/* Vulkan replay of verified_sincos.glsl against the CPU mtlx_verified_sincos.
 *
 * Usage: vk_sincos_harness SPV STRIDE [DEVICE-SUBSTRING]
 * Checks inputs k * STRIDE (k = 0 .. ceil(2^32 / STRIDE) - 1) plus a fixed
 * edge-case list, requiring bit-identical sin/cos/invalid results. STRIDE 1
 * is exhaustive. Returns 77 when no Vulkan device is available.
 */
#include "verified_math.h"
#include "verified_float.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <vulkan/vulkan.h>

#define CHECK(x) do { VkResult r_ = (x); if (r_ != VK_SUCCESS) { \
    fprintf(stderr, "%s failed: %d\n", #x, (int)r_); return 2; } } while (0)
#define GROUP 64u
#define BATCH (65535u * GROUP)

typedef struct { uint32_t base, stride, count; } Push;

static uint32_t *load_spv(const char *path, size_t *size) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
    uint32_t *buf = malloc((size_t)n);
    if (buf && fread(buf, 1, (size_t)n, f) != (size_t)n) { free(buf); buf = NULL; }
    fclose(f); *size = (size_t)n;
    return buf;
}

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    if (!mtlx_verified_float_supported()) return 77;
    uint32_t stride = (uint32_t)strtoul(argv[2], NULL, 10);
    const char *want = argc > 3 ? argv[3] : NULL;
    if (!stride) return 2;
    size_t spv_size; uint32_t *spv = load_spv(argv[1], &spv_size);
    if (!spv) { fprintf(stderr, "cannot read %s\n", argv[1]); return 2; }

    VkApplicationInfo app = {VK_STRUCTURE_TYPE_APPLICATION_INFO, NULL, "vk_sincos", 1, NULL, 0, VK_API_VERSION_1_1};
    VkInstanceCreateInfo ici = {VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, NULL, 0, &app, 0, NULL, 0, NULL};
    VkInstance inst;
    if (vkCreateInstance(&ici, NULL, &inst) != VK_SUCCESS) return 77;
    uint32_t ndev = 0; vkEnumeratePhysicalDevices(inst, &ndev, NULL);
    if (!ndev) return 77;
    VkPhysicalDevice devs[16]; if (ndev > 16) ndev = 16;
    vkEnumeratePhysicalDevices(inst, &ndev, devs);
    VkPhysicalDevice pd = VK_NULL_HANDLE; VkPhysicalDeviceProperties props;
    for (uint32_t i = 0; i < ndev; ++i) {
        vkGetPhysicalDeviceProperties(devs[i], &props);
        if (!want || strstr(props.deviceName, want)) { pd = devs[i]; break; }
    }
    if (!pd) { fprintf(stderr, "no device matching %s\n", want); return 77; }
    vkGetPhysicalDeviceProperties(pd, &props);
    VkPhysicalDeviceFloatControlsProperties fc; memset(&fc, 0, sizeof fc); fc.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FLOAT_CONTROLS_PROPERTIES;
    VkPhysicalDeviceProperties2 p2; memset(&p2, 0, sizeof p2); p2.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2; p2.pNext = &fc;
    vkGetPhysicalDeviceProperties2(pd, &p2);
    printf("device: %s (denormPreserve32=%u, denormFTZ32=%u, RTE32=%u)\n", props.deviceName,
           fc.shaderDenormPreserveFloat32, fc.shaderDenormFlushToZeroFloat32, fc.shaderRoundingModeRTEFloat32);

    uint32_t nq = 0; vkGetPhysicalDeviceQueueFamilyProperties(pd, &nq, NULL);
    VkQueueFamilyProperties qf[16]; if (nq > 16) nq = 16;
    vkGetPhysicalDeviceQueueFamilyProperties(pd, &nq, qf);
    uint32_t qfi = UINT32_MAX;
    for (uint32_t i = 0; i < nq; ++i) if (qf[i].queueFlags & VK_QUEUE_COMPUTE_BIT) { qfi = i; break; }
    if (qfi == UINT32_MAX) return 77;
    float prio = 1.0f;
    VkDeviceQueueCreateInfo qci = {VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, NULL, 0, qfi, 1, &prio};
    VkDeviceCreateInfo dci = {VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, NULL, 0, 1, &qci, 0, NULL, 0, NULL, NULL};
    VkDevice dev; CHECK(vkCreateDevice(pd, &dci, NULL, &dev));
    VkQueue queue; vkGetDeviceQueue(dev, qfi, 0, &queue);

    VkDeviceSize bytes = (VkDeviceSize)BATCH * 3 * sizeof(uint32_t);
    VkBufferCreateInfo bci = {VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, NULL, 0, bytes,
        VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, VK_SHARING_MODE_EXCLUSIVE, 0, NULL};
    VkBuffer buf; CHECK(vkCreateBuffer(dev, &bci, NULL, &buf));
    VkMemoryRequirements mr; vkGetBufferMemoryRequirements(dev, buf, &mr);
    VkPhysicalDeviceMemoryProperties mp; vkGetPhysicalDeviceMemoryProperties(pd, &mp);
    uint32_t mt = UINT32_MAX;
    for (uint32_t i = 0; i < mp.memoryTypeCount; ++i) {
        VkMemoryPropertyFlags f = mp.memoryTypes[i].propertyFlags;
        if ((mr.memoryTypeBits & (1u << i)) && (f & VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT) &&
            (f & VK_MEMORY_PROPERTY_HOST_COHERENT_BIT)) { mt = i; break; }
    }
    if (mt == UINT32_MAX) return 2;
    VkMemoryAllocateInfo mai = {VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, NULL, mr.size, mt};
    VkDeviceMemory mem; CHECK(vkAllocateMemory(dev, &mai, NULL, &mem));
    CHECK(vkBindBufferMemory(dev, buf, mem, 0));
    uint32_t *out; CHECK(vkMapMemory(dev, mem, 0, bytes, 0, (void **)&out));

    VkDescriptorSetLayoutBinding b = {0, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, NULL};
    VkDescriptorSetLayoutCreateInfo dl = {VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, NULL, 0, 1, &b};
    VkDescriptorSetLayout dsl; CHECK(vkCreateDescriptorSetLayout(dev, &dl, NULL, &dsl));
    VkPushConstantRange pcr = {VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(Push)};
    VkPipelineLayoutCreateInfo plci = {VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, NULL, 0, 1, &dsl, 1, &pcr};
    VkPipelineLayout pl; CHECK(vkCreatePipelineLayout(dev, &plci, NULL, &pl));
    VkShaderModuleCreateInfo smci = {VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, NULL, 0, spv_size, spv};
    VkShaderModule sm; CHECK(vkCreateShaderModule(dev, &smci, NULL, &sm));
    VkComputePipelineCreateInfo cpci = {VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO, NULL, 0,
        {VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, NULL, 0, VK_SHADER_STAGE_COMPUTE_BIT, sm, "main", NULL},
        pl, VK_NULL_HANDLE, 0};
    VkPipeline pipe; CHECK(vkCreateComputePipelines(dev, VK_NULL_HANDLE, 1, &cpci, NULL, &pipe));
    VkDescriptorPoolSize ps = {VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1};
    VkDescriptorPoolCreateInfo dpci = {VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, NULL, 0, 1, 1, &ps};
    VkDescriptorPool dp; CHECK(vkCreateDescriptorPool(dev, &dpci, NULL, &dp));
    VkDescriptorSetAllocateInfo dsai = {VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO, NULL, dp, 1, &dsl};
    VkDescriptorSet ds; CHECK(vkAllocateDescriptorSets(dev, &dsai, &ds));
    VkDescriptorBufferInfo dbi = {buf, 0, bytes};
    VkWriteDescriptorSet w = {VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, NULL, ds, 0, 0, 1,
        VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, NULL, &dbi, NULL};
    vkUpdateDescriptorSets(dev, 1, &w, 0, NULL);
    VkCommandPoolCreateInfo cpi = {VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, NULL,
        VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT, qfi};
    VkCommandPool cp; CHECK(vkCreateCommandPool(dev, &cpi, NULL, &cp));
    VkCommandBufferAllocateInfo cbai = {VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, NULL, cp,
        VK_COMMAND_BUFFER_LEVEL_PRIMARY, 1};
    VkCommandBuffer cb; CHECK(vkAllocateCommandBuffers(dev, &cbai, &cb));
    VkFenceCreateInfo fci = {VK_STRUCTURE_TYPE_FENCE_CREATE_INFO, NULL, 0};
    VkFence fence; CHECK(vkCreateFence(dev, &fci, NULL, &fence));

    static const uint32_t edges[] = {0, 1, 0x007fffff, 0x00800000, 0x39800000, 0x39800001, 0x3f490fdb,
        0x3fc90fda, 0x3fc90fdb, 0x3fc90fdc, 0x40490fdb, 0x5a8a2e8b, 0x7f7fffff, 0x7f800000,
        0x7f800001, 0x7fc00000, 0x7fffffff};
    uint64_t total = ((UINT64_C(1) << 32) + stride - 1) / stride, checked = 0;
    /* pass 0: edge list (each as a 1-element batch, both signs); pass 1: strided sweep */
    uint64_t nedge = 2 * sizeof edges / sizeof edges[0];
    for (uint64_t k = 0; k < nedge + total;) {
        Push push;
        if (k < nedge) { uint32_t e = edges[k / 2] | (k & 1 ? 0x80000000u : 0); push = (Push){e, 1, 1}; }
        else {
            uint64_t idx = k - nedge, n = total - idx < BATCH ? total - idx : BATCH;
            push = (Push){(uint32_t)(idx * stride), stride, (uint32_t)n};
        }
        VkCommandBufferBeginInfo bi = {VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO, NULL,
            VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT, NULL};
        CHECK(vkResetCommandBuffer(cb, 0));
        CHECK(vkBeginCommandBuffer(cb, &bi));
        vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe);
        vkCmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pl, 0, 1, &ds, 0, NULL);
        vkCmdPushConstants(cb, pl, VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof push, &push);
        vkCmdDispatch(cb, (push.count + GROUP - 1) / GROUP, 1, 1);
        VkMemoryBarrier mb = {VK_STRUCTURE_TYPE_MEMORY_BARRIER, NULL, VK_ACCESS_SHADER_WRITE_BIT, VK_ACCESS_HOST_READ_BIT};
        vkCmdPipelineBarrier(cb, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_HOST_BIT, 0, 1, &mb, 0, NULL, 0, NULL);
        CHECK(vkEndCommandBuffer(cb));
        VkSubmitInfo si = {VK_STRUCTURE_TYPE_SUBMIT_INFO, NULL, 0, NULL, NULL, 1, &cb, 0, NULL};
        CHECK(vkQueueSubmit(queue, 1, &si, fence));
        CHECK(vkWaitForFences(dev, 1, &fence, VK_TRUE, UINT64_MAX));
        CHECK(vkResetFences(dev, 1, &fence));
        for (uint32_t i = 0; i < push.count; ++i) {
            uint32_t x = push.base + i * push.stride;
            MtlxVerifiedSinCos ref;
            if (!mtlx_verified_sincos(x, &ref)) return 2;
            if (out[3 * i] != ref.sin_bits || out[3 * i + 1] != ref.cos_bits || out[3 * i + 2] != ref.invalid) {
                fprintf(stderr, "FAIL %08" PRIx32 ": gpu %08" PRIx32 ",%08" PRIx32 "/%u cpu %08" PRIx32
                        ",%08" PRIx32 "/%u\n", x, out[3 * i], out[3 * i + 1], out[3 * i + 2],
                        ref.sin_bits, ref.cos_bits, ref.invalid);
                return 1;
            }
        }
        checked += push.count;
        k += k < nedge ? 1 : push.count;
    }
    printf("PASS: %" PRIu64 " inputs (stride %" PRIu32 ", %" PRIu64 " edge cases) bit-identical to CPU on %s\n",
           checked, stride, nedge, props.deviceName);
    vkDestroyFence(dev, fence, NULL); vkDestroyCommandPool(dev, cp, NULL);
    vkDestroyDescriptorPool(dev, dp, NULL); vkDestroyPipeline(dev, pipe, NULL);
    vkDestroyShaderModule(dev, sm, NULL); vkDestroyPipelineLayout(dev, pl, NULL);
    vkDestroyDescriptorSetLayout(dev, dsl, NULL); vkUnmapMemory(dev, mem);
    vkFreeMemory(dev, mem, NULL); vkDestroyBuffer(dev, buf, NULL);
    vkDestroyDevice(dev, NULL); vkDestroyInstance(inst, NULL);
    free(spv);
    return 0;
}
