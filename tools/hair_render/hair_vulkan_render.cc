// Vulkan compute ribbon renderer: uses the CPU tessellation from ribbon.cc,
// the shared log-domain BSDF kernel, and writes a PPM image.
// Usage: hair_vulkan_render <scene> <w> <h> <seed> <shader.spv> <out.ppm>
#include <vulkan/vulkan.h>

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>

#include "ribbon.h"

namespace {
struct Params { int w, h, n; };

bool loadSpv(const std::string &path, std::vector<uint32_t> &code) {
  std::ifstream in(path, std::ios::binary);
  if (!in) return false;
  in.seekg(0, std::ios::end);
  const auto n = in.tellg();
  if (n <= 0 || n % 4 != 0) return false;
  in.seekg(0);
  code.resize(static_cast<size_t>(n) / 4);
  in.read(reinterpret_cast<char *>(code.data()), n);
  return true;
}

uint32_t pickQueue(VkPhysicalDevice dev) {
  uint32_t n = 0;
  vkGetPhysicalDeviceQueueFamilyProperties(dev, &n, nullptr);
  std::vector<VkQueueFamilyProperties> props(n);
  vkGetPhysicalDeviceQueueFamilyProperties(dev, &n, props.data());
  for (uint32_t i = 0; i < n; ++i)
    if (props[i].queueFlags & VK_QUEUE_COMPUTE_BIT) return i;
  return UINT32_MAX;
}

bool makeBuffer(VkDevice dev, VkPhysicalDevice phys, VkDeviceSize size,
                VkBuffer &buf, VkDeviceMemory &mem) {
  VkBufferCreateInfo bci{};
  bci.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO;
  bci.size = size;
  bci.usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;
  bci.sharingMode = VK_SHARING_MODE_EXCLUSIVE;
  if (vkCreateBuffer(dev, &bci, nullptr, &buf) != VK_SUCCESS) return false;
  VkMemoryRequirements req{};
  vkGetBufferMemoryRequirements(dev, buf, &req);
  VkPhysicalDeviceMemoryProperties mp{};
  vkGetPhysicalDeviceMemoryProperties(phys, &mp);
  const VkMemoryPropertyFlags want = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                     VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
  uint32_t mt = UINT32_MAX;
  for (uint32_t i = 0; i < mp.memoryTypeCount; ++i)
    if ((req.memoryTypeBits & (1u << i)) && (mp.memoryTypes[i].propertyFlags & want) == want)
      mt = i;
  if (mt == UINT32_MAX) return false;
  VkMemoryAllocateInfo ai{};
  ai.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO;
  ai.allocationSize = req.size;
  ai.memoryTypeIndex = mt;
  if (vkAllocateMemory(dev, &ai, nullptr, &mem) != VK_SUCCESS) return false;
  return vkBindBufferMemory(dev, buf, mem, 0) == VK_SUCCESS;
}

void upload(VkDevice dev, VkDeviceMemory mem, VkDeviceSize size,
            const void *data) {
  void *mapped = nullptr;
  vkMapMemory(dev, mem, 0, size, 0, &mapped);
  std::memcpy(mapped, data, static_cast<size_t>(size));
  vkUnmapMemory(dev, mem);
}
}

int main(int argc, char **argv) {
  if (argc != 7) {
    std::fprintf(stderr, "usage: hair_vulkan_render <scene> <w> <h> <seed> "
                         "<shader.spv> <out.ppm>\n");
    return 2;
  }
  const std::string scene = argv[1];
  const int w = std::atoi(argv[2]), h = std::atoi(argv[3]);
  const unsigned seed = static_cast<unsigned>(strtoul(argv[4], nullptr, 10));
  std::vector<uint32_t> code;
  if (!loadSpv(argv[5], code)) return 2;
  const auto quads = tessellateRibbons(scene, seed, w, h);
  if (quads.empty()) return 2;
  std::vector<RibbonVertex> vertices;
  std::vector<HairMaterial> materials;
  vertices.reserve(quads.size() * 4);
  materials.reserve(quads.size());
  for (const auto &q : quads) {
    for (int i = 0; i < 4; ++i) vertices.push_back(q.v[i]);
    materials.push_back(q.mat);
  }
  const Params cpuParams{w, h, static_cast<int>(quads.size())};

  VkInstanceCreateInfo ici{};
  ici.sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO;
  VkInstance inst = nullptr;
  if (vkCreateInstance(&ici, nullptr, &inst) != VK_SUCCESS) return 1;
  uint32_t nd = 0;
  vkEnumeratePhysicalDevices(inst, &nd, nullptr);
  std::vector<VkPhysicalDevice> devs(nd);
  vkEnumeratePhysicalDevices(inst, &nd, devs.data());
  VkPhysicalDevice phys = nullptr;
  uint32_t qfam = UINT32_MAX;
  std::string devName = "unknown";
  for (auto d : devs) {
    const uint32_t q = pickQueue(d);
    if (q == UINT32_MAX) continue;
    VkPhysicalDeviceProperties props{};
    vkGetPhysicalDeviceProperties(d, &props);
    if (!phys || props.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU) {
      phys = d; qfam = q; devName = props.deviceName;
    }
  }
  if (!phys) return 1;

  const float prio = 1.0f;
  VkDeviceQueueCreateInfo qci{};
  qci.sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO;
  qci.queueFamilyIndex = qfam;
  qci.queueCount = 1;
  qci.pQueuePriorities = &prio;
  VkDeviceCreateInfo dci{};
  dci.sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO;
  dci.queueCreateInfoCount = 1;
  dci.pQueueCreateInfos = &qci;
  VkDevice dev = nullptr;
  if (vkCreateDevice(phys, &dci, nullptr, &dev) != VK_SUCCESS) return 1;
  VkQueue queue = nullptr;
  vkGetDeviceQueue(dev, qfam, 0, &queue);

  const VkDeviceSize vbSize = vertices.size() * sizeof(RibbonVertex);
  const VkDeviceSize mbSize = materials.size() * sizeof(HairMaterial);
  const VkDeviceSize pbSize = sizeof(Params);
  VkBuffer vb, mb, pb;
  VkDeviceMemory vm, mm, pm;
  if (!makeBuffer(dev, phys, vbSize, vb, vm) ||
      !makeBuffer(dev, phys, mbSize, mb, mm) ||
      !makeBuffer(dev, phys, pbSize, pb, pm)) return 1;
  upload(dev, vm, vbSize, vertices.data());
  upload(dev, mm, mbSize, materials.data());
  upload(dev, pm, pbSize, &cpuParams);

  VkImageCreateInfo ii{};
  ii.sType = VK_STRUCTURE_TYPE_IMAGE_CREATE_INFO;
  ii.imageType = VK_IMAGE_TYPE_2D;
  ii.format = VK_FORMAT_R8G8B8A8_UNORM;
  ii.extent = {static_cast<uint32_t>(w), static_cast<uint32_t>(h), 1};
  ii.mipLevels = 1;
  ii.arrayLayers = 1;
  ii.samples = VK_SAMPLE_COUNT_1_BIT;
  ii.tiling = VK_IMAGE_TILING_LINEAR;
  ii.usage = VK_IMAGE_USAGE_STORAGE_BIT | VK_IMAGE_USAGE_TRANSFER_SRC_BIT;
  ii.sharingMode = VK_SHARING_MODE_EXCLUSIVE;
  ii.initialLayout = VK_IMAGE_LAYOUT_UNDEFINED;
  VkImage image = nullptr;
  if (vkCreateImage(dev, &ii, nullptr, &image) != VK_SUCCESS) return 1;
  VkMemoryRequirements req{};
  vkGetImageMemoryRequirements(dev, image, &req);
  VkPhysicalDeviceMemoryProperties mp{};
  vkGetPhysicalDeviceMemoryProperties(phys, &mp);
  const VkMemoryPropertyFlags want = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                     VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
  uint32_t mt = UINT32_MAX;
  for (uint32_t i = 0; i < mp.memoryTypeCount; ++i)
    if ((req.memoryTypeBits & (1u << i)) && (mp.memoryTypes[i].propertyFlags & want) == want)
      mt = i;
  if (mt == UINT32_MAX) return 1;
  VkMemoryAllocateInfo ai{};
  ai.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO;
  ai.allocationSize = req.size;
  ai.memoryTypeIndex = mt;
  VkDeviceMemory imageMem = nullptr;
  if (vkAllocateMemory(dev, &ai, nullptr, &imageMem) != VK_SUCCESS) return 1;
  if (vkBindImageMemory(dev, image, imageMem, 0) != VK_SUCCESS) return 1;

  VkImageViewCreateInfo vi{};
  vi.sType = VK_STRUCTURE_TYPE_IMAGE_VIEW_CREATE_INFO;
  vi.image = image;
  vi.viewType = VK_IMAGE_VIEW_TYPE_2D;
  vi.format = VK_FORMAT_R8G8B8A8_UNORM;
  vi.subresourceRange = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 1, 0, 1};
  VkImageView view = nullptr;
  vkCreateImageView(dev, &vi, nullptr, &view);

  VkShaderModuleCreateInfo sci{};
  sci.sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO;
  sci.codeSize = code.size() * sizeof(uint32_t);
  sci.pCode = code.data();
  VkShaderModule mod = nullptr;
  vkCreateShaderModule(dev, &sci, nullptr, &mod);

  VkDescriptorSetLayoutBinding bind[4]{};
  for (int i = 0; i < 3; ++i) {
    bind[i].binding = static_cast<uint32_t>(i);
    bind[i].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
    bind[i].descriptorCount = 1;
    bind[i].stageFlags = VK_SHADER_STAGE_COMPUTE_BIT;
  }
  bind[3].binding = 3;
  bind[3].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_IMAGE;
  bind[3].descriptorCount = 1;
  bind[3].stageFlags = VK_SHADER_STAGE_COMPUTE_BIT;
  VkDescriptorSetLayoutCreateInfo dsl{};
  dsl.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO;
  dsl.bindingCount = 4;
  dsl.pBindings = bind;
  VkDescriptorSetLayout layout = nullptr;
  vkCreateDescriptorSetLayout(dev, &dsl, nullptr, &layout);
  VkPipelineLayoutCreateInfo pli{};
  pli.sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO;
  pli.setLayoutCount = 1;
  pli.pSetLayouts = &layout;
  VkPipelineLayout pl = nullptr;
  vkCreatePipelineLayout(dev, &pli, nullptr, &pl);
  VkComputePipelineCreateInfo cpi{};
  cpi.sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO;
  cpi.stage.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO;
  cpi.stage.stage = VK_SHADER_STAGE_COMPUTE_BIT;
  cpi.stage.module = mod;
  cpi.stage.pName = "main";
  cpi.layout = pl;
  VkPipeline pipe = nullptr;
  if (vkCreateComputePipelines(dev, nullptr, 1, &cpi, nullptr, &pipe) != VK_SUCCESS) {
    std::fprintf(stderr, "Vulkan render pipeline failed\n");
    return 1;
  }

  VkDescriptorPoolSize ps[2] = {
      {VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 3},
      {VK_DESCRIPTOR_TYPE_STORAGE_IMAGE, 1}};
  VkDescriptorPoolCreateInfo dpi{};
  dpi.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO;
  dpi.maxSets = 1;
  dpi.poolSizeCount = 2;
  dpi.pPoolSizes = ps;
  VkDescriptorPool pool = nullptr;
  vkCreateDescriptorPool(dev, &dpi, nullptr, &pool);
  VkDescriptorSetAllocateInfo dai{};
  dai.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO;
  dai.descriptorPool = pool;
  dai.descriptorSetCount = 1;
  dai.pSetLayouts = &layout;
  VkDescriptorSet set = nullptr;
  vkAllocateDescriptorSets(dev, &dai, &set);
  VkDescriptorBufferInfo bi[3] = {{vb, 0, vbSize}, {mb, 0, mbSize}, {pb, 0, pbSize}};
  VkDescriptorImageInfo di{};
  di.imageView = view;
  di.imageLayout = VK_IMAGE_LAYOUT_GENERAL;
  VkWriteDescriptorSet wr[4]{};
  for (int i = 0; i < 3; ++i) {
    wr[i].sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET;
    wr[i].dstSet = set;
    wr[i].dstBinding = static_cast<uint32_t>(i);
    wr[i].descriptorCount = 1;
    wr[i].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
    wr[i].pBufferInfo = &bi[i];
  }
  wr[3].sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET;
  wr[3].dstSet = set;
  wr[3].dstBinding = 3;
  wr[3].descriptorCount = 1;
  wr[3].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_IMAGE;
  wr[3].pImageInfo = &di;
  vkUpdateDescriptorSets(dev, 4, wr, 0, nullptr);

  VkCommandPoolCreateInfo cpi2{};
  cpi2.sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO;
  cpi2.queueFamilyIndex = qfam;
  VkCommandPool cp = nullptr;
  vkCreateCommandPool(dev, &cpi2, nullptr, &cp);
  VkCommandBufferAllocateInfo cbai{};
  cbai.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO;
  cbai.commandPool = cp;
  cbai.level = VK_COMMAND_BUFFER_LEVEL_PRIMARY;
  cbai.commandBufferCount = 1;
  VkCommandBuffer cb = nullptr;
  vkAllocateCommandBuffers(dev, &cbai, &cb);
  VkCommandBufferBeginInfo cbi{};
  cbi.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO;
  vkBeginCommandBuffer(cb, &cbi);
  VkImageMemoryBarrier bar{};
  bar.sType = VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER;
  bar.oldLayout = VK_IMAGE_LAYOUT_UNDEFINED;
  bar.newLayout = VK_IMAGE_LAYOUT_GENERAL;
  bar.image = image;
  bar.subresourceRange = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 1, 0, 1};
  bar.dstAccessMask = VK_ACCESS_SHADER_WRITE_BIT;
  vkCmdPipelineBarrier(cb, VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT,
                       VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 0, nullptr,
                       0, nullptr, 1, &bar);
  vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe);
  vkCmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pl, 0, 1, &set, 0, nullptr);
  vkCmdDispatch(cb, (w + 7) / 8, (h + 7) / 8, 1);
  vkEndCommandBuffer(cb);
  VkSubmitInfo si{};
  si.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO;
  si.commandBufferCount = 1;
  si.pCommandBuffers = &cb;
  vkQueueSubmit(queue, 1, &si, nullptr);
  vkQueueWaitIdle(queue);

  VkImageSubresource sub{};
  sub.aspectMask = VK_IMAGE_ASPECT_COLOR_BIT;
  VkSubresourceLayout layoutInfo{};
  vkGetImageSubresourceLayout(dev, image, &sub, &layoutInfo);
  void *pixels = nullptr;
  vkMapMemory(dev, imageMem, 0, VK_WHOLE_SIZE, 0, &pixels);
  auto *base = static_cast<unsigned char *>(pixels);
  std::vector<unsigned char> rgb(static_cast<size_t>(w) * h * 3);
  for (int y = 0; y < h; ++y) {
    auto *row = base + layoutInfo.offset + static_cast<size_t>(y) * layoutInfo.rowPitch;
    for (int x = 0; x < w; ++x) {
      rgb[(static_cast<size_t>(y) * w + x) * 3] = row[x * 4];
      rgb[(static_cast<size_t>(y) * w + x) * 3 + 1] = row[x * 4 + 1];
      rgb[(static_cast<size_t>(y) * w + x) * 3 + 2] = row[x * 4 + 2];
    }
  }
  vkUnmapMemory(dev, imageMem);
  std::ofstream out(argv[6], std::ios::binary);
  out << "P6\n" << w << ' ' << h << "\n255\n";
  out.write(reinterpret_cast<const char *>(rgb.data()), rgb.size());
  if (!out.good()) return 1;
  std::printf("hair Vulkan render (%s): %dx%d -> %s\n", devName.c_str(), w, h,
              argv[6]);

  vkFreeMemory(dev, vm, nullptr);
  vkFreeMemory(dev, mm, nullptr);
  vkFreeMemory(dev, pm, nullptr);
  vkFreeMemory(dev, imageMem, nullptr);
  vkDestroyBuffer(dev, vb, nullptr);
  vkDestroyBuffer(dev, mb, nullptr);
  vkDestroyBuffer(dev, pb, nullptr);
  vkDestroyImage(dev, image, nullptr);
  vkDestroyImageView(dev, view, nullptr);
  vkDestroyCommandPool(dev, cp, nullptr);
  vkDestroyDescriptorPool(dev, pool, nullptr);
  vkDestroyDescriptorSetLayout(dev, layout, nullptr);
  vkDestroyPipeline(dev, pipe, nullptr);
  vkDestroyPipelineLayout(dev, pl, nullptr);
  vkDestroyShaderModule(dev, mod, nullptr);
  vkDestroyDevice(dev, nullptr);
  vkDestroyInstance(inst, nullptr);
  return 0;
}
