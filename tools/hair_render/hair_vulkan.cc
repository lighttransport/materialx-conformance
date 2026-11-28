// Vulkan compute parity check for the hair BSDF sample kernel.
// Usage: hair_vulkan_check <golden.csv> <shader.spv>
#include <vulkan/vulkan.h>

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace {
struct Params { float p[12]; };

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

bool readGolden(const std::string &path, std::vector<Params> &in,
                std::vector<double> &expected) {
  std::ifstream f(path);
  if (!f) return false;
  std::string line;
  std::getline(f, line);
  while (std::getline(f, line)) {
    std::istringstream ss(line);
    std::string cell;
    Params q;
    for (int i = 0; i < 12; ++i) {
      if (!std::getline(ss, cell, ',') || cell.empty()) return false;
      q.p[i] = static_cast<float>(strtod(cell.c_str(), nullptr));
    }
    if (!std::getline(ss, cell, ',') || cell.empty()) return false;
    in.push_back(q);
    expected.push_back(strtod(cell.c_str(), nullptr));
  }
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
}

int main(int argc, char **argv) {
  if (argc != 3) {
    std::fprintf(stderr, "usage: hair_vulkan_check <golden.csv> <shader.spv>\n");
    return 2;
  }
  std::vector<Params> inputs;
  std::vector<double> expected;
  std::vector<uint32_t> code;
  if (!readGolden(argv[1], inputs, expected) || !loadSpv(argv[2], code))
    return 2;

  VkInstanceCreateInfo ici{};
  ici.sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO;
  VkInstance inst = nullptr;
  if (vkCreateInstance(&ici, nullptr, &inst) != VK_SUCCESS) {
    std::fprintf(stderr, "vkCreateInstance failed\n");
    return 1;
  }
  uint32_t nd = 0;
  vkEnumeratePhysicalDevices(inst, &nd, nullptr);
  std::vector<VkPhysicalDevice> devs(nd);
  vkEnumeratePhysicalDevices(inst, &nd, devs.data());
  VkPhysicalDevice phys = nullptr;
  uint32_t qfam = UINT32_MAX;
  std::string devName = "unknown";
  for (auto d : devs) {
    uint32_t q = pickQueue(d);
    if (q == UINT32_MAX) continue;
    VkPhysicalDeviceProperties props{};
    vkGetPhysicalDeviceProperties(d, &props);
    if (!phys || props.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU) {
      phys = d; qfam = q; devName = props.deviceName;
    }
  }
  if (!phys) {
    std::fprintf(stderr, "no Vulkan compute device\n");
    vkDestroyInstance(inst, nullptr);
    return 1;
  }

  const float qp = 1.0f;
  VkDeviceQueueCreateInfo qci{};
  qci.sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO;
  qci.queueFamilyIndex = qfam;
  qci.queueCount = 1;
  qci.pQueuePriorities = &qp;
  VkDeviceCreateInfo dci{};
  dci.sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO;
  dci.queueCreateInfoCount = 1;
  dci.pQueueCreateInfos = &qci;
  VkDevice dev = nullptr;
  if (vkCreateDevice(phys, &dci, nullptr, &dev) != VK_SUCCESS) return 1;
  VkQueue queue = nullptr;
  vkGetDeviceQueue(dev, qfam, 0, &queue);

  auto makeBuffer = [&](VkDeviceSize size, VkBufferUsageFlags usage,
                        VkBuffer &buf, VkDeviceMemory &mem) {
    VkBufferCreateInfo bci{};
    bci.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO;
    bci.size = size;
    bci.usage = usage;
    bci.sharingMode = VK_SHARING_MODE_EXCLUSIVE;
    if (vkCreateBuffer(dev, &bci, nullptr, &buf) != VK_SUCCESS) return false;
    VkMemoryRequirements req{};
    vkGetBufferMemoryRequirements(dev, buf, &req);
    uint32_t mt = UINT32_MAX;
    VkPhysicalDeviceMemoryProperties mp{};
    vkGetPhysicalDeviceMemoryProperties(phys, &mp);
    const VkMemoryPropertyFlags want = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                       VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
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
  };

  VkBuffer inBuf, outBuf;
  VkDeviceMemory inMem, outMem;
  const auto inSize = static_cast<VkDeviceSize>(inputs.size() * sizeof(Params));
  const auto outSize = static_cast<VkDeviceSize>(inputs.size() * sizeof(float));
  if (!makeBuffer(inSize, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, inBuf, inMem) ||
      !makeBuffer(outSize, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, outBuf, outMem)) {
    std::fprintf(stderr, "buffer allocation failed\n");
    return 1;
  }
  void *mapped = nullptr;
  vkMapMemory(dev, inMem, 0, inSize, 0, &mapped);
  std::memcpy(mapped, inputs.data(), inSize);
  vkUnmapMemory(dev, inMem);

  VkShaderModuleCreateInfo sci{};
  sci.sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO;
  sci.codeSize = code.size() * sizeof(uint32_t);
  sci.pCode = code.data();
  VkShaderModule mod = nullptr;
  if (vkCreateShaderModule(dev, &sci, nullptr, &mod) != VK_SUCCESS) return 1;

  VkDescriptorSetLayoutBinding bind[2]{};
  for (int i = 0; i < 2; ++i) {
    bind[i].binding = static_cast<uint32_t>(i);
    bind[i].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
    bind[i].descriptorCount = 1;
    bind[i].stageFlags = VK_SHADER_STAGE_COMPUTE_BIT;
  }
  VkDescriptorSetLayoutCreateInfo dsl{};
  dsl.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO;
  dsl.bindingCount = 2;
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
    std::fprintf(stderr, "pipeline creation failed\n");
    return 1;
  }

  VkDescriptorPoolSize ps{VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 2};
  VkDescriptorPoolCreateInfo dpi{};
  dpi.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO;
  dpi.maxSets = 1;
  dpi.poolSizeCount = 1;
  dpi.pPoolSizes = &ps;
  VkDescriptorPool pool = nullptr;
  vkCreateDescriptorPool(dev, &dpi, nullptr, &pool);
  VkDescriptorSetAllocateInfo dai{};
  dai.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO;
  dai.descriptorPool = pool;
  dai.descriptorSetCount = 1;
  dai.pSetLayouts = &layout;
  VkDescriptorSet set = nullptr;
  vkAllocateDescriptorSets(dev, &dai, &set);
  VkDescriptorBufferInfo bi[2] = {{inBuf, 0, inSize}, {outBuf, 0, outSize}};
  VkWriteDescriptorSet w[2]{};
  for (int i = 0; i < 2; ++i) {
    w[i].sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET;
    w[i].dstSet = set;
    w[i].dstBinding = static_cast<uint32_t>(i);
    w[i].descriptorCount = 1;
    w[i].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
    w[i].pBufferInfo = &bi[i];
  }
  vkUpdateDescriptorSets(dev, 2, w, 0, nullptr);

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
  vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe);
  vkCmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pl, 0, 1, &set, 0, nullptr);
  vkCmdDispatch(cb, static_cast<uint32_t>((inputs.size() + 63) / 64), 1, 1);
  vkEndCommandBuffer(cb);
  VkSubmitInfo si{};
  si.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO;
  si.commandBufferCount = 1;
  si.pCommandBuffers = &cb;
  vkQueueSubmit(queue, 1, &si, nullptr);
  vkQueueWaitIdle(queue);

  std::vector<float> got(inputs.size());
  vkMapMemory(dev, outMem, 0, outSize, 0, &mapped);
  std::memcpy(got.data(), mapped, outSize);
  vkUnmapMemory(dev, outMem);

  double worstAbs = 0.0, worstRel = 0.0;
  bool ok = true;
  for (size_t i = 0; i < got.size(); ++i) {
    const double d = std::abs(static_cast<double>(got[i]) - expected[i]);
    const double r = d / std::max(1.0, std::abs(expected[i]));
    worstAbs = std::max(worstAbs, d);
    worstRel = std::max(worstRel, r);
    if (!std::isfinite(got[i]) || r > 1e-4) {
      if (ok) std::fprintf(stderr, "first mismatch case %zu: gpu=%.9g expected=%.9g\n",
                           i, got[i], expected[i]);
      ok = false;
    }
  }
  std::printf("hair renderer Vulkan parity (%s): %zu cases, worst |err| = %.3e, "
              "worst rel = %.3e%s\n", devName.c_str(), got.size(), worstAbs,
              worstRel, ok ? "" : " FAILED");

  vkFreeMemory(dev, inMem, nullptr);
  vkFreeMemory(dev, outMem, nullptr);
  vkDestroyBuffer(dev, inBuf, nullptr);
  vkDestroyBuffer(dev, outBuf, nullptr);
  vkDestroyCommandPool(dev, cp, nullptr);
  vkDestroyDescriptorPool(dev, pool, nullptr);
  vkDestroyDescriptorSetLayout(dev, layout, nullptr);
  vkDestroyPipeline(dev, pipe, nullptr);
  vkDestroyPipelineLayout(dev, pl, nullptr);
  vkDestroyShaderModule(dev, mod, nullptr);
  vkDestroyDevice(dev, nullptr);
  vkDestroyInstance(inst, nullptr);
  return ok ? 0 : 1;
}
