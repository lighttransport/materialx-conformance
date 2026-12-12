import MtlxSpec.Xml
open MtlxSpec

/- OpenPBR 1.1.2 scattering graph. Inputs denote nodes, @interface ports or =literals.
Order in the XML is immaterial. Keep this transcription independent of the XML reader. -/
def expected : List (String × String × List String) := [
  ("subsurface_thin_walled_reflection_bsdf", "oren_nayar_diffuse_bsdf",
    ["color:subsurface_color_nonnegative", "roughness:@base_diffuse_roughness", "normal:@geometry_normal"]),
  ("subsurface_thin_walled_transmission_bsdf", "translucent_bsdf",
    ["color:subsurface_color_nonnegative", "normal:@geometry_normal"]),
  ("subsurface_scatter_anisotropy_half", "multiply",
    ["in1:@subsurface_scatter_anisotropy", "in2:=0.5"]),
  ("subsurface_thin_walled_mix", "add",
    ["in1:=0.5", "in2:subsurface_scatter_anisotropy_half"]),
  ("subsurface_thin_walled", "mix",
    ["fg:subsurface_thin_walled_transmission_bsdf", "bg:subsurface_thin_walled_reflection_bsdf", "mix:subsurface_thin_walled_mix"]),
  ("subsurface_bsdf", "subsurface_bsdf",
    ["color:subsurface_color_nonnegative", "radius:subsurface_radius_scaled", "anisotropy:@subsurface_scatter_anisotropy", "normal:@geometry_normal"]),
  ("diffuse_bsdf", "oren_nayar_diffuse_bsdf",
    ["weight:@base_weight", "color:base_color_nonnegative", "roughness:@base_diffuse_roughness", "normal:@geometry_normal", "energy_compensation:=true"]),
  ("subsurface_selector", "convert",
    ["in:@geometry_thin_walled"]),
  ("selected_subsurface", "mix",
    ["fg:subsurface_thin_walled", "bg:subsurface_bsdf", "mix:subsurface_selector"]),
  ("opaque_base", "mix",
    ["fg:selected_subsurface", "bg:diffuse_bsdf", "mix:@subsurface_weight"]),
  ("scaled_specular_F0", "multiply",
    ["in1:@specular_weight", "in2:specular_F0"]),
  ("if_transmission_tint", "ifgreater",
    ["value1:@transmission_depth", "value2:=0.0", "in1:=1.0, 1.0, 1.0", "in2:@transmission_color"]),
  ("dielectric_transmission", "dielectric_bsdf",
    ["tint:if_transmission_tint", "ior:modulated_eta_s", "roughness:main_roughness", "normal:@geometry_normal", "tangent:@geometry_tangent", "scatter_mode:=T"]),
  ("dielectric_volume_transmission", "layer",
    ["top:dielectric_transmission", "base:dielectric_volume"]),
  ("dielectric_substrate", "mix",
    ["fg:dielectric_volume_transmission", "bg:opaque_base", "mix:@transmission_weight"]),
  ("dielectric_reflection", "dielectric_bsdf",
    ["tint:@specular_color", "ior:modulated_eta_s", "roughness:main_roughness", "normal:@geometry_normal", "tangent:@geometry_tangent", "scatter_mode:=R"]),
  ("dielectric_reflection_tf", "dielectric_bsdf",
    ["tint:@specular_color", "ior:modulated_eta_s", "roughness:main_roughness", "normal:@geometry_normal", "tangent:@geometry_tangent", "scatter_mode:=R", "thinfilm_thickness:thin_film_thickness_nm", "thinfilm_ior:@thin_film_ior"]),
  ("dielectric_reflection_tf_mix", "mix",
    ["fg:dielectric_reflection_tf", "bg:dielectric_reflection", "mix:@thin_film_weight"]),
  ("dielectric_base", "layer",
    ["top:dielectric_reflection_tf_mix", "base:dielectric_substrate"]),
  ("metal_reflectivity", "multiply",
    ["in1:@base_color", "in2:@base_weight"]),
  ("metal_bsdf", "generalized_schlick_bsdf",
    ["weight:@specular_weight", "color0:metal_reflectivity", "color82:@specular_color", "roughness:main_roughness", "normal:@geometry_normal", "tangent:@geometry_tangent"]),
  ("metal_bsdf_tf", "generalized_schlick_bsdf",
    ["weight:@specular_weight", "color0:metal_reflectivity", "color82:@specular_color", "roughness:main_roughness", "normal:@geometry_normal", "tangent:@geometry_tangent", "thinfilm_thickness:thin_film_thickness_nm", "thinfilm_ior:@thin_film_ior"]),
  ("metal_bsdf_tf_mix", "mix",
    ["fg:metal_bsdf_tf", "bg:metal_bsdf", "mix:@thin_film_weight"]),
  ("base_substrate", "mix",
    ["fg:metal_bsdf_tf_mix", "bg:dielectric_base", "mix:@base_metalness"]),
  ("modulated_base_darkening", "mix",
    ["fg:base_darkening", "bg:=1.0, 1.0, 1.0", "mix:coat_weight_times_coat_darkening"]),
  ("darkened_base_substrate", "multiply",
    ["in1:base_substrate", "in2:modulated_base_darkening"]),
  ("coat_attenuation", "mix",
    ["fg:@coat_color", "bg:=1.0, 1.0, 1.0", "mix:@coat_weight"]),
  ("coat_substrate_attenuated", "multiply",
    ["in1:darkened_base_substrate", "in2:coat_attenuation"]),
  ("coat_bsdf", "dielectric_bsdf",
    ["weight:@coat_weight", "ior:@coat_ior", "roughness:coat_roughness_vector", "normal:@geometry_coat_normal", "tangent:@geometry_coat_tangent", "scatter_mode:=R"]),
  ("coat_layer", "layer",
    ["top:coat_bsdf", "base:coat_substrate_attenuated"]),
  ("fuzz_bsdf", "sheen_bsdf",
    ["weight:@fuzz_weight", "color:@fuzz_color", "roughness:@fuzz_roughness", "normal:@geometry_normal", "mode:=zeltner"]),
  ("fuzz_layer", "layer",
    ["top:fuzz_bsdf", "base:coat_layer"]),
  ("shader_constructor", "surface",
    ["bsdf:fuzz_layer", "edf:emission_edf", "opacity:@geometry_opacity", "thin_walled:@geometry_thin_walled"])]

def binding (e : Elem) : String :=
  let sources := [("nodename", ""), ("interfacename", "@"), ("value", "=")].filterMap
    fun (key, marker) => (e.attr? key.toList).map fun s => marker ++ String.ofList s
  String.ofList e.name ++ ":" ++ String.intercalate "|" sources

def unique (root : Elem) (name : String) : IO Elem := do
  let [e] := root.children.filter (·.name == name.toList)
    | throw (IO.userError s!"missing or duplicate {name}")
  return e

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected open_pbr_surface.mtlx")
  let .ok root := parseXml (← IO.FS.readFile path) | throw (IO.userError "invalid MaterialX")
  let graph ← unique root "NG_open_pbr_surface_surfaceshader"
  let out ← unique graph "out"
  unless graph.tag == "nodegraph" && out.tag == "output" &&
      out.attr? "nodename" == some "shader_constructor" do
    throw (IO.userError "wrong graph output")
  for (name, kind, ports) in expected do
    let n ← unique graph name
    let actual := (n.childrenOf "input").map binding
    unless n.tag == kind.toList && actual.mergeSort == ports.mergeSort do
      throw (IO.userError s!"OpenPBR drift at {name}, expected {kind} {ports}, got {String.ofList n.tag} {actual}")
  IO.println s!"OpenPBR scattering graph checked {expected.length} nodes"
