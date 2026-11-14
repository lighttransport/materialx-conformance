cmake_minimum_required(VERSION 3.16)
project(materialx_conformance NONE)
enable_testing()

# This project has no C++ of its own: CMake is only a ctest runner for the Lean
# proofs and the conformance scripts. Implementations under test are external.
#
#   -DLIGHTUSD_ROOT=<LightUSD checkout>        (native vector copy check)
#   -DLIGHTUSD_BUILD_DIR=<LightUSD build dir>  (lmtlxinfo, test_mtlx_lean_vectors)
#   -DLIGHTRT_ROOT=<LightRT checkout>          (node evaluation vectors)
#   -DMATERIALX_ROOT=<MaterialX checkout>      (TestSuite / Examples corpus)
#   -DORACLE_PYTHON=python3 -DORACLE_PYTHONPATH=<dir holding the MaterialX wheel>
#     (scripts/setup-oracle.sh installs it under build/ and prints these flags)
set(LIGHTUSD_ROOT "" CACHE PATH "LightUSD source checkout")
set(LIGHTUSD_BUILD_DIR "" CACHE PATH "LightUSD build directory")
set(LIGHTRT_ROOT "" CACHE PATH "LightRT source checkout (examples/mtlxrender evaluator)")
set(MATERIALX_ROOT "" CACHE PATH "MaterialX source checkout (corpus)")
set(MATERIALX_VIEW "" CACHE FILEPATH "Optional independently built MaterialXView executable")
set(OSL_INSTALL "" CACHE PATH "Optional OSL install from scripts/setup-osl.sh (oslc, testrender, mtlx_osl_render)")
set(ORACLE_PYTHON "" CACHE STRING "Python used with the reference MaterialX wheel")
set(ORACLE_PYTHONPATH "" CACHE PATH "site-packages directory holding the MaterialX wheel")
option(MTLXSPEC_REQUIRE_FULL_SUITE "Require every external implementation" OFF)

find_program(LAKE lake HINTS $ENV{HOME}/.elan/bin)
find_package(Python3 REQUIRED COMPONENTS Interpreter)

set(SRC ${CMAKE_CURRENT_SOURCE_DIR})
set(LEAN_DIR ${SRC}/verif/lean)
set(LEAN_CHECKER ${LEAN_DIR}/.lake/build/bin/mtlxspec-check-corpus)
set(LMTLXINFO ${LIGHTUSD_BUILD_DIR}/lmtlxinfo)
set(NATIVE_VECTORS ${LIGHTUSD_BUILD_DIR}/src/test_mtlx_lean_vectors)
if(NOT EXISTS ${NATIVE_VECTORS})
  set(NATIVE_VECTORS ${LIGHTUSD_BUILD_DIR}/test_mtlx_lean_vectors)
endif()

if(MTLXSPEC_REQUIRE_FULL_SUITE)
  if(NOT LAKE OR NOT ORACLE_PYTHON)
    message(FATAL_ERROR "Full suite requires lake and ORACLE_PYTHON")
  endif()
  foreach(path ${LMTLXINFO} ${NATIVE_VECTORS} ${ORACLE_PYTHONPATH}/MaterialX/__init__.py
               ${MATERIALX_ROOT}/resources/Materials/TestSuite ${LIGHTUSD_ROOT}/src/core/mtlx-resolve.cc
               ${LIGHTRT_ROOT}/examples/mtlxrender/tests/lean_vectors.c
               ${LIGHTUSD_BUILD_DIR}/src/test_schemas
               ${LIGHTUSD_BUILD_DIR}/mtlx_mip_evaluator_test
               ${LIGHTUSD_BUILD_DIR}/examples/lusdview/lusdview_lightrt_bridge_test
               ${LIGHTUSD_BUILD_DIR}/lusdview_lightrt_c_build/lusdrender-mtlx-conductor-mixture
               ${LIGHTUSD_BUILD_DIR}/lusdview_lightrt_c_build/lusdrender-mtlx-conductor-response
               ${LIGHTUSD_BUILD_DIR}/lusdview_lightrt_c_build/lusdrender-mtlx-diffuse-mixture)
    if(NOT EXISTS "${path}")
      message(FATAL_ERROR "Full suite requires: ${path}")
    endif()
  endforeach()
  set(REQUIRE_FLAGS --require-lightusd --require-oracle)
endif()

function(conf_test name)
  add_test(NAME ${name} COMMAND ${ARGN})
  set_tests_properties(${name} PROPERTIES LABELS "conformance" SKIP_RETURN_CODE 77)
endfunction()

# Optional OSL reference: MaterialX-generated OSL rendered by OSL's testrender versus LightRT.
# Build the tools with scripts/setup-osl.sh (MATERIALX_ROOT and LIGHTRT_ROOT set), then configure
# with -DOSL_INSTALL=<prefix>/install. Gates: masked sRGB RMSE and fitted exposure per material.
if(OSL_INSTALL AND LIGHTRT_ROOT AND MATERIALX_ROOT)
  foreach(path ${OSL_INSTALL}/bin/oslc ${OSL_INSTALL}/bin/testrender ${OSL_INSTALL}/bin/mtlx_osl_render
               ${OSL_INSTALL}/share/OSL/shaders/stdosl.h)
    if(NOT EXISTS "${path}")
      message(FATAL_ERROR "OSL comparison requires: ${path}")
    endif()
  endforeach()
  conf_test(osl_image_comparison ${Python3_EXECUTABLE} ${SRC}/scripts/osl_image_compare.py
    --driver ${OSL_INSTALL}/bin/mtlx_osl_render --oslc ${OSL_INSTALL}/bin/oslc
    --testrender ${OSL_INSTALL}/bin/testrender --osl-include ${OSL_INSTALL}/share/OSL/shaders
    --lightrt-root ${LIGHTRT_ROOT} --materialx-root ${MATERIALX_ROOT}
    --osl-ld-library-path ${OSL_INSTALL}/lib:${OSL_INSTALL}/lib64
    --max-rmse 0.04 --exposure-range 0.7,1.3)
  set_tests_properties(osl_image_comparison PROPERTIES TIMEOUT 900)
endif()

# Optional independent image reference. The test runs the viewer under a private
# display and compares decoded sRGB captures against scene-linear CPU renders.
if(MATERIALX_VIEW)
  set(MTLX_RENDER ${LIGHTUSD_BUILD_DIR}/lusdview_lightrt_c_build/lusdrender)
  foreach(path ${MATERIALX_VIEW} ${MTLX_RENDER}
               ${LIGHTUSD_ROOT}/scripts/xctest.sh
               ${MATERIALX_ROOT}/resources/Geometry/sphere.obj)
    if(NOT EXISTS "${path}")
      message(FATAL_ERROR "MaterialXView comparison requires: ${path}")
    endif()
  endforeach()
  conf_test(materialxview_image_comparison bash ${LIGHTUSD_ROOT}/scripts/xctest.sh
    ${Python3_EXECUTABLE} ${SRC}/scripts/materialx_view_compare.py
    --viewer ${MATERIALX_VIEW} --materialx-root ${MATERIALX_ROOT}
    --lusdrender ${MTLX_RENDER})
  set_tests_properties(materialxview_image_comparison PROPERTIES TIMEOUT 600)
endif()

# ---- Lean proofs and generated artifacts (need only elan/lake) ----
if(LAKE)
  add_test(NAME lean_build
    COMMAND ${LAKE} build MtlxSpec mtlxspec-test mtlxspec-gen mtlxspec-check-corpus mtlxspec-check-direct-graphs
    WORKING_DIRECTORY ${LEAN_DIR})
  add_test(NAME lean_test COMMAND ${LAKE} exe mtlxspec-test WORKING_DIRECTORY ${LEAN_DIR})
  add_test(NAME lean_vectors_check
    COMMAND ${LAKE} exe mtlxspec-gen --check --out ${SRC}/tests/generated/lean
    WORKING_DIRECTORY ${LEAN_DIR})
  add_test(NAME lean_axioms COMMAND ${LAKE} env lean Audit/Axioms.lean WORKING_DIRECTORY ${LEAN_DIR})
  add_test(NAME direct_graph_corpus
    COMMAND ${LEAN_DIR}/.lake/build/bin/mtlxspec-check-direct-graphs
      ${SRC}/materialx/1.39/libraries/stdlib/stdlib_defs.mtlx
      ${SRC}/materialx/1.39/libraries/stdlib/stdlib_ng.mtlx
      ${SRC}/materialx/1.39/libraries/bxdf/standard_surface.mtlx)
  set_tests_properties(direct_graph_corpus PROPERTIES DEPENDS lean_build LABELS "lean;conformance" TIMEOUT 3600)
  set_tests_properties(lean_build lean_test lean_vectors_check lean_axioms
    PROPERTIES LABELS "lean;proofs" TIMEOUT 3600)
  set_tests_properties(lean_test lean_vectors_check lean_axioms PROPERTIES DEPENDS lean_build)
else()
  message(WARNING "lake not found: Lean proof tests are not registered")
endif()

# ---- Registry and provenance gates ----
conf_test(stdlib_geometry_defaults ${Python3_EXECUTABLE} ${SRC}/tests/check-stdlib-geomprop.py)
conf_test(spec_citations ${Python3_EXECUTABLE} ${SRC}/scripts/check-lean-spec-citations.py --max-unverified 0)
conf_test(issue_tags bash ${SRC}/scripts/check-lean-issues.sh)
add_test(NAME spec_provenance COMMAND sha256sum -c --quiet SHA256SUMS
  WORKING_DIRECTORY ${SRC}/materialx/1.39)
set_tests_properties(spec_provenance PROPERTIES LABELS "conformance")

# ---- LightUSD native consumers ----
if(LIGHTUSD_ROOT)
  conf_test(native_vector_copy ${Python3_EXECUTABLE} ${SRC}/scripts/check-native-vector-copy.py
    --lightusd ${LIGHTUSD_ROOT})
endif()
if(EXISTS ${NATIVE_VECTORS})
  conf_test(native_lean_vectors ${NATIVE_VECTORS})
  set_tests_properties(native_lean_vectors PROPERTIES WORKING_DIRECTORY ${LIGHTUSD_ROOT})
endif()
if(EXISTS ${LIGHTUSD_BUILD_DIR}/src/test_schemas)
  conf_test(lightusd_schema_tests bash ${LIGHTUSD_ROOT}/scripts/xctest.sh
    ${LIGHTUSD_BUILD_DIR}/src/test_schemas)
endif()
set(LIGHTUSD_MTLX_MIP_TEST
  ${LIGHTUSD_BUILD_DIR}/mtlx_mip_evaluator_test)
if(EXISTS ${LIGHTUSD_MTLX_MIP_TEST})
  conf_test(lightusd_mtlx_mip_tests bash ${LIGHTUSD_ROOT}/scripts/xctest.sh
    ${LIGHTUSD_MTLX_MIP_TEST})
endif()

set(LIGHTUSD_MTLX_CONDUCTOR_TEST
  ${LIGHTUSD_BUILD_DIR}/lusdview_lightrt_c_build/lusdrender-mtlx-conductor-response)
if(EXISTS ${LIGHTUSD_MTLX_CONDUCTOR_TEST})
  conf_test(lightusd_mtlx_conductor_response ${LIGHTUSD_MTLX_CONDUCTOR_TEST})
endif()

set(LIGHTUSD_MTLX_CONDUCTOR_MIXTURE_TEST
  ${LIGHTUSD_BUILD_DIR}/lusdview_lightrt_c_build/lusdrender-mtlx-conductor-mixture)
if(EXISTS ${LIGHTUSD_MTLX_CONDUCTOR_MIXTURE_TEST})
  conf_test(lightusd_mtlx_conductor_mixture ${LIGHTUSD_MTLX_CONDUCTOR_MIXTURE_TEST})
endif()

if(LIGHTUSD_ROOT AND LIGHTRT_ROOT)
  conf_test(conductor_reference ${Python3_EXECUTABLE} ${SRC}/tests/conductor_reference.py
    ${LIGHTRT_ROOT}/examples/mtlxrender/tests/conductor_response.c
    ${LIGHTUSD_ROOT}/tools/lusdrender/tests/mtlx_conductor_response.c)
  conf_test(conductor_film_reference ${Python3_EXECUTABLE} ${SRC}/tests/conductor_film_reference.py
    ${LIGHTRT_ROOT}/examples/mtlxrender/tests/conductor_mixture.c
    ${LIGHTUSD_ROOT}/tools/lusdrender/tests/mtlx_conductor_mixture.c)
  conf_test(specular_layer_reference ${Python3_EXECUTABLE} ${SRC}/tests/specular_layer_reference.py
    ${LIGHTRT_ROOT}/examples/mtlxrender/tests/diffuse_mixture.c
    ${LIGHTUSD_ROOT}/tools/lusdrender/tests/mtlx_diffuse_mixture.c)
  conf_test(specular_response_reference ${Python3_EXECUTABLE} ${SRC}/tests/specular_response_reference.py
    ${LIGHTRT_ROOT}/examples/mtlxrender/tests/diffuse_mixture.c
    ${LIGHTUSD_ROOT}/tools/lusdrender/tests/mtlx_diffuse_mixture.c)
endif()

# ---- LightRT node evaluator ----
if(LIGHTRT_ROOT)
  conf_test(lightrt_vector_copy ${Python3_EXECUTABLE} ${SRC}/scripts/check-native-vector-copy.py
    --lightrt ${LIGHTRT_ROOT})
  conf_test(lightrt_lean_vectors make -C ${LIGHTRT_ROOT}/examples/mtlxrender test-lean)
  conf_test(lightrt_bsdf_response make -C ${LIGHTRT_ROOT}/examples/mtlxrender test-bsdf-response)
  conf_test(lightrt_texture make -C ${LIGHTRT_ROOT}/examples/mtlxrender test-texture)
  conf_test(lightrt_viewdirection make -C ${LIGHTRT_ROOT}/examples/mtlxrender test-viewdirection)
  conf_test(lightrt_conductor_anisotropic make -C ${LIGHTRT_ROOT}/examples/mtlxrender test-conductor-anisotropic)
  conf_test(lightrt_node_truth sh -c "cd ${LIGHTRT_ROOT}/examples/mtlxrender && cc -std=c11 -O2 -D_POSIX_C_SOURCE=200809L -I. -o ${CMAKE_BINARY_DIR}/lightrt_node_truth tests/node_truth.c tests/texture_stub.c mtlx_doc.c mtlx_xml.c mtlx_eval.c color.c -lm && ${CMAKE_BINARY_DIR}/lightrt_node_truth")
endif()

# ---- Reference nodegraph definitions against the node formulas ----
conf_test(nodegraph_formulas ${Python3_EXECUTABLE} ${SRC}/tests/run-nodegraph-check.py
  --lean ${LEAN_CHECKER}
  --defs ${SRC}/materialx/1.39/libraries/stdlib/stdlib_defs.mtlx
  --ng ${SRC}/materialx/1.39/libraries/stdlib/stdlib_ng.mtlx
  --allowlist ${SRC}/tests/nodegraph-diff-allowlist.txt --min-agree 229 --max-undefined 0 --max-unmodelled 140)
set_tests_properties(nodegraph_formulas PROPERTIES DEPENDS lean_build)
conf_test(real_line_structure ${Python3_EXECUTABLE} ${SRC}/tests/check-real-line-structure.py
  --graph ${SRC}/materialx/1.39/libraries/stdlib/stdlib_ng.mtlx
  --defs ${SRC}/materialx/1.39/libraries/stdlib/stdlib_defs.mtlx
  --lean ${SRC}/verif/lean/MtlxSpec/GraphRealLine.lean)
conf_test(openpbr_structure ${Python3_EXECUTABLE} ${SRC}/tests/check-openpbr-structure.py
  --graph ${SRC}/materialx/1.39/libraries/bxdf/open_pbr_surface.mtlx)
if(MATERIALX_ROOT)
  conf_test(real_line_source_structure ${Python3_EXECUTABLE} ${SRC}/tests/check-real-line-structure.py
    --graph ${MATERIALX_ROOT}/libraries/stdlib/stdlib_ng.mtlx
    --defs ${MATERIALX_ROOT}/libraries/stdlib/stdlib_defs.mtlx
    --lean ${SRC}/verif/lean/MtlxSpec/GraphRealLine.lean)
  conf_test(openpbr_source_structure ${Python3_EXECUTABLE} ${SRC}/tests/check-openpbr-structure.py
    --graph ${MATERIALX_ROOT}/libraries/bxdf/open_pbr_surface.mtlx)
  conf_test(openpbr_vectors ${Python3_EXECUTABLE} ${SRC}/tests/generate-openpbr-weights.py
    --materials ${MATERIALX_ROOT}/resources/Materials/Examples/OpenPbr
    --library ${MATERIALX_ROOT}/libraries/bxdf/open_pbr_surface.mtlx
    --out ${SRC}/tests/generated/lean/openpbr-weights.json --check)
endif()

# ---- Three-way resolved-document differential ----
set(LIBS ${SRC}/materialx/1.39/libraries)
set(DUMP_DIFF ${Python3_EXECUTABLE} ${SRC}/tests/run-dump-diff.py
  --lean ${LEAN_CHECKER} --lmtlxinfo ${LMTLXINFO}
  --oracle-python "${ORACLE_PYTHON}" --oracle-path "${ORACLE_PYTHONPATH}"
  --allowlist ${SRC}/tests/dump-diff-allowlist.txt ${REQUIRE_FLAGS})
conf_test(dump_diff_libraries ${DUMP_DIFF}
  --lib ${LIBS}/stdlib/stdlib_defs.mtlx --lib ${LIBS}/pbrlib/pbrlib_defs.mtlx
  --lib ${LIBS}/bxdf/open_pbr_surface.mtlx --lib ${LIBS}/bxdf/standard_surface.mtlx
  --root ${LIBS})
conf_test(dump_diff_fixtures ${DUMP_DIFF} --root ${SRC}/tests/fixtures)
if(MATERIALX_ROOT)
  set(MXL ${MATERIALX_ROOT}/libraries)
  conf_test(dump_diff_corpus ${DUMP_DIFF}
    --lib ${MXL}/stdlib/stdlib_defs.mtlx --lib ${MXL}/pbrlib/pbrlib_defs.mtlx
    --lib ${MXL}/bxdf/open_pbr_surface.mtlx --lib ${MXL}/bxdf/standard_surface.mtlx
    --lib ${MXL}/bxdf/gltf_pbr.mtlx --lib ${MXL}/bxdf/usd_preview_surface.mtlx
    --lib ${MXL}/bxdf/disney_principled.mtlx --lib ${MXL}/nprlib/nprlib_defs.mtlx
    --lib ${MXL}/lights/lights_defs.mtlx
    --root ${MATERIALX_ROOT}/libraries --root ${MATERIALX_ROOT}/resources/Materials)
  set_tests_properties(dump_diff_corpus PROPERTIES TIMEOUT 1800 DEPENDS lean_build)
endif()
set_tests_properties(dump_diff_libraries dump_diff_fixtures PROPERTIES DEPENDS lean_build)
# Numerical check of the two sphere facts assumed by EnergyGeneral.ggxAlbedo_le_one (needs numpy).
set(NUMPY_PYTHON python3 CACHE STRING "Python with numpy for scripts/check-ggx-albedo.py (test skips if numpy is missing)")
conf_test(ggx_albedo_facts ${NUMPY_PYTHON} ${SRC}/scripts/check-ggx-albedo.py)
set_tests_properties(ggx_albedo_facts PROPERTIES TIMEOUT 600)

conf_test(lobe_energy_numeric ${NUMPY_PYTHON} ${SRC}/scripts/check-lobe-energy.py)
set_tests_properties(lobe_energy_numeric PROPERTIES TIMEOUT 600)

# stdSemPartial_sound premise: every separate2/3/4 definition declares float ports.
conf_test(std_sem_sep_float ${LEAN_CHECKER} --check-sep-float
  --lib ${LIBS}/stdlib/stdlib_defs.mtlx --lib ${LIBS}/pbrlib/pbrlib_defs.mtlx
  --lib ${LIBS}/bxdf/open_pbr_surface.mtlx --lib ${LIBS}/bxdf/standard_surface.mtlx
  ${LIBS}/stdlib/stdlib_defs.mtlx)
set_tests_properties(std_sem_sep_float PROPERTIES DEPENDS lean_build)
if(MATERIALX_ROOT)
  conf_test(std_sem_sep_float_current ${LEAN_CHECKER} --check-sep-float
    --lib ${MXL}/stdlib/stdlib_defs.mtlx --lib ${MXL}/pbrlib/pbrlib_defs.mtlx
    --lib ${MXL}/bxdf/open_pbr_surface.mtlx --lib ${MXL}/bxdf/standard_surface.mtlx
    --lib ${MXL}/bxdf/gltf_pbr.mtlx --lib ${MXL}/bxdf/usd_preview_surface.mtlx
    --lib ${MXL}/bxdf/disney_principled.mtlx --lib ${MXL}/nprlib/nprlib_defs.mtlx
    --lib ${MXL}/lights/lights_defs.mtlx ${MXL}/stdlib/stdlib_defs.mtlx)
  set_tests_properties(std_sem_sep_float_current PROPERTIES DEPENDS lean_build)
endif()

if(MATERIALX_ROOT)
  conf_test(upgrade_diff_legacy ${Python3_EXECUTABLE} ${SRC}/tests/run-upgrade-diff.py
    --lmtlxinfo ${LMTLXINFO}
    --oracle-python "${ORACLE_PYTHON}" --oracle-path "${ORACLE_PYTHONPATH}"
    --oracle-script ${SRC}/tests/oracle_dump.py
    --materialx-root ${MATERIALX_ROOT}
    --lib ${MXL}/stdlib/stdlib_defs.mtlx --lib ${MXL}/pbrlib/pbrlib_defs.mtlx
    --lib ${MXL}/bxdf/open_pbr_surface.mtlx --lib ${MXL}/bxdf/standard_surface.mtlx
    --lib ${MXL}/bxdf/gltf_pbr.mtlx --lib ${MXL}/bxdf/usd_preview_surface.mtlx
    --lib ${MXL}/bxdf/disney_principled.mtlx --lib ${MXL}/nprlib/nprlib_defs.mtlx
    --lib ${MXL}/lights/lights_defs.mtlx
    # Every current document re-labelled as 1.22/1.25/1.36/1.37/1.38 and upgraded by both
    # implementations (about 1,700 comparisons).
    --corpus ${MATERIALX_ROOT}/resources/Materials --corpus ${MXL}
    --variants 22,23,24,25,26,34,35,36,37,38
    --fixtures ${SRC}/tests/fixtures/legacy-upgrade
    --allowlist ${SRC}/tests/upgrade-diff-allowlist.txt)
  set_tests_properties(upgrade_diff_legacy PROPERTIES LABELS "conformance" TIMEOUT 1200)
endif()
