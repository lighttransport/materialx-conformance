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

# Lean builds/proofs are expensive and must not run inside ctest.  With this
# option OFF (default), ctest contains no `lake` invocations; run the Lean
# build and proof gates through scripts/run-lean-tests.sh as a separate job.
option(MTLXSPEC_LEAN_IN_CTEST
  "Register the legacy Lean build/proof tests inside ctest (off: separate job)" OFF)
set(LEAN_CTEST_DEPENDS spec_provenance)
set(CAP_SLIVER_CTEST_DEPENDS spec_provenance)
if(MTLXSPEC_LEAN_IN_CTEST)
  set(LEAN_CTEST_DEPENDS lean_build)
  set(CAP_SLIVER_CTEST_DEPENDS cap_sliver_kernel)
endif()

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
               ${MATERIALX_ROOT}/resources/Materials/TestSuite ${LIGHTUSD_ROOT}/src/c/mtlx/mtlx-resolve.c
               ${LIGHTRT_ROOT}/examples/mtlxrender/tests/lean_vectors.c
               ${LIGHTUSD_BUILD_DIR}/src/test_schemas
               ${LIGHTRT_ROOT}/examples/mtlxrender/mtlxrender
               ${LIGHTUSD_BUILD_DIR}/lusdview_lightrt_c_build/lusdrender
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
  # The reference testrender must carry patches/osl (setup-osl.sh applies them).
  conf_test(osl_patches_applied sh -c
    "LD_LIBRARY_PATH=${OSL_INSTALL}/lib:${OSL_INSTALL}/lib64 ${OSL_INSTALL}/bin/testrender --help 2>&1 | grep -q -- --bsdl-single-scatter && LD_LIBRARY_PATH=${OSL_INSTALL}/lib:${OSL_INSTALL}/lib64 ${OSL_INSTALL}/bin/testrender --help 2>&1 | grep -q -- --no-path-regularization")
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
  add_test(NAME openpbr_graph
    COMMAND ${LEAN_DIR}/.lake/build/bin/mtlxspec-check-openpbr
      ${SRC}/materialx/1.39/libraries/bxdf/open_pbr_surface.mtlx)
  add_test(NAME openpbr_graph_regression
    COMMAND ${Python3_EXECUTABLE} ${SRC}/tests/openpbr-graph-regression.py
      ${LEAN_DIR}/.lake/build/bin/mtlxspec-check-openpbr
      ${SRC}/materialx/1.39/libraries/bxdf/open_pbr_surface.mtlx)
  set_tests_properties(openpbr_graph openpbr_graph_regression PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 60)
  if(MTLXSPEC_LEAN_IN_CTEST)
    add_test(NAME lean_build
      COMMAND ${LAKE} build MtlxSpec Audit mtlxspec-test mtlxspec-gen mtlxspec-check-corpus mtlxspec-check-direct-graphs mtlxspec-check-openpbr mtlxspec-binary32 mtlxspec-sincos mtlxspec-bounds mtlxspec-ranges mtlxspec-normal-program mtlxspec-normal-certificate mtlxspec-fixed mtlxspec-fixed-normal mtlxspec-joint-factor mtlxspec-float-program mtlxspec-power-scale mtlxspec-real-input mtlxspec-expanded-normal mtlxspec-ndf-sampling mtlxspec-uniform24 mtlxspec-ndf24 mtlxspec-ndf-direction mtlxspec-geometry-albedo mtlxspec-shared-allocation mtlxspec-branch-power mtlxspec-branch-event mtlxspec-world-half mtlxspec-outgoing mtlxspec-transmission mtlxspec-surface mtlxspec-index-matched mtlxspec-ndf-collapsed mtlxspec-atomic-surface mtlxspec-scaled-transmission mtlxspec-anisotropic-single mtlxspec-anisotropic-local mtlxspec-anisotropic-tir mtlxspec-anisotropic-horizon mtlxspec-anisotropic-null mtlxspec-anisotropic-matched mtlxspec-transmission-horizon mtlxspec-vndf-native mtlxspec-material-integral mtlxspec-memo-jet-compiler mtlxspec-global-material-integral mtlxspec-shared-fresnel-response mtlxspec-albedo-lookup mtlxspec-albedo-partition mtlxspec-albedo-geometry mtlxspec-albedo-uniform-integral mtlxspec-albedo-range-witness mtlxspec-albedo-rational-certificate mtlxspec-albedo-range-program mtlxspec-cap-sliver-tree mtlxspec-cap-sliver-cache mtlxspec-cap-sliver-scalar-tree mtlxspec-cap-sliver-second-tree
      WORKING_DIRECTORY ${LEAN_DIR})
    add_test(NAME hair_lean_build
      COMMAND ${LAKE} build HairSpec mtlxspec-hair-test mtlxspec-hair-reference WORKING_DIRECTORY ${LEAN_DIR})
    add_test(NAME hair_lean_test
      COMMAND ${LAKE} exe mtlxspec-hair-test WORKING_DIRECTORY ${LEAN_DIR})
    add_test(NAME hair_lean_axioms
      COMMAND ${LAKE} env lean Audit/HairAxioms.lean WORKING_DIRECTORY ${LEAN_DIR})
    set_tests_properties(hair_lean_build PROPERTIES LABELS "lean;proofs" TIMEOUT 3600)
    set_tests_properties(hair_lean_test hair_lean_axioms
      PROPERTIES DEPENDS hair_lean_build LABELS "lean;proofs" TIMEOUT 600)
    add_test(NAME lean_test COMMAND ${LAKE} exe mtlxspec-test WORKING_DIRECTORY ${LEAN_DIR})
    add_test(NAME lean_vndf_stretched_view COMMAND ${LAKE} env lean --run Check/VndfStretchedView.lean WORKING_DIRECTORY ${LEAN_DIR})
    set_tests_properties(lean_vndf_stretched_view PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    add_test(NAME lean_vndf_grid_regions COMMAND ${LAKE} env lean --run Check/VndfGridRegions.lean WORKING_DIRECTORY ${LEAN_DIR})
    set_tests_properties(lean_vndf_grid_regions PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    add_test(NAME lean_vndf_cell_certificate COMMAND ${LAKE} env lean --run Check/VndfCellCertificate.lean WORKING_DIRECTORY ${LEAN_DIR})
    set_tests_properties(lean_vndf_cell_certificate PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    add_test(NAME lean_vndf_azimuth_cell COMMAND ${LAKE} env lean --run Check/VndfAzimuthCell.lean WORKING_DIRECTORY ${LEAN_DIR})
    set_tests_properties(lean_vndf_azimuth_cell PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    add_test(NAME lean_reflection_roundoff COMMAND ${LAKE} env lean --run Check/ReflectionRoundoff.lean WORKING_DIRECTORY ${LEAN_DIR})
    set_tests_properties(lean_reflection_roundoff PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    add_test(NAME lean_snell_roundoff COMMAND ${LAKE} env lean --run Check/SnellRoundoff.lean WORKING_DIRECTORY ${LEAN_DIR})
    set_tests_properties(lean_snell_roundoff PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    add_test(NAME lean_half_cell_reflection COMMAND ${LAKE} env lean --run Check/HalfCellReflection.lean WORKING_DIRECTORY ${LEAN_DIR})
    set_tests_properties(lean_half_cell_reflection PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    add_test(NAME lean_vectors_check
      COMMAND ${LAKE} exe mtlxspec-gen --check --out ${SRC}/tests/generated/lean
      WORKING_DIRECTORY ${LEAN_DIR})
    add_test(NAME lean_axioms COMMAND ${LAKE} env lean Audit/Axioms.lean WORKING_DIRECTORY ${LEAN_DIR})
    # The extension track (MtlxSpec/Extension/) has its own umbrella and audit (label "extension").
    add_test(NAME lean_extension_build COMMAND ${LAKE} build MtlxSpecExtension Audit mtlxspec-ext-gen WORKING_DIRECTORY ${LEAN_DIR})
    add_test(NAME lean_extension_axioms COMMAND ${LAKE} env lean Audit/ExtensionAxioms.lean WORKING_DIRECTORY ${LEAN_DIR})
    # LightBSDF response vectors (tests/generated/lean/lightbsdf.inc) come from the extension track.
    add_test(NAME lean_extension_vectors_check
      COMMAND ${LAKE} exe mtlxspec-ext-gen --check --out ${SRC}/tests/generated/lean
      WORKING_DIRECTORY ${LEAN_DIR})
    set_tests_properties(lean_extension_build lean_extension_axioms lean_extension_vectors_check PROPERTIES LABELS "lean;proofs;extension" TIMEOUT 7200)
    set_tests_properties(lean_extension_axioms lean_extension_vectors_check PROPERTIES DEPENDS lean_extension_build)
    add_test(NAME lean_audit_runtime_rejection
      COMMAND ${Python3_EXECUTABLE} ${SRC}/tests/lean_audit_runtime_rejection.py
        --lean-dir ${LEAN_DIR} --lake ${LAKE})
    set_tests_properties(lean_audit_runtime_rejection PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;proofs" TIMEOUT 240)
    add_test(NAME direct_graph_corpus
      COMMAND ${LEAN_DIR}/.lake/build/bin/mtlxspec-check-direct-graphs
        ${SRC}/materialx/1.39/libraries/stdlib/stdlib_defs.mtlx
        ${SRC}/materialx/1.39/libraries/stdlib/stdlib_ng.mtlx
        ${SRC}/materialx/1.39/libraries/bxdf/standard_surface.mtlx)
    set_tests_properties(direct_graph_corpus PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 3600)
    set_tests_properties(lean_build lean_test lean_vectors_check lean_axioms
      PROPERTIES LABELS "lean;proofs" TIMEOUT 3600)
    set_tests_properties(lean_test lean_vectors_check lean_axioms PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS})
  endif()
else()
  message(WARNING "lake not found: Lean proof tests are not registered")
endif()

# ---- Registry and provenance gates ----
conf_test(stdlib_geometry_defaults ${Python3_EXECUTABLE} ${SRC}/tests/check-stdlib-geomprop.py)
conf_test(spec_citations ${Python3_EXECUTABLE} ${SRC}/scripts/check-lean-spec-citations.py --max-unverified 0)
conf_test(issue_tags bash ${SRC}/scripts/check-lean-issues.sh)
conf_test(ext_tags bash ${SRC}/scripts/check-ext-tags.sh)
conf_test(hair_ext_tags bash ${SRC}/scripts/check-hair-ext-tags.sh)
conf_test(hair_issue_tags bash ${SRC}/scripts/check-hair-issues.sh)
if(ORACLE_PYTHONPATH)
  conf_test(hair_ext_oracle ${Python3_EXECUTABLE} ${SRC}/tests/hair_ext_oracle.py)
  set_tests_properties(hair_ext_oracle PROPERTIES
    ENVIRONMENT "PYTHONPATH=${ORACLE_PYTHONPATH}" LABELS "conformance")
endif()
conf_test(hair_reference_compare ${Python3_EXECUTABLE} ${SRC}/tests/hair_reference_compare.py)
conf_test(hair_full_reference ${Python3_EXECUTABLE} ${SRC}/tests/hair_full_reference.py)
conf_test(hair_fast_table ${Python3_EXECUTABLE} ${SRC}/scripts/gen-hair-fast-table.py --check)
conf_test(hair_fast_compare ${Python3_EXECUTABLE} ${SRC}/tests/hair_fast_compare.py)
add_test(NAME spec_provenance COMMAND sha256sum -c --quiet SHA256SUMS
  WORKING_DIRECTORY ${SRC}/materialx/1.39)
set_tests_properties(spec_provenance PROPERTIES LABELS "conformance")
add_test(NAME hair_ext_provenance COMMAND sha256sum -c --quiet SHA256SUMS
  WORKING_DIRECTORY ${SRC}/materialx/hair/1.0)
set_tests_properties(hair_ext_provenance PROPERTIES LABELS "conformance")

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

if(LAKE)
  # Legacy Lean kernel albedo certificates (opt-in, label "legacy"): generated, untracked, and not
  # imported by the MtlxSpec umbrella. The Rocq table run (albedo_rocq_certificates,
  # scripts/verify-all.sh) certifies every useful cell instead.
  add_test(NAME lean_certificate_sources
    COMMAND sh -c "${LAKE} build mtlxspec-albedo-rational-certificate && ${Python3_EXECUTABLE} ${SRC}/scripts/regenerate-albedo-certificates.py --missing"
    WORKING_DIRECTORY ${LEAN_DIR})
  set_tests_properties(lean_certificate_sources PROPERTIES LABELS "lean;proofs;legacy" TIMEOUT 7200)
  conf_test(lean_certificate_runner_control ${Python3_EXECUTABLE} ${SRC}/tests/lean_certificate_runner_control.py)
  set_tests_properties(lean_certificate_runner_control PROPERTIES TIMEOUT 30 LABELS "lean;conformance")
  conf_test(albedo_certificate_inventory ${Python3_EXECUTABLE} ${SRC}/scripts/albedo-certificate-inventory.py --check)
  set_tests_properties(albedo_certificate_inventory PROPERTIES TIMEOUT 60 LABELS "lean;conformance;proofs")
  conf_test(albedo_certificate_replay ${Python3_EXECUTABLE} ${SRC}/tests/albedo_certificate_replay.py
    --lean-dir ${LEAN_DIR})
  set_tests_properties(albedo_certificate_replay PROPERTIES DEPENDS "${LEAN_CTEST_DEPENDS};lean_certificate_sources" TIMEOUT 3600 LABELS "lean;conformance;proofs;legacy")
  # Rocq leaf checks plus Lean cell files for the albedo certificates (verif/rocq/README.md).
  find_program(OPAM opam)
  if(OPAM)
    execute_process(COMMAND ${OPAM} switch list -s OUTPUT_VARIABLE OPAM_SWITCHES ERROR_QUIET)
    if(OPAM_SWITCHES MATCHES "mtlx-rocq")
      # One α row of the table pipeline (C search, Rocq partition-sum check) plus parameter-tree
      # cells with half-map pieces; the whole table is `scripts/certify-albedo-table.py` with no
      # arguments (about 27 min on 4 cores from the tree cache).
      add_test(NAME albedo_rocq_certificates
        COMMAND sh -c "ulimit -s unlimited; ${OPAM} exec --switch mtlx-rocq -- sh -c 'cd ${SRC}/verif/rocq && rocq makefile -f _CoqProject -o Makefile && make' && ${OPAM} exec --switch mtlx-rocq -- ${Python3_EXECUTABLE} ${SRC}/scripts/certify-albedo-table.py --slabs 1 --rows 48 && ${OPAM} exec --switch mtlx-rocq -- ${Python3_EXECUTABLE} ${SRC}/scripts/certify-albedo-table.py --no-cache --cells 0,48,63 2,60,60 3,5,62"
        WORKING_DIRECTORY ${LEAN_DIR})
      set_tests_properties(albedo_rocq_certificates PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} TIMEOUT 1800 LABELS "lean;rocq;proofs")
    endif()
  endif()
  if(MTLXSPEC_LEAN_IN_CTEST)
    add_test(NAME cap_sliver_kernel COMMAND ${LAKE} build
      MtlxSpec.Extension.CapSliverMassKernel WORKING_DIRECTORY ${LEAN_DIR})
    set_tests_properties(cap_sliver_kernel PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} TIMEOUT 21600 LABELS "lean;proofs")
  endif()
  conf_test(cap_sliver_certificate_audit ${Python3_EXECUTABLE}
    ${SRC}/tests/cap_sliver_certificate_audit.py --root ${SRC})
  set_tests_properties(cap_sliver_certificate_audit PROPERTIES TIMEOUT 60 LABELS "lean;proofs")
  conf_test(cap_sliver_tree_repro ${Python3_EXECUTABLE}
    ${SRC}/tests/cap_sliver_tree_repro.py --lean-dir ${LEAN_DIR})
  set_tests_properties(cap_sliver_tree_repro PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} TIMEOUT 900 LABELS "lean;proofs")
  conf_test(cap_sliver_axioms ${Python3_EXECUTABLE} ${SRC}/tests/cap_sliver_axioms.py
    --lean-dir ${LEAN_DIR})
  set_tests_properties(cap_sliver_axioms PROPERTIES DEPENDS ${CAP_SLIVER_CTEST_DEPENDS} TIMEOUT 1800 LABELS "lean;proofs")
  if(MTLXSPEC_LEAN_IN_CTEST)
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(albedo_rational_range_witness ${Python3_EXECUTABLE} ${SRC}/tests/albedo_range_witness.py
        --lean-dir ${LEAN_DIR} --lake ${LAKE})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(albedo_rational_range_witness PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} TIMEOUT 420 LABELS "lean;conformance;proofs")
    endif()
  endif()
  if(MTLXSPEC_LEAN_IN_CTEST)
    add_test(NAME lean_isotropic_albedo_rejection COMMAND ${LAKE} env lean Test/IsotropicAlbedoRejection.lean WORKING_DIRECTORY ${LEAN_DIR})
    set_tests_properties(lean_isotropic_albedo_rejection PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} TIMEOUT 180 LABELS "lean;proofs")
    add_test(NAME lean_rational_albedo_rejection COMMAND ${LAKE} env lean Test/RationalAlbedoRejection.lean WORKING_DIRECTORY ${LEAN_DIR})
    set_tests_properties(lean_rational_albedo_rejection PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} TIMEOUT 180 LABELS "lean;proofs")
    add_test(NAME lean_rational_range_rejection COMMAND ${LAKE} env lean Test/RationalRangeWitness.lean WORKING_DIRECTORY ${LEAN_DIR})
    set_tests_properties(lean_rational_range_rejection PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} TIMEOUT 180 LABELS "lean;proofs")
  endif()
  if(MTLXSPEC_LEAN_IN_CTEST)
    add_test(NAME lean_albedo_transmission_scale COMMAND ${LAKE} env lean Test/AlbedoTransmissionScaleBudget.lean WORKING_DIRECTORY ${LEAN_DIR})
    set_tests_properties(lean_albedo_transmission_scale PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} TIMEOUT 180 LABELS "lean;proofs")
    add_test(NAME lean_albedo_reflection_native COMMAND ${LAKE} env lean Test/AlbedoReflectionNative.lean WORKING_DIRECTORY ${LEAN_DIR})
    set_tests_properties(lean_albedo_reflection_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} TIMEOUT 180 LABELS "lean;proofs")
  endif()
  conf_test(albedo_uniform_geometry ${Python3_EXECUTABLE} ${SRC}/tests/albedo_uniform_geometry.py
    --lean-checker ${LEAN_DIR}/.lake/build/bin/mtlxspec-albedo-geometry)
  set_tests_properties(albedo_uniform_geometry PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} TIMEOUT 180)
  conf_test(albedo_uniform_integral ${CMAKE_COMMAND} -E env
    ALBEDO_UNIFORM_READER=${LEAN_DIR}/.lake/build/bin/mtlxspec-albedo-uniform-integral
    ${Python3_EXECUTABLE} ${SRC}/tests/test_albedo_uniform_integral.py)
  set_tests_properties(albedo_uniform_integral PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} TIMEOUT 180)
  conf_test(albedo_partition_reader ${CMAKE_COMMAND} -E env
    ALBEDO_PARTITION_READER=${LEAN_DIR}/.lake/build/bin/mtlxspec-albedo-partition
    ${Python3_EXECUTABLE} ${SRC}/tests/test_albedo_witness.py)
  set_tests_properties(albedo_partition_reader PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS})
endif()
conf_test(albedo_certifier_smoke ${Python3_EXECUTABLE} ${SRC}/tests/albedo_certifier_smoke.py)
conf_test(albedo_witness_structure ${Python3_EXECUTABLE} ${SRC}/tests/test_albedo_witness.py)
conf_test(albedo_cell_domain ${Python3_EXECUTABLE} ${SRC}/tests/test_albedo_cell_domain.py)

# ---- LightRT node evaluator ----
if(LIGHTRT_ROOT)
  conf_test(albedo_grazing_patch ${Python3_EXECUTABLE} ${SRC}/tests/albedo_grazing_patch.py
    --source ${LIGHTRT_ROOT}/examples/mtlxrender
    --patch ${SRC}/patches/lightrt-conservative-finite-response.patch)
  conf_test(albedo_lookup_native ${Python3_EXECUTABLE} ${SRC}/tests/albedo_lookup_native.py
    --source ${LIGHTRT_ROOT}/examples/mtlxrender)
  if(LAKE)
    conf_test(albedo_uniform_installed_cell ${Python3_EXECUTABLE} ${SRC}/tests/albedo_uniform_installed_cell.py
      --lean-checker ${LEAN_DIR}/.lake/build/bin/mtlxspec-albedo-uniform-integral
      --header ${LIGHTRT_ROOT}/examples/mtlxrender/cert_albedo_table.h)
    set_tests_properties(albedo_uniform_installed_cell PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance;slow" TIMEOUT 600)
    conf_test(albedo_lookup_lean_native ${Python3_EXECUTABLE} ${SRC}/tests/albedo_lookup_native.py
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --lean-checker ${LEAN_DIR}/.lake/build/bin/mtlxspec-albedo-lookup)
    set_tests_properties(albedo_lookup_lean_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} TIMEOUT 600)
  endif()
  conf_test(lightrt_vector_copy ${Python3_EXECUTABLE} ${SRC}/scripts/check-native-vector-copy.py
    --lightrt ${LIGHTRT_ROOT})
  # The Lean data module must be the exact image of every installed copy of the table.
  set(CERT_TABLE_HEADERS ${LIGHTRT_ROOT}/examples/mtlxrender/cert_albedo_table.h)
  if(LIGHTUSD_ROOT AND EXISTS ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender/cert_albedo_table.h)
    list(APPEND CERT_TABLE_HEADERS ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender/cert_albedo_table.h)
  endif()
  conf_test(lean_albedo_table_data ${Python3_EXECUTABLE} ${SRC}/scripts/gen-albedo-table-lean.py
    --check ${SRC}/verif/lean/MtlxSpec/AlbedoTableData.lean ${CERT_TABLE_HEADERS})
  conf_test(lightrt_lean_vectors ${Python3_EXECUTABLE} ${SRC}/tests/lightrt_cpu_replay.py
    --lightrt-root ${LIGHTRT_ROOT} --build-dir ${CMAKE_BINARY_DIR}/lightrt-cpu-replay lean_vectors)
  conf_test(lightrt_bsdf_response ${Python3_EXECUTABLE} ${SRC}/tests/lightrt_cpu_replay.py
    --lightrt-root ${LIGHTRT_ROOT} --build-dir ${CMAKE_BINARY_DIR}/lightrt-cpu-replay bsdf_response)
  conf_test(lightrt_lightbsdf_response ${Python3_EXECUTABLE} ${SRC}/tests/lightrt_cpu_replay.py
    --lightrt-root ${LIGHTRT_ROOT} --build-dir ${CMAKE_BINARY_DIR}/lightrt-cpu-replay lightbsdf_response)
  conf_test(lightrt_texture make -C ${LIGHTRT_ROOT}/examples/mtlxrender test-texture)
  conf_test(lightrt_viewdirection make -C ${LIGHTRT_ROOT}/examples/mtlxrender test-viewdirection)
  conf_test(lightrt_conductor_anisotropic make -C ${LIGHTRT_ROOT}/examples/mtlxrender test-conductor-anisotropic)
  # Native MaterialX chiang_hair_bsdf kernel against the HairSpec golden vectors.
  if(EXISTS ${LIGHTRT_ROOT}/common/hair_chiang.hh)
    enable_language(CXX)
    add_executable(lightrt_hair_replay ${SRC}/tests/lightrt_hair_replay.cc)
    target_include_directories(lightrt_hair_replay PRIVATE ${LIGHTRT_ROOT})
    target_compile_features(lightrt_hair_replay PRIVATE cxx_std_17)
    conf_test(lightrt_hair_replay $<TARGET_FILE:lightrt_hair_replay>
      ${SRC}/tests/hair_renderer/golden.csv)
    # Renderer entry point chiangEval: angle extraction and white furnace.
    add_executable(lightrt_hair_geometry ${SRC}/tests/lightrt_hair_geometry.cc)
    target_include_directories(lightrt_hair_geometry PRIVATE ${LIGHTRT_ROOT})
    target_compile_features(lightrt_hair_geometry PRIVATE cxx_std_17)
    target_compile_options(lightrt_hair_geometry PRIVATE -O2)
    conf_test(lightrt_hair_geometry $<TARGET_FILE:lightrt_hair_geometry>)
    add_executable(lightrt_hair_mtlx ${SRC}/tests/lightrt_hair_mtlx.cc)
    target_include_directories(lightrt_hair_mtlx PRIVATE ${LIGHTRT_ROOT})
    target_compile_features(lightrt_hair_mtlx PRIVATE cxx_std_17)
    conf_test(lightrt_hair_mtlx $<TARGET_FILE:lightrt_hair_mtlx>)
    add_executable(lightrt_hair_sample ${SRC}/tests/lightrt_hair_sample.cc)
    target_include_directories(lightrt_hair_sample PRIVATE ${LIGHTRT_ROOT})
    target_compile_features(lightrt_hair_sample PRIVATE cxx_std_17)
    target_compile_options(lightrt_hair_sample PRIVATE -O2)
    conf_test(lightrt_hair_sample $<TARGET_FILE:lightrt_hair_sample>)
  endif()
  conf_test(lightrt_node_truth sh -c "cd ${LIGHTRT_ROOT}/examples/mtlxrender && cc -std=c11 -O2 -D_POSIX_C_SOURCE=200809L -I. -o ${CMAKE_BINARY_DIR}/lightrt_node_truth tests/node_truth.c tests/texture_stub.c mtlx_doc.c mtlx_xml.c mtlx_eval.c color.c -lm && ${CMAKE_BINARY_DIR}/lightrt_node_truth")
endif()

# ---- Reference nodegraph definitions against the node formulas ----
conf_test(nodegraph_formulas ${Python3_EXECUTABLE} ${SRC}/tests/run-nodegraph-check.py
  --lean ${LEAN_CHECKER}
  --defs ${SRC}/materialx/1.39/libraries/stdlib/stdlib_defs.mtlx
  --ng ${SRC}/materialx/1.39/libraries/stdlib/stdlib_ng.mtlx
  --allowlist ${SRC}/tests/nodegraph-diff-allowlist.txt --min-agree 229 --max-undefined 0 --max-unmodelled 140)
set_tests_properties(nodegraph_formulas PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS})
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

# Replay every registry row currently marked confirmed with the pinned reference.
if(ORACLE_PYTHON AND ORACLE_PYTHONPATH)
  # LEAN-301/302 replay the reference genosl code through oslc/testshade when OSL is configured.
  set(REPLAY_OSL_ARGS)
  if(OSL_INSTALL)
    set(REPLAY_OSL_ARGS --osl-install ${OSL_INSTALL})
  endif()
  conf_test(reference_issue_replay ${CMAKE_COMMAND} -E env
    "PYTHONPATH=${ORACLE_PYTHONPATH}" ${ORACLE_PYTHON}
    ${SRC}/tests/reference_issue_replay.py
    ${REPLAY_OSL_ARGS})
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
  set_tests_properties(dump_diff_corpus PROPERTIES TIMEOUT 1800 DEPENDS ${LEAN_CTEST_DEPENDS})
endif()
set_tests_properties(dump_diff_libraries dump_diff_fixtures PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS})
# Numerical check of the two sphere facts assumed by EnergyGeneral.ggxAlbedo_le_one (needs numpy).
set(NUMPY_PYTHON python3 CACHE STRING "Python with numpy for scripts/check-ggx-albedo.py (test skips if numpy is missing)")
set(MPMATH_PYTHON "${NUMPY_PYTHON}" CACHE STRING "Python with mpmath for passive-film high-precision checks")
set(PASSIVE_FILM_REQUIRE_ORACLE)
if(MTLXSPEC_REQUIRE_FULL_SUITE)
  set(PASSIVE_FILM_REQUIRE_ORACLE --require-oracle)
endif()
conf_test(ggx_albedo_facts ${NUMPY_PYTHON} ${SRC}/scripts/check-ggx-albedo.py)
set_tests_properties(ggx_albedo_facts PROPERTIES TIMEOUT 600)

# GPU/CPU white-furnace energy sweep (needs lusdview with Vulkan RT / HIP,
# LightRT mtlxrender and oiiotool; skips with 77 otherwise).
if(LIGHTUSD_BUILD_DIR AND LIGHTRT_ROOT AND EXISTS "${LIGHTUSD_BUILD_DIR}/lusdview")
  conf_test(gpu_furnace_energy ${NUMPY_PYTHON} ${SRC}/tests/gpu-furnace/furnace_sweep.py
    --lusdview ${LIGHTUSD_BUILD_DIR}/lusdview
    --mtlxrender ${LIGHTRT_ROOT}/examples/mtlxrender/mtlxrender
    --out ${CMAKE_BINARY_DIR}/gpu-furnace --samples 256)
  set_tests_properties(gpu_furnace_energy PROPERTIES LABELS "conformance;energy;gpu"
    TIMEOUT 3600 SKIP_RETURN_CODE 77)
endif()
conf_test(lobe_energy_numeric ${NUMPY_PYTHON} ${SRC}/scripts/check-lobe-energy.py)
# Certified dielectric albedo bounds (interval + centred form) must contain an independent
# fine midpoint quadrature. The full table run is offline; see doc/validation/certified-albedo.md.
conf_test(certified_albedo_selftest ${NUMPY_PYTHON} ${SRC}/scripts/certify-albedo.py --self-test)
set_tests_properties(certified_albedo_selftest PROPERTIES TIMEOUT 900)
# EXT-001: binary32 Chebyshev surrogate pieces must regenerate byte-identically and
# stay inside the 2^-12 full-scale budget (manifest under doc/validation/).
conf_test(surrogate_table ${MPMATH_PYTHON} ${SRC}/scripts/lobe-error/gen_surrogates.py --check)
set_tests_properties(surrogate_table PROPERTIES TIMEOUT 300)
# EXT-001 GPU port: generated GLSL/CUDA/HIP device kernels must compile offline.
conf_test(gpu_kernel_compile bash ${SRC}/scripts/check-gpu-kernel.sh)
set_tests_properties(gpu_kernel_compile PROPERTIES TIMEOUT 300)
set_tests_properties(lobe_energy_numeric PROPERTIES TIMEOUT 600)

if(LIGHTUSD_ROOT AND LIGHTRT_ROOT)
  conf_test(integrated_energy_native ${NUMPY_PYTHON} ${SRC}/tests/integrated_energy_native.py
    --source lightrt=${LIGHTRT_ROOT}/examples/mtlxrender
    --source lightusd=${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender
    --report ${CMAKE_BINARY_DIR}/integrated-energy-report.json)
  set_tests_properties(integrated_energy_native PROPERTIES TIMEOUT 600)
  conf_test(eon_grazing_native ${NUMPY_PYTHON} ${SRC}/tests/eon_grazing_native.py
    --source ${LIGHTRT_ROOT}/examples/mtlxrender
    --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
  set_tests_properties(eon_grazing_native PROPERTIES TIMEOUT 120)
  conf_test(ggx_transmission_support_native ${MPMATH_PYTHON} ${SRC}/tests/ggx_transmission_support_native.py
    --source ${LIGHTRT_ROOT}/examples/mtlxrender
    --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
  conf_test(ggx_joint_angular_native ${MPMATH_PYTHON} ${SRC}/tests/ggx_joint_angular_native.py
    --source ${LIGHTRT_ROOT}/examples/mtlxrender
    --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
  set_tests_properties(ggx_transmission_support_native ggx_joint_angular_native PROPERTIES TIMEOUT 180)
  conf_test(ggx_half_measure_native ${MPMATH_PYTHON} ${SRC}/tests/ggx_half_measure_native.py
    --source ${LIGHTRT_ROOT}/examples/mtlxrender
    --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
  set_tests_properties(ggx_half_measure_native PROPERTIES TIMEOUT 180)
  conf_test(microfacet_transport_native ${MPMATH_PYTHON} ${SRC}/tests/microfacet_transport_native.py
    --source ${LIGHTRT_ROOT}/examples/mtlxrender
    --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
  set_tests_properties(microfacet_transport_native PROPERTIES TIMEOUT 180)
  conf_test(passive_film_native ${MPMATH_PYTHON} ${SRC}/tests/passive_film_native.py ${PASSIVE_FILM_REQUIRE_ORACLE}
    --source ${LIGHTRT_ROOT}/examples/mtlxrender
    --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
  set_tests_properties(passive_film_native PROPERTIES TIMEOUT 180)

  conf_test(verified_math_cli ${Python3_EXECUTABLE} ${SRC}/tests/verified_math_cli.py
    --lightrt ${LIGHTRT_ROOT}/examples/mtlxrender/mtlxrender
    --lightusd ${LIGHTUSD_BUILD_DIR}/lusdview_lightrt_c_build/lusdrender)
  set_tests_properties(verified_math_cli PROPERTIES TIMEOUT 180)

  if(LAKE)
    conf_test(binary32_native ${Python3_EXECUTABLE} ${SRC}/tests/binary32_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-binary32
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    conf_test(verified_fixed_native ${Python3_EXECUTABLE} ${SRC}/tests/verified_fixed_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-fixed
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    conf_test(fixed_normal_native ${MPMATH_PYTHON} ${SRC}/tests/fixed_normal_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-fixed-normal --check-full
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(fixed_normal_native PROPERTIES
      DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 1800)
    conf_test(joint_factor_native ${Python3_EXECUTABLE} ${SRC}/tests/joint_factor_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-joint-factor
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(joint_factor_native PROPERTIES
      DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    conf_test(float_program_native ${MPMATH_PYTHON} ${SRC}/tests/float_program_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-float-program
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(float_program_native PROPERTIES
      DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    conf_test(power_scale_native ${Python3_EXECUTABLE} ${SRC}/tests/power_scale_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-power-scale
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(power_scale_native PROPERTIES
      DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    conf_test(real_input_native ${Python3_EXECUTABLE} ${SRC}/tests/real_input_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-real-input
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(real_input_native PROPERTIES
      DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    conf_test(expanded_normal_native ${Python3_EXECUTABLE} ${SRC}/tests/expanded_normal_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-expanded-normal
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(expanded_normal_native PROPERTIES
      DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    conf_test(ndf_sampling_native ${Python3_EXECUTABLE} ${SRC}/tests/ndf_sampling_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-ndf-sampling
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    conf_test(ndf_sample_certificate ${Python3_EXECUTABLE} ${SRC}/tests/ndf_sample_certificate.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-ndf-sampling
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(ndf_sampling_native PROPERTIES
      DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    set_tests_properties(ndf_sample_certificate PROPERTIES
      DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance;proofs;slow" TIMEOUT 1800)
    conf_test(uniform24_native ${Python3_EXECUTABLE} ${SRC}/tests/uniform24_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-uniform24
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    conf_test(ndf24_sampling_native ${Python3_EXECUTABLE} ${SRC}/tests/ndf24_sampling_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-ndf24
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    conf_test(ndf24_sample_certificate ${Python3_EXECUTABLE} ${SRC}/tests/ndf24_sample_certificate.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-ndf24
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(uniform24_native ndf24_sampling_native PROPERTIES
      DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    set_tests_properties(ndf24_sample_certificate PROPERTIES
      DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance;proofs;slow" TIMEOUT 1800)
    conf_test(ndf_direction_native ${Python3_EXECUTABLE} ${SRC}/tests/ndf_direction_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-ndf-direction
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(ndf_direction_native PROPERTIES
      DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    conf_test(vndf_native ${MPMATH_PYTHON} ${SRC}/tests/vndf_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-vndf-native
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(vndf_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(transmission_roundoff ${MPMATH_PYTHON} ${SRC}/tests/transmission_roundoff.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(transmission_roundoff PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(anisotropic_response_cell ${MPMATH_PYTHON} ${SRC}/tests/anisotropic_response_cell.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(anisotropic_response_cell PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(vndf_cell_variation ${MPMATH_PYTHON} ${SRC}/tests/vndf_cell_variation.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(vndf_cell_variation PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(half_cell_transmission ${MPMATH_PYTHON} ${SRC}/tests/half_cell_transmission.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(half_cell_transmission PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(half_cell_response ${MPMATH_PYTHON} ${SRC}/tests/half_cell_response.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(half_cell_response PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(vndf_half_box ${MPMATH_PYTHON} ${SRC}/tests/vndf_half_box.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(vndf_half_box PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(ideal_small_trig ${MPMATH_PYTHON} ${SRC}/tests/ideal_small_trig.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(ideal_small_trig PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(ideal_azimuth_trig ${MPMATH_PYTHON} ${SRC}/tests/ideal_azimuth_trig.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(ideal_azimuth_trig PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(ideal_cap_cell ${MPMATH_PYTHON} ${SRC}/tests/ideal_cap_cell.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(ideal_cap_cell PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(ideal_half_cell ${MPMATH_PYTHON} ${SRC}/tests/ideal_half_cell.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(ideal_half_cell PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(vndf_rectangle_integral ${MPMATH_PYTHON} ${SRC}/tests/vndf_rectangle_integral.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(vndf_rectangle_integral PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(vndf_partition ${MPMATH_PYTHON} ${SRC}/tests/vndf_partition.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(vndf_partition PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(vndf_unit_fallback ${MPMATH_PYTHON} ${SRC}/tests/vndf_unit_fallback.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(vndf_unit_fallback PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(vndf_adaptive ${MPMATH_PYTHON} ${SRC}/tests/vndf_adaptive.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(vndf_adaptive PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(ideal_normalize_upper ${MPMATH_PYTHON} ${SRC}/tests/ideal_normalize_upper.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(ideal_normalize_upper PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(ideal_square_expr ${MPMATH_PYTHON} ${SRC}/tests/ideal_square_expr.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(ideal_square_expr PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(ideal_half_response ${MPMATH_PYTHON} ${SRC}/tests/ideal_half_response.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(ideal_half_response PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(ideal_sqrt_boundary ${MPMATH_PYTHON} ${SRC}/tests/ideal_sqrt_boundary.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(ideal_sqrt_boundary PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(vndf_midpoint ${MPMATH_PYTHON} ${SRC}/tests/vndf_midpoint.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(vndf_midpoint PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(vndf_cap_curvature ${MPMATH_PYTHON} ${SRC}/tests/vndf_cap_curvature.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(vndf_cap_curvature PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(second_jet_bounds ${MPMATH_PYTHON} ${SRC}/tests/second_jet_bounds.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(second_jet_bounds PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(cap_radius_jet_bounds ${MPMATH_PYTHON} ${SRC}/tests/cap_radius_jet_bounds.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(cap_radius_jet_bounds PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(cap_coordinate_jet_bounds ${MPMATH_PYTHON} ${SRC}/tests/cap_coordinate_jet_bounds.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(cap_coordinate_jet_bounds PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(half_geometry_jet_bounds ${MPMATH_PYTHON} ${SRC}/tests/half_geometry_jet_bounds.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(half_geometry_jet_bounds PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(jet_expression_compiler ${MPMATH_PYTHON} ${SRC}/tests/jet_expression_compiler.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(jet_expression_compiler PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(half_expression_jet_bounds ${MPMATH_PYTHON} ${SRC}/tests/half_expression_jet_bounds.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(half_expression_jet_bounds PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(inline_half_transmission ${MPMATH_PYTHON} ${SRC}/tests/inline_half_transmission.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(inline_half_transmission PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(inline_half_response ${MPMATH_PYTHON} ${SRC}/tests/inline_half_response.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(inline_half_response PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(material_midpoint_cell ${MPMATH_PYTHON} ${SRC}/tests/material_midpoint_cell.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(material_midpoint_cell PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    conf_test(material_integral_partition ${Python3_EXECUTABLE} ${SRC}/tests/material_integral_partition.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-material-integral)
    set_tests_properties(material_integral_partition PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    conf_test(memo_jet_compiler ${LEAN_DIR}/.lake/build/bin/mtlxspec-memo-jet-compiler)
    set_tests_properties(memo_jet_compiler PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(analytic_cap_radius_jet ${MPMATH_PYTHON} ${SRC}/tests/analytic_cap_radius_jet.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(analytic_cap_radius_jet PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(positive_normalized_jet ${MPMATH_PYTHON} ${SRC}/tests/positive_normalized_jet.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(positive_normalized_jet PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    conf_test(global_material_integral ${LEAN_DIR}/.lake/build/bin/mtlxspec-global-material-integral)
    set_tests_properties(global_material_integral PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(positive_mask_range ${MPMATH_PYTHON} ${SRC}/tests/positive_mask_range.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(positive_mask_range PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      conf_test(ideal_raw_half_response ${MPMATH_PYTHON} ${SRC}/tests/ideal_raw_half_response.py
        --lake ${LAKE} --lean-dir ${LEAN_DIR})
    endif()
    if(MTLXSPEC_LEAN_IN_CTEST)
      set_tests_properties(ideal_raw_half_response PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    conf_test(global_material_inspection ${Python3_EXECUTABLE} ${SRC}/tests/global_material_inspection.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-global-material-integral)
    set_tests_properties(global_material_inspection PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 30)
    conf_test(shared_fresnel_response ${MPMATH_PYTHON} ${SRC}/tests/shared_fresnel_response.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-shared-fresnel-response)
    set_tests_properties(shared_fresnel_response PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    conf_test(vndf_real_source_drift ${Python3_EXECUTABLE} ${SRC}/tests/vndf_real_source_drift.py
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(vndf_real_source_drift PROPERTIES LABELS "lean;conformance;drift" TIMEOUT 30)
    conf_test(transmission_horizon_native ${MPMATH_PYTHON} ${SRC}/tests/transmission_horizon_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-transmission-horizon
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(transmission_horizon_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 900)
    conf_test(anisotropic_matched_native ${Python3_EXECUTABLE} ${SRC}/tests/anisotropic_matched_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-anisotropic-matched
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(anisotropic_matched_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 900)
    conf_test(anisotropic_null_native ${Python3_EXECUTABLE} ${SRC}/tests/anisotropic_null_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-anisotropic-null
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(anisotropic_null_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 900)
    conf_test(anisotropic_horizon_native ${Python3_EXECUTABLE} ${SRC}/tests/anisotropic_horizon_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-anisotropic-horizon
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(anisotropic_horizon_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 900)
    conf_test(anisotropic_tir_native ${Python3_EXECUTABLE} ${SRC}/tests/anisotropic_tir_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-anisotropic-tir
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(anisotropic_tir_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 900)
    conf_test(anisotropic_local_native ${Python3_EXECUTABLE} ${SRC}/tests/anisotropic_local_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-anisotropic-local
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(anisotropic_local_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 900)
    conf_test(anisotropic_single_native ${MPMATH_PYTHON} ${SRC}/tests/anisotropic_single_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-anisotropic-single
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(anisotropic_single_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 900)
    conf_test(scaled_transmission_native ${MPMATH_PYTHON} ${SRC}/tests/scaled_transmission_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-scaled-transmission
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(scaled_transmission_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 900)
    conf_test(atomic_surface_native ${Python3_EXECUTABLE} ${SRC}/tests/atomic_surface_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-atomic-surface
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(atomic_surface_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 900)
    conf_test(ndf_collapsed_native ${Python3_EXECUTABLE} ${SRC}/tests/ndf_collapsed_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-ndf-collapsed
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(ndf_collapsed_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 300)
    conf_test(index_matched_native ${Python3_EXECUTABLE} ${SRC}/tests/index_matched_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-index-matched
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(index_matched_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 300)
    conf_test(surface_native ${MPMATH_PYTHON} ${SRC}/tests/surface_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-surface
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(surface_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 900)
    conf_test(transmission_native ${MPMATH_PYTHON} ${SRC}/tests/transmission_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-transmission
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(transmission_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 900)
    conf_test(outgoing_native ${Python3_EXECUTABLE} ${SRC}/tests/outgoing_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-outgoing
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(outgoing_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    conf_test(world_half_native ${Python3_EXECUTABLE} ${SRC}/tests/world_half_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-world-half
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(world_half_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    conf_test(branch_event_native ${Python3_EXECUTABLE} ${SRC}/tests/branch_event_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-branch-event
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(branch_event_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    conf_test(branch_power_native ${Python3_EXECUTABLE} ${SRC}/tests/branch_power_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-branch-power
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(branch_power_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    conf_test(shared_allocation_native ${Python3_EXECUTABLE} ${SRC}/tests/shared_allocation_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-shared-allocation
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(shared_allocation_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    conf_test(geometry_albedo_native ${Python3_EXECUTABLE} ${SRC}/tests/geometry_albedo_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-geometry-albedo
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    conf_test(geometry_albedo_certificate ${Python3_EXECUTABLE} ${SRC}/tests/geometry_albedo_certificate.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-geometry-albedo
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(geometry_albedo_native PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    set_tests_properties(geometry_albedo_certificate PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance;proofs;slow" TIMEOUT 2400)
    conf_test(verified_ranges_native ${Python3_EXECUTABLE} ${SRC}/tests/verified_ranges_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-ranges
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    conf_test(verified_normal_native ${MPMATH_PYTHON} ${SRC}/tests/verified_normal_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-normal-program
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    conf_test(normal_albedo_certificate ${MPMATH_PYTHON} ${SRC}/tests/normal_albedo_certificate.py
      --checker ${LEAN_DIR}/.lake/build/bin/mtlxspec-normal-certificate
      --source ${LIGHTRT_ROOT}/examples/mtlxrender)
    set_tests_properties(normal_albedo_certificate PROPERTIES
      DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 1800)
    conf_test(verified_bounds_native ${Python3_EXECUTABLE} ${SRC}/tests/verified_bounds_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-bounds
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    conf_test(verified_sincos_native ${Python3_EXECUTABLE} ${SRC}/tests/verified_sincos_native.py
      --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-sincos
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    # Sampled sweep in the default suite; the full 2^32 sweep is label "exhaustive".
    conf_test(verified_sincos_sweep ${Python3_EXECUTABLE} ${SRC}/tests/verified_sincos_exhaustive.py
      --stride 4099
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(verified_sincos_sweep PROPERTIES LABELS "lean;conformance" TIMEOUT 600)
    conf_test(noise_rotation_verified ${Python3_EXECUTABLE} ${SRC}/tests/verified_sincos_exhaustive.py
      --program noise_rotation_verified.c
      --source ${LIGHTRT_ROOT}/examples/mtlxrender
      --source ${LIGHTUSD_ROOT}/src/external/lightrt/mtlxrender)
    set_tests_properties(noise_rotation_verified PROPERTIES LABELS "lean;conformance" TIMEOUT 600)
    conf_test(verified_sincos_ftz ${Python3_EXECUTABLE} ${SRC}/tests/verified_sincos_exhaustive.py
      --program verified_sincos_ftz.c
      --source ${LIGHTRT_ROOT}/examples/mtlxrender)
    set_tests_properties(verified_sincos_ftz PROPERTIES LABELS "lean;conformance" TIMEOUT 1800)
    # CPU Vulkan driver (lavapipe) by default: no GPU is used.
    # Needs a LightRT checkout that has the GLSL port (vk/shaders/verified_trig_constants.glsl).
    if(EXISTS ${LIGHTRT_ROOT}/vk/shaders/verified_trig_constants.glsl)
      conf_test(verified_sincos_vulkan ${Python3_EXECUTABLE} ${SRC}/tests/verified_sincos_vulkan.py
        --oracle ${LEAN_DIR}/.lake/build/bin/mtlxspec-sincos
        --lightrt ${LIGHTRT_ROOT})
      set_tests_properties(verified_sincos_vulkan PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
    endif()
    option(MTLX_EXHAUSTIVE_TESTS "Register multi-minute exhaustive binary32 sweeps" OFF)
    if(MTLX_EXHAUSTIVE_TESTS)
      conf_test(verified_sincos_exhaustive ${Python3_EXECUTABLE} ${SRC}/tests/verified_sincos_exhaustive.py
        --stride 1
        --source ${LIGHTRT_ROOT}/examples/mtlxrender)
      set_tests_properties(verified_sincos_exhaustive PROPERTIES LABELS "exhaustive" TIMEOUT 7200)
    endif()
    conf_test(verified_pi_drift ${Python3_EXECUTABLE} ${SRC}/scripts/generate-verified-pi.py --check)
    set_tests_properties(binary32_native verified_bounds_native verified_fixed_native verified_ranges_native verified_normal_native verified_sincos_native PROPERTIES
      DEPENDS ${LEAN_CTEST_DEPENDS} LABELS "lean;conformance" TIMEOUT 600)
  endif()


endif()


# stdSemPartial_sound premise: every separate2/3/4 definition declares float ports.
conf_test(std_sem_sep_float ${LEAN_CHECKER} --check-sep-float
  --lib ${LIBS}/stdlib/stdlib_defs.mtlx --lib ${LIBS}/pbrlib/pbrlib_defs.mtlx
  --lib ${LIBS}/bxdf/open_pbr_surface.mtlx --lib ${LIBS}/bxdf/standard_surface.mtlx
  ${LIBS}/stdlib/stdlib_defs.mtlx)
set_tests_properties(std_sem_sep_float PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS})
if(MATERIALX_ROOT)
  conf_test(std_sem_sep_float_current ${LEAN_CHECKER} --check-sep-float
    --lib ${MXL}/stdlib/stdlib_defs.mtlx --lib ${MXL}/pbrlib/pbrlib_defs.mtlx
    --lib ${MXL}/bxdf/open_pbr_surface.mtlx --lib ${MXL}/bxdf/standard_surface.mtlx
    --lib ${MXL}/bxdf/gltf_pbr.mtlx --lib ${MXL}/bxdf/usd_preview_surface.mtlx
    --lib ${MXL}/bxdf/disney_principled.mtlx --lib ${MXL}/nprlib/nprlib_defs.mtlx
    --lib ${MXL}/lights/lights_defs.mtlx ${MXL}/stdlib/stdlib_defs.mtlx)
  set_tests_properties(std_sem_sep_float_current PROPERTIES DEPENDS ${LEAN_CTEST_DEPENDS})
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
