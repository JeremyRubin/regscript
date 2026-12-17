cmake_minimum_required(VERSION 3.15)
project(sqisign_guest_fixture_signer C)
set(SQISIGN_SOURCE "" CACHE PATH "Official SQIsign nist-v3 checkout")
set(SQISIGN_BUILD_TYPE ref)
add_subdirectory("${SQISIGN_SOURCE}" sqisign EXCLUDE_FROM_ALL)
add_executable(fixture_signer signer.c)
target_include_directories(fixture_signer PRIVATE
    "${SQISIGN_SOURCE}/include" "${SQISIGN_SOURCE}/src/nistapi/p324_3")
target_compile_definitions(fixture_signer PRIVATE ENABLE_SIGN SQISIGN_BUILD_TYPE_REF SQISIGN_VARIANT=p324_3)
target_link_libraries(fixture_signer PRIVATE sqisign_p324_3_test_nistapi)

add_executable(ancestor_differential ancestor_differential.c)
target_include_directories(ancestor_differential PRIVATE
    "${SQISIGN_SOURCE}/src/verification/ref/lvlx")
target_compile_definitions(ancestor_differential PRIVATE
    SQISIGN_BUILD_TYPE_REF SQISIGN_GF_IMPL_REF RADIX_64 HAVE_UINT128)
target_link_libraries(ancestor_differential PRIVATE sqisign_p324_3_test)
