// Lean compiler output
// Module: G2Num.StripStructN4
// Imports: public import Init public meta import Init public import Std.Data.HashMap public import G2Num.SixJCore
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_SixJ_canonKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_SixJ_sixjSqP(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_SixJ_factTable(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
LEAN_EXPORT uint8_t l_G2Num_StripS_admB(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_StripS_admB___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_G2Num_StripS_instInhabitedTupS_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_G2Num_StripS_instInhabitedTupS_default___closed__0 = (const lean_object*)&l_G2Num_StripS_instInhabitedTupS_default___closed__0_value;
static const lean_ctor_object l_G2Num_StripS_instInhabitedTupS_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 0, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_G2Num_StripS_instInhabitedTupS_default___closed__0_value),((lean_object*)&l_G2Num_StripS_instInhabitedTupS_default___closed__0_value),((lean_object*)&l_G2Num_StripS_instInhabitedTupS_default___closed__0_value),((lean_object*)&l_G2Num_StripS_instInhabitedTupS_default___closed__0_value),((lean_object*)&l_G2Num_StripS_instInhabitedTupS_default___closed__0_value),((lean_object*)&l_G2Num_StripS_instInhabitedTupS_default___closed__0_value)}};
static const lean_object* l_G2Num_StripS_instInhabitedTupS_default___closed__1 = (const lean_object*)&l_G2Num_StripS_instInhabitedTupS_default___closed__1_value;
LEAN_EXPORT const lean_object* l_G2Num_StripS_instInhabitedTupS_default = (const lean_object*)&l_G2Num_StripS_instInhabitedTupS_default___closed__1_value;
LEAN_EXPORT const lean_object* l_G2Num_StripS_instInhabitedTupS = (const lean_object*)&l_G2Num_StripS_instInhabitedTupS_default___closed__1_value;
static const lean_ctor_object l_G2Num_StripS_instInhabitedStructL_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*10 + 0, .m_other = 10, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_G2Num_StripS_instInhabitedTupS_default___closed__0_value),((lean_object*)&l_G2Num_StripS_instInhabitedTupS_default___closed__0_value),((lean_object*)&l_G2Num_StripS_instInhabitedTupS_default___closed__0_value),((lean_object*)&l_G2Num_StripS_instInhabitedTupS_default___closed__1_value),((lean_object*)&l_G2Num_StripS_instInhabitedTupS_default___closed__1_value),((lean_object*)&l_G2Num_StripS_instInhabitedTupS_default___closed__0_value),((lean_object*)&l_G2Num_StripS_instInhabitedTupS_default___closed__0_value)}};
static const lean_object* l_G2Num_StripS_instInhabitedStructL_default___closed__0 = (const lean_object*)&l_G2Num_StripS_instInhabitedStructL_default___closed__0_value;
LEAN_EXPORT const lean_object* l_G2Num_StripS_instInhabitedStructL_default = (const lean_object*)&l_G2Num_StripS_instInhabitedStructL_default___closed__0_value;
LEAN_EXPORT const lean_object* l_G2Num_StripS_instInhabitedStructL = (const lean_object*)&l_G2Num_StripS_instInhabitedStructL_default___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__8___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9_spec__10_spec__21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12_spec__17___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14_spec__20___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__16___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__17___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_G2Num_StripS_buildStruct___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_G2Num_StripS_buildStruct___closed__0 = (const lean_object*)&l_G2Num_StripS_buildStruct___closed__0_value;
static const lean_ctor_object l_G2Num_StripS_buildStruct___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_G2Num_StripS_buildStruct___closed__0_value),((lean_object*)&l_G2Num_StripS_buildStruct___closed__0_value)}};
static const lean_object* l_G2Num_StripS_buildStruct___closed__1 = (const lean_object*)&l_G2Num_StripS_buildStruct___closed__1_value;
static const lean_ctor_object l_G2Num_StripS_buildStruct___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_G2Num_StripS_buildStruct___closed__0_value),((lean_object*)&l_G2Num_StripS_buildStruct___closed__1_value)}};
static const lean_object* l_G2Num_StripS_buildStruct___closed__2 = (const lean_object*)&l_G2Num_StripS_buildStruct___closed__2_value;
static lean_once_cell_t l_G2Num_StripS_buildStruct___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_StripS_buildStruct___closed__3;
static lean_once_cell_t l_G2Num_StripS_buildStruct___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_StripS_buildStruct___closed__4;
static const lean_array_object l_G2Num_StripS_buildStruct___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_G2Num_StripS_buildStruct___closed__5 = (const lean_object*)&l_G2Num_StripS_buildStruct___closed__5_value;
static const lean_ctor_object l_G2Num_StripS_buildStruct___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_G2Num_StripS_buildStruct___closed__5_value),((lean_object*)&l_G2Num_StripS_buildStruct___closed__2_value)}};
static const lean_object* l_G2Num_StripS_buildStruct___closed__6 = (const lean_object*)&l_G2Num_StripS_buildStruct___closed__6_value;
static const lean_ctor_object l_G2Num_StripS_buildStruct___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_G2Num_StripS_buildStruct___closed__0_value),((lean_object*)&l_G2Num_StripS_buildStruct___closed__6_value)}};
static const lean_object* l_G2Num_StripS_buildStruct___closed__7 = (const lean_object*)&l_G2Num_StripS_buildStruct___closed__7_value;
static const lean_ctor_object l_G2Num_StripS_buildStruct___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_G2Num_StripS_buildStruct___closed__5_value),((lean_object*)&l_G2Num_StripS_buildStruct___closed__7_value)}};
static const lean_object* l_G2Num_StripS_buildStruct___closed__8 = (const lean_object*)&l_G2Num_StripS_buildStruct___closed__8_value;
static const lean_ctor_object l_G2Num_StripS_buildStruct___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_G2Num_StripS_buildStruct___closed__0_value),((lean_object*)&l_G2Num_StripS_buildStruct___closed__8_value)}};
static const lean_object* l_G2Num_StripS_buildStruct___closed__9 = (const lean_object*)&l_G2Num_StripS_buildStruct___closed__9_value;
static const lean_ctor_object l_G2Num_StripS_buildStruct___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_G2Num_StripS_buildStruct___closed__0_value),((lean_object*)&l_G2Num_StripS_buildStruct___closed__9_value)}};
static const lean_object* l_G2Num_StripS_buildStruct___closed__10 = (const lean_object*)&l_G2Num_StripS_buildStruct___closed__10_value;
static lean_once_cell_t l_G2Num_StripS_buildStruct___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_StripS_buildStruct___closed__11;
static const lean_ctor_object l_G2Num_StripS_buildStruct___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_G2Num_StripS_buildStruct___closed__5_value),((lean_object*)&l_G2Num_StripS_buildStruct___closed__1_value)}};
static const lean_object* l_G2Num_StripS_buildStruct___closed__12 = (const lean_object*)&l_G2Num_StripS_buildStruct___closed__12_value;
static const lean_ctor_object l_G2Num_StripS_buildStruct___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_G2Num_StripS_buildStruct___closed__0_value),((lean_object*)&l_G2Num_StripS_buildStruct___closed__12_value)}};
static const lean_object* l_G2Num_StripS_buildStruct___closed__13 = (const lean_object*)&l_G2Num_StripS_buildStruct___closed__13_value;
static const lean_ctor_object l_G2Num_StripS_buildStruct___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_G2Num_StripS_buildStruct___closed__5_value),((lean_object*)&l_G2Num_StripS_buildStruct___closed__13_value)}};
static const lean_object* l_G2Num_StripS_buildStruct___closed__14 = (const lean_object*)&l_G2Num_StripS_buildStruct___closed__14_value;
LEAN_EXPORT lean_object* l_G2Num_StripS_buildStruct(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_StripS_buildStruct___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9_spec__10_spec__21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_StripS_admB(lean_object* v_a_1_, lean_object* v_b_2_, lean_object* v_c_3_){
_start:
{
lean_object* v___y_5_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; uint8_t v___x_14_; 
v___x_9_ = lean_nat_add(v_a_1_, v_b_2_);
v___x_10_ = lean_nat_add(v___x_9_, v_c_3_);
lean_dec(v___x_9_);
v___x_11_ = lean_unsigned_to_nat(2u);
v___x_12_ = lean_nat_mod(v___x_10_, v___x_11_);
lean_dec(v___x_10_);
v___x_13_ = lean_unsigned_to_nat(0u);
v___x_14_ = lean_nat_dec_eq(v___x_12_, v___x_13_);
lean_dec(v___x_12_);
if (v___x_14_ == 0)
{
return v___x_14_;
}
else
{
uint8_t v___x_15_; 
v___x_15_ = lean_nat_dec_le(v_b_2_, v_a_1_);
if (v___x_15_ == 0)
{
lean_object* v___x_16_; 
v___x_16_ = lean_nat_sub(v_b_2_, v_a_1_);
v___y_5_ = v___x_16_;
goto v___jp_4_;
}
else
{
lean_object* v___x_17_; 
v___x_17_ = lean_nat_sub(v_a_1_, v_b_2_);
v___y_5_ = v___x_17_;
goto v___jp_4_;
}
}
v___jp_4_:
{
uint8_t v___x_6_; 
v___x_6_ = lean_nat_dec_le(v___y_5_, v_c_3_);
lean_dec(v___y_5_);
if (v___x_6_ == 0)
{
return v___x_6_;
}
else
{
lean_object* v___x_7_; uint8_t v___x_8_; 
v___x_7_ = lean_nat_add(v_a_1_, v_b_2_);
v___x_8_ = lean_nat_dec_le(v_c_3_, v___x_7_);
lean_dec(v___x_7_);
return v___x_8_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_StripS_admB___boxed(lean_object* v_a_18_, lean_object* v_b_19_, lean_object* v_c_20_){
_start:
{
uint8_t v_res_21_; lean_object* v_r_22_; 
v_res_21_ = l_G2Num_StripS_admB(v_a_18_, v_b_19_, v_c_20_);
lean_dec(v_c_20_);
lean_dec(v_b_19_);
lean_dec(v_a_18_);
v_r_22_ = lean_box(v_res_21_);
return v_r_22_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__0___redArg(lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_n_38_, lean_object* v_range_39_, lean_object* v_b_40_, lean_object* v_i_41_){
_start:
{
lean_object* v_stop_42_; lean_object* v_step_43_; lean_object* v_a_45_; uint8_t v___x_48_; 
v_stop_42_ = lean_ctor_get(v_range_39_, 1);
v_step_43_ = lean_ctor_get(v_range_39_, 2);
v___x_48_ = lean_nat_dec_lt(v_i_41_, v_stop_42_);
if (v___x_48_ == 0)
{
lean_dec(v_i_41_);
lean_dec(v_a_37_);
lean_dec(v_a_36_);
return v_b_40_;
}
else
{
lean_object* v_snd_49_; lean_object* v_snd_50_; lean_object* v_fst_51_; lean_object* v___x_53_; uint8_t v_isShared_54_; uint8_t v_isSharedCheck_95_; 
v_snd_49_ = lean_ctor_get(v_b_40_, 1);
lean_inc(v_snd_49_);
v_snd_50_ = lean_ctor_get(v_snd_49_, 1);
lean_inc(v_snd_50_);
v_fst_51_ = lean_ctor_get(v_b_40_, 0);
v_isSharedCheck_95_ = !lean_is_exclusive(v_b_40_);
if (v_isSharedCheck_95_ == 0)
{
lean_object* v_unused_96_; 
v_unused_96_ = lean_ctor_get(v_b_40_, 1);
lean_dec(v_unused_96_);
v___x_53_ = v_b_40_;
v_isShared_54_ = v_isSharedCheck_95_;
goto v_resetjp_52_;
}
else
{
lean_inc(v_fst_51_);
lean_dec(v_b_40_);
v___x_53_ = lean_box(0);
v_isShared_54_ = v_isSharedCheck_95_;
goto v_resetjp_52_;
}
v_resetjp_52_:
{
lean_object* v_fst_55_; lean_object* v___x_57_; uint8_t v_isShared_58_; uint8_t v_isSharedCheck_93_; 
v_fst_55_ = lean_ctor_get(v_snd_49_, 0);
v_isSharedCheck_93_ = !lean_is_exclusive(v_snd_49_);
if (v_isSharedCheck_93_ == 0)
{
lean_object* v_unused_94_; 
v_unused_94_ = lean_ctor_get(v_snd_49_, 1);
lean_dec(v_unused_94_);
v___x_57_ = v_snd_49_;
v_isShared_58_ = v_isSharedCheck_93_;
goto v_resetjp_56_;
}
else
{
lean_inc(v_fst_55_);
lean_dec(v_snd_49_);
v___x_57_ = lean_box(0);
v_isShared_58_ = v_isSharedCheck_93_;
goto v_resetjp_56_;
}
v_resetjp_56_:
{
lean_object* v_fst_59_; lean_object* v_snd_60_; lean_object* v___x_62_; uint8_t v_isShared_63_; uint8_t v_isSharedCheck_92_; 
v_fst_59_ = lean_ctor_get(v_snd_50_, 0);
v_snd_60_ = lean_ctor_get(v_snd_50_, 1);
v_isSharedCheck_92_ = !lean_is_exclusive(v_snd_50_);
if (v_isSharedCheck_92_ == 0)
{
v___x_62_ = v_snd_50_;
v_isShared_63_ = v_isSharedCheck_92_;
goto v_resetjp_61_;
}
else
{
lean_inc(v_snd_60_);
lean_inc(v_fst_59_);
lean_dec(v_snd_50_);
v___x_62_ = lean_box(0);
v_isShared_63_ = v_isSharedCheck_92_;
goto v_resetjp_61_;
}
v_resetjp_61_:
{
uint8_t v___x_64_; 
v___x_64_ = l_G2Num_StripS_admB(v_a_36_, v_a_37_, v_i_41_);
if (v___x_64_ == 0)
{
lean_object* v___x_66_; 
if (v_isShared_63_ == 0)
{
v___x_66_ = v___x_62_;
goto v_reusejp_65_;
}
else
{
lean_object* v_reuseFailAlloc_73_; 
v_reuseFailAlloc_73_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_73_, 0, v_fst_59_);
lean_ctor_set(v_reuseFailAlloc_73_, 1, v_snd_60_);
v___x_66_ = v_reuseFailAlloc_73_;
goto v_reusejp_65_;
}
v_reusejp_65_:
{
lean_object* v___x_68_; 
if (v_isShared_58_ == 0)
{
lean_ctor_set(v___x_57_, 1, v___x_66_);
v___x_68_ = v___x_57_;
goto v_reusejp_67_;
}
else
{
lean_object* v_reuseFailAlloc_72_; 
v_reuseFailAlloc_72_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_72_, 0, v_fst_55_);
lean_ctor_set(v_reuseFailAlloc_72_, 1, v___x_66_);
v___x_68_ = v_reuseFailAlloc_72_;
goto v_reusejp_67_;
}
v_reusejp_67_:
{
lean_object* v___x_70_; 
if (v_isShared_54_ == 0)
{
lean_ctor_set(v___x_53_, 1, v___x_68_);
v___x_70_ = v___x_53_;
goto v_reusejp_69_;
}
else
{
lean_object* v_reuseFailAlloc_71_; 
v_reuseFailAlloc_71_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_71_, 0, v_fst_51_);
lean_ctor_set(v_reuseFailAlloc_71_, 1, v___x_68_);
v___x_70_ = v_reuseFailAlloc_71_;
goto v_reusejp_69_;
}
v_reusejp_69_:
{
v_a_45_ = v___x_70_;
goto v___jp_44_;
}
}
}
}
else
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_84_; 
v___x_74_ = lean_nat_mul(v_a_36_, v_n_38_);
v___x_75_ = lean_nat_add(v___x_74_, v_a_37_);
lean_dec(v___x_74_);
v___x_76_ = lean_nat_mul(v___x_75_, v_n_38_);
lean_dec(v___x_75_);
v___x_77_ = lean_nat_add(v___x_76_, v_i_41_);
lean_dec(v___x_76_);
v___x_78_ = lean_array_get_size(v_fst_55_);
v___x_79_ = lean_array_set(v_fst_51_, v___x_77_, v___x_78_);
lean_dec(v___x_77_);
lean_inc(v_a_36_);
v___x_80_ = lean_array_push(v_fst_55_, v_a_36_);
lean_inc(v_a_37_);
v___x_81_ = lean_array_push(v_fst_59_, v_a_37_);
lean_inc(v_i_41_);
v___x_82_ = lean_array_push(v_snd_60_, v_i_41_);
if (v_isShared_63_ == 0)
{
lean_ctor_set(v___x_62_, 1, v___x_82_);
lean_ctor_set(v___x_62_, 0, v___x_81_);
v___x_84_ = v___x_62_;
goto v_reusejp_83_;
}
else
{
lean_object* v_reuseFailAlloc_91_; 
v_reuseFailAlloc_91_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_91_, 0, v___x_81_);
lean_ctor_set(v_reuseFailAlloc_91_, 1, v___x_82_);
v___x_84_ = v_reuseFailAlloc_91_;
goto v_reusejp_83_;
}
v_reusejp_83_:
{
lean_object* v___x_86_; 
if (v_isShared_58_ == 0)
{
lean_ctor_set(v___x_57_, 1, v___x_84_);
lean_ctor_set(v___x_57_, 0, v___x_80_);
v___x_86_ = v___x_57_;
goto v_reusejp_85_;
}
else
{
lean_object* v_reuseFailAlloc_90_; 
v_reuseFailAlloc_90_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_90_, 0, v___x_80_);
lean_ctor_set(v_reuseFailAlloc_90_, 1, v___x_84_);
v___x_86_ = v_reuseFailAlloc_90_;
goto v_reusejp_85_;
}
v_reusejp_85_:
{
lean_object* v___x_88_; 
if (v_isShared_54_ == 0)
{
lean_ctor_set(v___x_53_, 1, v___x_86_);
lean_ctor_set(v___x_53_, 0, v___x_79_);
v___x_88_ = v___x_53_;
goto v_reusejp_87_;
}
else
{
lean_object* v_reuseFailAlloc_89_; 
v_reuseFailAlloc_89_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_89_, 0, v___x_79_);
lean_ctor_set(v_reuseFailAlloc_89_, 1, v___x_86_);
v___x_88_ = v_reuseFailAlloc_89_;
goto v_reusejp_87_;
}
v_reusejp_87_:
{
v_a_45_ = v___x_88_;
goto v___jp_44_;
}
}
}
}
}
}
}
}
v___jp_44_:
{
lean_object* v___x_46_; 
v___x_46_ = lean_nat_add(v_i_41_, v_step_43_);
lean_dec(v_i_41_);
v_b_40_ = v_a_45_;
v_i_41_ = v___x_46_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__0___redArg___boxed(lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_n_99_, lean_object* v_range_100_, lean_object* v_b_101_, lean_object* v_i_102_){
_start:
{
lean_object* v_res_103_; 
v_res_103_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__0___redArg(v_a_97_, v_a_98_, v_n_99_, v_range_100_, v_b_101_, v_i_102_);
lean_dec_ref(v_range_100_);
lean_dec(v_n_99_);
return v_res_103_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__1___redArg(lean_object* v_a_104_, lean_object* v_n_105_, lean_object* v___x_106_, lean_object* v_range_107_, lean_object* v_b_108_, lean_object* v_i_109_){
_start:
{
lean_object* v_stop_110_; lean_object* v_step_111_; uint8_t v___x_112_; 
v_stop_110_ = lean_ctor_get(v_range_107_, 1);
v_step_111_ = lean_ctor_get(v_range_107_, 2);
v___x_112_ = lean_nat_dec_lt(v_i_109_, v_stop_110_);
if (v___x_112_ == 0)
{
lean_dec(v_i_109_);
lean_dec(v_a_104_);
return v_b_108_;
}
else
{
lean_object* v_snd_113_; lean_object* v_snd_114_; lean_object* v_fst_115_; lean_object* v___x_117_; uint8_t v_isShared_118_; uint8_t v_isSharedCheck_173_; 
v_snd_113_ = lean_ctor_get(v_b_108_, 1);
lean_inc(v_snd_113_);
v_snd_114_ = lean_ctor_get(v_snd_113_, 1);
lean_inc(v_snd_114_);
v_fst_115_ = lean_ctor_get(v_b_108_, 0);
v_isSharedCheck_173_ = !lean_is_exclusive(v_b_108_);
if (v_isSharedCheck_173_ == 0)
{
lean_object* v_unused_174_; 
v_unused_174_ = lean_ctor_get(v_b_108_, 1);
lean_dec(v_unused_174_);
v___x_117_ = v_b_108_;
v_isShared_118_ = v_isSharedCheck_173_;
goto v_resetjp_116_;
}
else
{
lean_inc(v_fst_115_);
lean_dec(v_b_108_);
v___x_117_ = lean_box(0);
v_isShared_118_ = v_isSharedCheck_173_;
goto v_resetjp_116_;
}
v_resetjp_116_:
{
lean_object* v_fst_119_; lean_object* v___x_121_; uint8_t v_isShared_122_; uint8_t v_isSharedCheck_171_; 
v_fst_119_ = lean_ctor_get(v_snd_113_, 0);
v_isSharedCheck_171_ = !lean_is_exclusive(v_snd_113_);
if (v_isSharedCheck_171_ == 0)
{
lean_object* v_unused_172_; 
v_unused_172_ = lean_ctor_get(v_snd_113_, 1);
lean_dec(v_unused_172_);
v___x_121_ = v_snd_113_;
v_isShared_122_ = v_isSharedCheck_171_;
goto v_resetjp_120_;
}
else
{
lean_inc(v_fst_119_);
lean_dec(v_snd_113_);
v___x_121_ = lean_box(0);
v_isShared_122_ = v_isSharedCheck_171_;
goto v_resetjp_120_;
}
v_resetjp_120_:
{
lean_object* v_fst_123_; lean_object* v_snd_124_; lean_object* v___x_126_; uint8_t v_isShared_127_; uint8_t v_isSharedCheck_170_; 
v_fst_123_ = lean_ctor_get(v_snd_114_, 0);
v_snd_124_ = lean_ctor_get(v_snd_114_, 1);
v_isSharedCheck_170_ = !lean_is_exclusive(v_snd_114_);
if (v_isSharedCheck_170_ == 0)
{
v___x_126_ = v_snd_114_;
v_isShared_127_ = v_isSharedCheck_170_;
goto v_resetjp_125_;
}
else
{
lean_inc(v_snd_124_);
lean_inc(v_fst_123_);
lean_dec(v_snd_114_);
v___x_126_ = lean_box(0);
v_isShared_127_ = v_isSharedCheck_170_;
goto v_resetjp_125_;
}
v_resetjp_125_:
{
lean_object* v_nH_128_; lean_object* v___x_130_; 
v_nH_128_ = lean_unsigned_to_nat(0u);
if (v_isShared_127_ == 0)
{
v___x_130_ = v___x_126_;
goto v_reusejp_129_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v_fst_123_);
lean_ctor_set(v_reuseFailAlloc_169_, 1, v_snd_124_);
v___x_130_ = v_reuseFailAlloc_169_;
goto v_reusejp_129_;
}
v_reusejp_129_:
{
lean_object* v___x_132_; 
if (v_isShared_122_ == 0)
{
lean_ctor_set(v___x_121_, 1, v___x_130_);
v___x_132_ = v___x_121_;
goto v_reusejp_131_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v_fst_119_);
lean_ctor_set(v_reuseFailAlloc_168_, 1, v___x_130_);
v___x_132_ = v_reuseFailAlloc_168_;
goto v_reusejp_131_;
}
v_reusejp_131_:
{
lean_object* v___x_134_; 
if (v_isShared_118_ == 0)
{
lean_ctor_set(v___x_117_, 1, v___x_132_);
v___x_134_ = v___x_117_;
goto v_reusejp_133_;
}
else
{
lean_object* v_reuseFailAlloc_167_; 
v_reuseFailAlloc_167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_167_, 0, v_fst_115_);
lean_ctor_set(v_reuseFailAlloc_167_, 1, v___x_132_);
v___x_134_ = v_reuseFailAlloc_167_;
goto v_reusejp_133_;
}
v_reusejp_133_:
{
lean_object* v___x_135_; lean_object* v_snd_136_; lean_object* v_snd_137_; lean_object* v_fst_138_; lean_object* v___x_140_; uint8_t v_isShared_141_; uint8_t v_isSharedCheck_165_; 
lean_inc(v_i_109_);
lean_inc(v_a_104_);
v___x_135_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__0___redArg(v_a_104_, v_i_109_, v_n_105_, v___x_106_, v___x_134_, v_nH_128_);
v_snd_136_ = lean_ctor_get(v___x_135_, 1);
lean_inc(v_snd_136_);
v_snd_137_ = lean_ctor_get(v_snd_136_, 1);
lean_inc(v_snd_137_);
v_fst_138_ = lean_ctor_get(v___x_135_, 0);
v_isSharedCheck_165_ = !lean_is_exclusive(v___x_135_);
if (v_isSharedCheck_165_ == 0)
{
lean_object* v_unused_166_; 
v_unused_166_ = lean_ctor_get(v___x_135_, 1);
lean_dec(v_unused_166_);
v___x_140_ = v___x_135_;
v_isShared_141_ = v_isSharedCheck_165_;
goto v_resetjp_139_;
}
else
{
lean_inc(v_fst_138_);
lean_dec(v___x_135_);
v___x_140_ = lean_box(0);
v_isShared_141_ = v_isSharedCheck_165_;
goto v_resetjp_139_;
}
v_resetjp_139_:
{
lean_object* v_fst_142_; lean_object* v___x_144_; uint8_t v_isShared_145_; uint8_t v_isSharedCheck_163_; 
v_fst_142_ = lean_ctor_get(v_snd_136_, 0);
v_isSharedCheck_163_ = !lean_is_exclusive(v_snd_136_);
if (v_isSharedCheck_163_ == 0)
{
lean_object* v_unused_164_; 
v_unused_164_ = lean_ctor_get(v_snd_136_, 1);
lean_dec(v_unused_164_);
v___x_144_ = v_snd_136_;
v_isShared_145_ = v_isSharedCheck_163_;
goto v_resetjp_143_;
}
else
{
lean_inc(v_fst_142_);
lean_dec(v_snd_136_);
v___x_144_ = lean_box(0);
v_isShared_145_ = v_isSharedCheck_163_;
goto v_resetjp_143_;
}
v_resetjp_143_:
{
lean_object* v_fst_146_; lean_object* v_snd_147_; lean_object* v___x_149_; uint8_t v_isShared_150_; uint8_t v_isSharedCheck_162_; 
v_fst_146_ = lean_ctor_get(v_snd_137_, 0);
v_snd_147_ = lean_ctor_get(v_snd_137_, 1);
v_isSharedCheck_162_ = !lean_is_exclusive(v_snd_137_);
if (v_isSharedCheck_162_ == 0)
{
v___x_149_ = v_snd_137_;
v_isShared_150_ = v_isSharedCheck_162_;
goto v_resetjp_148_;
}
else
{
lean_inc(v_snd_147_);
lean_inc(v_fst_146_);
lean_dec(v_snd_137_);
v___x_149_ = lean_box(0);
v_isShared_150_ = v_isSharedCheck_162_;
goto v_resetjp_148_;
}
v_resetjp_148_:
{
lean_object* v___x_152_; 
if (v_isShared_150_ == 0)
{
v___x_152_ = v___x_149_;
goto v_reusejp_151_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v_fst_146_);
lean_ctor_set(v_reuseFailAlloc_161_, 1, v_snd_147_);
v___x_152_ = v_reuseFailAlloc_161_;
goto v_reusejp_151_;
}
v_reusejp_151_:
{
lean_object* v___x_154_; 
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 1, v___x_152_);
v___x_154_ = v___x_144_;
goto v_reusejp_153_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v_fst_142_);
lean_ctor_set(v_reuseFailAlloc_160_, 1, v___x_152_);
v___x_154_ = v_reuseFailAlloc_160_;
goto v_reusejp_153_;
}
v_reusejp_153_:
{
lean_object* v___x_156_; 
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 1, v___x_154_);
v___x_156_ = v___x_140_;
goto v_reusejp_155_;
}
else
{
lean_object* v_reuseFailAlloc_159_; 
v_reuseFailAlloc_159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_159_, 0, v_fst_138_);
lean_ctor_set(v_reuseFailAlloc_159_, 1, v___x_154_);
v___x_156_ = v_reuseFailAlloc_159_;
goto v_reusejp_155_;
}
v_reusejp_155_:
{
lean_object* v___x_157_; 
v___x_157_ = lean_nat_add(v_i_109_, v_step_111_);
lean_dec(v_i_109_);
v_b_108_ = v___x_156_;
v_i_109_ = v___x_157_;
goto _start;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__1___redArg___boxed(lean_object* v_a_175_, lean_object* v_n_176_, lean_object* v___x_177_, lean_object* v_range_178_, lean_object* v_b_179_, lean_object* v_i_180_){
_start:
{
lean_object* v_res_181_; 
v_res_181_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__1___redArg(v_a_175_, v_n_176_, v___x_177_, v_range_178_, v_b_179_, v_i_180_);
lean_dec_ref(v_range_178_);
lean_dec_ref(v___x_177_);
lean_dec(v_n_176_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__4___redArg(lean_object* v_n_182_, lean_object* v___x_183_, lean_object* v_range_184_, lean_object* v_b_185_, lean_object* v_i_186_){
_start:
{
lean_object* v_stop_187_; lean_object* v_step_188_; uint8_t v___x_189_; 
v_stop_187_ = lean_ctor_get(v_range_184_, 1);
v_step_188_ = lean_ctor_get(v_range_184_, 2);
v___x_189_ = lean_nat_dec_lt(v_i_186_, v_stop_187_);
if (v___x_189_ == 0)
{
lean_dec(v_i_186_);
return v_b_185_;
}
else
{
lean_object* v_snd_190_; lean_object* v_snd_191_; lean_object* v_fst_192_; lean_object* v___x_194_; uint8_t v_isShared_195_; uint8_t v_isSharedCheck_250_; 
v_snd_190_ = lean_ctor_get(v_b_185_, 1);
lean_inc(v_snd_190_);
v_snd_191_ = lean_ctor_get(v_snd_190_, 1);
lean_inc(v_snd_191_);
v_fst_192_ = lean_ctor_get(v_b_185_, 0);
v_isSharedCheck_250_ = !lean_is_exclusive(v_b_185_);
if (v_isSharedCheck_250_ == 0)
{
lean_object* v_unused_251_; 
v_unused_251_ = lean_ctor_get(v_b_185_, 1);
lean_dec(v_unused_251_);
v___x_194_ = v_b_185_;
v_isShared_195_ = v_isSharedCheck_250_;
goto v_resetjp_193_;
}
else
{
lean_inc(v_fst_192_);
lean_dec(v_b_185_);
v___x_194_ = lean_box(0);
v_isShared_195_ = v_isSharedCheck_250_;
goto v_resetjp_193_;
}
v_resetjp_193_:
{
lean_object* v_fst_196_; lean_object* v___x_198_; uint8_t v_isShared_199_; uint8_t v_isSharedCheck_248_; 
v_fst_196_ = lean_ctor_get(v_snd_190_, 0);
v_isSharedCheck_248_ = !lean_is_exclusive(v_snd_190_);
if (v_isSharedCheck_248_ == 0)
{
lean_object* v_unused_249_; 
v_unused_249_ = lean_ctor_get(v_snd_190_, 1);
lean_dec(v_unused_249_);
v___x_198_ = v_snd_190_;
v_isShared_199_ = v_isSharedCheck_248_;
goto v_resetjp_197_;
}
else
{
lean_inc(v_fst_196_);
lean_dec(v_snd_190_);
v___x_198_ = lean_box(0);
v_isShared_199_ = v_isSharedCheck_248_;
goto v_resetjp_197_;
}
v_resetjp_197_:
{
lean_object* v_fst_200_; lean_object* v_snd_201_; lean_object* v___x_203_; uint8_t v_isShared_204_; uint8_t v_isSharedCheck_247_; 
v_fst_200_ = lean_ctor_get(v_snd_191_, 0);
v_snd_201_ = lean_ctor_get(v_snd_191_, 1);
v_isSharedCheck_247_ = !lean_is_exclusive(v_snd_191_);
if (v_isSharedCheck_247_ == 0)
{
v___x_203_ = v_snd_191_;
v_isShared_204_ = v_isSharedCheck_247_;
goto v_resetjp_202_;
}
else
{
lean_inc(v_snd_201_);
lean_inc(v_fst_200_);
lean_dec(v_snd_191_);
v___x_203_ = lean_box(0);
v_isShared_204_ = v_isSharedCheck_247_;
goto v_resetjp_202_;
}
v_resetjp_202_:
{
lean_object* v_nH_205_; lean_object* v___x_207_; 
v_nH_205_ = lean_unsigned_to_nat(0u);
if (v_isShared_204_ == 0)
{
v___x_207_ = v___x_203_;
goto v_reusejp_206_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v_fst_200_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v_snd_201_);
v___x_207_ = v_reuseFailAlloc_246_;
goto v_reusejp_206_;
}
v_reusejp_206_:
{
lean_object* v___x_209_; 
if (v_isShared_199_ == 0)
{
lean_ctor_set(v___x_198_, 1, v___x_207_);
v___x_209_ = v___x_198_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v_fst_196_);
lean_ctor_set(v_reuseFailAlloc_245_, 1, v___x_207_);
v___x_209_ = v_reuseFailAlloc_245_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
lean_object* v___x_211_; 
if (v_isShared_195_ == 0)
{
lean_ctor_set(v___x_194_, 1, v___x_209_);
v___x_211_ = v___x_194_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_244_; 
v_reuseFailAlloc_244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_244_, 0, v_fst_192_);
lean_ctor_set(v_reuseFailAlloc_244_, 1, v___x_209_);
v___x_211_ = v_reuseFailAlloc_244_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
lean_object* v___x_212_; lean_object* v_snd_213_; lean_object* v_snd_214_; lean_object* v_fst_215_; lean_object* v___x_217_; uint8_t v_isShared_218_; uint8_t v_isSharedCheck_242_; 
lean_inc(v_i_186_);
v___x_212_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__1___redArg(v_i_186_, v_n_182_, v___x_183_, v___x_183_, v___x_211_, v_nH_205_);
v_snd_213_ = lean_ctor_get(v___x_212_, 1);
lean_inc(v_snd_213_);
v_snd_214_ = lean_ctor_get(v_snd_213_, 1);
lean_inc(v_snd_214_);
v_fst_215_ = lean_ctor_get(v___x_212_, 0);
v_isSharedCheck_242_ = !lean_is_exclusive(v___x_212_);
if (v_isSharedCheck_242_ == 0)
{
lean_object* v_unused_243_; 
v_unused_243_ = lean_ctor_get(v___x_212_, 1);
lean_dec(v_unused_243_);
v___x_217_ = v___x_212_;
v_isShared_218_ = v_isSharedCheck_242_;
goto v_resetjp_216_;
}
else
{
lean_inc(v_fst_215_);
lean_dec(v___x_212_);
v___x_217_ = lean_box(0);
v_isShared_218_ = v_isSharedCheck_242_;
goto v_resetjp_216_;
}
v_resetjp_216_:
{
lean_object* v_fst_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_240_; 
v_fst_219_ = lean_ctor_get(v_snd_213_, 0);
v_isSharedCheck_240_ = !lean_is_exclusive(v_snd_213_);
if (v_isSharedCheck_240_ == 0)
{
lean_object* v_unused_241_; 
v_unused_241_ = lean_ctor_get(v_snd_213_, 1);
lean_dec(v_unused_241_);
v___x_221_ = v_snd_213_;
v_isShared_222_ = v_isSharedCheck_240_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_fst_219_);
lean_dec(v_snd_213_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_240_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v_fst_223_; lean_object* v_snd_224_; lean_object* v___x_226_; uint8_t v_isShared_227_; uint8_t v_isSharedCheck_239_; 
v_fst_223_ = lean_ctor_get(v_snd_214_, 0);
v_snd_224_ = lean_ctor_get(v_snd_214_, 1);
v_isSharedCheck_239_ = !lean_is_exclusive(v_snd_214_);
if (v_isSharedCheck_239_ == 0)
{
v___x_226_ = v_snd_214_;
v_isShared_227_ = v_isSharedCheck_239_;
goto v_resetjp_225_;
}
else
{
lean_inc(v_snd_224_);
lean_inc(v_fst_223_);
lean_dec(v_snd_214_);
v___x_226_ = lean_box(0);
v_isShared_227_ = v_isSharedCheck_239_;
goto v_resetjp_225_;
}
v_resetjp_225_:
{
lean_object* v___x_229_; 
if (v_isShared_227_ == 0)
{
v___x_229_ = v___x_226_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v_fst_223_);
lean_ctor_set(v_reuseFailAlloc_238_, 1, v_snd_224_);
v___x_229_ = v_reuseFailAlloc_238_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
lean_object* v___x_231_; 
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 1, v___x_229_);
v___x_231_ = v___x_221_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_237_; 
v_reuseFailAlloc_237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_237_, 0, v_fst_219_);
lean_ctor_set(v_reuseFailAlloc_237_, 1, v___x_229_);
v___x_231_ = v_reuseFailAlloc_237_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
lean_object* v___x_233_; 
if (v_isShared_218_ == 0)
{
lean_ctor_set(v___x_217_, 1, v___x_231_);
v___x_233_ = v___x_217_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_236_; 
v_reuseFailAlloc_236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_236_, 0, v_fst_215_);
lean_ctor_set(v_reuseFailAlloc_236_, 1, v___x_231_);
v___x_233_ = v_reuseFailAlloc_236_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
lean_object* v___x_234_; 
v___x_234_ = lean_nat_add(v_i_186_, v_step_188_);
lean_dec(v_i_186_);
v_b_185_ = v___x_233_;
v_i_186_ = v___x_234_;
goto _start;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__4___redArg___boxed(lean_object* v_n_252_, lean_object* v___x_253_, lean_object* v_range_254_, lean_object* v_b_255_, lean_object* v_i_256_){
_start:
{
lean_object* v_res_257_; 
v_res_257_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__4___redArg(v_n_252_, v___x_253_, v_range_254_, v_b_255_, v_i_256_);
lean_dec_ref(v_range_254_);
lean_dec_ref(v___x_253_);
lean_dec(v_n_252_);
return v_res_257_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__2___redArg(lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_ng_260_, lean_object* v_n_261_, lean_object* v_range_262_, lean_object* v_b_263_, lean_object* v_i_264_){
_start:
{
lean_object* v_stop_265_; lean_object* v_step_266_; lean_object* v_a_268_; uint8_t v___x_271_; 
v_stop_265_ = lean_ctor_get(v_range_262_, 1);
v_step_266_ = lean_ctor_get(v_range_262_, 2);
v___x_271_ = lean_nat_dec_lt(v_i_264_, v_stop_265_);
if (v___x_271_ == 0)
{
lean_dec(v_i_264_);
return v_b_263_;
}
else
{
lean_object* v_fst_272_; lean_object* v_snd_273_; lean_object* v___x_275_; uint8_t v_isShared_276_; uint8_t v_isSharedCheck_291_; 
v_fst_272_ = lean_ctor_get(v_b_263_, 0);
v_snd_273_ = lean_ctor_get(v_b_263_, 1);
v_isSharedCheck_291_ = !lean_is_exclusive(v_b_263_);
if (v_isSharedCheck_291_ == 0)
{
v___x_275_ = v_b_263_;
v_isShared_276_ = v_isSharedCheck_291_;
goto v_resetjp_274_;
}
else
{
lean_inc(v_snd_273_);
lean_inc(v_fst_272_);
lean_dec(v_b_263_);
v___x_275_ = lean_box(0);
v_isShared_276_ = v_isSharedCheck_291_;
goto v_resetjp_274_;
}
v_resetjp_274_:
{
uint8_t v___x_277_; 
v___x_277_ = l_G2Num_StripS_admB(v_a_258_, v_a_259_, v_i_264_);
if (v___x_277_ == 0)
{
lean_object* v___x_279_; 
if (v_isShared_276_ == 0)
{
v___x_279_ = v___x_275_;
goto v_reusejp_278_;
}
else
{
lean_object* v_reuseFailAlloc_280_; 
v_reuseFailAlloc_280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_280_, 0, v_fst_272_);
lean_ctor_set(v_reuseFailAlloc_280_, 1, v_snd_273_);
v___x_279_ = v_reuseFailAlloc_280_;
goto v_reusejp_278_;
}
v_reusejp_278_:
{
v_a_268_ = v___x_279_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_289_; 
v___x_281_ = lean_unsigned_to_nat(1u);
v___x_282_ = lean_nat_mul(v_a_258_, v_ng_260_);
v___x_283_ = lean_nat_add(v___x_282_, v_a_259_);
lean_dec(v___x_282_);
v___x_284_ = lean_nat_mul(v___x_283_, v_n_261_);
lean_dec(v___x_283_);
v___x_285_ = lean_nat_add(v___x_284_, v_i_264_);
lean_dec(v___x_284_);
lean_inc(v_snd_273_);
v___x_286_ = lean_array_set(v_fst_272_, v___x_285_, v_snd_273_);
lean_dec(v___x_285_);
v___x_287_ = lean_nat_add(v_snd_273_, v___x_281_);
lean_dec(v_snd_273_);
if (v_isShared_276_ == 0)
{
lean_ctor_set(v___x_275_, 1, v___x_287_);
lean_ctor_set(v___x_275_, 0, v___x_286_);
v___x_289_ = v___x_275_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v___x_286_);
lean_ctor_set(v_reuseFailAlloc_290_, 1, v___x_287_);
v___x_289_ = v_reuseFailAlloc_290_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
v_a_268_ = v___x_289_;
goto v___jp_267_;
}
}
}
}
v___jp_267_:
{
lean_object* v___x_269_; 
v___x_269_ = lean_nat_add(v_i_264_, v_step_266_);
lean_dec(v_i_264_);
v_b_263_ = v_a_268_;
v_i_264_ = v___x_269_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__2___redArg___boxed(lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_ng_294_, lean_object* v_n_295_, lean_object* v_range_296_, lean_object* v_b_297_, lean_object* v_i_298_){
_start:
{
lean_object* v_res_299_; 
v_res_299_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__2___redArg(v_a_292_, v_a_293_, v_ng_294_, v_n_295_, v_range_296_, v_b_297_, v_i_298_);
lean_dec_ref(v_range_296_);
lean_dec(v_n_295_);
lean_dec(v_ng_294_);
lean_dec(v_a_293_);
lean_dec(v_a_292_);
return v_res_299_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__3___redArg(lean_object* v_a_300_, lean_object* v_ng_301_, lean_object* v_n_302_, lean_object* v___x_303_, lean_object* v_range_304_, lean_object* v_b_305_, lean_object* v_i_306_){
_start:
{
lean_object* v_stop_307_; lean_object* v_step_308_; uint8_t v___x_309_; 
v_stop_307_ = lean_ctor_get(v_range_304_, 1);
v_step_308_ = lean_ctor_get(v_range_304_, 2);
v___x_309_ = lean_nat_dec_lt(v_i_306_, v_stop_307_);
if (v___x_309_ == 0)
{
lean_dec(v_i_306_);
return v_b_305_;
}
else
{
lean_object* v_fst_310_; lean_object* v_snd_311_; lean_object* v___x_313_; uint8_t v_isShared_314_; uint8_t v_isSharedCheck_331_; 
v_fst_310_ = lean_ctor_get(v_b_305_, 0);
v_snd_311_ = lean_ctor_get(v_b_305_, 1);
v_isSharedCheck_331_ = !lean_is_exclusive(v_b_305_);
if (v_isSharedCheck_331_ == 0)
{
v___x_313_ = v_b_305_;
v_isShared_314_ = v_isSharedCheck_331_;
goto v_resetjp_312_;
}
else
{
lean_inc(v_snd_311_);
lean_inc(v_fst_310_);
lean_dec(v_b_305_);
v___x_313_ = lean_box(0);
v_isShared_314_ = v_isSharedCheck_331_;
goto v_resetjp_312_;
}
v_resetjp_312_:
{
lean_object* v_nH_315_; lean_object* v___x_317_; 
v_nH_315_ = lean_unsigned_to_nat(0u);
if (v_isShared_314_ == 0)
{
v___x_317_ = v___x_313_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v_fst_310_);
lean_ctor_set(v_reuseFailAlloc_330_, 1, v_snd_311_);
v___x_317_ = v_reuseFailAlloc_330_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
lean_object* v___x_318_; lean_object* v_fst_319_; lean_object* v_snd_320_; lean_object* v___x_322_; uint8_t v_isShared_323_; uint8_t v_isSharedCheck_329_; 
v___x_318_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__2___redArg(v_a_300_, v_i_306_, v_ng_301_, v_n_302_, v___x_303_, v___x_317_, v_nH_315_);
v_fst_319_ = lean_ctor_get(v___x_318_, 0);
v_snd_320_ = lean_ctor_get(v___x_318_, 1);
v_isSharedCheck_329_ = !lean_is_exclusive(v___x_318_);
if (v_isSharedCheck_329_ == 0)
{
v___x_322_ = v___x_318_;
v_isShared_323_ = v_isSharedCheck_329_;
goto v_resetjp_321_;
}
else
{
lean_inc(v_snd_320_);
lean_inc(v_fst_319_);
lean_dec(v___x_318_);
v___x_322_ = lean_box(0);
v_isShared_323_ = v_isSharedCheck_329_;
goto v_resetjp_321_;
}
v_resetjp_321_:
{
lean_object* v___x_325_; 
if (v_isShared_323_ == 0)
{
v___x_325_ = v___x_322_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_328_; 
v_reuseFailAlloc_328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_328_, 0, v_fst_319_);
lean_ctor_set(v_reuseFailAlloc_328_, 1, v_snd_320_);
v___x_325_ = v_reuseFailAlloc_328_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
lean_object* v___x_326_; 
v___x_326_ = lean_nat_add(v_i_306_, v_step_308_);
lean_dec(v_i_306_);
v_b_305_ = v___x_325_;
v_i_306_ = v___x_326_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__3___redArg___boxed(lean_object* v_a_332_, lean_object* v_ng_333_, lean_object* v_n_334_, lean_object* v___x_335_, lean_object* v_range_336_, lean_object* v_b_337_, lean_object* v_i_338_){
_start:
{
lean_object* v_res_339_; 
v_res_339_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__3___redArg(v_a_332_, v_ng_333_, v_n_334_, v___x_335_, v_range_336_, v_b_337_, v_i_338_);
lean_dec_ref(v_range_336_);
lean_dec_ref(v___x_335_);
lean_dec(v_n_334_);
lean_dec(v_ng_333_);
lean_dec(v_a_332_);
return v_res_339_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__5___redArg(lean_object* v_ng_340_, lean_object* v_n_341_, lean_object* v___x_342_, lean_object* v_range_343_, lean_object* v_b_344_, lean_object* v_i_345_){
_start:
{
lean_object* v_stop_346_; lean_object* v_step_347_; uint8_t v___x_348_; 
v_stop_346_ = lean_ctor_get(v_range_343_, 1);
v_step_347_ = lean_ctor_get(v_range_343_, 2);
v___x_348_ = lean_nat_dec_lt(v_i_345_, v_stop_346_);
if (v___x_348_ == 0)
{
lean_dec(v_i_345_);
lean_dec(v_ng_340_);
return v_b_344_;
}
else
{
lean_object* v_fst_349_; lean_object* v_snd_350_; lean_object* v___x_352_; uint8_t v_isShared_353_; uint8_t v_isSharedCheck_372_; 
v_fst_349_ = lean_ctor_get(v_b_344_, 0);
v_snd_350_ = lean_ctor_get(v_b_344_, 1);
v_isSharedCheck_372_ = !lean_is_exclusive(v_b_344_);
if (v_isSharedCheck_372_ == 0)
{
v___x_352_ = v_b_344_;
v_isShared_353_ = v_isSharedCheck_372_;
goto v_resetjp_351_;
}
else
{
lean_inc(v_snd_350_);
lean_inc(v_fst_349_);
lean_dec(v_b_344_);
v___x_352_ = lean_box(0);
v_isShared_353_ = v_isSharedCheck_372_;
goto v_resetjp_351_;
}
v_resetjp_351_:
{
lean_object* v___x_354_; lean_object* v_nH_355_; lean_object* v___x_356_; lean_object* v___x_358_; 
v___x_354_ = lean_unsigned_to_nat(1u);
v_nH_355_ = lean_unsigned_to_nat(0u);
lean_inc(v_ng_340_);
v___x_356_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_356_, 0, v_nH_355_);
lean_ctor_set(v___x_356_, 1, v_ng_340_);
lean_ctor_set(v___x_356_, 2, v___x_354_);
if (v_isShared_353_ == 0)
{
v___x_358_ = v___x_352_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_371_; 
v_reuseFailAlloc_371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_371_, 0, v_fst_349_);
lean_ctor_set(v_reuseFailAlloc_371_, 1, v_snd_350_);
v___x_358_ = v_reuseFailAlloc_371_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
lean_object* v___x_359_; lean_object* v_fst_360_; lean_object* v_snd_361_; lean_object* v___x_363_; uint8_t v_isShared_364_; uint8_t v_isSharedCheck_370_; 
v___x_359_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__3___redArg(v_i_345_, v_ng_340_, v_n_341_, v___x_342_, v___x_356_, v___x_358_, v_nH_355_);
lean_dec_ref_known(v___x_356_, 3);
v_fst_360_ = lean_ctor_get(v___x_359_, 0);
v_snd_361_ = lean_ctor_get(v___x_359_, 1);
v_isSharedCheck_370_ = !lean_is_exclusive(v___x_359_);
if (v_isSharedCheck_370_ == 0)
{
v___x_363_ = v___x_359_;
v_isShared_364_ = v_isSharedCheck_370_;
goto v_resetjp_362_;
}
else
{
lean_inc(v_snd_361_);
lean_inc(v_fst_360_);
lean_dec(v___x_359_);
v___x_363_ = lean_box(0);
v_isShared_364_ = v_isSharedCheck_370_;
goto v_resetjp_362_;
}
v_resetjp_362_:
{
lean_object* v___x_366_; 
if (v_isShared_364_ == 0)
{
v___x_366_ = v___x_363_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v_fst_360_);
lean_ctor_set(v_reuseFailAlloc_369_, 1, v_snd_361_);
v___x_366_ = v_reuseFailAlloc_369_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
lean_object* v___x_367_; 
v___x_367_ = lean_nat_add(v_i_345_, v_step_347_);
lean_dec(v_i_345_);
v_b_344_ = v___x_366_;
v_i_345_ = v___x_367_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__5___redArg___boxed(lean_object* v_ng_373_, lean_object* v_n_374_, lean_object* v___x_375_, lean_object* v_range_376_, lean_object* v_b_377_, lean_object* v_i_378_){
_start:
{
lean_object* v_res_379_; 
v_res_379_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__5___redArg(v_ng_373_, v_n_374_, v___x_375_, v_range_376_, v_b_377_, v_i_378_);
lean_dec_ref(v_range_376_);
lean_dec_ref(v___x_375_);
lean_dec(v_n_374_);
return v_res_379_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__8___redArg(lean_object* v_a_380_, lean_object* v_x_381_){
_start:
{
if (lean_obj_tag(v_x_381_) == 0)
{
uint8_t v___x_382_; 
v___x_382_ = 0;
return v___x_382_;
}
else
{
lean_object* v_key_383_; lean_object* v_tail_384_; uint8_t v___x_385_; 
v_key_383_ = lean_ctor_get(v_x_381_, 0);
v_tail_384_ = lean_ctor_get(v_x_381_, 2);
v___x_385_ = lean_nat_dec_eq(v_key_383_, v_a_380_);
if (v___x_385_ == 0)
{
v_x_381_ = v_tail_384_;
goto _start;
}
else
{
return v___x_385_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__8___redArg___boxed(lean_object* v_a_387_, lean_object* v_x_388_){
_start:
{
uint8_t v_res_389_; lean_object* v_r_390_; 
v_res_389_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__8___redArg(v_a_387_, v_x_388_);
lean_dec(v_x_388_);
lean_dec(v_a_387_);
v_r_390_ = lean_box(v_res_389_);
return v_r_390_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__10___redArg(lean_object* v_a_391_, lean_object* v_b_392_, lean_object* v_x_393_){
_start:
{
if (lean_obj_tag(v_x_393_) == 0)
{
lean_dec(v_b_392_);
lean_dec(v_a_391_);
return v_x_393_;
}
else
{
lean_object* v_key_394_; lean_object* v_value_395_; lean_object* v_tail_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_408_; 
v_key_394_ = lean_ctor_get(v_x_393_, 0);
v_value_395_ = lean_ctor_get(v_x_393_, 1);
v_tail_396_ = lean_ctor_get(v_x_393_, 2);
v_isSharedCheck_408_ = !lean_is_exclusive(v_x_393_);
if (v_isSharedCheck_408_ == 0)
{
v___x_398_ = v_x_393_;
v_isShared_399_ = v_isSharedCheck_408_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_tail_396_);
lean_inc(v_value_395_);
lean_inc(v_key_394_);
lean_dec(v_x_393_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_408_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
uint8_t v___x_400_; 
v___x_400_ = lean_nat_dec_eq(v_key_394_, v_a_391_);
if (v___x_400_ == 0)
{
lean_object* v___x_401_; lean_object* v___x_403_; 
v___x_401_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__10___redArg(v_a_391_, v_b_392_, v_tail_396_);
if (v_isShared_399_ == 0)
{
lean_ctor_set(v___x_398_, 2, v___x_401_);
v___x_403_ = v___x_398_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_404_; 
v_reuseFailAlloc_404_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_404_, 0, v_key_394_);
lean_ctor_set(v_reuseFailAlloc_404_, 1, v_value_395_);
lean_ctor_set(v_reuseFailAlloc_404_, 2, v___x_401_);
v___x_403_ = v_reuseFailAlloc_404_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
return v___x_403_;
}
}
else
{
lean_object* v___x_406_; 
lean_dec(v_value_395_);
lean_dec(v_key_394_);
if (v_isShared_399_ == 0)
{
lean_ctor_set(v___x_398_, 1, v_b_392_);
lean_ctor_set(v___x_398_, 0, v_a_391_);
v___x_406_ = v___x_398_;
goto v_reusejp_405_;
}
else
{
lean_object* v_reuseFailAlloc_407_; 
v_reuseFailAlloc_407_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_407_, 0, v_a_391_);
lean_ctor_set(v_reuseFailAlloc_407_, 1, v_b_392_);
lean_ctor_set(v_reuseFailAlloc_407_, 2, v_tail_396_);
v___x_406_ = v_reuseFailAlloc_407_;
goto v_reusejp_405_;
}
v_reusejp_405_:
{
return v___x_406_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9_spec__10_spec__21___redArg(lean_object* v_x_409_, lean_object* v_x_410_){
_start:
{
if (lean_obj_tag(v_x_410_) == 0)
{
return v_x_409_;
}
else
{
lean_object* v_key_411_; lean_object* v_value_412_; lean_object* v_tail_413_; lean_object* v___x_415_; uint8_t v_isShared_416_; uint8_t v_isSharedCheck_436_; 
v_key_411_ = lean_ctor_get(v_x_410_, 0);
v_value_412_ = lean_ctor_get(v_x_410_, 1);
v_tail_413_ = lean_ctor_get(v_x_410_, 2);
v_isSharedCheck_436_ = !lean_is_exclusive(v_x_410_);
if (v_isSharedCheck_436_ == 0)
{
v___x_415_ = v_x_410_;
v_isShared_416_ = v_isSharedCheck_436_;
goto v_resetjp_414_;
}
else
{
lean_inc(v_tail_413_);
lean_inc(v_value_412_);
lean_inc(v_key_411_);
lean_dec(v_x_410_);
v___x_415_ = lean_box(0);
v_isShared_416_ = v_isSharedCheck_436_;
goto v_resetjp_414_;
}
v_resetjp_414_:
{
lean_object* v___x_417_; uint64_t v___x_418_; uint64_t v___x_419_; uint64_t v___x_420_; uint64_t v_fold_421_; uint64_t v___x_422_; uint64_t v___x_423_; uint64_t v___x_424_; size_t v___x_425_; size_t v___x_426_; size_t v___x_427_; size_t v___x_428_; size_t v___x_429_; lean_object* v___x_430_; lean_object* v___x_432_; 
v___x_417_ = lean_array_get_size(v_x_409_);
v___x_418_ = lean_uint64_of_nat(v_key_411_);
v___x_419_ = 32ULL;
v___x_420_ = lean_uint64_shift_right(v___x_418_, v___x_419_);
v_fold_421_ = lean_uint64_xor(v___x_418_, v___x_420_);
v___x_422_ = 16ULL;
v___x_423_ = lean_uint64_shift_right(v_fold_421_, v___x_422_);
v___x_424_ = lean_uint64_xor(v_fold_421_, v___x_423_);
v___x_425_ = lean_uint64_to_usize(v___x_424_);
v___x_426_ = lean_usize_of_nat(v___x_417_);
v___x_427_ = ((size_t)1ULL);
v___x_428_ = lean_usize_sub(v___x_426_, v___x_427_);
v___x_429_ = lean_usize_land(v___x_425_, v___x_428_);
v___x_430_ = lean_array_uget_borrowed(v_x_409_, v___x_429_);
lean_inc(v___x_430_);
if (v_isShared_416_ == 0)
{
lean_ctor_set(v___x_415_, 2, v___x_430_);
v___x_432_ = v___x_415_;
goto v_reusejp_431_;
}
else
{
lean_object* v_reuseFailAlloc_435_; 
v_reuseFailAlloc_435_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_435_, 0, v_key_411_);
lean_ctor_set(v_reuseFailAlloc_435_, 1, v_value_412_);
lean_ctor_set(v_reuseFailAlloc_435_, 2, v___x_430_);
v___x_432_ = v_reuseFailAlloc_435_;
goto v_reusejp_431_;
}
v_reusejp_431_:
{
lean_object* v___x_433_; 
v___x_433_ = lean_array_uset(v_x_409_, v___x_429_, v___x_432_);
v_x_409_ = v___x_433_;
v_x_410_ = v_tail_413_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9_spec__10___redArg(lean_object* v_i_437_, lean_object* v_source_438_, lean_object* v_target_439_){
_start:
{
lean_object* v___x_440_; uint8_t v___x_441_; 
v___x_440_ = lean_array_get_size(v_source_438_);
v___x_441_ = lean_nat_dec_lt(v_i_437_, v___x_440_);
if (v___x_441_ == 0)
{
lean_dec_ref(v_source_438_);
lean_dec(v_i_437_);
return v_target_439_;
}
else
{
lean_object* v_es_442_; lean_object* v___x_443_; lean_object* v_source_444_; lean_object* v_target_445_; lean_object* v___x_446_; lean_object* v___x_447_; 
v_es_442_ = lean_array_fget(v_source_438_, v_i_437_);
v___x_443_ = lean_box(0);
v_source_444_ = lean_array_fset(v_source_438_, v_i_437_, v___x_443_);
v_target_445_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9_spec__10_spec__21___redArg(v_target_439_, v_es_442_);
v___x_446_ = lean_unsigned_to_nat(1u);
v___x_447_ = lean_nat_add(v_i_437_, v___x_446_);
lean_dec(v_i_437_);
v_i_437_ = v___x_447_;
v_source_438_ = v_source_444_;
v_target_439_ = v_target_445_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9___redArg(lean_object* v_data_449_){
_start:
{
lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v_nbuckets_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; 
v___x_450_ = lean_array_get_size(v_data_449_);
v___x_451_ = lean_unsigned_to_nat(2u);
v_nbuckets_452_ = lean_nat_mul(v___x_450_, v___x_451_);
v___x_453_ = lean_unsigned_to_nat(0u);
v___x_454_ = lean_box(0);
v___x_455_ = lean_mk_array(v_nbuckets_452_, v___x_454_);
v___x_456_ = lean_array_propagate_mark(v_data_449_, v___x_455_);
v___x_457_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9_spec__10___redArg(v___x_453_, v_data_449_, v___x_456_);
return v___x_457_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7___redArg(lean_object* v_m_458_, lean_object* v_a_459_, lean_object* v_b_460_){
_start:
{
lean_object* v_size_461_; lean_object* v_buckets_462_; lean_object* v___x_464_; uint8_t v_isShared_465_; uint8_t v_isSharedCheck_505_; 
v_size_461_ = lean_ctor_get(v_m_458_, 0);
v_buckets_462_ = lean_ctor_get(v_m_458_, 1);
v_isSharedCheck_505_ = !lean_is_exclusive(v_m_458_);
if (v_isSharedCheck_505_ == 0)
{
v___x_464_ = v_m_458_;
v_isShared_465_ = v_isSharedCheck_505_;
goto v_resetjp_463_;
}
else
{
lean_inc(v_buckets_462_);
lean_inc(v_size_461_);
lean_dec(v_m_458_);
v___x_464_ = lean_box(0);
v_isShared_465_ = v_isSharedCheck_505_;
goto v_resetjp_463_;
}
v_resetjp_463_:
{
lean_object* v___x_466_; uint64_t v___x_467_; uint64_t v___x_468_; uint64_t v___x_469_; uint64_t v_fold_470_; uint64_t v___x_471_; uint64_t v___x_472_; uint64_t v___x_473_; size_t v___x_474_; size_t v___x_475_; size_t v___x_476_; size_t v___x_477_; size_t v___x_478_; lean_object* v_bkt_479_; uint8_t v___x_480_; 
v___x_466_ = lean_array_get_size(v_buckets_462_);
v___x_467_ = lean_uint64_of_nat(v_a_459_);
v___x_468_ = 32ULL;
v___x_469_ = lean_uint64_shift_right(v___x_467_, v___x_468_);
v_fold_470_ = lean_uint64_xor(v___x_467_, v___x_469_);
v___x_471_ = 16ULL;
v___x_472_ = lean_uint64_shift_right(v_fold_470_, v___x_471_);
v___x_473_ = lean_uint64_xor(v_fold_470_, v___x_472_);
v___x_474_ = lean_uint64_to_usize(v___x_473_);
v___x_475_ = lean_usize_of_nat(v___x_466_);
v___x_476_ = ((size_t)1ULL);
v___x_477_ = lean_usize_sub(v___x_475_, v___x_476_);
v___x_478_ = lean_usize_land(v___x_474_, v___x_477_);
v_bkt_479_ = lean_array_uget_borrowed(v_buckets_462_, v___x_478_);
v___x_480_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__8___redArg(v_a_459_, v_bkt_479_);
if (v___x_480_ == 0)
{
lean_object* v___x_481_; lean_object* v_size_x27_482_; lean_object* v___x_483_; lean_object* v_buckets_x27_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; uint8_t v___x_490_; 
v___x_481_ = lean_unsigned_to_nat(1u);
v_size_x27_482_ = lean_nat_add(v_size_461_, v___x_481_);
lean_dec(v_size_461_);
lean_inc(v_bkt_479_);
v___x_483_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_483_, 0, v_a_459_);
lean_ctor_set(v___x_483_, 1, v_b_460_);
lean_ctor_set(v___x_483_, 2, v_bkt_479_);
v_buckets_x27_484_ = lean_array_uset(v_buckets_462_, v___x_478_, v___x_483_);
v___x_485_ = lean_unsigned_to_nat(4u);
v___x_486_ = lean_nat_mul(v_size_x27_482_, v___x_485_);
v___x_487_ = lean_unsigned_to_nat(3u);
v___x_488_ = lean_nat_div(v___x_486_, v___x_487_);
lean_dec(v___x_486_);
v___x_489_ = lean_array_get_size(v_buckets_x27_484_);
v___x_490_ = lean_nat_dec_le(v___x_488_, v___x_489_);
lean_dec(v___x_488_);
if (v___x_490_ == 0)
{
lean_object* v_val_491_; lean_object* v___x_493_; 
v_val_491_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9___redArg(v_buckets_x27_484_);
if (v_isShared_465_ == 0)
{
lean_ctor_set(v___x_464_, 1, v_val_491_);
lean_ctor_set(v___x_464_, 0, v_size_x27_482_);
v___x_493_ = v___x_464_;
goto v_reusejp_492_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v_size_x27_482_);
lean_ctor_set(v_reuseFailAlloc_494_, 1, v_val_491_);
v___x_493_ = v_reuseFailAlloc_494_;
goto v_reusejp_492_;
}
v_reusejp_492_:
{
return v___x_493_;
}
}
else
{
lean_object* v___x_496_; 
if (v_isShared_465_ == 0)
{
lean_ctor_set(v___x_464_, 1, v_buckets_x27_484_);
lean_ctor_set(v___x_464_, 0, v_size_x27_482_);
v___x_496_ = v___x_464_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v_size_x27_482_);
lean_ctor_set(v_reuseFailAlloc_497_, 1, v_buckets_x27_484_);
v___x_496_ = v_reuseFailAlloc_497_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
return v___x_496_;
}
}
}
else
{
lean_object* v___x_498_; lean_object* v_buckets_x27_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_503_; 
lean_inc(v_bkt_479_);
v___x_498_ = lean_box(0);
v_buckets_x27_499_ = lean_array_uset(v_buckets_462_, v___x_478_, v___x_498_);
v___x_500_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__10___redArg(v_a_459_, v_b_460_, v_bkt_479_);
v___x_501_ = lean_array_uset(v_buckets_x27_499_, v___x_478_, v___x_500_);
if (v_isShared_465_ == 0)
{
lean_ctor_set(v___x_464_, 1, v___x_501_);
v___x_503_ = v___x_464_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v_size_461_);
lean_ctor_set(v_reuseFailAlloc_504_, 1, v___x_501_);
v___x_503_ = v_reuseFailAlloc_504_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
return v___x_503_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6_spec__6___redArg(lean_object* v_a_506_, lean_object* v_x_507_){
_start:
{
if (lean_obj_tag(v_x_507_) == 0)
{
lean_object* v___x_508_; 
v___x_508_ = lean_box(0);
return v___x_508_;
}
else
{
lean_object* v_key_509_; lean_object* v_value_510_; lean_object* v_tail_511_; uint8_t v___x_512_; 
v_key_509_ = lean_ctor_get(v_x_507_, 0);
v_value_510_ = lean_ctor_get(v_x_507_, 1);
v_tail_511_ = lean_ctor_get(v_x_507_, 2);
v___x_512_ = lean_nat_dec_eq(v_key_509_, v_a_506_);
if (v___x_512_ == 0)
{
v_x_507_ = v_tail_511_;
goto _start;
}
else
{
lean_object* v___x_514_; 
lean_inc(v_value_510_);
v___x_514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_514_, 0, v_value_510_);
return v___x_514_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6_spec__6___redArg___boxed(lean_object* v_a_515_, lean_object* v_x_516_){
_start:
{
lean_object* v_res_517_; 
v_res_517_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6_spec__6___redArg(v_a_515_, v_x_516_);
lean_dec(v_x_516_);
lean_dec(v_a_515_);
return v_res_517_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6___redArg(lean_object* v_m_518_, lean_object* v_a_519_){
_start:
{
lean_object* v_buckets_520_; lean_object* v___x_521_; uint64_t v___x_522_; uint64_t v___x_523_; uint64_t v___x_524_; uint64_t v_fold_525_; uint64_t v___x_526_; uint64_t v___x_527_; uint64_t v___x_528_; size_t v___x_529_; size_t v___x_530_; size_t v___x_531_; size_t v___x_532_; size_t v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; 
v_buckets_520_ = lean_ctor_get(v_m_518_, 1);
v___x_521_ = lean_array_get_size(v_buckets_520_);
v___x_522_ = lean_uint64_of_nat(v_a_519_);
v___x_523_ = 32ULL;
v___x_524_ = lean_uint64_shift_right(v___x_522_, v___x_523_);
v_fold_525_ = lean_uint64_xor(v___x_522_, v___x_524_);
v___x_526_ = 16ULL;
v___x_527_ = lean_uint64_shift_right(v_fold_525_, v___x_526_);
v___x_528_ = lean_uint64_xor(v_fold_525_, v___x_527_);
v___x_529_ = lean_uint64_to_usize(v___x_528_);
v___x_530_ = lean_usize_of_nat(v___x_521_);
v___x_531_ = ((size_t)1ULL);
v___x_532_ = lean_usize_sub(v___x_530_, v___x_531_);
v___x_533_ = lean_usize_land(v___x_529_, v___x_532_);
v___x_534_ = lean_array_uget_borrowed(v_buckets_520_, v___x_533_);
v___x_535_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6_spec__6___redArg(v_a_519_, v___x_534_);
return v___x_535_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6___redArg___boxed(lean_object* v_m_536_, lean_object* v_a_537_){
_start:
{
lean_object* v_res_538_; 
v_res_538_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6___redArg(v_m_536_, v_a_537_);
lean_dec(v_a_537_);
lean_dec_ref(v_m_536_);
return v_res_538_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__11___redArg(lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_F_544_, lean_object* v_P_545_, lean_object* v_range_546_, lean_object* v_b_547_, lean_object* v_i_548_){
_start:
{
lean_object* v_stop_549_; lean_object* v_step_550_; lean_object* v_a_552_; uint8_t v___x_555_; 
v_stop_549_ = lean_ctor_get(v_range_546_, 1);
v_step_550_ = lean_ctor_get(v_range_546_, 2);
v___x_555_ = lean_nat_dec_lt(v_i_548_, v_stop_549_);
if (v___x_555_ == 0)
{
lean_dec(v_i_548_);
return v_b_547_;
}
else
{
lean_object* v_snd_556_; lean_object* v_snd_557_; lean_object* v_snd_558_; lean_object* v_snd_559_; lean_object* v_snd_560_; lean_object* v_fst_561_; lean_object* v___x_563_; uint8_t v_isShared_564_; uint8_t v_isSharedCheck_665_; 
v_snd_556_ = lean_ctor_get(v_b_547_, 1);
lean_inc(v_snd_556_);
v_snd_557_ = lean_ctor_get(v_snd_556_, 1);
lean_inc(v_snd_557_);
v_snd_558_ = lean_ctor_get(v_snd_557_, 1);
lean_inc(v_snd_558_);
v_snd_559_ = lean_ctor_get(v_snd_558_, 1);
lean_inc(v_snd_559_);
v_snd_560_ = lean_ctor_get(v_snd_559_, 1);
lean_inc(v_snd_560_);
v_fst_561_ = lean_ctor_get(v_b_547_, 0);
v_isSharedCheck_665_ = !lean_is_exclusive(v_b_547_);
if (v_isSharedCheck_665_ == 0)
{
lean_object* v_unused_666_; 
v_unused_666_ = lean_ctor_get(v_b_547_, 1);
lean_dec(v_unused_666_);
v___x_563_ = v_b_547_;
v_isShared_564_ = v_isSharedCheck_665_;
goto v_resetjp_562_;
}
else
{
lean_inc(v_fst_561_);
lean_dec(v_b_547_);
v___x_563_ = lean_box(0);
v_isShared_564_ = v_isSharedCheck_665_;
goto v_resetjp_562_;
}
v_resetjp_562_:
{
lean_object* v_fst_565_; lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_663_; 
v_fst_565_ = lean_ctor_get(v_snd_556_, 0);
v_isSharedCheck_663_ = !lean_is_exclusive(v_snd_556_);
if (v_isSharedCheck_663_ == 0)
{
lean_object* v_unused_664_; 
v_unused_664_ = lean_ctor_get(v_snd_556_, 1);
lean_dec(v_unused_664_);
v___x_567_ = v_snd_556_;
v_isShared_568_ = v_isSharedCheck_663_;
goto v_resetjp_566_;
}
else
{
lean_inc(v_fst_565_);
lean_dec(v_snd_556_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_663_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
lean_object* v_fst_569_; lean_object* v___x_571_; uint8_t v_isShared_572_; uint8_t v_isSharedCheck_661_; 
v_fst_569_ = lean_ctor_get(v_snd_557_, 0);
v_isSharedCheck_661_ = !lean_is_exclusive(v_snd_557_);
if (v_isSharedCheck_661_ == 0)
{
lean_object* v_unused_662_; 
v_unused_662_ = lean_ctor_get(v_snd_557_, 1);
lean_dec(v_unused_662_);
v___x_571_ = v_snd_557_;
v_isShared_572_ = v_isSharedCheck_661_;
goto v_resetjp_570_;
}
else
{
lean_inc(v_fst_569_);
lean_dec(v_snd_557_);
v___x_571_ = lean_box(0);
v_isShared_572_ = v_isSharedCheck_661_;
goto v_resetjp_570_;
}
v_resetjp_570_:
{
lean_object* v_fst_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_659_; 
v_fst_573_ = lean_ctor_get(v_snd_558_, 0);
v_isSharedCheck_659_ = !lean_is_exclusive(v_snd_558_);
if (v_isSharedCheck_659_ == 0)
{
lean_object* v_unused_660_; 
v_unused_660_ = lean_ctor_get(v_snd_558_, 1);
lean_dec(v_unused_660_);
v___x_575_ = v_snd_558_;
v_isShared_576_ = v_isSharedCheck_659_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_fst_573_);
lean_dec(v_snd_558_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_659_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v_fst_577_; lean_object* v___x_579_; uint8_t v_isShared_580_; uint8_t v_isSharedCheck_657_; 
v_fst_577_ = lean_ctor_get(v_snd_559_, 0);
v_isSharedCheck_657_ = !lean_is_exclusive(v_snd_559_);
if (v_isSharedCheck_657_ == 0)
{
lean_object* v_unused_658_; 
v_unused_658_ = lean_ctor_get(v_snd_559_, 1);
lean_dec(v_unused_658_);
v___x_579_ = v_snd_559_;
v_isShared_580_ = v_isSharedCheck_657_;
goto v_resetjp_578_;
}
else
{
lean_inc(v_fst_577_);
lean_dec(v_snd_559_);
v___x_579_ = lean_box(0);
v_isShared_580_ = v_isSharedCheck_657_;
goto v_resetjp_578_;
}
v_resetjp_578_:
{
lean_object* v_fst_581_; lean_object* v_snd_582_; lean_object* v___x_584_; uint8_t v_isShared_585_; uint8_t v_isSharedCheck_656_; 
v_fst_581_ = lean_ctor_get(v_snd_560_, 0);
v_snd_582_ = lean_ctor_get(v_snd_560_, 1);
v_isSharedCheck_656_ = !lean_is_exclusive(v_snd_560_);
if (v_isSharedCheck_656_ == 0)
{
v___x_584_ = v_snd_560_;
v_isShared_585_ = v_isSharedCheck_656_;
goto v_resetjp_583_;
}
else
{
lean_inc(v_snd_582_);
lean_inc(v_fst_581_);
lean_dec(v_snd_560_);
v___x_584_ = lean_box(0);
v_isShared_585_ = v_isSharedCheck_656_;
goto v_resetjp_583_;
}
v_resetjp_583_:
{
lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v_cmap_589_; lean_object* v_clo_590_; lean_object* v_chi_591_; lean_object* v_ci_592_; uint8_t v___y_637_; uint8_t v___x_654_; 
v___x_586_ = lean_unsigned_to_nat(0u);
v___x_587_ = lean_unsigned_to_nat(1u);
v___x_654_ = l_G2Num_StripS_admB(v_i_548_, v_a_539_, v_a_543_);
if (v___x_654_ == 0)
{
v___y_637_ = v___x_654_;
goto v___jp_636_;
}
else
{
uint8_t v___x_655_; 
v___x_655_ = l_G2Num_StripS_admB(v_i_548_, v_a_542_, v_a_541_);
v___y_637_ = v___x_655_;
goto v___jp_636_;
}
v___jp_588_:
{
lean_object* v___x_593_; uint8_t v___x_594_; 
v___x_593_ = lean_array_get_borrowed(v___x_586_, v_chi_591_, v_ci_592_);
v___x_594_ = lean_nat_dec_lt(v___x_586_, v___x_593_);
if (v___x_594_ == 0)
{
lean_object* v___x_596_; 
lean_dec(v_ci_592_);
if (v_isShared_585_ == 0)
{
v___x_596_ = v___x_584_;
goto v_reusejp_595_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v_fst_581_);
lean_ctor_set(v_reuseFailAlloc_612_, 1, v_snd_582_);
v___x_596_ = v_reuseFailAlloc_612_;
goto v_reusejp_595_;
}
v_reusejp_595_:
{
lean_object* v___x_598_; 
if (v_isShared_580_ == 0)
{
lean_ctor_set(v___x_579_, 1, v___x_596_);
v___x_598_ = v___x_579_;
goto v_reusejp_597_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v_fst_577_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v___x_596_);
v___x_598_ = v_reuseFailAlloc_611_;
goto v_reusejp_597_;
}
v_reusejp_597_:
{
lean_object* v___x_600_; 
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 1, v___x_598_);
v___x_600_ = v___x_575_;
goto v_reusejp_599_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v_fst_573_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v___x_598_);
v___x_600_ = v_reuseFailAlloc_610_;
goto v_reusejp_599_;
}
v_reusejp_599_:
{
lean_object* v___x_602_; 
if (v_isShared_572_ == 0)
{
lean_ctor_set(v___x_571_, 1, v___x_600_);
lean_ctor_set(v___x_571_, 0, v_chi_591_);
v___x_602_ = v___x_571_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v_chi_591_);
lean_ctor_set(v_reuseFailAlloc_609_, 1, v___x_600_);
v___x_602_ = v_reuseFailAlloc_609_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
lean_object* v___x_604_; 
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 1, v___x_602_);
lean_ctor_set(v___x_567_, 0, v_clo_590_);
v___x_604_ = v___x_567_;
goto v_reusejp_603_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v_clo_590_);
lean_ctor_set(v_reuseFailAlloc_608_, 1, v___x_602_);
v___x_604_ = v_reuseFailAlloc_608_;
goto v_reusejp_603_;
}
v_reusejp_603_:
{
lean_object* v___x_606_; 
if (v_isShared_564_ == 0)
{
lean_ctor_set(v___x_563_, 1, v___x_604_);
lean_ctor_set(v___x_563_, 0, v_cmap_589_);
v___x_606_ = v___x_563_;
goto v_reusejp_605_;
}
else
{
lean_object* v_reuseFailAlloc_607_; 
v_reuseFailAlloc_607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_607_, 0, v_cmap_589_);
lean_ctor_set(v_reuseFailAlloc_607_, 1, v___x_604_);
v___x_606_ = v_reuseFailAlloc_607_;
goto v_reusejp_605_;
}
v_reusejp_605_:
{
v_a_552_ = v___x_606_;
goto v___jp_551_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_619_; 
lean_inc(v_i_548_);
v___x_613_ = lean_array_push(v_fst_573_, v_i_548_);
v___x_614_ = lean_array_push(v_fst_577_, v_ci_592_);
v___x_615_ = lean_nat_add(v_a_539_, v___x_587_);
v___x_616_ = lean_array_push(v_fst_581_, v___x_615_);
v___x_617_ = lean_nat_add(v_snd_582_, v___x_587_);
lean_dec(v_snd_582_);
if (v_isShared_585_ == 0)
{
lean_ctor_set(v___x_584_, 1, v___x_617_);
lean_ctor_set(v___x_584_, 0, v___x_616_);
v___x_619_ = v___x_584_;
goto v_reusejp_618_;
}
else
{
lean_object* v_reuseFailAlloc_635_; 
v_reuseFailAlloc_635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_635_, 0, v___x_616_);
lean_ctor_set(v_reuseFailAlloc_635_, 1, v___x_617_);
v___x_619_ = v_reuseFailAlloc_635_;
goto v_reusejp_618_;
}
v_reusejp_618_:
{
lean_object* v___x_621_; 
if (v_isShared_580_ == 0)
{
lean_ctor_set(v___x_579_, 1, v___x_619_);
lean_ctor_set(v___x_579_, 0, v___x_614_);
v___x_621_ = v___x_579_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_634_; 
v_reuseFailAlloc_634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_634_, 0, v___x_614_);
lean_ctor_set(v_reuseFailAlloc_634_, 1, v___x_619_);
v___x_621_ = v_reuseFailAlloc_634_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
lean_object* v___x_623_; 
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 1, v___x_621_);
lean_ctor_set(v___x_575_, 0, v___x_613_);
v___x_623_ = v___x_575_;
goto v_reusejp_622_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v___x_613_);
lean_ctor_set(v_reuseFailAlloc_633_, 1, v___x_621_);
v___x_623_ = v_reuseFailAlloc_633_;
goto v_reusejp_622_;
}
v_reusejp_622_:
{
lean_object* v___x_625_; 
if (v_isShared_572_ == 0)
{
lean_ctor_set(v___x_571_, 1, v___x_623_);
lean_ctor_set(v___x_571_, 0, v_chi_591_);
v___x_625_ = v___x_571_;
goto v_reusejp_624_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v_chi_591_);
lean_ctor_set(v_reuseFailAlloc_632_, 1, v___x_623_);
v___x_625_ = v_reuseFailAlloc_632_;
goto v_reusejp_624_;
}
v_reusejp_624_:
{
lean_object* v___x_627_; 
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 1, v___x_625_);
lean_ctor_set(v___x_567_, 0, v_clo_590_);
v___x_627_ = v___x_567_;
goto v_reusejp_626_;
}
else
{
lean_object* v_reuseFailAlloc_631_; 
v_reuseFailAlloc_631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_631_, 0, v_clo_590_);
lean_ctor_set(v_reuseFailAlloc_631_, 1, v___x_625_);
v___x_627_ = v_reuseFailAlloc_631_;
goto v_reusejp_626_;
}
v_reusejp_626_:
{
lean_object* v___x_629_; 
if (v_isShared_564_ == 0)
{
lean_ctor_set(v___x_563_, 1, v___x_627_);
lean_ctor_set(v___x_563_, 0, v_cmap_589_);
v___x_629_ = v___x_563_;
goto v_reusejp_628_;
}
else
{
lean_object* v_reuseFailAlloc_630_; 
v_reuseFailAlloc_630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_630_, 0, v_cmap_589_);
lean_ctor_set(v_reuseFailAlloc_630_, 1, v___x_627_);
v___x_629_ = v_reuseFailAlloc_630_;
goto v_reusejp_628_;
}
v_reusejp_628_:
{
v_a_552_ = v___x_629_;
goto v___jp_551_;
}
}
}
}
}
}
}
}
v___jp_636_:
{
if (v___y_637_ == 0)
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; 
lean_del_object(v___x_584_);
lean_del_object(v___x_579_);
lean_del_object(v___x_575_);
lean_del_object(v___x_571_);
lean_del_object(v___x_567_);
lean_del_object(v___x_563_);
v___x_638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_638_, 0, v_fst_581_);
lean_ctor_set(v___x_638_, 1, v_snd_582_);
v___x_639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_639_, 0, v_fst_577_);
lean_ctor_set(v___x_639_, 1, v___x_638_);
v___x_640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_640_, 0, v_fst_573_);
lean_ctor_set(v___x_640_, 1, v___x_639_);
v___x_641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_641_, 0, v_fst_569_);
lean_ctor_set(v___x_641_, 1, v___x_640_);
v___x_642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_642_, 0, v_fst_565_);
lean_ctor_set(v___x_642_, 1, v___x_641_);
v___x_643_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_643_, 0, v_fst_561_);
lean_ctor_set(v___x_643_, 1, v___x_642_);
v_a_552_ = v___x_643_;
goto v___jp_551_;
}
else
{
lean_object* v___x_644_; lean_object* v___x_645_; 
v___x_644_ = l_G2Num_SixJ_canonKey(v_a_540_, v_a_539_, v_a_541_, v_i_548_, v_a_542_, v_a_543_);
v___x_645_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6___redArg(v_fst_561_, v___x_644_);
if (lean_obj_tag(v___x_645_) == 0)
{
lean_object* v___x_646_; lean_object* v_fst_647_; lean_object* v_snd_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; 
v___x_646_ = l_G2Num_SixJ_sixjSqP(v_F_544_, v_P_545_, v_a_540_, v_a_539_, v_a_541_, v_i_548_, v_a_542_, v_a_543_);
v_fst_647_ = lean_ctor_get(v___x_646_, 0);
lean_inc(v_fst_647_);
v_snd_648_ = lean_ctor_get(v___x_646_, 1);
lean_inc(v_snd_648_);
lean_dec_ref(v___x_646_);
v___x_649_ = lean_array_get_size(v_fst_565_);
v___x_650_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7___redArg(v_fst_561_, v___x_644_, v___x_649_);
v___x_651_ = lean_array_push(v_fst_565_, v_fst_647_);
v___x_652_ = lean_array_push(v_fst_569_, v_snd_648_);
v_cmap_589_ = v___x_650_;
v_clo_590_ = v___x_651_;
v_chi_591_ = v___x_652_;
v_ci_592_ = v___x_649_;
goto v___jp_588_;
}
else
{
lean_object* v_val_653_; 
lean_dec(v___x_644_);
v_val_653_ = lean_ctor_get(v___x_645_, 0);
lean_inc(v_val_653_);
lean_dec_ref_known(v___x_645_, 1);
v_cmap_589_ = v_fst_561_;
v_clo_590_ = v_fst_565_;
v_chi_591_ = v_fst_569_;
v_ci_592_ = v_val_653_;
goto v___jp_588_;
}
}
}
}
}
}
}
}
}
}
v___jp_551_:
{
lean_object* v___x_553_; 
v___x_553_ = lean_nat_add(v_i_548_, v_step_550_);
lean_dec(v_i_548_);
v_b_547_ = v_a_552_;
v_i_548_ = v___x_553_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__11___redArg___boxed(lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_F_672_, lean_object* v_P_673_, lean_object* v_range_674_, lean_object* v_b_675_, lean_object* v_i_676_){
_start:
{
lean_object* v_res_677_; 
v_res_677_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__11___redArg(v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_, v_F_672_, v_P_673_, v_range_674_, v_b_675_, v_i_676_);
lean_dec_ref(v_range_674_);
lean_dec(v_P_673_);
lean_dec_ref(v_F_672_);
lean_dec(v_a_671_);
lean_dec(v_a_670_);
lean_dec(v_a_669_);
lean_dec(v_a_668_);
lean_dec(v_a_667_);
return v_res_677_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12_spec__17___redArg(lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_F_682_, lean_object* v_P_683_, lean_object* v___x_684_, lean_object* v_n_685_, lean_object* v___x_686_, lean_object* v_range_687_, lean_object* v_b_688_, lean_object* v_i_689_){
_start:
{
lean_object* v_stop_690_; lean_object* v_step_691_; lean_object* v_a_693_; uint8_t v___x_696_; 
v_stop_690_ = lean_ctor_get(v_range_687_, 1);
v_step_691_ = lean_ctor_get(v_range_687_, 2);
v___x_696_ = lean_nat_dec_lt(v_i_689_, v_stop_690_);
if (v___x_696_ == 0)
{
lean_dec(v_i_689_);
return v_b_688_;
}
else
{
lean_object* v_snd_697_; lean_object* v_snd_698_; lean_object* v_snd_699_; lean_object* v_snd_700_; lean_object* v_snd_701_; lean_object* v_snd_702_; lean_object* v_fst_703_; lean_object* v___x_705_; uint8_t v_isShared_706_; uint8_t v_isSharedCheck_877_; 
v_snd_697_ = lean_ctor_get(v_b_688_, 1);
lean_inc(v_snd_697_);
v_snd_698_ = lean_ctor_get(v_snd_697_, 1);
lean_inc(v_snd_698_);
v_snd_699_ = lean_ctor_get(v_snd_698_, 1);
lean_inc(v_snd_699_);
v_snd_700_ = lean_ctor_get(v_snd_699_, 1);
lean_inc(v_snd_700_);
v_snd_701_ = lean_ctor_get(v_snd_700_, 1);
lean_inc(v_snd_701_);
v_snd_702_ = lean_ctor_get(v_snd_701_, 1);
lean_inc(v_snd_702_);
v_fst_703_ = lean_ctor_get(v_b_688_, 0);
v_isSharedCheck_877_ = !lean_is_exclusive(v_b_688_);
if (v_isSharedCheck_877_ == 0)
{
lean_object* v_unused_878_; 
v_unused_878_ = lean_ctor_get(v_b_688_, 1);
lean_dec(v_unused_878_);
v___x_705_ = v_b_688_;
v_isShared_706_ = v_isSharedCheck_877_;
goto v_resetjp_704_;
}
else
{
lean_inc(v_fst_703_);
lean_dec(v_b_688_);
v___x_705_ = lean_box(0);
v_isShared_706_ = v_isSharedCheck_877_;
goto v_resetjp_704_;
}
v_resetjp_704_:
{
lean_object* v_fst_707_; lean_object* v___x_709_; uint8_t v_isShared_710_; uint8_t v_isSharedCheck_875_; 
v_fst_707_ = lean_ctor_get(v_snd_697_, 0);
v_isSharedCheck_875_ = !lean_is_exclusive(v_snd_697_);
if (v_isSharedCheck_875_ == 0)
{
lean_object* v_unused_876_; 
v_unused_876_ = lean_ctor_get(v_snd_697_, 1);
lean_dec(v_unused_876_);
v___x_709_ = v_snd_697_;
v_isShared_710_ = v_isSharedCheck_875_;
goto v_resetjp_708_;
}
else
{
lean_inc(v_fst_707_);
lean_dec(v_snd_697_);
v___x_709_ = lean_box(0);
v_isShared_710_ = v_isSharedCheck_875_;
goto v_resetjp_708_;
}
v_resetjp_708_:
{
lean_object* v_fst_711_; lean_object* v___x_713_; uint8_t v_isShared_714_; uint8_t v_isSharedCheck_873_; 
v_fst_711_ = lean_ctor_get(v_snd_698_, 0);
v_isSharedCheck_873_ = !lean_is_exclusive(v_snd_698_);
if (v_isSharedCheck_873_ == 0)
{
lean_object* v_unused_874_; 
v_unused_874_ = lean_ctor_get(v_snd_698_, 1);
lean_dec(v_unused_874_);
v___x_713_ = v_snd_698_;
v_isShared_714_ = v_isSharedCheck_873_;
goto v_resetjp_712_;
}
else
{
lean_inc(v_fst_711_);
lean_dec(v_snd_698_);
v___x_713_ = lean_box(0);
v_isShared_714_ = v_isSharedCheck_873_;
goto v_resetjp_712_;
}
v_resetjp_712_:
{
lean_object* v_fst_715_; lean_object* v___x_717_; uint8_t v_isShared_718_; uint8_t v_isSharedCheck_871_; 
v_fst_715_ = lean_ctor_get(v_snd_699_, 0);
v_isSharedCheck_871_ = !lean_is_exclusive(v_snd_699_);
if (v_isSharedCheck_871_ == 0)
{
lean_object* v_unused_872_; 
v_unused_872_ = lean_ctor_get(v_snd_699_, 1);
lean_dec(v_unused_872_);
v___x_717_ = v_snd_699_;
v_isShared_718_ = v_isSharedCheck_871_;
goto v_resetjp_716_;
}
else
{
lean_inc(v_fst_715_);
lean_dec(v_snd_699_);
v___x_717_ = lean_box(0);
v_isShared_718_ = v_isSharedCheck_871_;
goto v_resetjp_716_;
}
v_resetjp_716_:
{
lean_object* v_fst_719_; lean_object* v___x_721_; uint8_t v_isShared_722_; uint8_t v_isSharedCheck_869_; 
v_fst_719_ = lean_ctor_get(v_snd_700_, 0);
v_isSharedCheck_869_ = !lean_is_exclusive(v_snd_700_);
if (v_isSharedCheck_869_ == 0)
{
lean_object* v_unused_870_; 
v_unused_870_ = lean_ctor_get(v_snd_700_, 1);
lean_dec(v_unused_870_);
v___x_721_ = v_snd_700_;
v_isShared_722_ = v_isSharedCheck_869_;
goto v_resetjp_720_;
}
else
{
lean_inc(v_fst_719_);
lean_dec(v_snd_700_);
v___x_721_ = lean_box(0);
v_isShared_722_ = v_isSharedCheck_869_;
goto v_resetjp_720_;
}
v_resetjp_720_:
{
lean_object* v_fst_723_; lean_object* v___x_725_; uint8_t v_isShared_726_; uint8_t v_isSharedCheck_867_; 
v_fst_723_ = lean_ctor_get(v_snd_701_, 0);
v_isSharedCheck_867_ = !lean_is_exclusive(v_snd_701_);
if (v_isSharedCheck_867_ == 0)
{
lean_object* v_unused_868_; 
v_unused_868_ = lean_ctor_get(v_snd_701_, 1);
lean_dec(v_unused_868_);
v___x_725_ = v_snd_701_;
v_isShared_726_ = v_isSharedCheck_867_;
goto v_resetjp_724_;
}
else
{
lean_inc(v_fst_723_);
lean_dec(v_snd_701_);
v___x_725_ = lean_box(0);
v_isShared_726_ = v_isSharedCheck_867_;
goto v_resetjp_724_;
}
v_resetjp_724_:
{
lean_object* v_fst_727_; lean_object* v_snd_728_; lean_object* v___x_730_; uint8_t v_isShared_731_; uint8_t v_isSharedCheck_866_; 
v_fst_727_ = lean_ctor_get(v_snd_702_, 0);
v_snd_728_ = lean_ctor_get(v_snd_702_, 1);
v_isSharedCheck_866_ = !lean_is_exclusive(v_snd_702_);
if (v_isSharedCheck_866_ == 0)
{
v___x_730_ = v_snd_702_;
v_isShared_731_ = v_isSharedCheck_866_;
goto v_resetjp_729_;
}
else
{
lean_inc(v_snd_728_);
lean_inc(v_fst_727_);
lean_dec(v_snd_702_);
v___x_730_ = lean_box(0);
v_isShared_731_ = v_isSharedCheck_866_;
goto v_resetjp_729_;
}
v_resetjp_729_:
{
uint8_t v___x_732_; 
v___x_732_ = l_G2Num_StripS_admB(v_a_678_, v_i_689_, v_a_679_);
if (v___x_732_ == 0)
{
lean_object* v___x_734_; 
if (v_isShared_731_ == 0)
{
v___x_734_ = v___x_730_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_753_; 
v_reuseFailAlloc_753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_753_, 0, v_fst_727_);
lean_ctor_set(v_reuseFailAlloc_753_, 1, v_snd_728_);
v___x_734_ = v_reuseFailAlloc_753_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
lean_object* v___x_736_; 
if (v_isShared_726_ == 0)
{
lean_ctor_set(v___x_725_, 1, v___x_734_);
v___x_736_ = v___x_725_;
goto v_reusejp_735_;
}
else
{
lean_object* v_reuseFailAlloc_752_; 
v_reuseFailAlloc_752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_752_, 0, v_fst_723_);
lean_ctor_set(v_reuseFailAlloc_752_, 1, v___x_734_);
v___x_736_ = v_reuseFailAlloc_752_;
goto v_reusejp_735_;
}
v_reusejp_735_:
{
lean_object* v___x_738_; 
if (v_isShared_722_ == 0)
{
lean_ctor_set(v___x_721_, 1, v___x_736_);
v___x_738_ = v___x_721_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v_fst_719_);
lean_ctor_set(v_reuseFailAlloc_751_, 1, v___x_736_);
v___x_738_ = v_reuseFailAlloc_751_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
lean_object* v___x_740_; 
if (v_isShared_718_ == 0)
{
lean_ctor_set(v___x_717_, 1, v___x_738_);
v___x_740_ = v___x_717_;
goto v_reusejp_739_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v_fst_715_);
lean_ctor_set(v_reuseFailAlloc_750_, 1, v___x_738_);
v___x_740_ = v_reuseFailAlloc_750_;
goto v_reusejp_739_;
}
v_reusejp_739_:
{
lean_object* v___x_742_; 
if (v_isShared_714_ == 0)
{
lean_ctor_set(v___x_713_, 1, v___x_740_);
v___x_742_ = v___x_713_;
goto v_reusejp_741_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v_fst_711_);
lean_ctor_set(v_reuseFailAlloc_749_, 1, v___x_740_);
v___x_742_ = v_reuseFailAlloc_749_;
goto v_reusejp_741_;
}
v_reusejp_741_:
{
lean_object* v___x_744_; 
if (v_isShared_710_ == 0)
{
lean_ctor_set(v___x_709_, 1, v___x_742_);
v___x_744_ = v___x_709_;
goto v_reusejp_743_;
}
else
{
lean_object* v_reuseFailAlloc_748_; 
v_reuseFailAlloc_748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_748_, 0, v_fst_707_);
lean_ctor_set(v_reuseFailAlloc_748_, 1, v___x_742_);
v___x_744_ = v_reuseFailAlloc_748_;
goto v_reusejp_743_;
}
v_reusejp_743_:
{
lean_object* v___x_746_; 
if (v_isShared_706_ == 0)
{
lean_ctor_set(v___x_705_, 1, v___x_744_);
v___x_746_ = v___x_705_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v_fst_703_);
lean_ctor_set(v_reuseFailAlloc_747_, 1, v___x_744_);
v___x_746_ = v_reuseFailAlloc_747_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
v_a_693_ = v___x_746_;
goto v___jp_692_;
}
}
}
}
}
}
}
}
else
{
lean_object* v_nH_754_; lean_object* v___x_756_; 
v_nH_754_ = lean_unsigned_to_nat(0u);
if (v_isShared_731_ == 0)
{
lean_ctor_set(v___x_730_, 1, v_nH_754_);
lean_ctor_set(v___x_730_, 0, v_snd_728_);
v___x_756_ = v___x_730_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_865_; 
v_reuseFailAlloc_865_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_865_, 0, v_snd_728_);
lean_ctor_set(v_reuseFailAlloc_865_, 1, v_nH_754_);
v___x_756_ = v_reuseFailAlloc_865_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
lean_object* v___x_758_; 
if (v_isShared_726_ == 0)
{
lean_ctor_set(v___x_725_, 1, v___x_756_);
lean_ctor_set(v___x_725_, 0, v_fst_727_);
v___x_758_ = v___x_725_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v_fst_727_);
lean_ctor_set(v_reuseFailAlloc_864_, 1, v___x_756_);
v___x_758_ = v_reuseFailAlloc_864_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
lean_object* v___x_760_; 
if (v_isShared_722_ == 0)
{
lean_ctor_set(v___x_721_, 1, v___x_758_);
lean_ctor_set(v___x_721_, 0, v_fst_723_);
v___x_760_ = v___x_721_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v_fst_723_);
lean_ctor_set(v_reuseFailAlloc_863_, 1, v___x_758_);
v___x_760_ = v_reuseFailAlloc_863_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
lean_object* v___x_762_; 
if (v_isShared_718_ == 0)
{
lean_ctor_set(v___x_717_, 1, v___x_760_);
lean_ctor_set(v___x_717_, 0, v_fst_711_);
v___x_762_ = v___x_717_;
goto v_reusejp_761_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v_fst_711_);
lean_ctor_set(v_reuseFailAlloc_862_, 1, v___x_760_);
v___x_762_ = v_reuseFailAlloc_862_;
goto v_reusejp_761_;
}
v_reusejp_761_:
{
lean_object* v___x_764_; 
if (v_isShared_714_ == 0)
{
lean_ctor_set(v___x_713_, 1, v___x_762_);
lean_ctor_set(v___x_713_, 0, v_fst_707_);
v___x_764_ = v___x_713_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_861_; 
v_reuseFailAlloc_861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_861_, 0, v_fst_707_);
lean_ctor_set(v_reuseFailAlloc_861_, 1, v___x_762_);
v___x_764_ = v_reuseFailAlloc_861_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
lean_object* v___x_766_; 
if (v_isShared_710_ == 0)
{
lean_ctor_set(v___x_709_, 1, v___x_764_);
lean_ctor_set(v___x_709_, 0, v_fst_703_);
v___x_766_ = v___x_709_;
goto v_reusejp_765_;
}
else
{
lean_object* v_reuseFailAlloc_860_; 
v_reuseFailAlloc_860_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_860_, 0, v_fst_703_);
lean_ctor_set(v_reuseFailAlloc_860_, 1, v___x_764_);
v___x_766_ = v_reuseFailAlloc_860_;
goto v_reusejp_765_;
}
v_reusejp_765_:
{
lean_object* v___x_767_; lean_object* v_snd_768_; lean_object* v_snd_769_; lean_object* v_snd_770_; lean_object* v_snd_771_; lean_object* v_snd_772_; lean_object* v_fst_773_; lean_object* v___x_775_; uint8_t v_isShared_776_; uint8_t v_isSharedCheck_858_; 
v___x_767_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__11___redArg(v_a_680_, v_a_679_, v_a_681_, v_a_678_, v_i_689_, v_F_682_, v_P_683_, v___x_684_, v___x_766_, v_nH_754_);
v_snd_768_ = lean_ctor_get(v___x_767_, 1);
lean_inc(v_snd_768_);
v_snd_769_ = lean_ctor_get(v_snd_768_, 1);
lean_inc(v_snd_769_);
v_snd_770_ = lean_ctor_get(v_snd_769_, 1);
lean_inc(v_snd_770_);
v_snd_771_ = lean_ctor_get(v_snd_770_, 1);
lean_inc(v_snd_771_);
v_snd_772_ = lean_ctor_get(v_snd_771_, 1);
lean_inc(v_snd_772_);
v_fst_773_ = lean_ctor_get(v___x_767_, 0);
v_isSharedCheck_858_ = !lean_is_exclusive(v___x_767_);
if (v_isSharedCheck_858_ == 0)
{
lean_object* v_unused_859_; 
v_unused_859_ = lean_ctor_get(v___x_767_, 1);
lean_dec(v_unused_859_);
v___x_775_ = v___x_767_;
v_isShared_776_ = v_isSharedCheck_858_;
goto v_resetjp_774_;
}
else
{
lean_inc(v_fst_773_);
lean_dec(v___x_767_);
v___x_775_ = lean_box(0);
v_isShared_776_ = v_isSharedCheck_858_;
goto v_resetjp_774_;
}
v_resetjp_774_:
{
lean_object* v_fst_777_; lean_object* v___x_779_; uint8_t v_isShared_780_; uint8_t v_isSharedCheck_856_; 
v_fst_777_ = lean_ctor_get(v_snd_768_, 0);
v_isSharedCheck_856_ = !lean_is_exclusive(v_snd_768_);
if (v_isSharedCheck_856_ == 0)
{
lean_object* v_unused_857_; 
v_unused_857_ = lean_ctor_get(v_snd_768_, 1);
lean_dec(v_unused_857_);
v___x_779_ = v_snd_768_;
v_isShared_780_ = v_isSharedCheck_856_;
goto v_resetjp_778_;
}
else
{
lean_inc(v_fst_777_);
lean_dec(v_snd_768_);
v___x_779_ = lean_box(0);
v_isShared_780_ = v_isSharedCheck_856_;
goto v_resetjp_778_;
}
v_resetjp_778_:
{
lean_object* v_fst_781_; lean_object* v___x_783_; uint8_t v_isShared_784_; uint8_t v_isSharedCheck_854_; 
v_fst_781_ = lean_ctor_get(v_snd_769_, 0);
v_isSharedCheck_854_ = !lean_is_exclusive(v_snd_769_);
if (v_isSharedCheck_854_ == 0)
{
lean_object* v_unused_855_; 
v_unused_855_ = lean_ctor_get(v_snd_769_, 1);
lean_dec(v_unused_855_);
v___x_783_ = v_snd_769_;
v_isShared_784_ = v_isSharedCheck_854_;
goto v_resetjp_782_;
}
else
{
lean_inc(v_fst_781_);
lean_dec(v_snd_769_);
v___x_783_ = lean_box(0);
v_isShared_784_ = v_isSharedCheck_854_;
goto v_resetjp_782_;
}
v_resetjp_782_:
{
lean_object* v_fst_785_; lean_object* v___x_787_; uint8_t v_isShared_788_; uint8_t v_isSharedCheck_852_; 
v_fst_785_ = lean_ctor_get(v_snd_770_, 0);
v_isSharedCheck_852_ = !lean_is_exclusive(v_snd_770_);
if (v_isSharedCheck_852_ == 0)
{
lean_object* v_unused_853_; 
v_unused_853_ = lean_ctor_get(v_snd_770_, 1);
lean_dec(v_unused_853_);
v___x_787_ = v_snd_770_;
v_isShared_788_ = v_isSharedCheck_852_;
goto v_resetjp_786_;
}
else
{
lean_inc(v_fst_785_);
lean_dec(v_snd_770_);
v___x_787_ = lean_box(0);
v_isShared_788_ = v_isSharedCheck_852_;
goto v_resetjp_786_;
}
v_resetjp_786_:
{
lean_object* v_fst_789_; lean_object* v___x_791_; uint8_t v_isShared_792_; uint8_t v_isSharedCheck_850_; 
v_fst_789_ = lean_ctor_get(v_snd_771_, 0);
v_isSharedCheck_850_ = !lean_is_exclusive(v_snd_771_);
if (v_isSharedCheck_850_ == 0)
{
lean_object* v_unused_851_; 
v_unused_851_ = lean_ctor_get(v_snd_771_, 1);
lean_dec(v_unused_851_);
v___x_791_ = v_snd_771_;
v_isShared_792_ = v_isSharedCheck_850_;
goto v_resetjp_790_;
}
else
{
lean_inc(v_fst_789_);
lean_dec(v_snd_771_);
v___x_791_ = lean_box(0);
v_isShared_792_ = v_isSharedCheck_850_;
goto v_resetjp_790_;
}
v_resetjp_790_:
{
lean_object* v_fst_793_; lean_object* v_snd_794_; lean_object* v___x_796_; uint8_t v_isShared_797_; uint8_t v_isSharedCheck_849_; 
v_fst_793_ = lean_ctor_get(v_snd_772_, 0);
v_snd_794_ = lean_ctor_get(v_snd_772_, 1);
v_isSharedCheck_849_ = !lean_is_exclusive(v_snd_772_);
if (v_isSharedCheck_849_ == 0)
{
v___x_796_ = v_snd_772_;
v_isShared_797_ = v_isSharedCheck_849_;
goto v_resetjp_795_;
}
else
{
lean_inc(v_snd_794_);
lean_inc(v_fst_793_);
lean_dec(v_snd_772_);
v___x_796_ = lean_box(0);
v_isShared_797_ = v_isSharedCheck_849_;
goto v_resetjp_795_;
}
v_resetjp_795_:
{
uint8_t v___x_798_; 
v___x_798_ = lean_nat_dec_lt(v_nH_754_, v_snd_794_);
lean_dec(v_snd_794_);
if (v___x_798_ == 0)
{
lean_object* v___x_800_; 
if (v_isShared_797_ == 0)
{
lean_ctor_set(v___x_796_, 1, v_fst_793_);
lean_ctor_set(v___x_796_, 0, v_fst_789_);
v___x_800_ = v___x_796_;
goto v_reusejp_799_;
}
else
{
lean_object* v_reuseFailAlloc_819_; 
v_reuseFailAlloc_819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_819_, 0, v_fst_789_);
lean_ctor_set(v_reuseFailAlloc_819_, 1, v_fst_793_);
v___x_800_ = v_reuseFailAlloc_819_;
goto v_reusejp_799_;
}
v_reusejp_799_:
{
lean_object* v___x_802_; 
if (v_isShared_792_ == 0)
{
lean_ctor_set(v___x_791_, 1, v___x_800_);
lean_ctor_set(v___x_791_, 0, v_fst_785_);
v___x_802_ = v___x_791_;
goto v_reusejp_801_;
}
else
{
lean_object* v_reuseFailAlloc_818_; 
v_reuseFailAlloc_818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_818_, 0, v_fst_785_);
lean_ctor_set(v_reuseFailAlloc_818_, 1, v___x_800_);
v___x_802_ = v_reuseFailAlloc_818_;
goto v_reusejp_801_;
}
v_reusejp_801_:
{
lean_object* v___x_804_; 
if (v_isShared_788_ == 0)
{
lean_ctor_set(v___x_787_, 1, v___x_802_);
lean_ctor_set(v___x_787_, 0, v_fst_719_);
v___x_804_ = v___x_787_;
goto v_reusejp_803_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v_fst_719_);
lean_ctor_set(v_reuseFailAlloc_817_, 1, v___x_802_);
v___x_804_ = v_reuseFailAlloc_817_;
goto v_reusejp_803_;
}
v_reusejp_803_:
{
lean_object* v___x_806_; 
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 1, v___x_804_);
lean_ctor_set(v___x_783_, 0, v_fst_715_);
v___x_806_ = v___x_783_;
goto v_reusejp_805_;
}
else
{
lean_object* v_reuseFailAlloc_816_; 
v_reuseFailAlloc_816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_816_, 0, v_fst_715_);
lean_ctor_set(v_reuseFailAlloc_816_, 1, v___x_804_);
v___x_806_ = v_reuseFailAlloc_816_;
goto v_reusejp_805_;
}
v_reusejp_805_:
{
lean_object* v___x_808_; 
if (v_isShared_780_ == 0)
{
lean_ctor_set(v___x_779_, 1, v___x_806_);
lean_ctor_set(v___x_779_, 0, v_fst_781_);
v___x_808_ = v___x_779_;
goto v_reusejp_807_;
}
else
{
lean_object* v_reuseFailAlloc_815_; 
v_reuseFailAlloc_815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_815_, 0, v_fst_781_);
lean_ctor_set(v_reuseFailAlloc_815_, 1, v___x_806_);
v___x_808_ = v_reuseFailAlloc_815_;
goto v_reusejp_807_;
}
v_reusejp_807_:
{
lean_object* v___x_810_; 
if (v_isShared_776_ == 0)
{
lean_ctor_set(v___x_775_, 1, v___x_808_);
lean_ctor_set(v___x_775_, 0, v_fst_777_);
v___x_810_ = v___x_775_;
goto v_reusejp_809_;
}
else
{
lean_object* v_reuseFailAlloc_814_; 
v_reuseFailAlloc_814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_814_, 0, v_fst_777_);
lean_ctor_set(v_reuseFailAlloc_814_, 1, v___x_808_);
v___x_810_ = v_reuseFailAlloc_814_;
goto v_reusejp_809_;
}
v_reusejp_809_:
{
lean_object* v___x_812_; 
if (v_isShared_706_ == 0)
{
lean_ctor_set(v___x_705_, 1, v___x_810_);
lean_ctor_set(v___x_705_, 0, v_fst_773_);
v___x_812_ = v___x_705_;
goto v_reusejp_811_;
}
else
{
lean_object* v_reuseFailAlloc_813_; 
v_reuseFailAlloc_813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_813_, 0, v_fst_773_);
lean_ctor_set(v_reuseFailAlloc_813_, 1, v___x_810_);
v___x_812_ = v_reuseFailAlloc_813_;
goto v_reusejp_811_;
}
v_reusejp_811_:
{
v_a_693_ = v___x_812_;
goto v___jp_692_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_829_; 
v___x_820_ = lean_nat_mul(v_a_678_, v_n_685_);
v___x_821_ = lean_nat_add(v___x_820_, v_i_689_);
lean_dec(v___x_820_);
v___x_822_ = lean_nat_mul(v___x_821_, v_n_685_);
lean_dec(v___x_821_);
v___x_823_ = lean_nat_add(v___x_822_, v_a_679_);
lean_dec(v___x_822_);
v___x_824_ = lean_array_get_borrowed(v_nH_754_, v___x_686_, v___x_823_);
lean_dec(v___x_823_);
lean_inc(v___x_824_);
v___x_825_ = lean_array_push(v_fst_715_, v___x_824_);
v___x_826_ = lean_array_get_size(v_fst_785_);
v___x_827_ = lean_array_push(v_fst_719_, v___x_826_);
if (v_isShared_797_ == 0)
{
lean_ctor_set(v___x_796_, 1, v_fst_793_);
lean_ctor_set(v___x_796_, 0, v_fst_789_);
v___x_829_ = v___x_796_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_848_; 
v_reuseFailAlloc_848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_848_, 0, v_fst_789_);
lean_ctor_set(v_reuseFailAlloc_848_, 1, v_fst_793_);
v___x_829_ = v_reuseFailAlloc_848_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
lean_object* v___x_831_; 
if (v_isShared_792_ == 0)
{
lean_ctor_set(v___x_791_, 1, v___x_829_);
lean_ctor_set(v___x_791_, 0, v_fst_785_);
v___x_831_ = v___x_791_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v_fst_785_);
lean_ctor_set(v_reuseFailAlloc_847_, 1, v___x_829_);
v___x_831_ = v_reuseFailAlloc_847_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
lean_object* v___x_833_; 
if (v_isShared_788_ == 0)
{
lean_ctor_set(v___x_787_, 1, v___x_831_);
lean_ctor_set(v___x_787_, 0, v___x_827_);
v___x_833_ = v___x_787_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_846_; 
v_reuseFailAlloc_846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_846_, 0, v___x_827_);
lean_ctor_set(v_reuseFailAlloc_846_, 1, v___x_831_);
v___x_833_ = v_reuseFailAlloc_846_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
lean_object* v___x_835_; 
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 1, v___x_833_);
lean_ctor_set(v___x_783_, 0, v___x_825_);
v___x_835_ = v___x_783_;
goto v_reusejp_834_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v___x_825_);
lean_ctor_set(v_reuseFailAlloc_845_, 1, v___x_833_);
v___x_835_ = v_reuseFailAlloc_845_;
goto v_reusejp_834_;
}
v_reusejp_834_:
{
lean_object* v___x_837_; 
if (v_isShared_780_ == 0)
{
lean_ctor_set(v___x_779_, 1, v___x_835_);
lean_ctor_set(v___x_779_, 0, v_fst_781_);
v___x_837_ = v___x_779_;
goto v_reusejp_836_;
}
else
{
lean_object* v_reuseFailAlloc_844_; 
v_reuseFailAlloc_844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_844_, 0, v_fst_781_);
lean_ctor_set(v_reuseFailAlloc_844_, 1, v___x_835_);
v___x_837_ = v_reuseFailAlloc_844_;
goto v_reusejp_836_;
}
v_reusejp_836_:
{
lean_object* v___x_839_; 
if (v_isShared_776_ == 0)
{
lean_ctor_set(v___x_775_, 1, v___x_837_);
lean_ctor_set(v___x_775_, 0, v_fst_777_);
v___x_839_ = v___x_775_;
goto v_reusejp_838_;
}
else
{
lean_object* v_reuseFailAlloc_843_; 
v_reuseFailAlloc_843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_843_, 0, v_fst_777_);
lean_ctor_set(v_reuseFailAlloc_843_, 1, v___x_837_);
v___x_839_ = v_reuseFailAlloc_843_;
goto v_reusejp_838_;
}
v_reusejp_838_:
{
lean_object* v___x_841_; 
if (v_isShared_706_ == 0)
{
lean_ctor_set(v___x_705_, 1, v___x_839_);
lean_ctor_set(v___x_705_, 0, v_fst_773_);
v___x_841_ = v___x_705_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v_fst_773_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v___x_839_);
v___x_841_ = v_reuseFailAlloc_842_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
v_a_693_ = v___x_841_;
goto v___jp_692_;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
v___jp_692_:
{
lean_object* v___x_694_; 
v___x_694_ = lean_nat_add(v_i_689_, v_step_691_);
lean_dec(v_i_689_);
v_b_688_ = v_a_693_;
v_i_689_ = v___x_694_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12_spec__17___redArg___boxed(lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_F_883_, lean_object* v_P_884_, lean_object* v___x_885_, lean_object* v_n_886_, lean_object* v___x_887_, lean_object* v_range_888_, lean_object* v_b_889_, lean_object* v_i_890_){
_start:
{
lean_object* v_res_891_; 
v_res_891_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12_spec__17___redArg(v_a_879_, v_a_880_, v_a_881_, v_a_882_, v_F_883_, v_P_884_, v___x_885_, v_n_886_, v___x_887_, v_range_888_, v_b_889_, v_i_890_);
lean_dec_ref(v_range_888_);
lean_dec_ref(v___x_887_);
lean_dec(v_n_886_);
lean_dec_ref(v___x_885_);
lean_dec(v_P_884_);
lean_dec_ref(v_F_883_);
lean_dec(v_a_882_);
lean_dec(v_a_881_);
lean_dec(v_a_880_);
lean_dec(v_a_879_);
return v_res_891_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12___redArg(lean_object* v_a_892_, lean_object* v_a_893_, lean_object* v_a_894_, lean_object* v_a_895_, lean_object* v_F_896_, lean_object* v_P_897_, lean_object* v___x_898_, lean_object* v_n_899_, lean_object* v___x_900_, lean_object* v_range_901_, lean_object* v_b_902_, lean_object* v_i_903_){
_start:
{
lean_object* v_stop_904_; lean_object* v_step_905_; lean_object* v_a_907_; uint8_t v___x_910_; 
v_stop_904_ = lean_ctor_get(v_range_901_, 1);
v_step_905_ = lean_ctor_get(v_range_901_, 2);
v___x_910_ = lean_nat_dec_lt(v_i_903_, v_stop_904_);
if (v___x_910_ == 0)
{
return v_b_902_;
}
else
{
lean_object* v_snd_911_; lean_object* v_snd_912_; lean_object* v_snd_913_; lean_object* v_snd_914_; lean_object* v_snd_915_; lean_object* v_snd_916_; lean_object* v_fst_917_; lean_object* v___x_919_; uint8_t v_isShared_920_; uint8_t v_isSharedCheck_1091_; 
v_snd_911_ = lean_ctor_get(v_b_902_, 1);
lean_inc(v_snd_911_);
v_snd_912_ = lean_ctor_get(v_snd_911_, 1);
lean_inc(v_snd_912_);
v_snd_913_ = lean_ctor_get(v_snd_912_, 1);
lean_inc(v_snd_913_);
v_snd_914_ = lean_ctor_get(v_snd_913_, 1);
lean_inc(v_snd_914_);
v_snd_915_ = lean_ctor_get(v_snd_914_, 1);
lean_inc(v_snd_915_);
v_snd_916_ = lean_ctor_get(v_snd_915_, 1);
lean_inc(v_snd_916_);
v_fst_917_ = lean_ctor_get(v_b_902_, 0);
v_isSharedCheck_1091_ = !lean_is_exclusive(v_b_902_);
if (v_isSharedCheck_1091_ == 0)
{
lean_object* v_unused_1092_; 
v_unused_1092_ = lean_ctor_get(v_b_902_, 1);
lean_dec(v_unused_1092_);
v___x_919_ = v_b_902_;
v_isShared_920_ = v_isSharedCheck_1091_;
goto v_resetjp_918_;
}
else
{
lean_inc(v_fst_917_);
lean_dec(v_b_902_);
v___x_919_ = lean_box(0);
v_isShared_920_ = v_isSharedCheck_1091_;
goto v_resetjp_918_;
}
v_resetjp_918_:
{
lean_object* v_fst_921_; lean_object* v___x_923_; uint8_t v_isShared_924_; uint8_t v_isSharedCheck_1089_; 
v_fst_921_ = lean_ctor_get(v_snd_911_, 0);
v_isSharedCheck_1089_ = !lean_is_exclusive(v_snd_911_);
if (v_isSharedCheck_1089_ == 0)
{
lean_object* v_unused_1090_; 
v_unused_1090_ = lean_ctor_get(v_snd_911_, 1);
lean_dec(v_unused_1090_);
v___x_923_ = v_snd_911_;
v_isShared_924_ = v_isSharedCheck_1089_;
goto v_resetjp_922_;
}
else
{
lean_inc(v_fst_921_);
lean_dec(v_snd_911_);
v___x_923_ = lean_box(0);
v_isShared_924_ = v_isSharedCheck_1089_;
goto v_resetjp_922_;
}
v_resetjp_922_:
{
lean_object* v_fst_925_; lean_object* v___x_927_; uint8_t v_isShared_928_; uint8_t v_isSharedCheck_1087_; 
v_fst_925_ = lean_ctor_get(v_snd_912_, 0);
v_isSharedCheck_1087_ = !lean_is_exclusive(v_snd_912_);
if (v_isSharedCheck_1087_ == 0)
{
lean_object* v_unused_1088_; 
v_unused_1088_ = lean_ctor_get(v_snd_912_, 1);
lean_dec(v_unused_1088_);
v___x_927_ = v_snd_912_;
v_isShared_928_ = v_isSharedCheck_1087_;
goto v_resetjp_926_;
}
else
{
lean_inc(v_fst_925_);
lean_dec(v_snd_912_);
v___x_927_ = lean_box(0);
v_isShared_928_ = v_isSharedCheck_1087_;
goto v_resetjp_926_;
}
v_resetjp_926_:
{
lean_object* v_fst_929_; lean_object* v___x_931_; uint8_t v_isShared_932_; uint8_t v_isSharedCheck_1085_; 
v_fst_929_ = lean_ctor_get(v_snd_913_, 0);
v_isSharedCheck_1085_ = !lean_is_exclusive(v_snd_913_);
if (v_isSharedCheck_1085_ == 0)
{
lean_object* v_unused_1086_; 
v_unused_1086_ = lean_ctor_get(v_snd_913_, 1);
lean_dec(v_unused_1086_);
v___x_931_ = v_snd_913_;
v_isShared_932_ = v_isSharedCheck_1085_;
goto v_resetjp_930_;
}
else
{
lean_inc(v_fst_929_);
lean_dec(v_snd_913_);
v___x_931_ = lean_box(0);
v_isShared_932_ = v_isSharedCheck_1085_;
goto v_resetjp_930_;
}
v_resetjp_930_:
{
lean_object* v_fst_933_; lean_object* v___x_935_; uint8_t v_isShared_936_; uint8_t v_isSharedCheck_1083_; 
v_fst_933_ = lean_ctor_get(v_snd_914_, 0);
v_isSharedCheck_1083_ = !lean_is_exclusive(v_snd_914_);
if (v_isSharedCheck_1083_ == 0)
{
lean_object* v_unused_1084_; 
v_unused_1084_ = lean_ctor_get(v_snd_914_, 1);
lean_dec(v_unused_1084_);
v___x_935_ = v_snd_914_;
v_isShared_936_ = v_isSharedCheck_1083_;
goto v_resetjp_934_;
}
else
{
lean_inc(v_fst_933_);
lean_dec(v_snd_914_);
v___x_935_ = lean_box(0);
v_isShared_936_ = v_isSharedCheck_1083_;
goto v_resetjp_934_;
}
v_resetjp_934_:
{
lean_object* v_fst_937_; lean_object* v___x_939_; uint8_t v_isShared_940_; uint8_t v_isSharedCheck_1081_; 
v_fst_937_ = lean_ctor_get(v_snd_915_, 0);
v_isSharedCheck_1081_ = !lean_is_exclusive(v_snd_915_);
if (v_isSharedCheck_1081_ == 0)
{
lean_object* v_unused_1082_; 
v_unused_1082_ = lean_ctor_get(v_snd_915_, 1);
lean_dec(v_unused_1082_);
v___x_939_ = v_snd_915_;
v_isShared_940_ = v_isSharedCheck_1081_;
goto v_resetjp_938_;
}
else
{
lean_inc(v_fst_937_);
lean_dec(v_snd_915_);
v___x_939_ = lean_box(0);
v_isShared_940_ = v_isSharedCheck_1081_;
goto v_resetjp_938_;
}
v_resetjp_938_:
{
lean_object* v_fst_941_; lean_object* v_snd_942_; lean_object* v___x_944_; uint8_t v_isShared_945_; uint8_t v_isSharedCheck_1080_; 
v_fst_941_ = lean_ctor_get(v_snd_916_, 0);
v_snd_942_ = lean_ctor_get(v_snd_916_, 1);
v_isSharedCheck_1080_ = !lean_is_exclusive(v_snd_916_);
if (v_isSharedCheck_1080_ == 0)
{
v___x_944_ = v_snd_916_;
v_isShared_945_ = v_isSharedCheck_1080_;
goto v_resetjp_943_;
}
else
{
lean_inc(v_snd_942_);
lean_inc(v_fst_941_);
lean_dec(v_snd_916_);
v___x_944_ = lean_box(0);
v_isShared_945_ = v_isSharedCheck_1080_;
goto v_resetjp_943_;
}
v_resetjp_943_:
{
uint8_t v___x_946_; 
v___x_946_ = l_G2Num_StripS_admB(v_a_895_, v_i_903_, v_a_893_);
if (v___x_946_ == 0)
{
lean_object* v___x_948_; 
if (v_isShared_945_ == 0)
{
v___x_948_ = v___x_944_;
goto v_reusejp_947_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v_fst_941_);
lean_ctor_set(v_reuseFailAlloc_967_, 1, v_snd_942_);
v___x_948_ = v_reuseFailAlloc_967_;
goto v_reusejp_947_;
}
v_reusejp_947_:
{
lean_object* v___x_950_; 
if (v_isShared_940_ == 0)
{
lean_ctor_set(v___x_939_, 1, v___x_948_);
v___x_950_ = v___x_939_;
goto v_reusejp_949_;
}
else
{
lean_object* v_reuseFailAlloc_966_; 
v_reuseFailAlloc_966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_966_, 0, v_fst_937_);
lean_ctor_set(v_reuseFailAlloc_966_, 1, v___x_948_);
v___x_950_ = v_reuseFailAlloc_966_;
goto v_reusejp_949_;
}
v_reusejp_949_:
{
lean_object* v___x_952_; 
if (v_isShared_936_ == 0)
{
lean_ctor_set(v___x_935_, 1, v___x_950_);
v___x_952_ = v___x_935_;
goto v_reusejp_951_;
}
else
{
lean_object* v_reuseFailAlloc_965_; 
v_reuseFailAlloc_965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_965_, 0, v_fst_933_);
lean_ctor_set(v_reuseFailAlloc_965_, 1, v___x_950_);
v___x_952_ = v_reuseFailAlloc_965_;
goto v_reusejp_951_;
}
v_reusejp_951_:
{
lean_object* v___x_954_; 
if (v_isShared_932_ == 0)
{
lean_ctor_set(v___x_931_, 1, v___x_952_);
v___x_954_ = v___x_931_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_964_; 
v_reuseFailAlloc_964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_964_, 0, v_fst_929_);
lean_ctor_set(v_reuseFailAlloc_964_, 1, v___x_952_);
v___x_954_ = v_reuseFailAlloc_964_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
lean_object* v___x_956_; 
if (v_isShared_928_ == 0)
{
lean_ctor_set(v___x_927_, 1, v___x_954_);
v___x_956_ = v___x_927_;
goto v_reusejp_955_;
}
else
{
lean_object* v_reuseFailAlloc_963_; 
v_reuseFailAlloc_963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_963_, 0, v_fst_925_);
lean_ctor_set(v_reuseFailAlloc_963_, 1, v___x_954_);
v___x_956_ = v_reuseFailAlloc_963_;
goto v_reusejp_955_;
}
v_reusejp_955_:
{
lean_object* v___x_958_; 
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 1, v___x_956_);
v___x_958_ = v___x_923_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_962_; 
v_reuseFailAlloc_962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_962_, 0, v_fst_921_);
lean_ctor_set(v_reuseFailAlloc_962_, 1, v___x_956_);
v___x_958_ = v_reuseFailAlloc_962_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
lean_object* v___x_960_; 
if (v_isShared_920_ == 0)
{
lean_ctor_set(v___x_919_, 1, v___x_958_);
v___x_960_ = v___x_919_;
goto v_reusejp_959_;
}
else
{
lean_object* v_reuseFailAlloc_961_; 
v_reuseFailAlloc_961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_961_, 0, v_fst_917_);
lean_ctor_set(v_reuseFailAlloc_961_, 1, v___x_958_);
v___x_960_ = v_reuseFailAlloc_961_;
goto v_reusejp_959_;
}
v_reusejp_959_:
{
v_a_907_ = v___x_960_;
goto v___jp_906_;
}
}
}
}
}
}
}
}
else
{
lean_object* v_nH_968_; lean_object* v___x_970_; 
v_nH_968_ = lean_unsigned_to_nat(0u);
if (v_isShared_945_ == 0)
{
lean_ctor_set(v___x_944_, 1, v_nH_968_);
lean_ctor_set(v___x_944_, 0, v_snd_942_);
v___x_970_ = v___x_944_;
goto v_reusejp_969_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v_snd_942_);
lean_ctor_set(v_reuseFailAlloc_1079_, 1, v_nH_968_);
v___x_970_ = v_reuseFailAlloc_1079_;
goto v_reusejp_969_;
}
v_reusejp_969_:
{
lean_object* v___x_972_; 
if (v_isShared_940_ == 0)
{
lean_ctor_set(v___x_939_, 1, v___x_970_);
lean_ctor_set(v___x_939_, 0, v_fst_941_);
v___x_972_ = v___x_939_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_1078_; 
v_reuseFailAlloc_1078_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1078_, 0, v_fst_941_);
lean_ctor_set(v_reuseFailAlloc_1078_, 1, v___x_970_);
v___x_972_ = v_reuseFailAlloc_1078_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
lean_object* v___x_974_; 
if (v_isShared_936_ == 0)
{
lean_ctor_set(v___x_935_, 1, v___x_972_);
lean_ctor_set(v___x_935_, 0, v_fst_937_);
v___x_974_ = v___x_935_;
goto v_reusejp_973_;
}
else
{
lean_object* v_reuseFailAlloc_1077_; 
v_reuseFailAlloc_1077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1077_, 0, v_fst_937_);
lean_ctor_set(v_reuseFailAlloc_1077_, 1, v___x_972_);
v___x_974_ = v_reuseFailAlloc_1077_;
goto v_reusejp_973_;
}
v_reusejp_973_:
{
lean_object* v___x_976_; 
if (v_isShared_932_ == 0)
{
lean_ctor_set(v___x_931_, 1, v___x_974_);
lean_ctor_set(v___x_931_, 0, v_fst_925_);
v___x_976_ = v___x_931_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_1076_; 
v_reuseFailAlloc_1076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1076_, 0, v_fst_925_);
lean_ctor_set(v_reuseFailAlloc_1076_, 1, v___x_974_);
v___x_976_ = v_reuseFailAlloc_1076_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
lean_object* v___x_978_; 
if (v_isShared_928_ == 0)
{
lean_ctor_set(v___x_927_, 1, v___x_976_);
lean_ctor_set(v___x_927_, 0, v_fst_921_);
v___x_978_ = v___x_927_;
goto v_reusejp_977_;
}
else
{
lean_object* v_reuseFailAlloc_1075_; 
v_reuseFailAlloc_1075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1075_, 0, v_fst_921_);
lean_ctor_set(v_reuseFailAlloc_1075_, 1, v___x_976_);
v___x_978_ = v_reuseFailAlloc_1075_;
goto v_reusejp_977_;
}
v_reusejp_977_:
{
lean_object* v___x_980_; 
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 1, v___x_978_);
lean_ctor_set(v___x_923_, 0, v_fst_917_);
v___x_980_ = v___x_923_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_1074_; 
v_reuseFailAlloc_1074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1074_, 0, v_fst_917_);
lean_ctor_set(v_reuseFailAlloc_1074_, 1, v___x_978_);
v___x_980_ = v_reuseFailAlloc_1074_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
lean_object* v___x_981_; lean_object* v_snd_982_; lean_object* v_snd_983_; lean_object* v_snd_984_; lean_object* v_snd_985_; lean_object* v_snd_986_; lean_object* v_fst_987_; lean_object* v___x_989_; uint8_t v_isShared_990_; uint8_t v_isSharedCheck_1072_; 
v___x_981_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__11___redArg(v_a_892_, v_a_893_, v_a_894_, v_a_895_, v_i_903_, v_F_896_, v_P_897_, v___x_898_, v___x_980_, v_nH_968_);
v_snd_982_ = lean_ctor_get(v___x_981_, 1);
lean_inc(v_snd_982_);
v_snd_983_ = lean_ctor_get(v_snd_982_, 1);
lean_inc(v_snd_983_);
v_snd_984_ = lean_ctor_get(v_snd_983_, 1);
lean_inc(v_snd_984_);
v_snd_985_ = lean_ctor_get(v_snd_984_, 1);
lean_inc(v_snd_985_);
v_snd_986_ = lean_ctor_get(v_snd_985_, 1);
lean_inc(v_snd_986_);
v_fst_987_ = lean_ctor_get(v___x_981_, 0);
v_isSharedCheck_1072_ = !lean_is_exclusive(v___x_981_);
if (v_isSharedCheck_1072_ == 0)
{
lean_object* v_unused_1073_; 
v_unused_1073_ = lean_ctor_get(v___x_981_, 1);
lean_dec(v_unused_1073_);
v___x_989_ = v___x_981_;
v_isShared_990_ = v_isSharedCheck_1072_;
goto v_resetjp_988_;
}
else
{
lean_inc(v_fst_987_);
lean_dec(v___x_981_);
v___x_989_ = lean_box(0);
v_isShared_990_ = v_isSharedCheck_1072_;
goto v_resetjp_988_;
}
v_resetjp_988_:
{
lean_object* v_fst_991_; lean_object* v___x_993_; uint8_t v_isShared_994_; uint8_t v_isSharedCheck_1070_; 
v_fst_991_ = lean_ctor_get(v_snd_982_, 0);
v_isSharedCheck_1070_ = !lean_is_exclusive(v_snd_982_);
if (v_isSharedCheck_1070_ == 0)
{
lean_object* v_unused_1071_; 
v_unused_1071_ = lean_ctor_get(v_snd_982_, 1);
lean_dec(v_unused_1071_);
v___x_993_ = v_snd_982_;
v_isShared_994_ = v_isSharedCheck_1070_;
goto v_resetjp_992_;
}
else
{
lean_inc(v_fst_991_);
lean_dec(v_snd_982_);
v___x_993_ = lean_box(0);
v_isShared_994_ = v_isSharedCheck_1070_;
goto v_resetjp_992_;
}
v_resetjp_992_:
{
lean_object* v_fst_995_; lean_object* v___x_997_; uint8_t v_isShared_998_; uint8_t v_isSharedCheck_1068_; 
v_fst_995_ = lean_ctor_get(v_snd_983_, 0);
v_isSharedCheck_1068_ = !lean_is_exclusive(v_snd_983_);
if (v_isSharedCheck_1068_ == 0)
{
lean_object* v_unused_1069_; 
v_unused_1069_ = lean_ctor_get(v_snd_983_, 1);
lean_dec(v_unused_1069_);
v___x_997_ = v_snd_983_;
v_isShared_998_ = v_isSharedCheck_1068_;
goto v_resetjp_996_;
}
else
{
lean_inc(v_fst_995_);
lean_dec(v_snd_983_);
v___x_997_ = lean_box(0);
v_isShared_998_ = v_isSharedCheck_1068_;
goto v_resetjp_996_;
}
v_resetjp_996_:
{
lean_object* v_fst_999_; lean_object* v___x_1001_; uint8_t v_isShared_1002_; uint8_t v_isSharedCheck_1066_; 
v_fst_999_ = lean_ctor_get(v_snd_984_, 0);
v_isSharedCheck_1066_ = !lean_is_exclusive(v_snd_984_);
if (v_isSharedCheck_1066_ == 0)
{
lean_object* v_unused_1067_; 
v_unused_1067_ = lean_ctor_get(v_snd_984_, 1);
lean_dec(v_unused_1067_);
v___x_1001_ = v_snd_984_;
v_isShared_1002_ = v_isSharedCheck_1066_;
goto v_resetjp_1000_;
}
else
{
lean_inc(v_fst_999_);
lean_dec(v_snd_984_);
v___x_1001_ = lean_box(0);
v_isShared_1002_ = v_isSharedCheck_1066_;
goto v_resetjp_1000_;
}
v_resetjp_1000_:
{
lean_object* v_fst_1003_; lean_object* v___x_1005_; uint8_t v_isShared_1006_; uint8_t v_isSharedCheck_1064_; 
v_fst_1003_ = lean_ctor_get(v_snd_985_, 0);
v_isSharedCheck_1064_ = !lean_is_exclusive(v_snd_985_);
if (v_isSharedCheck_1064_ == 0)
{
lean_object* v_unused_1065_; 
v_unused_1065_ = lean_ctor_get(v_snd_985_, 1);
lean_dec(v_unused_1065_);
v___x_1005_ = v_snd_985_;
v_isShared_1006_ = v_isSharedCheck_1064_;
goto v_resetjp_1004_;
}
else
{
lean_inc(v_fst_1003_);
lean_dec(v_snd_985_);
v___x_1005_ = lean_box(0);
v_isShared_1006_ = v_isSharedCheck_1064_;
goto v_resetjp_1004_;
}
v_resetjp_1004_:
{
lean_object* v_fst_1007_; lean_object* v_snd_1008_; lean_object* v___x_1010_; uint8_t v_isShared_1011_; uint8_t v_isSharedCheck_1063_; 
v_fst_1007_ = lean_ctor_get(v_snd_986_, 0);
v_snd_1008_ = lean_ctor_get(v_snd_986_, 1);
v_isSharedCheck_1063_ = !lean_is_exclusive(v_snd_986_);
if (v_isSharedCheck_1063_ == 0)
{
v___x_1010_ = v_snd_986_;
v_isShared_1011_ = v_isSharedCheck_1063_;
goto v_resetjp_1009_;
}
else
{
lean_inc(v_snd_1008_);
lean_inc(v_fst_1007_);
lean_dec(v_snd_986_);
v___x_1010_ = lean_box(0);
v_isShared_1011_ = v_isSharedCheck_1063_;
goto v_resetjp_1009_;
}
v_resetjp_1009_:
{
uint8_t v___x_1012_; 
v___x_1012_ = lean_nat_dec_lt(v_nH_968_, v_snd_1008_);
lean_dec(v_snd_1008_);
if (v___x_1012_ == 0)
{
lean_object* v___x_1014_; 
if (v_isShared_1011_ == 0)
{
lean_ctor_set(v___x_1010_, 1, v_fst_1007_);
lean_ctor_set(v___x_1010_, 0, v_fst_1003_);
v___x_1014_ = v___x_1010_;
goto v_reusejp_1013_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v_fst_1003_);
lean_ctor_set(v_reuseFailAlloc_1033_, 1, v_fst_1007_);
v___x_1014_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1013_;
}
v_reusejp_1013_:
{
lean_object* v___x_1016_; 
if (v_isShared_1006_ == 0)
{
lean_ctor_set(v___x_1005_, 1, v___x_1014_);
lean_ctor_set(v___x_1005_, 0, v_fst_999_);
v___x_1016_ = v___x_1005_;
goto v_reusejp_1015_;
}
else
{
lean_object* v_reuseFailAlloc_1032_; 
v_reuseFailAlloc_1032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1032_, 0, v_fst_999_);
lean_ctor_set(v_reuseFailAlloc_1032_, 1, v___x_1014_);
v___x_1016_ = v_reuseFailAlloc_1032_;
goto v_reusejp_1015_;
}
v_reusejp_1015_:
{
lean_object* v___x_1018_; 
if (v_isShared_1002_ == 0)
{
lean_ctor_set(v___x_1001_, 1, v___x_1016_);
lean_ctor_set(v___x_1001_, 0, v_fst_933_);
v___x_1018_ = v___x_1001_;
goto v_reusejp_1017_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v_fst_933_);
lean_ctor_set(v_reuseFailAlloc_1031_, 1, v___x_1016_);
v___x_1018_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1017_;
}
v_reusejp_1017_:
{
lean_object* v___x_1020_; 
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 1, v___x_1018_);
lean_ctor_set(v___x_997_, 0, v_fst_929_);
v___x_1020_ = v___x_997_;
goto v_reusejp_1019_;
}
else
{
lean_object* v_reuseFailAlloc_1030_; 
v_reuseFailAlloc_1030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1030_, 0, v_fst_929_);
lean_ctor_set(v_reuseFailAlloc_1030_, 1, v___x_1018_);
v___x_1020_ = v_reuseFailAlloc_1030_;
goto v_reusejp_1019_;
}
v_reusejp_1019_:
{
lean_object* v___x_1022_; 
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 1, v___x_1020_);
lean_ctor_set(v___x_993_, 0, v_fst_995_);
v___x_1022_ = v___x_993_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1029_; 
v_reuseFailAlloc_1029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1029_, 0, v_fst_995_);
lean_ctor_set(v_reuseFailAlloc_1029_, 1, v___x_1020_);
v___x_1022_ = v_reuseFailAlloc_1029_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
lean_object* v___x_1024_; 
if (v_isShared_990_ == 0)
{
lean_ctor_set(v___x_989_, 1, v___x_1022_);
lean_ctor_set(v___x_989_, 0, v_fst_991_);
v___x_1024_ = v___x_989_;
goto v_reusejp_1023_;
}
else
{
lean_object* v_reuseFailAlloc_1028_; 
v_reuseFailAlloc_1028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1028_, 0, v_fst_991_);
lean_ctor_set(v_reuseFailAlloc_1028_, 1, v___x_1022_);
v___x_1024_ = v_reuseFailAlloc_1028_;
goto v_reusejp_1023_;
}
v_reusejp_1023_:
{
lean_object* v___x_1026_; 
if (v_isShared_920_ == 0)
{
lean_ctor_set(v___x_919_, 1, v___x_1024_);
lean_ctor_set(v___x_919_, 0, v_fst_987_);
v___x_1026_ = v___x_919_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1027_; 
v_reuseFailAlloc_1027_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1027_, 0, v_fst_987_);
lean_ctor_set(v_reuseFailAlloc_1027_, 1, v___x_1024_);
v___x_1026_ = v_reuseFailAlloc_1027_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
v_a_907_ = v___x_1026_;
goto v___jp_906_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1043_; 
v___x_1034_ = lean_nat_mul(v_a_895_, v_n_899_);
v___x_1035_ = lean_nat_add(v___x_1034_, v_i_903_);
lean_dec(v___x_1034_);
v___x_1036_ = lean_nat_mul(v___x_1035_, v_n_899_);
lean_dec(v___x_1035_);
v___x_1037_ = lean_nat_add(v___x_1036_, v_a_893_);
lean_dec(v___x_1036_);
v___x_1038_ = lean_array_get_borrowed(v_nH_968_, v___x_900_, v___x_1037_);
lean_dec(v___x_1037_);
lean_inc(v___x_1038_);
v___x_1039_ = lean_array_push(v_fst_929_, v___x_1038_);
v___x_1040_ = lean_array_get_size(v_fst_999_);
v___x_1041_ = lean_array_push(v_fst_933_, v___x_1040_);
if (v_isShared_1011_ == 0)
{
lean_ctor_set(v___x_1010_, 1, v_fst_1007_);
lean_ctor_set(v___x_1010_, 0, v_fst_1003_);
v___x_1043_ = v___x_1010_;
goto v_reusejp_1042_;
}
else
{
lean_object* v_reuseFailAlloc_1062_; 
v_reuseFailAlloc_1062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1062_, 0, v_fst_1003_);
lean_ctor_set(v_reuseFailAlloc_1062_, 1, v_fst_1007_);
v___x_1043_ = v_reuseFailAlloc_1062_;
goto v_reusejp_1042_;
}
v_reusejp_1042_:
{
lean_object* v___x_1045_; 
if (v_isShared_1006_ == 0)
{
lean_ctor_set(v___x_1005_, 1, v___x_1043_);
lean_ctor_set(v___x_1005_, 0, v_fst_999_);
v___x_1045_ = v___x_1005_;
goto v_reusejp_1044_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v_fst_999_);
lean_ctor_set(v_reuseFailAlloc_1061_, 1, v___x_1043_);
v___x_1045_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1044_;
}
v_reusejp_1044_:
{
lean_object* v___x_1047_; 
if (v_isShared_1002_ == 0)
{
lean_ctor_set(v___x_1001_, 1, v___x_1045_);
lean_ctor_set(v___x_1001_, 0, v___x_1041_);
v___x_1047_ = v___x_1001_;
goto v_reusejp_1046_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v___x_1041_);
lean_ctor_set(v_reuseFailAlloc_1060_, 1, v___x_1045_);
v___x_1047_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1046_;
}
v_reusejp_1046_:
{
lean_object* v___x_1049_; 
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 1, v___x_1047_);
lean_ctor_set(v___x_997_, 0, v___x_1039_);
v___x_1049_ = v___x_997_;
goto v_reusejp_1048_;
}
else
{
lean_object* v_reuseFailAlloc_1059_; 
v_reuseFailAlloc_1059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1059_, 0, v___x_1039_);
lean_ctor_set(v_reuseFailAlloc_1059_, 1, v___x_1047_);
v___x_1049_ = v_reuseFailAlloc_1059_;
goto v_reusejp_1048_;
}
v_reusejp_1048_:
{
lean_object* v___x_1051_; 
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 1, v___x_1049_);
lean_ctor_set(v___x_993_, 0, v_fst_995_);
v___x_1051_ = v___x_993_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1058_; 
v_reuseFailAlloc_1058_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1058_, 0, v_fst_995_);
lean_ctor_set(v_reuseFailAlloc_1058_, 1, v___x_1049_);
v___x_1051_ = v_reuseFailAlloc_1058_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
lean_object* v___x_1053_; 
if (v_isShared_990_ == 0)
{
lean_ctor_set(v___x_989_, 1, v___x_1051_);
lean_ctor_set(v___x_989_, 0, v_fst_991_);
v___x_1053_ = v___x_989_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1057_; 
v_reuseFailAlloc_1057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1057_, 0, v_fst_991_);
lean_ctor_set(v_reuseFailAlloc_1057_, 1, v___x_1051_);
v___x_1053_ = v_reuseFailAlloc_1057_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
lean_object* v___x_1055_; 
if (v_isShared_920_ == 0)
{
lean_ctor_set(v___x_919_, 1, v___x_1053_);
lean_ctor_set(v___x_919_, 0, v_fst_987_);
v___x_1055_ = v___x_919_;
goto v_reusejp_1054_;
}
else
{
lean_object* v_reuseFailAlloc_1056_; 
v_reuseFailAlloc_1056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1056_, 0, v_fst_987_);
lean_ctor_set(v_reuseFailAlloc_1056_, 1, v___x_1053_);
v___x_1055_ = v_reuseFailAlloc_1056_;
goto v_reusejp_1054_;
}
v_reusejp_1054_:
{
v_a_907_ = v___x_1055_;
goto v___jp_906_;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
v___jp_906_:
{
lean_object* v___x_908_; lean_object* v___x_909_; 
v___x_908_ = lean_nat_add(v_i_903_, v_step_905_);
v___x_909_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12_spec__17___redArg(v_a_895_, v_a_893_, v_a_892_, v_a_894_, v_F_896_, v_P_897_, v___x_898_, v_n_899_, v___x_900_, v_range_901_, v_a_907_, v___x_908_);
return v___x_909_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12___redArg___boxed(lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_F_1097_, lean_object* v_P_1098_, lean_object* v___x_1099_, lean_object* v_n_1100_, lean_object* v___x_1101_, lean_object* v_range_1102_, lean_object* v_b_1103_, lean_object* v_i_1104_){
_start:
{
lean_object* v_res_1105_; 
v_res_1105_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12___redArg(v_a_1093_, v_a_1094_, v_a_1095_, v_a_1096_, v_F_1097_, v_P_1098_, v___x_1099_, v_n_1100_, v___x_1101_, v_range_1102_, v_b_1103_, v_i_1104_);
lean_dec(v_i_1104_);
lean_dec_ref(v_range_1102_);
lean_dec_ref(v___x_1101_);
lean_dec(v_n_1100_);
lean_dec_ref(v___x_1099_);
lean_dec(v_P_1098_);
lean_dec_ref(v_F_1097_);
lean_dec(v_a_1096_);
lean_dec(v_a_1095_);
lean_dec(v_a_1094_);
lean_dec(v_a_1093_);
return v_res_1105_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__13___redArg(lean_object* v_a_1106_, lean_object* v_a_1107_, lean_object* v_a_1108_, lean_object* v_F_1109_, lean_object* v_P_1110_, lean_object* v___x_1111_, lean_object* v_n_1112_, lean_object* v___x_1113_, lean_object* v___x_1114_, lean_object* v_range_1115_, lean_object* v_b_1116_, lean_object* v_i_1117_){
_start:
{
lean_object* v_stop_1118_; lean_object* v_step_1119_; uint8_t v___x_1120_; 
v_stop_1118_ = lean_ctor_get(v_range_1115_, 1);
v_step_1119_ = lean_ctor_get(v_range_1115_, 2);
v___x_1120_ = lean_nat_dec_lt(v_i_1117_, v_stop_1118_);
if (v___x_1120_ == 0)
{
lean_dec(v_i_1117_);
return v_b_1116_;
}
else
{
lean_object* v_snd_1121_; lean_object* v_snd_1122_; lean_object* v_snd_1123_; lean_object* v_snd_1124_; lean_object* v_snd_1125_; lean_object* v_snd_1126_; lean_object* v_fst_1127_; lean_object* v___x_1129_; uint8_t v_isShared_1130_; uint8_t v_isSharedCheck_1261_; 
v_snd_1121_ = lean_ctor_get(v_b_1116_, 1);
lean_inc(v_snd_1121_);
v_snd_1122_ = lean_ctor_get(v_snd_1121_, 1);
lean_inc(v_snd_1122_);
v_snd_1123_ = lean_ctor_get(v_snd_1122_, 1);
lean_inc(v_snd_1123_);
v_snd_1124_ = lean_ctor_get(v_snd_1123_, 1);
lean_inc(v_snd_1124_);
v_snd_1125_ = lean_ctor_get(v_snd_1124_, 1);
lean_inc(v_snd_1125_);
v_snd_1126_ = lean_ctor_get(v_snd_1125_, 1);
lean_inc(v_snd_1126_);
v_fst_1127_ = lean_ctor_get(v_b_1116_, 0);
v_isSharedCheck_1261_ = !lean_is_exclusive(v_b_1116_);
if (v_isSharedCheck_1261_ == 0)
{
lean_object* v_unused_1262_; 
v_unused_1262_ = lean_ctor_get(v_b_1116_, 1);
lean_dec(v_unused_1262_);
v___x_1129_ = v_b_1116_;
v_isShared_1130_ = v_isSharedCheck_1261_;
goto v_resetjp_1128_;
}
else
{
lean_inc(v_fst_1127_);
lean_dec(v_b_1116_);
v___x_1129_ = lean_box(0);
v_isShared_1130_ = v_isSharedCheck_1261_;
goto v_resetjp_1128_;
}
v_resetjp_1128_:
{
lean_object* v_fst_1131_; lean_object* v___x_1133_; uint8_t v_isShared_1134_; uint8_t v_isSharedCheck_1259_; 
v_fst_1131_ = lean_ctor_get(v_snd_1121_, 0);
v_isSharedCheck_1259_ = !lean_is_exclusive(v_snd_1121_);
if (v_isSharedCheck_1259_ == 0)
{
lean_object* v_unused_1260_; 
v_unused_1260_ = lean_ctor_get(v_snd_1121_, 1);
lean_dec(v_unused_1260_);
v___x_1133_ = v_snd_1121_;
v_isShared_1134_ = v_isSharedCheck_1259_;
goto v_resetjp_1132_;
}
else
{
lean_inc(v_fst_1131_);
lean_dec(v_snd_1121_);
v___x_1133_ = lean_box(0);
v_isShared_1134_ = v_isSharedCheck_1259_;
goto v_resetjp_1132_;
}
v_resetjp_1132_:
{
lean_object* v_fst_1135_; lean_object* v___x_1137_; uint8_t v_isShared_1138_; uint8_t v_isSharedCheck_1257_; 
v_fst_1135_ = lean_ctor_get(v_snd_1122_, 0);
v_isSharedCheck_1257_ = !lean_is_exclusive(v_snd_1122_);
if (v_isSharedCheck_1257_ == 0)
{
lean_object* v_unused_1258_; 
v_unused_1258_ = lean_ctor_get(v_snd_1122_, 1);
lean_dec(v_unused_1258_);
v___x_1137_ = v_snd_1122_;
v_isShared_1138_ = v_isSharedCheck_1257_;
goto v_resetjp_1136_;
}
else
{
lean_inc(v_fst_1135_);
lean_dec(v_snd_1122_);
v___x_1137_ = lean_box(0);
v_isShared_1138_ = v_isSharedCheck_1257_;
goto v_resetjp_1136_;
}
v_resetjp_1136_:
{
lean_object* v_fst_1139_; lean_object* v___x_1141_; uint8_t v_isShared_1142_; uint8_t v_isSharedCheck_1255_; 
v_fst_1139_ = lean_ctor_get(v_snd_1123_, 0);
v_isSharedCheck_1255_ = !lean_is_exclusive(v_snd_1123_);
if (v_isSharedCheck_1255_ == 0)
{
lean_object* v_unused_1256_; 
v_unused_1256_ = lean_ctor_get(v_snd_1123_, 1);
lean_dec(v_unused_1256_);
v___x_1141_ = v_snd_1123_;
v_isShared_1142_ = v_isSharedCheck_1255_;
goto v_resetjp_1140_;
}
else
{
lean_inc(v_fst_1139_);
lean_dec(v_snd_1123_);
v___x_1141_ = lean_box(0);
v_isShared_1142_ = v_isSharedCheck_1255_;
goto v_resetjp_1140_;
}
v_resetjp_1140_:
{
lean_object* v_fst_1143_; lean_object* v___x_1145_; uint8_t v_isShared_1146_; uint8_t v_isSharedCheck_1253_; 
v_fst_1143_ = lean_ctor_get(v_snd_1124_, 0);
v_isSharedCheck_1253_ = !lean_is_exclusive(v_snd_1124_);
if (v_isSharedCheck_1253_ == 0)
{
lean_object* v_unused_1254_; 
v_unused_1254_ = lean_ctor_get(v_snd_1124_, 1);
lean_dec(v_unused_1254_);
v___x_1145_ = v_snd_1124_;
v_isShared_1146_ = v_isSharedCheck_1253_;
goto v_resetjp_1144_;
}
else
{
lean_inc(v_fst_1143_);
lean_dec(v_snd_1124_);
v___x_1145_ = lean_box(0);
v_isShared_1146_ = v_isSharedCheck_1253_;
goto v_resetjp_1144_;
}
v_resetjp_1144_:
{
lean_object* v_fst_1147_; lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1251_; 
v_fst_1147_ = lean_ctor_get(v_snd_1125_, 0);
v_isSharedCheck_1251_ = !lean_is_exclusive(v_snd_1125_);
if (v_isSharedCheck_1251_ == 0)
{
lean_object* v_unused_1252_; 
v_unused_1252_ = lean_ctor_get(v_snd_1125_, 1);
lean_dec(v_unused_1252_);
v___x_1149_ = v_snd_1125_;
v_isShared_1150_ = v_isSharedCheck_1251_;
goto v_resetjp_1148_;
}
else
{
lean_inc(v_fst_1147_);
lean_dec(v_snd_1125_);
v___x_1149_ = lean_box(0);
v_isShared_1150_ = v_isSharedCheck_1251_;
goto v_resetjp_1148_;
}
v_resetjp_1148_:
{
lean_object* v_fst_1151_; lean_object* v_snd_1152_; lean_object* v___x_1154_; uint8_t v_isShared_1155_; uint8_t v_isSharedCheck_1250_; 
v_fst_1151_ = lean_ctor_get(v_snd_1126_, 0);
v_snd_1152_ = lean_ctor_get(v_snd_1126_, 1);
v_isSharedCheck_1250_ = !lean_is_exclusive(v_snd_1126_);
if (v_isSharedCheck_1250_ == 0)
{
v___x_1154_ = v_snd_1126_;
v_isShared_1155_ = v_isSharedCheck_1250_;
goto v_resetjp_1153_;
}
else
{
lean_inc(v_snd_1152_);
lean_inc(v_fst_1151_);
lean_dec(v_snd_1126_);
v___x_1154_ = lean_box(0);
v_isShared_1155_ = v_isSharedCheck_1250_;
goto v_resetjp_1153_;
}
v_resetjp_1153_:
{
lean_object* v_nH_1156_; lean_object* v___x_1158_; 
v_nH_1156_ = lean_unsigned_to_nat(0u);
if (v_isShared_1155_ == 0)
{
v___x_1158_ = v___x_1154_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v_fst_1151_);
lean_ctor_set(v_reuseFailAlloc_1249_, 1, v_snd_1152_);
v___x_1158_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
lean_object* v___x_1160_; 
if (v_isShared_1150_ == 0)
{
lean_ctor_set(v___x_1149_, 1, v___x_1158_);
v___x_1160_ = v___x_1149_;
goto v_reusejp_1159_;
}
else
{
lean_object* v_reuseFailAlloc_1248_; 
v_reuseFailAlloc_1248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1248_, 0, v_fst_1147_);
lean_ctor_set(v_reuseFailAlloc_1248_, 1, v___x_1158_);
v___x_1160_ = v_reuseFailAlloc_1248_;
goto v_reusejp_1159_;
}
v_reusejp_1159_:
{
lean_object* v___x_1162_; 
if (v_isShared_1146_ == 0)
{
lean_ctor_set(v___x_1145_, 1, v___x_1160_);
v___x_1162_ = v___x_1145_;
goto v_reusejp_1161_;
}
else
{
lean_object* v_reuseFailAlloc_1247_; 
v_reuseFailAlloc_1247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1247_, 0, v_fst_1143_);
lean_ctor_set(v_reuseFailAlloc_1247_, 1, v___x_1160_);
v___x_1162_ = v_reuseFailAlloc_1247_;
goto v_reusejp_1161_;
}
v_reusejp_1161_:
{
lean_object* v___x_1164_; 
if (v_isShared_1142_ == 0)
{
lean_ctor_set(v___x_1141_, 1, v___x_1162_);
v___x_1164_ = v___x_1141_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1246_; 
v_reuseFailAlloc_1246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1246_, 0, v_fst_1139_);
lean_ctor_set(v_reuseFailAlloc_1246_, 1, v___x_1162_);
v___x_1164_ = v_reuseFailAlloc_1246_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
lean_object* v___x_1166_; 
if (v_isShared_1138_ == 0)
{
lean_ctor_set(v___x_1137_, 1, v___x_1164_);
v___x_1166_ = v___x_1137_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1245_; 
v_reuseFailAlloc_1245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1245_, 0, v_fst_1135_);
lean_ctor_set(v_reuseFailAlloc_1245_, 1, v___x_1164_);
v___x_1166_ = v_reuseFailAlloc_1245_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
lean_object* v___x_1168_; 
if (v_isShared_1134_ == 0)
{
lean_ctor_set(v___x_1133_, 1, v___x_1166_);
v___x_1168_ = v___x_1133_;
goto v_reusejp_1167_;
}
else
{
lean_object* v_reuseFailAlloc_1244_; 
v_reuseFailAlloc_1244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1244_, 0, v_fst_1131_);
lean_ctor_set(v_reuseFailAlloc_1244_, 1, v___x_1166_);
v___x_1168_ = v_reuseFailAlloc_1244_;
goto v_reusejp_1167_;
}
v_reusejp_1167_:
{
lean_object* v___x_1170_; 
if (v_isShared_1130_ == 0)
{
lean_ctor_set(v___x_1129_, 1, v___x_1168_);
v___x_1170_ = v___x_1129_;
goto v_reusejp_1169_;
}
else
{
lean_object* v_reuseFailAlloc_1243_; 
v_reuseFailAlloc_1243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1243_, 0, v_fst_1127_);
lean_ctor_set(v_reuseFailAlloc_1243_, 1, v___x_1168_);
v___x_1170_ = v_reuseFailAlloc_1243_;
goto v_reusejp_1169_;
}
v_reusejp_1169_:
{
lean_object* v___x_1171_; lean_object* v_snd_1172_; lean_object* v_snd_1173_; lean_object* v_snd_1174_; lean_object* v_snd_1175_; lean_object* v_snd_1176_; lean_object* v_snd_1177_; lean_object* v_fst_1178_; lean_object* v___x_1180_; uint8_t v_isShared_1181_; uint8_t v_isSharedCheck_1241_; 
v___x_1171_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12___redArg(v_a_1106_, v_a_1107_, v_a_1108_, v_i_1117_, v_F_1109_, v_P_1110_, v___x_1111_, v_n_1112_, v___x_1113_, v___x_1114_, v___x_1170_, v_nH_1156_);
v_snd_1172_ = lean_ctor_get(v___x_1171_, 1);
lean_inc(v_snd_1172_);
v_snd_1173_ = lean_ctor_get(v_snd_1172_, 1);
lean_inc(v_snd_1173_);
v_snd_1174_ = lean_ctor_get(v_snd_1173_, 1);
lean_inc(v_snd_1174_);
v_snd_1175_ = lean_ctor_get(v_snd_1174_, 1);
lean_inc(v_snd_1175_);
v_snd_1176_ = lean_ctor_get(v_snd_1175_, 1);
lean_inc(v_snd_1176_);
v_snd_1177_ = lean_ctor_get(v_snd_1176_, 1);
lean_inc(v_snd_1177_);
v_fst_1178_ = lean_ctor_get(v___x_1171_, 0);
v_isSharedCheck_1241_ = !lean_is_exclusive(v___x_1171_);
if (v_isSharedCheck_1241_ == 0)
{
lean_object* v_unused_1242_; 
v_unused_1242_ = lean_ctor_get(v___x_1171_, 1);
lean_dec(v_unused_1242_);
v___x_1180_ = v___x_1171_;
v_isShared_1181_ = v_isSharedCheck_1241_;
goto v_resetjp_1179_;
}
else
{
lean_inc(v_fst_1178_);
lean_dec(v___x_1171_);
v___x_1180_ = lean_box(0);
v_isShared_1181_ = v_isSharedCheck_1241_;
goto v_resetjp_1179_;
}
v_resetjp_1179_:
{
lean_object* v_fst_1182_; lean_object* v___x_1184_; uint8_t v_isShared_1185_; uint8_t v_isSharedCheck_1239_; 
v_fst_1182_ = lean_ctor_get(v_snd_1172_, 0);
v_isSharedCheck_1239_ = !lean_is_exclusive(v_snd_1172_);
if (v_isSharedCheck_1239_ == 0)
{
lean_object* v_unused_1240_; 
v_unused_1240_ = lean_ctor_get(v_snd_1172_, 1);
lean_dec(v_unused_1240_);
v___x_1184_ = v_snd_1172_;
v_isShared_1185_ = v_isSharedCheck_1239_;
goto v_resetjp_1183_;
}
else
{
lean_inc(v_fst_1182_);
lean_dec(v_snd_1172_);
v___x_1184_ = lean_box(0);
v_isShared_1185_ = v_isSharedCheck_1239_;
goto v_resetjp_1183_;
}
v_resetjp_1183_:
{
lean_object* v_fst_1186_; lean_object* v___x_1188_; uint8_t v_isShared_1189_; uint8_t v_isSharedCheck_1237_; 
v_fst_1186_ = lean_ctor_get(v_snd_1173_, 0);
v_isSharedCheck_1237_ = !lean_is_exclusive(v_snd_1173_);
if (v_isSharedCheck_1237_ == 0)
{
lean_object* v_unused_1238_; 
v_unused_1238_ = lean_ctor_get(v_snd_1173_, 1);
lean_dec(v_unused_1238_);
v___x_1188_ = v_snd_1173_;
v_isShared_1189_ = v_isSharedCheck_1237_;
goto v_resetjp_1187_;
}
else
{
lean_inc(v_fst_1186_);
lean_dec(v_snd_1173_);
v___x_1188_ = lean_box(0);
v_isShared_1189_ = v_isSharedCheck_1237_;
goto v_resetjp_1187_;
}
v_resetjp_1187_:
{
lean_object* v_fst_1190_; lean_object* v___x_1192_; uint8_t v_isShared_1193_; uint8_t v_isSharedCheck_1235_; 
v_fst_1190_ = lean_ctor_get(v_snd_1174_, 0);
v_isSharedCheck_1235_ = !lean_is_exclusive(v_snd_1174_);
if (v_isSharedCheck_1235_ == 0)
{
lean_object* v_unused_1236_; 
v_unused_1236_ = lean_ctor_get(v_snd_1174_, 1);
lean_dec(v_unused_1236_);
v___x_1192_ = v_snd_1174_;
v_isShared_1193_ = v_isSharedCheck_1235_;
goto v_resetjp_1191_;
}
else
{
lean_inc(v_fst_1190_);
lean_dec(v_snd_1174_);
v___x_1192_ = lean_box(0);
v_isShared_1193_ = v_isSharedCheck_1235_;
goto v_resetjp_1191_;
}
v_resetjp_1191_:
{
lean_object* v_fst_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1233_; 
v_fst_1194_ = lean_ctor_get(v_snd_1175_, 0);
v_isSharedCheck_1233_ = !lean_is_exclusive(v_snd_1175_);
if (v_isSharedCheck_1233_ == 0)
{
lean_object* v_unused_1234_; 
v_unused_1234_ = lean_ctor_get(v_snd_1175_, 1);
lean_dec(v_unused_1234_);
v___x_1196_ = v_snd_1175_;
v_isShared_1197_ = v_isSharedCheck_1233_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_fst_1194_);
lean_dec(v_snd_1175_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1233_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v_fst_1198_; lean_object* v___x_1200_; uint8_t v_isShared_1201_; uint8_t v_isSharedCheck_1231_; 
v_fst_1198_ = lean_ctor_get(v_snd_1176_, 0);
v_isSharedCheck_1231_ = !lean_is_exclusive(v_snd_1176_);
if (v_isSharedCheck_1231_ == 0)
{
lean_object* v_unused_1232_; 
v_unused_1232_ = lean_ctor_get(v_snd_1176_, 1);
lean_dec(v_unused_1232_);
v___x_1200_ = v_snd_1176_;
v_isShared_1201_ = v_isSharedCheck_1231_;
goto v_resetjp_1199_;
}
else
{
lean_inc(v_fst_1198_);
lean_dec(v_snd_1176_);
v___x_1200_ = lean_box(0);
v_isShared_1201_ = v_isSharedCheck_1231_;
goto v_resetjp_1199_;
}
v_resetjp_1199_:
{
lean_object* v_fst_1202_; lean_object* v_snd_1203_; lean_object* v___x_1205_; uint8_t v_isShared_1206_; uint8_t v_isSharedCheck_1230_; 
v_fst_1202_ = lean_ctor_get(v_snd_1177_, 0);
v_snd_1203_ = lean_ctor_get(v_snd_1177_, 1);
v_isSharedCheck_1230_ = !lean_is_exclusive(v_snd_1177_);
if (v_isSharedCheck_1230_ == 0)
{
v___x_1205_ = v_snd_1177_;
v_isShared_1206_ = v_isSharedCheck_1230_;
goto v_resetjp_1204_;
}
else
{
lean_inc(v_snd_1203_);
lean_inc(v_fst_1202_);
lean_dec(v_snd_1177_);
v___x_1205_ = lean_box(0);
v_isShared_1206_ = v_isSharedCheck_1230_;
goto v_resetjp_1204_;
}
v_resetjp_1204_:
{
lean_object* v___x_1208_; 
if (v_isShared_1206_ == 0)
{
v___x_1208_ = v___x_1205_;
goto v_reusejp_1207_;
}
else
{
lean_object* v_reuseFailAlloc_1229_; 
v_reuseFailAlloc_1229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1229_, 0, v_fst_1202_);
lean_ctor_set(v_reuseFailAlloc_1229_, 1, v_snd_1203_);
v___x_1208_ = v_reuseFailAlloc_1229_;
goto v_reusejp_1207_;
}
v_reusejp_1207_:
{
lean_object* v___x_1210_; 
if (v_isShared_1201_ == 0)
{
lean_ctor_set(v___x_1200_, 1, v___x_1208_);
v___x_1210_ = v___x_1200_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1228_; 
v_reuseFailAlloc_1228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1228_, 0, v_fst_1198_);
lean_ctor_set(v_reuseFailAlloc_1228_, 1, v___x_1208_);
v___x_1210_ = v_reuseFailAlloc_1228_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
lean_object* v___x_1212_; 
if (v_isShared_1197_ == 0)
{
lean_ctor_set(v___x_1196_, 1, v___x_1210_);
v___x_1212_ = v___x_1196_;
goto v_reusejp_1211_;
}
else
{
lean_object* v_reuseFailAlloc_1227_; 
v_reuseFailAlloc_1227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1227_, 0, v_fst_1194_);
lean_ctor_set(v_reuseFailAlloc_1227_, 1, v___x_1210_);
v___x_1212_ = v_reuseFailAlloc_1227_;
goto v_reusejp_1211_;
}
v_reusejp_1211_:
{
lean_object* v___x_1214_; 
if (v_isShared_1193_ == 0)
{
lean_ctor_set(v___x_1192_, 1, v___x_1212_);
v___x_1214_ = v___x_1192_;
goto v_reusejp_1213_;
}
else
{
lean_object* v_reuseFailAlloc_1226_; 
v_reuseFailAlloc_1226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1226_, 0, v_fst_1190_);
lean_ctor_set(v_reuseFailAlloc_1226_, 1, v___x_1212_);
v___x_1214_ = v_reuseFailAlloc_1226_;
goto v_reusejp_1213_;
}
v_reusejp_1213_:
{
lean_object* v___x_1216_; 
if (v_isShared_1189_ == 0)
{
lean_ctor_set(v___x_1188_, 1, v___x_1214_);
v___x_1216_ = v___x_1188_;
goto v_reusejp_1215_;
}
else
{
lean_object* v_reuseFailAlloc_1225_; 
v_reuseFailAlloc_1225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1225_, 0, v_fst_1186_);
lean_ctor_set(v_reuseFailAlloc_1225_, 1, v___x_1214_);
v___x_1216_ = v_reuseFailAlloc_1225_;
goto v_reusejp_1215_;
}
v_reusejp_1215_:
{
lean_object* v___x_1218_; 
if (v_isShared_1185_ == 0)
{
lean_ctor_set(v___x_1184_, 1, v___x_1216_);
v___x_1218_ = v___x_1184_;
goto v_reusejp_1217_;
}
else
{
lean_object* v_reuseFailAlloc_1224_; 
v_reuseFailAlloc_1224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1224_, 0, v_fst_1182_);
lean_ctor_set(v_reuseFailAlloc_1224_, 1, v___x_1216_);
v___x_1218_ = v_reuseFailAlloc_1224_;
goto v_reusejp_1217_;
}
v_reusejp_1217_:
{
lean_object* v___x_1220_; 
if (v_isShared_1181_ == 0)
{
lean_ctor_set(v___x_1180_, 1, v___x_1218_);
v___x_1220_ = v___x_1180_;
goto v_reusejp_1219_;
}
else
{
lean_object* v_reuseFailAlloc_1223_; 
v_reuseFailAlloc_1223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1223_, 0, v_fst_1178_);
lean_ctor_set(v_reuseFailAlloc_1223_, 1, v___x_1218_);
v___x_1220_ = v_reuseFailAlloc_1223_;
goto v_reusejp_1219_;
}
v_reusejp_1219_:
{
lean_object* v___x_1221_; 
v___x_1221_ = lean_nat_add(v_i_1117_, v_step_1119_);
lean_dec(v_i_1117_);
v_b_1116_ = v___x_1220_;
v_i_1117_ = v___x_1221_;
goto _start;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__13___redArg___boxed(lean_object* v_a_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_, lean_object* v_F_1266_, lean_object* v_P_1267_, lean_object* v___x_1268_, lean_object* v_n_1269_, lean_object* v___x_1270_, lean_object* v___x_1271_, lean_object* v_range_1272_, lean_object* v_b_1273_, lean_object* v_i_1274_){
_start:
{
lean_object* v_res_1275_; 
v_res_1275_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__13___redArg(v_a_1263_, v_a_1264_, v_a_1265_, v_F_1266_, v_P_1267_, v___x_1268_, v_n_1269_, v___x_1270_, v___x_1271_, v_range_1272_, v_b_1273_, v_i_1274_);
lean_dec_ref(v_range_1272_);
lean_dec_ref(v___x_1271_);
lean_dec_ref(v___x_1270_);
lean_dec(v_n_1269_);
lean_dec_ref(v___x_1268_);
lean_dec(v_P_1267_);
lean_dec_ref(v_F_1266_);
lean_dec(v_a_1265_);
lean_dec(v_a_1264_);
lean_dec(v_a_1263_);
return v_res_1275_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14_spec__20___redArg(lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_F_1278_, lean_object* v_P_1279_, lean_object* v___x_1280_, lean_object* v_n_1281_, lean_object* v___x_1282_, lean_object* v___x_1283_, lean_object* v_range_1284_, lean_object* v_b_1285_, lean_object* v_i_1286_){
_start:
{
lean_object* v_stop_1287_; lean_object* v_step_1288_; lean_object* v_a_1290_; uint8_t v___x_1293_; 
v_stop_1287_ = lean_ctor_get(v_range_1284_, 1);
v_step_1288_ = lean_ctor_get(v_range_1284_, 2);
v___x_1293_ = lean_nat_dec_lt(v_i_1286_, v_stop_1287_);
if (v___x_1293_ == 0)
{
lean_dec(v_i_1286_);
return v_b_1285_;
}
else
{
lean_object* v_snd_1294_; lean_object* v_snd_1295_; lean_object* v_snd_1296_; lean_object* v_snd_1297_; lean_object* v_snd_1298_; lean_object* v_snd_1299_; lean_object* v_snd_1300_; lean_object* v_fst_1301_; lean_object* v___x_1303_; uint8_t v_isShared_1304_; uint8_t v_isSharedCheck_1469_; 
v_snd_1294_ = lean_ctor_get(v_b_1285_, 1);
lean_inc(v_snd_1294_);
v_snd_1295_ = lean_ctor_get(v_snd_1294_, 1);
lean_inc(v_snd_1295_);
v_snd_1296_ = lean_ctor_get(v_snd_1295_, 1);
lean_inc(v_snd_1296_);
v_snd_1297_ = lean_ctor_get(v_snd_1296_, 1);
lean_inc(v_snd_1297_);
v_snd_1298_ = lean_ctor_get(v_snd_1297_, 1);
lean_inc(v_snd_1298_);
v_snd_1299_ = lean_ctor_get(v_snd_1298_, 1);
lean_inc(v_snd_1299_);
v_snd_1300_ = lean_ctor_get(v_snd_1299_, 1);
lean_inc(v_snd_1300_);
v_fst_1301_ = lean_ctor_get(v_b_1285_, 0);
v_isSharedCheck_1469_ = !lean_is_exclusive(v_b_1285_);
if (v_isSharedCheck_1469_ == 0)
{
lean_object* v_unused_1470_; 
v_unused_1470_ = lean_ctor_get(v_b_1285_, 1);
lean_dec(v_unused_1470_);
v___x_1303_ = v_b_1285_;
v_isShared_1304_ = v_isSharedCheck_1469_;
goto v_resetjp_1302_;
}
else
{
lean_inc(v_fst_1301_);
lean_dec(v_b_1285_);
v___x_1303_ = lean_box(0);
v_isShared_1304_ = v_isSharedCheck_1469_;
goto v_resetjp_1302_;
}
v_resetjp_1302_:
{
lean_object* v_fst_1305_; lean_object* v___x_1307_; uint8_t v_isShared_1308_; uint8_t v_isSharedCheck_1467_; 
v_fst_1305_ = lean_ctor_get(v_snd_1294_, 0);
v_isSharedCheck_1467_ = !lean_is_exclusive(v_snd_1294_);
if (v_isSharedCheck_1467_ == 0)
{
lean_object* v_unused_1468_; 
v_unused_1468_ = lean_ctor_get(v_snd_1294_, 1);
lean_dec(v_unused_1468_);
v___x_1307_ = v_snd_1294_;
v_isShared_1308_ = v_isSharedCheck_1467_;
goto v_resetjp_1306_;
}
else
{
lean_inc(v_fst_1305_);
lean_dec(v_snd_1294_);
v___x_1307_ = lean_box(0);
v_isShared_1308_ = v_isSharedCheck_1467_;
goto v_resetjp_1306_;
}
v_resetjp_1306_:
{
lean_object* v_fst_1309_; lean_object* v___x_1311_; uint8_t v_isShared_1312_; uint8_t v_isSharedCheck_1465_; 
v_fst_1309_ = lean_ctor_get(v_snd_1295_, 0);
v_isSharedCheck_1465_ = !lean_is_exclusive(v_snd_1295_);
if (v_isSharedCheck_1465_ == 0)
{
lean_object* v_unused_1466_; 
v_unused_1466_ = lean_ctor_get(v_snd_1295_, 1);
lean_dec(v_unused_1466_);
v___x_1311_ = v_snd_1295_;
v_isShared_1312_ = v_isSharedCheck_1465_;
goto v_resetjp_1310_;
}
else
{
lean_inc(v_fst_1309_);
lean_dec(v_snd_1295_);
v___x_1311_ = lean_box(0);
v_isShared_1312_ = v_isSharedCheck_1465_;
goto v_resetjp_1310_;
}
v_resetjp_1310_:
{
lean_object* v_fst_1313_; lean_object* v___x_1315_; uint8_t v_isShared_1316_; uint8_t v_isSharedCheck_1463_; 
v_fst_1313_ = lean_ctor_get(v_snd_1296_, 0);
v_isSharedCheck_1463_ = !lean_is_exclusive(v_snd_1296_);
if (v_isSharedCheck_1463_ == 0)
{
lean_object* v_unused_1464_; 
v_unused_1464_ = lean_ctor_get(v_snd_1296_, 1);
lean_dec(v_unused_1464_);
v___x_1315_ = v_snd_1296_;
v_isShared_1316_ = v_isSharedCheck_1463_;
goto v_resetjp_1314_;
}
else
{
lean_inc(v_fst_1313_);
lean_dec(v_snd_1296_);
v___x_1315_ = lean_box(0);
v_isShared_1316_ = v_isSharedCheck_1463_;
goto v_resetjp_1314_;
}
v_resetjp_1314_:
{
lean_object* v_fst_1317_; lean_object* v___x_1319_; uint8_t v_isShared_1320_; uint8_t v_isSharedCheck_1461_; 
v_fst_1317_ = lean_ctor_get(v_snd_1297_, 0);
v_isSharedCheck_1461_ = !lean_is_exclusive(v_snd_1297_);
if (v_isSharedCheck_1461_ == 0)
{
lean_object* v_unused_1462_; 
v_unused_1462_ = lean_ctor_get(v_snd_1297_, 1);
lean_dec(v_unused_1462_);
v___x_1319_ = v_snd_1297_;
v_isShared_1320_ = v_isSharedCheck_1461_;
goto v_resetjp_1318_;
}
else
{
lean_inc(v_fst_1317_);
lean_dec(v_snd_1297_);
v___x_1319_ = lean_box(0);
v_isShared_1320_ = v_isSharedCheck_1461_;
goto v_resetjp_1318_;
}
v_resetjp_1318_:
{
lean_object* v_fst_1321_; lean_object* v___x_1323_; uint8_t v_isShared_1324_; uint8_t v_isSharedCheck_1459_; 
v_fst_1321_ = lean_ctor_get(v_snd_1298_, 0);
v_isSharedCheck_1459_ = !lean_is_exclusive(v_snd_1298_);
if (v_isSharedCheck_1459_ == 0)
{
lean_object* v_unused_1460_; 
v_unused_1460_ = lean_ctor_get(v_snd_1298_, 1);
lean_dec(v_unused_1460_);
v___x_1323_ = v_snd_1298_;
v_isShared_1324_ = v_isSharedCheck_1459_;
goto v_resetjp_1322_;
}
else
{
lean_inc(v_fst_1321_);
lean_dec(v_snd_1298_);
v___x_1323_ = lean_box(0);
v_isShared_1324_ = v_isSharedCheck_1459_;
goto v_resetjp_1322_;
}
v_resetjp_1322_:
{
lean_object* v_fst_1325_; lean_object* v___x_1327_; uint8_t v_isShared_1328_; uint8_t v_isSharedCheck_1457_; 
v_fst_1325_ = lean_ctor_get(v_snd_1299_, 0);
v_isSharedCheck_1457_ = !lean_is_exclusive(v_snd_1299_);
if (v_isSharedCheck_1457_ == 0)
{
lean_object* v_unused_1458_; 
v_unused_1458_ = lean_ctor_get(v_snd_1299_, 1);
lean_dec(v_unused_1458_);
v___x_1327_ = v_snd_1299_;
v_isShared_1328_ = v_isSharedCheck_1457_;
goto v_resetjp_1326_;
}
else
{
lean_inc(v_fst_1325_);
lean_dec(v_snd_1299_);
v___x_1327_ = lean_box(0);
v_isShared_1328_ = v_isSharedCheck_1457_;
goto v_resetjp_1326_;
}
v_resetjp_1326_:
{
lean_object* v_fst_1329_; lean_object* v_snd_1330_; lean_object* v___x_1332_; uint8_t v_isShared_1333_; uint8_t v_isSharedCheck_1456_; 
v_fst_1329_ = lean_ctor_get(v_snd_1300_, 0);
v_snd_1330_ = lean_ctor_get(v_snd_1300_, 1);
v_isSharedCheck_1456_ = !lean_is_exclusive(v_snd_1300_);
if (v_isSharedCheck_1456_ == 0)
{
v___x_1332_ = v_snd_1300_;
v_isShared_1333_ = v_isSharedCheck_1456_;
goto v_resetjp_1331_;
}
else
{
lean_inc(v_snd_1330_);
lean_inc(v_fst_1329_);
lean_dec(v_snd_1300_);
v___x_1332_ = lean_box(0);
v_isShared_1333_ = v_isSharedCheck_1456_;
goto v_resetjp_1331_;
}
v_resetjp_1331_:
{
uint8_t v___x_1334_; 
v___x_1334_ = l_G2Num_StripS_admB(v_a_1276_, v_a_1277_, v_i_1286_);
if (v___x_1334_ == 0)
{
lean_object* v___x_1336_; 
if (v_isShared_1333_ == 0)
{
v___x_1336_ = v___x_1332_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1358_; 
v_reuseFailAlloc_1358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1358_, 0, v_fst_1329_);
lean_ctor_set(v_reuseFailAlloc_1358_, 1, v_snd_1330_);
v___x_1336_ = v_reuseFailAlloc_1358_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
lean_object* v___x_1338_; 
if (v_isShared_1328_ == 0)
{
lean_ctor_set(v___x_1327_, 1, v___x_1336_);
v___x_1338_ = v___x_1327_;
goto v_reusejp_1337_;
}
else
{
lean_object* v_reuseFailAlloc_1357_; 
v_reuseFailAlloc_1357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1357_, 0, v_fst_1325_);
lean_ctor_set(v_reuseFailAlloc_1357_, 1, v___x_1336_);
v___x_1338_ = v_reuseFailAlloc_1357_;
goto v_reusejp_1337_;
}
v_reusejp_1337_:
{
lean_object* v___x_1340_; 
if (v_isShared_1324_ == 0)
{
lean_ctor_set(v___x_1323_, 1, v___x_1338_);
v___x_1340_ = v___x_1323_;
goto v_reusejp_1339_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v_fst_1321_);
lean_ctor_set(v_reuseFailAlloc_1356_, 1, v___x_1338_);
v___x_1340_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1339_;
}
v_reusejp_1339_:
{
lean_object* v___x_1342_; 
if (v_isShared_1320_ == 0)
{
lean_ctor_set(v___x_1319_, 1, v___x_1340_);
v___x_1342_ = v___x_1319_;
goto v_reusejp_1341_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v_fst_1317_);
lean_ctor_set(v_reuseFailAlloc_1355_, 1, v___x_1340_);
v___x_1342_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1341_;
}
v_reusejp_1341_:
{
lean_object* v___x_1344_; 
if (v_isShared_1316_ == 0)
{
lean_ctor_set(v___x_1315_, 1, v___x_1342_);
v___x_1344_ = v___x_1315_;
goto v_reusejp_1343_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v_fst_1313_);
lean_ctor_set(v_reuseFailAlloc_1354_, 1, v___x_1342_);
v___x_1344_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1343_;
}
v_reusejp_1343_:
{
lean_object* v___x_1346_; 
if (v_isShared_1312_ == 0)
{
lean_ctor_set(v___x_1311_, 1, v___x_1344_);
v___x_1346_ = v___x_1311_;
goto v_reusejp_1345_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v_fst_1309_);
lean_ctor_set(v_reuseFailAlloc_1353_, 1, v___x_1344_);
v___x_1346_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1345_;
}
v_reusejp_1345_:
{
lean_object* v___x_1348_; 
if (v_isShared_1308_ == 0)
{
lean_ctor_set(v___x_1307_, 1, v___x_1346_);
v___x_1348_ = v___x_1307_;
goto v_reusejp_1347_;
}
else
{
lean_object* v_reuseFailAlloc_1352_; 
v_reuseFailAlloc_1352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1352_, 0, v_fst_1305_);
lean_ctor_set(v_reuseFailAlloc_1352_, 1, v___x_1346_);
v___x_1348_ = v_reuseFailAlloc_1352_;
goto v_reusejp_1347_;
}
v_reusejp_1347_:
{
lean_object* v___x_1350_; 
if (v_isShared_1304_ == 0)
{
lean_ctor_set(v___x_1303_, 1, v___x_1348_);
v___x_1350_ = v___x_1303_;
goto v_reusejp_1349_;
}
else
{
lean_object* v_reuseFailAlloc_1351_; 
v_reuseFailAlloc_1351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1351_, 0, v_fst_1301_);
lean_ctor_set(v_reuseFailAlloc_1351_, 1, v___x_1348_);
v___x_1350_ = v_reuseFailAlloc_1351_;
goto v_reusejp_1349_;
}
v_reusejp_1349_:
{
v_a_1290_ = v___x_1350_;
goto v___jp_1289_;
}
}
}
}
}
}
}
}
}
else
{
lean_object* v_nH_1359_; lean_object* v___x_1361_; 
v_nH_1359_ = lean_unsigned_to_nat(0u);
if (v_isShared_1333_ == 0)
{
v___x_1361_ = v___x_1332_;
goto v_reusejp_1360_;
}
else
{
lean_object* v_reuseFailAlloc_1455_; 
v_reuseFailAlloc_1455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1455_, 0, v_fst_1329_);
lean_ctor_set(v_reuseFailAlloc_1455_, 1, v_snd_1330_);
v___x_1361_ = v_reuseFailAlloc_1455_;
goto v_reusejp_1360_;
}
v_reusejp_1360_:
{
lean_object* v___x_1363_; 
if (v_isShared_1328_ == 0)
{
lean_ctor_set(v___x_1327_, 1, v___x_1361_);
v___x_1363_ = v___x_1327_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1454_; 
v_reuseFailAlloc_1454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1454_, 0, v_fst_1325_);
lean_ctor_set(v_reuseFailAlloc_1454_, 1, v___x_1361_);
v___x_1363_ = v_reuseFailAlloc_1454_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
lean_object* v___x_1365_; 
if (v_isShared_1324_ == 0)
{
lean_ctor_set(v___x_1323_, 1, v___x_1363_);
v___x_1365_ = v___x_1323_;
goto v_reusejp_1364_;
}
else
{
lean_object* v_reuseFailAlloc_1453_; 
v_reuseFailAlloc_1453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1453_, 0, v_fst_1321_);
lean_ctor_set(v_reuseFailAlloc_1453_, 1, v___x_1363_);
v___x_1365_ = v_reuseFailAlloc_1453_;
goto v_reusejp_1364_;
}
v_reusejp_1364_:
{
lean_object* v___x_1367_; 
if (v_isShared_1320_ == 0)
{
lean_ctor_set(v___x_1319_, 1, v___x_1365_);
v___x_1367_ = v___x_1319_;
goto v_reusejp_1366_;
}
else
{
lean_object* v_reuseFailAlloc_1452_; 
v_reuseFailAlloc_1452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1452_, 0, v_fst_1317_);
lean_ctor_set(v_reuseFailAlloc_1452_, 1, v___x_1365_);
v___x_1367_ = v_reuseFailAlloc_1452_;
goto v_reusejp_1366_;
}
v_reusejp_1366_:
{
lean_object* v___x_1369_; 
if (v_isShared_1316_ == 0)
{
lean_ctor_set(v___x_1315_, 1, v___x_1367_);
lean_ctor_set(v___x_1315_, 0, v_fst_1309_);
v___x_1369_ = v___x_1315_;
goto v_reusejp_1368_;
}
else
{
lean_object* v_reuseFailAlloc_1451_; 
v_reuseFailAlloc_1451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1451_, 0, v_fst_1309_);
lean_ctor_set(v_reuseFailAlloc_1451_, 1, v___x_1367_);
v___x_1369_ = v_reuseFailAlloc_1451_;
goto v_reusejp_1368_;
}
v_reusejp_1368_:
{
lean_object* v___x_1371_; 
if (v_isShared_1312_ == 0)
{
lean_ctor_set(v___x_1311_, 1, v___x_1369_);
lean_ctor_set(v___x_1311_, 0, v_fst_1305_);
v___x_1371_ = v___x_1311_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1450_; 
v_reuseFailAlloc_1450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1450_, 0, v_fst_1305_);
lean_ctor_set(v_reuseFailAlloc_1450_, 1, v___x_1369_);
v___x_1371_ = v_reuseFailAlloc_1450_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
lean_object* v___x_1373_; 
if (v_isShared_1308_ == 0)
{
lean_ctor_set(v___x_1307_, 1, v___x_1371_);
lean_ctor_set(v___x_1307_, 0, v_fst_1301_);
v___x_1373_ = v___x_1307_;
goto v_reusejp_1372_;
}
else
{
lean_object* v_reuseFailAlloc_1449_; 
v_reuseFailAlloc_1449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1449_, 0, v_fst_1301_);
lean_ctor_set(v_reuseFailAlloc_1449_, 1, v___x_1371_);
v___x_1373_ = v_reuseFailAlloc_1449_;
goto v_reusejp_1372_;
}
v_reusejp_1372_:
{
lean_object* v___x_1374_; lean_object* v_snd_1375_; lean_object* v_snd_1376_; lean_object* v_snd_1377_; lean_object* v_snd_1378_; lean_object* v_snd_1379_; lean_object* v_snd_1380_; lean_object* v_fst_1381_; lean_object* v___x_1383_; uint8_t v_isShared_1384_; uint8_t v_isSharedCheck_1447_; 
v___x_1374_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__13___redArg(v_a_1277_, v_a_1276_, v_i_1286_, v_F_1278_, v_P_1279_, v___x_1280_, v_n_1281_, v___x_1282_, v___x_1283_, v___x_1283_, v___x_1373_, v_nH_1359_);
v_snd_1375_ = lean_ctor_get(v___x_1374_, 1);
lean_inc(v_snd_1375_);
v_snd_1376_ = lean_ctor_get(v_snd_1375_, 1);
lean_inc(v_snd_1376_);
v_snd_1377_ = lean_ctor_get(v_snd_1376_, 1);
lean_inc(v_snd_1377_);
v_snd_1378_ = lean_ctor_get(v_snd_1377_, 1);
lean_inc(v_snd_1378_);
v_snd_1379_ = lean_ctor_get(v_snd_1378_, 1);
lean_inc(v_snd_1379_);
v_snd_1380_ = lean_ctor_get(v_snd_1379_, 1);
lean_inc(v_snd_1380_);
v_fst_1381_ = lean_ctor_get(v___x_1374_, 0);
v_isSharedCheck_1447_ = !lean_is_exclusive(v___x_1374_);
if (v_isSharedCheck_1447_ == 0)
{
lean_object* v_unused_1448_; 
v_unused_1448_ = lean_ctor_get(v___x_1374_, 1);
lean_dec(v_unused_1448_);
v___x_1383_ = v___x_1374_;
v_isShared_1384_ = v_isSharedCheck_1447_;
goto v_resetjp_1382_;
}
else
{
lean_inc(v_fst_1381_);
lean_dec(v___x_1374_);
v___x_1383_ = lean_box(0);
v_isShared_1384_ = v_isSharedCheck_1447_;
goto v_resetjp_1382_;
}
v_resetjp_1382_:
{
lean_object* v_fst_1385_; lean_object* v___x_1387_; uint8_t v_isShared_1388_; uint8_t v_isSharedCheck_1445_; 
v_fst_1385_ = lean_ctor_get(v_snd_1375_, 0);
v_isSharedCheck_1445_ = !lean_is_exclusive(v_snd_1375_);
if (v_isSharedCheck_1445_ == 0)
{
lean_object* v_unused_1446_; 
v_unused_1446_ = lean_ctor_get(v_snd_1375_, 1);
lean_dec(v_unused_1446_);
v___x_1387_ = v_snd_1375_;
v_isShared_1388_ = v_isSharedCheck_1445_;
goto v_resetjp_1386_;
}
else
{
lean_inc(v_fst_1385_);
lean_dec(v_snd_1375_);
v___x_1387_ = lean_box(0);
v_isShared_1388_ = v_isSharedCheck_1445_;
goto v_resetjp_1386_;
}
v_resetjp_1386_:
{
lean_object* v_fst_1389_; lean_object* v___x_1391_; uint8_t v_isShared_1392_; uint8_t v_isSharedCheck_1443_; 
v_fst_1389_ = lean_ctor_get(v_snd_1376_, 0);
v_isSharedCheck_1443_ = !lean_is_exclusive(v_snd_1376_);
if (v_isSharedCheck_1443_ == 0)
{
lean_object* v_unused_1444_; 
v_unused_1444_ = lean_ctor_get(v_snd_1376_, 1);
lean_dec(v_unused_1444_);
v___x_1391_ = v_snd_1376_;
v_isShared_1392_ = v_isSharedCheck_1443_;
goto v_resetjp_1390_;
}
else
{
lean_inc(v_fst_1389_);
lean_dec(v_snd_1376_);
v___x_1391_ = lean_box(0);
v_isShared_1392_ = v_isSharedCheck_1443_;
goto v_resetjp_1390_;
}
v_resetjp_1390_:
{
lean_object* v_fst_1393_; lean_object* v___x_1395_; uint8_t v_isShared_1396_; uint8_t v_isSharedCheck_1441_; 
v_fst_1393_ = lean_ctor_get(v_snd_1377_, 0);
v_isSharedCheck_1441_ = !lean_is_exclusive(v_snd_1377_);
if (v_isSharedCheck_1441_ == 0)
{
lean_object* v_unused_1442_; 
v_unused_1442_ = lean_ctor_get(v_snd_1377_, 1);
lean_dec(v_unused_1442_);
v___x_1395_ = v_snd_1377_;
v_isShared_1396_ = v_isSharedCheck_1441_;
goto v_resetjp_1394_;
}
else
{
lean_inc(v_fst_1393_);
lean_dec(v_snd_1377_);
v___x_1395_ = lean_box(0);
v_isShared_1396_ = v_isSharedCheck_1441_;
goto v_resetjp_1394_;
}
v_resetjp_1394_:
{
lean_object* v_fst_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1439_; 
v_fst_1397_ = lean_ctor_get(v_snd_1378_, 0);
v_isSharedCheck_1439_ = !lean_is_exclusive(v_snd_1378_);
if (v_isSharedCheck_1439_ == 0)
{
lean_object* v_unused_1440_; 
v_unused_1440_ = lean_ctor_get(v_snd_1378_, 1);
lean_dec(v_unused_1440_);
v___x_1399_ = v_snd_1378_;
v_isShared_1400_ = v_isSharedCheck_1439_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_fst_1397_);
lean_dec(v_snd_1378_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1439_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v_fst_1401_; lean_object* v___x_1403_; uint8_t v_isShared_1404_; uint8_t v_isSharedCheck_1437_; 
v_fst_1401_ = lean_ctor_get(v_snd_1379_, 0);
v_isSharedCheck_1437_ = !lean_is_exclusive(v_snd_1379_);
if (v_isSharedCheck_1437_ == 0)
{
lean_object* v_unused_1438_; 
v_unused_1438_ = lean_ctor_get(v_snd_1379_, 1);
lean_dec(v_unused_1438_);
v___x_1403_ = v_snd_1379_;
v_isShared_1404_ = v_isSharedCheck_1437_;
goto v_resetjp_1402_;
}
else
{
lean_inc(v_fst_1401_);
lean_dec(v_snd_1379_);
v___x_1403_ = lean_box(0);
v_isShared_1404_ = v_isSharedCheck_1437_;
goto v_resetjp_1402_;
}
v_resetjp_1402_:
{
lean_object* v_fst_1405_; lean_object* v_snd_1406_; lean_object* v___x_1408_; uint8_t v_isShared_1409_; uint8_t v_isSharedCheck_1436_; 
v_fst_1405_ = lean_ctor_get(v_snd_1380_, 0);
v_snd_1406_ = lean_ctor_get(v_snd_1380_, 1);
v_isSharedCheck_1436_ = !lean_is_exclusive(v_snd_1380_);
if (v_isSharedCheck_1436_ == 0)
{
v___x_1408_ = v_snd_1380_;
v_isShared_1409_ = v_isSharedCheck_1436_;
goto v_resetjp_1407_;
}
else
{
lean_inc(v_snd_1406_);
lean_inc(v_fst_1405_);
lean_dec(v_snd_1380_);
v___x_1408_ = lean_box(0);
v_isShared_1409_ = v_isSharedCheck_1436_;
goto v_resetjp_1407_;
}
v_resetjp_1407_:
{
lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1413_; 
v___x_1410_ = lean_array_get_size(v_fst_1393_);
v___x_1411_ = lean_array_push(v_fst_1313_, v___x_1410_);
if (v_isShared_1409_ == 0)
{
v___x_1413_ = v___x_1408_;
goto v_reusejp_1412_;
}
else
{
lean_object* v_reuseFailAlloc_1435_; 
v_reuseFailAlloc_1435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1435_, 0, v_fst_1405_);
lean_ctor_set(v_reuseFailAlloc_1435_, 1, v_snd_1406_);
v___x_1413_ = v_reuseFailAlloc_1435_;
goto v_reusejp_1412_;
}
v_reusejp_1412_:
{
lean_object* v___x_1415_; 
if (v_isShared_1404_ == 0)
{
lean_ctor_set(v___x_1403_, 1, v___x_1413_);
v___x_1415_ = v___x_1403_;
goto v_reusejp_1414_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v_fst_1401_);
lean_ctor_set(v_reuseFailAlloc_1434_, 1, v___x_1413_);
v___x_1415_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1414_;
}
v_reusejp_1414_:
{
lean_object* v___x_1417_; 
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 1, v___x_1415_);
v___x_1417_ = v___x_1399_;
goto v_reusejp_1416_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v_fst_1397_);
lean_ctor_set(v_reuseFailAlloc_1433_, 1, v___x_1415_);
v___x_1417_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1416_;
}
v_reusejp_1416_:
{
lean_object* v___x_1419_; 
if (v_isShared_1396_ == 0)
{
lean_ctor_set(v___x_1395_, 1, v___x_1417_);
v___x_1419_ = v___x_1395_;
goto v_reusejp_1418_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v_fst_1393_);
lean_ctor_set(v_reuseFailAlloc_1432_, 1, v___x_1417_);
v___x_1419_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1418_;
}
v_reusejp_1418_:
{
lean_object* v___x_1421_; 
if (v_isShared_1392_ == 0)
{
lean_ctor_set(v___x_1391_, 1, v___x_1419_);
lean_ctor_set(v___x_1391_, 0, v___x_1411_);
v___x_1421_ = v___x_1391_;
goto v_reusejp_1420_;
}
else
{
lean_object* v_reuseFailAlloc_1431_; 
v_reuseFailAlloc_1431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1431_, 0, v___x_1411_);
lean_ctor_set(v_reuseFailAlloc_1431_, 1, v___x_1419_);
v___x_1421_ = v_reuseFailAlloc_1431_;
goto v_reusejp_1420_;
}
v_reusejp_1420_:
{
lean_object* v___x_1423_; 
if (v_isShared_1388_ == 0)
{
lean_ctor_set(v___x_1387_, 1, v___x_1421_);
lean_ctor_set(v___x_1387_, 0, v_fst_1389_);
v___x_1423_ = v___x_1387_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1430_; 
v_reuseFailAlloc_1430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1430_, 0, v_fst_1389_);
lean_ctor_set(v_reuseFailAlloc_1430_, 1, v___x_1421_);
v___x_1423_ = v_reuseFailAlloc_1430_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
lean_object* v___x_1425_; 
if (v_isShared_1384_ == 0)
{
lean_ctor_set(v___x_1383_, 1, v___x_1423_);
lean_ctor_set(v___x_1383_, 0, v_fst_1385_);
v___x_1425_ = v___x_1383_;
goto v_reusejp_1424_;
}
else
{
lean_object* v_reuseFailAlloc_1429_; 
v_reuseFailAlloc_1429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1429_, 0, v_fst_1385_);
lean_ctor_set(v_reuseFailAlloc_1429_, 1, v___x_1423_);
v___x_1425_ = v_reuseFailAlloc_1429_;
goto v_reusejp_1424_;
}
v_reusejp_1424_:
{
lean_object* v___x_1427_; 
if (v_isShared_1304_ == 0)
{
lean_ctor_set(v___x_1303_, 1, v___x_1425_);
lean_ctor_set(v___x_1303_, 0, v_fst_1381_);
v___x_1427_ = v___x_1303_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1428_; 
v_reuseFailAlloc_1428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1428_, 0, v_fst_1381_);
lean_ctor_set(v_reuseFailAlloc_1428_, 1, v___x_1425_);
v___x_1427_ = v_reuseFailAlloc_1428_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
v_a_1290_ = v___x_1427_;
goto v___jp_1289_;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
v___jp_1289_:
{
lean_object* v___x_1291_; 
v___x_1291_ = lean_nat_add(v_i_1286_, v_step_1288_);
lean_dec(v_i_1286_);
v_b_1285_ = v_a_1290_;
v_i_1286_ = v___x_1291_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14_spec__20___redArg___boxed(lean_object* v_a_1471_, lean_object* v_a_1472_, lean_object* v_F_1473_, lean_object* v_P_1474_, lean_object* v___x_1475_, lean_object* v_n_1476_, lean_object* v___x_1477_, lean_object* v___x_1478_, lean_object* v_range_1479_, lean_object* v_b_1480_, lean_object* v_i_1481_){
_start:
{
lean_object* v_res_1482_; 
v_res_1482_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14_spec__20___redArg(v_a_1471_, v_a_1472_, v_F_1473_, v_P_1474_, v___x_1475_, v_n_1476_, v___x_1477_, v___x_1478_, v_range_1479_, v_b_1480_, v_i_1481_);
lean_dec_ref(v_range_1479_);
lean_dec_ref(v___x_1478_);
lean_dec_ref(v___x_1477_);
lean_dec(v_n_1476_);
lean_dec_ref(v___x_1475_);
lean_dec(v_P_1474_);
lean_dec_ref(v_F_1473_);
lean_dec(v_a_1472_);
lean_dec(v_a_1471_);
return v_res_1482_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14___redArg(lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_F_1485_, lean_object* v_P_1486_, lean_object* v___x_1487_, lean_object* v_n_1488_, lean_object* v___x_1489_, lean_object* v___x_1490_, lean_object* v_range_1491_, lean_object* v_b_1492_, lean_object* v_i_1493_){
_start:
{
lean_object* v_stop_1494_; lean_object* v_step_1495_; lean_object* v_a_1497_; uint8_t v___x_1500_; 
v_stop_1494_ = lean_ctor_get(v_range_1491_, 1);
v_step_1495_ = lean_ctor_get(v_range_1491_, 2);
v___x_1500_ = lean_nat_dec_lt(v_i_1493_, v_stop_1494_);
if (v___x_1500_ == 0)
{
return v_b_1492_;
}
else
{
lean_object* v_snd_1501_; lean_object* v_snd_1502_; lean_object* v_snd_1503_; lean_object* v_snd_1504_; lean_object* v_snd_1505_; lean_object* v_snd_1506_; lean_object* v_snd_1507_; lean_object* v_fst_1508_; lean_object* v___x_1510_; uint8_t v_isShared_1511_; uint8_t v_isSharedCheck_1676_; 
v_snd_1501_ = lean_ctor_get(v_b_1492_, 1);
lean_inc(v_snd_1501_);
v_snd_1502_ = lean_ctor_get(v_snd_1501_, 1);
lean_inc(v_snd_1502_);
v_snd_1503_ = lean_ctor_get(v_snd_1502_, 1);
lean_inc(v_snd_1503_);
v_snd_1504_ = lean_ctor_get(v_snd_1503_, 1);
lean_inc(v_snd_1504_);
v_snd_1505_ = lean_ctor_get(v_snd_1504_, 1);
lean_inc(v_snd_1505_);
v_snd_1506_ = lean_ctor_get(v_snd_1505_, 1);
lean_inc(v_snd_1506_);
v_snd_1507_ = lean_ctor_get(v_snd_1506_, 1);
lean_inc(v_snd_1507_);
v_fst_1508_ = lean_ctor_get(v_b_1492_, 0);
v_isSharedCheck_1676_ = !lean_is_exclusive(v_b_1492_);
if (v_isSharedCheck_1676_ == 0)
{
lean_object* v_unused_1677_; 
v_unused_1677_ = lean_ctor_get(v_b_1492_, 1);
lean_dec(v_unused_1677_);
v___x_1510_ = v_b_1492_;
v_isShared_1511_ = v_isSharedCheck_1676_;
goto v_resetjp_1509_;
}
else
{
lean_inc(v_fst_1508_);
lean_dec(v_b_1492_);
v___x_1510_ = lean_box(0);
v_isShared_1511_ = v_isSharedCheck_1676_;
goto v_resetjp_1509_;
}
v_resetjp_1509_:
{
lean_object* v_fst_1512_; lean_object* v___x_1514_; uint8_t v_isShared_1515_; uint8_t v_isSharedCheck_1674_; 
v_fst_1512_ = lean_ctor_get(v_snd_1501_, 0);
v_isSharedCheck_1674_ = !lean_is_exclusive(v_snd_1501_);
if (v_isSharedCheck_1674_ == 0)
{
lean_object* v_unused_1675_; 
v_unused_1675_ = lean_ctor_get(v_snd_1501_, 1);
lean_dec(v_unused_1675_);
v___x_1514_ = v_snd_1501_;
v_isShared_1515_ = v_isSharedCheck_1674_;
goto v_resetjp_1513_;
}
else
{
lean_inc(v_fst_1512_);
lean_dec(v_snd_1501_);
v___x_1514_ = lean_box(0);
v_isShared_1515_ = v_isSharedCheck_1674_;
goto v_resetjp_1513_;
}
v_resetjp_1513_:
{
lean_object* v_fst_1516_; lean_object* v___x_1518_; uint8_t v_isShared_1519_; uint8_t v_isSharedCheck_1672_; 
v_fst_1516_ = lean_ctor_get(v_snd_1502_, 0);
v_isSharedCheck_1672_ = !lean_is_exclusive(v_snd_1502_);
if (v_isSharedCheck_1672_ == 0)
{
lean_object* v_unused_1673_; 
v_unused_1673_ = lean_ctor_get(v_snd_1502_, 1);
lean_dec(v_unused_1673_);
v___x_1518_ = v_snd_1502_;
v_isShared_1519_ = v_isSharedCheck_1672_;
goto v_resetjp_1517_;
}
else
{
lean_inc(v_fst_1516_);
lean_dec(v_snd_1502_);
v___x_1518_ = lean_box(0);
v_isShared_1519_ = v_isSharedCheck_1672_;
goto v_resetjp_1517_;
}
v_resetjp_1517_:
{
lean_object* v_fst_1520_; lean_object* v___x_1522_; uint8_t v_isShared_1523_; uint8_t v_isSharedCheck_1670_; 
v_fst_1520_ = lean_ctor_get(v_snd_1503_, 0);
v_isSharedCheck_1670_ = !lean_is_exclusive(v_snd_1503_);
if (v_isSharedCheck_1670_ == 0)
{
lean_object* v_unused_1671_; 
v_unused_1671_ = lean_ctor_get(v_snd_1503_, 1);
lean_dec(v_unused_1671_);
v___x_1522_ = v_snd_1503_;
v_isShared_1523_ = v_isSharedCheck_1670_;
goto v_resetjp_1521_;
}
else
{
lean_inc(v_fst_1520_);
lean_dec(v_snd_1503_);
v___x_1522_ = lean_box(0);
v_isShared_1523_ = v_isSharedCheck_1670_;
goto v_resetjp_1521_;
}
v_resetjp_1521_:
{
lean_object* v_fst_1524_; lean_object* v___x_1526_; uint8_t v_isShared_1527_; uint8_t v_isSharedCheck_1668_; 
v_fst_1524_ = lean_ctor_get(v_snd_1504_, 0);
v_isSharedCheck_1668_ = !lean_is_exclusive(v_snd_1504_);
if (v_isSharedCheck_1668_ == 0)
{
lean_object* v_unused_1669_; 
v_unused_1669_ = lean_ctor_get(v_snd_1504_, 1);
lean_dec(v_unused_1669_);
v___x_1526_ = v_snd_1504_;
v_isShared_1527_ = v_isSharedCheck_1668_;
goto v_resetjp_1525_;
}
else
{
lean_inc(v_fst_1524_);
lean_dec(v_snd_1504_);
v___x_1526_ = lean_box(0);
v_isShared_1527_ = v_isSharedCheck_1668_;
goto v_resetjp_1525_;
}
v_resetjp_1525_:
{
lean_object* v_fst_1528_; lean_object* v___x_1530_; uint8_t v_isShared_1531_; uint8_t v_isSharedCheck_1666_; 
v_fst_1528_ = lean_ctor_get(v_snd_1505_, 0);
v_isSharedCheck_1666_ = !lean_is_exclusive(v_snd_1505_);
if (v_isSharedCheck_1666_ == 0)
{
lean_object* v_unused_1667_; 
v_unused_1667_ = lean_ctor_get(v_snd_1505_, 1);
lean_dec(v_unused_1667_);
v___x_1530_ = v_snd_1505_;
v_isShared_1531_ = v_isSharedCheck_1666_;
goto v_resetjp_1529_;
}
else
{
lean_inc(v_fst_1528_);
lean_dec(v_snd_1505_);
v___x_1530_ = lean_box(0);
v_isShared_1531_ = v_isSharedCheck_1666_;
goto v_resetjp_1529_;
}
v_resetjp_1529_:
{
lean_object* v_fst_1532_; lean_object* v___x_1534_; uint8_t v_isShared_1535_; uint8_t v_isSharedCheck_1664_; 
v_fst_1532_ = lean_ctor_get(v_snd_1506_, 0);
v_isSharedCheck_1664_ = !lean_is_exclusive(v_snd_1506_);
if (v_isSharedCheck_1664_ == 0)
{
lean_object* v_unused_1665_; 
v_unused_1665_ = lean_ctor_get(v_snd_1506_, 1);
lean_dec(v_unused_1665_);
v___x_1534_ = v_snd_1506_;
v_isShared_1535_ = v_isSharedCheck_1664_;
goto v_resetjp_1533_;
}
else
{
lean_inc(v_fst_1532_);
lean_dec(v_snd_1506_);
v___x_1534_ = lean_box(0);
v_isShared_1535_ = v_isSharedCheck_1664_;
goto v_resetjp_1533_;
}
v_resetjp_1533_:
{
lean_object* v_fst_1536_; lean_object* v_snd_1537_; lean_object* v___x_1539_; uint8_t v_isShared_1540_; uint8_t v_isSharedCheck_1663_; 
v_fst_1536_ = lean_ctor_get(v_snd_1507_, 0);
v_snd_1537_ = lean_ctor_get(v_snd_1507_, 1);
v_isSharedCheck_1663_ = !lean_is_exclusive(v_snd_1507_);
if (v_isSharedCheck_1663_ == 0)
{
v___x_1539_ = v_snd_1507_;
v_isShared_1540_ = v_isSharedCheck_1663_;
goto v_resetjp_1538_;
}
else
{
lean_inc(v_snd_1537_);
lean_inc(v_fst_1536_);
lean_dec(v_snd_1507_);
v___x_1539_ = lean_box(0);
v_isShared_1540_ = v_isSharedCheck_1663_;
goto v_resetjp_1538_;
}
v_resetjp_1538_:
{
uint8_t v___x_1541_; 
v___x_1541_ = l_G2Num_StripS_admB(v_a_1484_, v_a_1483_, v_i_1493_);
if (v___x_1541_ == 0)
{
lean_object* v___x_1543_; 
if (v_isShared_1540_ == 0)
{
v___x_1543_ = v___x_1539_;
goto v_reusejp_1542_;
}
else
{
lean_object* v_reuseFailAlloc_1565_; 
v_reuseFailAlloc_1565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1565_, 0, v_fst_1536_);
lean_ctor_set(v_reuseFailAlloc_1565_, 1, v_snd_1537_);
v___x_1543_ = v_reuseFailAlloc_1565_;
goto v_reusejp_1542_;
}
v_reusejp_1542_:
{
lean_object* v___x_1545_; 
if (v_isShared_1535_ == 0)
{
lean_ctor_set(v___x_1534_, 1, v___x_1543_);
v___x_1545_ = v___x_1534_;
goto v_reusejp_1544_;
}
else
{
lean_object* v_reuseFailAlloc_1564_; 
v_reuseFailAlloc_1564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1564_, 0, v_fst_1532_);
lean_ctor_set(v_reuseFailAlloc_1564_, 1, v___x_1543_);
v___x_1545_ = v_reuseFailAlloc_1564_;
goto v_reusejp_1544_;
}
v_reusejp_1544_:
{
lean_object* v___x_1547_; 
if (v_isShared_1531_ == 0)
{
lean_ctor_set(v___x_1530_, 1, v___x_1545_);
v___x_1547_ = v___x_1530_;
goto v_reusejp_1546_;
}
else
{
lean_object* v_reuseFailAlloc_1563_; 
v_reuseFailAlloc_1563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1563_, 0, v_fst_1528_);
lean_ctor_set(v_reuseFailAlloc_1563_, 1, v___x_1545_);
v___x_1547_ = v_reuseFailAlloc_1563_;
goto v_reusejp_1546_;
}
v_reusejp_1546_:
{
lean_object* v___x_1549_; 
if (v_isShared_1527_ == 0)
{
lean_ctor_set(v___x_1526_, 1, v___x_1547_);
v___x_1549_ = v___x_1526_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v_fst_1524_);
lean_ctor_set(v_reuseFailAlloc_1562_, 1, v___x_1547_);
v___x_1549_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
lean_object* v___x_1551_; 
if (v_isShared_1523_ == 0)
{
lean_ctor_set(v___x_1522_, 1, v___x_1549_);
v___x_1551_ = v___x_1522_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1561_; 
v_reuseFailAlloc_1561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1561_, 0, v_fst_1520_);
lean_ctor_set(v_reuseFailAlloc_1561_, 1, v___x_1549_);
v___x_1551_ = v_reuseFailAlloc_1561_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
lean_object* v___x_1553_; 
if (v_isShared_1519_ == 0)
{
lean_ctor_set(v___x_1518_, 1, v___x_1551_);
v___x_1553_ = v___x_1518_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1560_; 
v_reuseFailAlloc_1560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1560_, 0, v_fst_1516_);
lean_ctor_set(v_reuseFailAlloc_1560_, 1, v___x_1551_);
v___x_1553_ = v_reuseFailAlloc_1560_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
lean_object* v___x_1555_; 
if (v_isShared_1515_ == 0)
{
lean_ctor_set(v___x_1514_, 1, v___x_1553_);
v___x_1555_ = v___x_1514_;
goto v_reusejp_1554_;
}
else
{
lean_object* v_reuseFailAlloc_1559_; 
v_reuseFailAlloc_1559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1559_, 0, v_fst_1512_);
lean_ctor_set(v_reuseFailAlloc_1559_, 1, v___x_1553_);
v___x_1555_ = v_reuseFailAlloc_1559_;
goto v_reusejp_1554_;
}
v_reusejp_1554_:
{
lean_object* v___x_1557_; 
if (v_isShared_1511_ == 0)
{
lean_ctor_set(v___x_1510_, 1, v___x_1555_);
v___x_1557_ = v___x_1510_;
goto v_reusejp_1556_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v_fst_1508_);
lean_ctor_set(v_reuseFailAlloc_1558_, 1, v___x_1555_);
v___x_1557_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1556_;
}
v_reusejp_1556_:
{
v_a_1497_ = v___x_1557_;
goto v___jp_1496_;
}
}
}
}
}
}
}
}
}
else
{
lean_object* v_nH_1566_; lean_object* v___x_1568_; 
v_nH_1566_ = lean_unsigned_to_nat(0u);
if (v_isShared_1540_ == 0)
{
v___x_1568_ = v___x_1539_;
goto v_reusejp_1567_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v_fst_1536_);
lean_ctor_set(v_reuseFailAlloc_1662_, 1, v_snd_1537_);
v___x_1568_ = v_reuseFailAlloc_1662_;
goto v_reusejp_1567_;
}
v_reusejp_1567_:
{
lean_object* v___x_1570_; 
if (v_isShared_1535_ == 0)
{
lean_ctor_set(v___x_1534_, 1, v___x_1568_);
v___x_1570_ = v___x_1534_;
goto v_reusejp_1569_;
}
else
{
lean_object* v_reuseFailAlloc_1661_; 
v_reuseFailAlloc_1661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1661_, 0, v_fst_1532_);
lean_ctor_set(v_reuseFailAlloc_1661_, 1, v___x_1568_);
v___x_1570_ = v_reuseFailAlloc_1661_;
goto v_reusejp_1569_;
}
v_reusejp_1569_:
{
lean_object* v___x_1572_; 
if (v_isShared_1531_ == 0)
{
lean_ctor_set(v___x_1530_, 1, v___x_1570_);
v___x_1572_ = v___x_1530_;
goto v_reusejp_1571_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v_fst_1528_);
lean_ctor_set(v_reuseFailAlloc_1660_, 1, v___x_1570_);
v___x_1572_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1571_;
}
v_reusejp_1571_:
{
lean_object* v___x_1574_; 
if (v_isShared_1527_ == 0)
{
lean_ctor_set(v___x_1526_, 1, v___x_1572_);
v___x_1574_ = v___x_1526_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v_fst_1524_);
lean_ctor_set(v_reuseFailAlloc_1659_, 1, v___x_1572_);
v___x_1574_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1573_;
}
v_reusejp_1573_:
{
lean_object* v___x_1576_; 
if (v_isShared_1523_ == 0)
{
lean_ctor_set(v___x_1522_, 1, v___x_1574_);
lean_ctor_set(v___x_1522_, 0, v_fst_1516_);
v___x_1576_ = v___x_1522_;
goto v_reusejp_1575_;
}
else
{
lean_object* v_reuseFailAlloc_1658_; 
v_reuseFailAlloc_1658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1658_, 0, v_fst_1516_);
lean_ctor_set(v_reuseFailAlloc_1658_, 1, v___x_1574_);
v___x_1576_ = v_reuseFailAlloc_1658_;
goto v_reusejp_1575_;
}
v_reusejp_1575_:
{
lean_object* v___x_1578_; 
if (v_isShared_1519_ == 0)
{
lean_ctor_set(v___x_1518_, 1, v___x_1576_);
lean_ctor_set(v___x_1518_, 0, v_fst_1512_);
v___x_1578_ = v___x_1518_;
goto v_reusejp_1577_;
}
else
{
lean_object* v_reuseFailAlloc_1657_; 
v_reuseFailAlloc_1657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1657_, 0, v_fst_1512_);
lean_ctor_set(v_reuseFailAlloc_1657_, 1, v___x_1576_);
v___x_1578_ = v_reuseFailAlloc_1657_;
goto v_reusejp_1577_;
}
v_reusejp_1577_:
{
lean_object* v___x_1580_; 
if (v_isShared_1515_ == 0)
{
lean_ctor_set(v___x_1514_, 1, v___x_1578_);
lean_ctor_set(v___x_1514_, 0, v_fst_1508_);
v___x_1580_ = v___x_1514_;
goto v_reusejp_1579_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v_fst_1508_);
lean_ctor_set(v_reuseFailAlloc_1656_, 1, v___x_1578_);
v___x_1580_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1579_;
}
v_reusejp_1579_:
{
lean_object* v___x_1581_; lean_object* v_snd_1582_; lean_object* v_snd_1583_; lean_object* v_snd_1584_; lean_object* v_snd_1585_; lean_object* v_snd_1586_; lean_object* v_snd_1587_; lean_object* v_fst_1588_; lean_object* v___x_1590_; uint8_t v_isShared_1591_; uint8_t v_isSharedCheck_1654_; 
v___x_1581_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__13___redArg(v_a_1483_, v_a_1484_, v_i_1493_, v_F_1485_, v_P_1486_, v___x_1487_, v_n_1488_, v___x_1489_, v___x_1490_, v___x_1490_, v___x_1580_, v_nH_1566_);
v_snd_1582_ = lean_ctor_get(v___x_1581_, 1);
lean_inc(v_snd_1582_);
v_snd_1583_ = lean_ctor_get(v_snd_1582_, 1);
lean_inc(v_snd_1583_);
v_snd_1584_ = lean_ctor_get(v_snd_1583_, 1);
lean_inc(v_snd_1584_);
v_snd_1585_ = lean_ctor_get(v_snd_1584_, 1);
lean_inc(v_snd_1585_);
v_snd_1586_ = lean_ctor_get(v_snd_1585_, 1);
lean_inc(v_snd_1586_);
v_snd_1587_ = lean_ctor_get(v_snd_1586_, 1);
lean_inc(v_snd_1587_);
v_fst_1588_ = lean_ctor_get(v___x_1581_, 0);
v_isSharedCheck_1654_ = !lean_is_exclusive(v___x_1581_);
if (v_isSharedCheck_1654_ == 0)
{
lean_object* v_unused_1655_; 
v_unused_1655_ = lean_ctor_get(v___x_1581_, 1);
lean_dec(v_unused_1655_);
v___x_1590_ = v___x_1581_;
v_isShared_1591_ = v_isSharedCheck_1654_;
goto v_resetjp_1589_;
}
else
{
lean_inc(v_fst_1588_);
lean_dec(v___x_1581_);
v___x_1590_ = lean_box(0);
v_isShared_1591_ = v_isSharedCheck_1654_;
goto v_resetjp_1589_;
}
v_resetjp_1589_:
{
lean_object* v_fst_1592_; lean_object* v___x_1594_; uint8_t v_isShared_1595_; uint8_t v_isSharedCheck_1652_; 
v_fst_1592_ = lean_ctor_get(v_snd_1582_, 0);
v_isSharedCheck_1652_ = !lean_is_exclusive(v_snd_1582_);
if (v_isSharedCheck_1652_ == 0)
{
lean_object* v_unused_1653_; 
v_unused_1653_ = lean_ctor_get(v_snd_1582_, 1);
lean_dec(v_unused_1653_);
v___x_1594_ = v_snd_1582_;
v_isShared_1595_ = v_isSharedCheck_1652_;
goto v_resetjp_1593_;
}
else
{
lean_inc(v_fst_1592_);
lean_dec(v_snd_1582_);
v___x_1594_ = lean_box(0);
v_isShared_1595_ = v_isSharedCheck_1652_;
goto v_resetjp_1593_;
}
v_resetjp_1593_:
{
lean_object* v_fst_1596_; lean_object* v___x_1598_; uint8_t v_isShared_1599_; uint8_t v_isSharedCheck_1650_; 
v_fst_1596_ = lean_ctor_get(v_snd_1583_, 0);
v_isSharedCheck_1650_ = !lean_is_exclusive(v_snd_1583_);
if (v_isSharedCheck_1650_ == 0)
{
lean_object* v_unused_1651_; 
v_unused_1651_ = lean_ctor_get(v_snd_1583_, 1);
lean_dec(v_unused_1651_);
v___x_1598_ = v_snd_1583_;
v_isShared_1599_ = v_isSharedCheck_1650_;
goto v_resetjp_1597_;
}
else
{
lean_inc(v_fst_1596_);
lean_dec(v_snd_1583_);
v___x_1598_ = lean_box(0);
v_isShared_1599_ = v_isSharedCheck_1650_;
goto v_resetjp_1597_;
}
v_resetjp_1597_:
{
lean_object* v_fst_1600_; lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1648_; 
v_fst_1600_ = lean_ctor_get(v_snd_1584_, 0);
v_isSharedCheck_1648_ = !lean_is_exclusive(v_snd_1584_);
if (v_isSharedCheck_1648_ == 0)
{
lean_object* v_unused_1649_; 
v_unused_1649_ = lean_ctor_get(v_snd_1584_, 1);
lean_dec(v_unused_1649_);
v___x_1602_ = v_snd_1584_;
v_isShared_1603_ = v_isSharedCheck_1648_;
goto v_resetjp_1601_;
}
else
{
lean_inc(v_fst_1600_);
lean_dec(v_snd_1584_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1648_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v_fst_1604_; lean_object* v___x_1606_; uint8_t v_isShared_1607_; uint8_t v_isSharedCheck_1646_; 
v_fst_1604_ = lean_ctor_get(v_snd_1585_, 0);
v_isSharedCheck_1646_ = !lean_is_exclusive(v_snd_1585_);
if (v_isSharedCheck_1646_ == 0)
{
lean_object* v_unused_1647_; 
v_unused_1647_ = lean_ctor_get(v_snd_1585_, 1);
lean_dec(v_unused_1647_);
v___x_1606_ = v_snd_1585_;
v_isShared_1607_ = v_isSharedCheck_1646_;
goto v_resetjp_1605_;
}
else
{
lean_inc(v_fst_1604_);
lean_dec(v_snd_1585_);
v___x_1606_ = lean_box(0);
v_isShared_1607_ = v_isSharedCheck_1646_;
goto v_resetjp_1605_;
}
v_resetjp_1605_:
{
lean_object* v_fst_1608_; lean_object* v___x_1610_; uint8_t v_isShared_1611_; uint8_t v_isSharedCheck_1644_; 
v_fst_1608_ = lean_ctor_get(v_snd_1586_, 0);
v_isSharedCheck_1644_ = !lean_is_exclusive(v_snd_1586_);
if (v_isSharedCheck_1644_ == 0)
{
lean_object* v_unused_1645_; 
v_unused_1645_ = lean_ctor_get(v_snd_1586_, 1);
lean_dec(v_unused_1645_);
v___x_1610_ = v_snd_1586_;
v_isShared_1611_ = v_isSharedCheck_1644_;
goto v_resetjp_1609_;
}
else
{
lean_inc(v_fst_1608_);
lean_dec(v_snd_1586_);
v___x_1610_ = lean_box(0);
v_isShared_1611_ = v_isSharedCheck_1644_;
goto v_resetjp_1609_;
}
v_resetjp_1609_:
{
lean_object* v_fst_1612_; lean_object* v_snd_1613_; lean_object* v___x_1615_; uint8_t v_isShared_1616_; uint8_t v_isSharedCheck_1643_; 
v_fst_1612_ = lean_ctor_get(v_snd_1587_, 0);
v_snd_1613_ = lean_ctor_get(v_snd_1587_, 1);
v_isSharedCheck_1643_ = !lean_is_exclusive(v_snd_1587_);
if (v_isSharedCheck_1643_ == 0)
{
v___x_1615_ = v_snd_1587_;
v_isShared_1616_ = v_isSharedCheck_1643_;
goto v_resetjp_1614_;
}
else
{
lean_inc(v_snd_1613_);
lean_inc(v_fst_1612_);
lean_dec(v_snd_1587_);
v___x_1615_ = lean_box(0);
v_isShared_1616_ = v_isSharedCheck_1643_;
goto v_resetjp_1614_;
}
v_resetjp_1614_:
{
lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1620_; 
v___x_1617_ = lean_array_get_size(v_fst_1600_);
v___x_1618_ = lean_array_push(v_fst_1520_, v___x_1617_);
if (v_isShared_1616_ == 0)
{
v___x_1620_ = v___x_1615_;
goto v_reusejp_1619_;
}
else
{
lean_object* v_reuseFailAlloc_1642_; 
v_reuseFailAlloc_1642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1642_, 0, v_fst_1612_);
lean_ctor_set(v_reuseFailAlloc_1642_, 1, v_snd_1613_);
v___x_1620_ = v_reuseFailAlloc_1642_;
goto v_reusejp_1619_;
}
v_reusejp_1619_:
{
lean_object* v___x_1622_; 
if (v_isShared_1611_ == 0)
{
lean_ctor_set(v___x_1610_, 1, v___x_1620_);
v___x_1622_ = v___x_1610_;
goto v_reusejp_1621_;
}
else
{
lean_object* v_reuseFailAlloc_1641_; 
v_reuseFailAlloc_1641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1641_, 0, v_fst_1608_);
lean_ctor_set(v_reuseFailAlloc_1641_, 1, v___x_1620_);
v___x_1622_ = v_reuseFailAlloc_1641_;
goto v_reusejp_1621_;
}
v_reusejp_1621_:
{
lean_object* v___x_1624_; 
if (v_isShared_1607_ == 0)
{
lean_ctor_set(v___x_1606_, 1, v___x_1622_);
v___x_1624_ = v___x_1606_;
goto v_reusejp_1623_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v_fst_1604_);
lean_ctor_set(v_reuseFailAlloc_1640_, 1, v___x_1622_);
v___x_1624_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1623_;
}
v_reusejp_1623_:
{
lean_object* v___x_1626_; 
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 1, v___x_1624_);
v___x_1626_ = v___x_1602_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v_fst_1600_);
lean_ctor_set(v_reuseFailAlloc_1639_, 1, v___x_1624_);
v___x_1626_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1625_;
}
v_reusejp_1625_:
{
lean_object* v___x_1628_; 
if (v_isShared_1599_ == 0)
{
lean_ctor_set(v___x_1598_, 1, v___x_1626_);
lean_ctor_set(v___x_1598_, 0, v___x_1618_);
v___x_1628_ = v___x_1598_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v___x_1618_);
lean_ctor_set(v_reuseFailAlloc_1638_, 1, v___x_1626_);
v___x_1628_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
lean_object* v___x_1630_; 
if (v_isShared_1595_ == 0)
{
lean_ctor_set(v___x_1594_, 1, v___x_1628_);
lean_ctor_set(v___x_1594_, 0, v_fst_1596_);
v___x_1630_ = v___x_1594_;
goto v_reusejp_1629_;
}
else
{
lean_object* v_reuseFailAlloc_1637_; 
v_reuseFailAlloc_1637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1637_, 0, v_fst_1596_);
lean_ctor_set(v_reuseFailAlloc_1637_, 1, v___x_1628_);
v___x_1630_ = v_reuseFailAlloc_1637_;
goto v_reusejp_1629_;
}
v_reusejp_1629_:
{
lean_object* v___x_1632_; 
if (v_isShared_1591_ == 0)
{
lean_ctor_set(v___x_1590_, 1, v___x_1630_);
lean_ctor_set(v___x_1590_, 0, v_fst_1592_);
v___x_1632_ = v___x_1590_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1636_; 
v_reuseFailAlloc_1636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1636_, 0, v_fst_1592_);
lean_ctor_set(v_reuseFailAlloc_1636_, 1, v___x_1630_);
v___x_1632_ = v_reuseFailAlloc_1636_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
lean_object* v___x_1634_; 
if (v_isShared_1511_ == 0)
{
lean_ctor_set(v___x_1510_, 1, v___x_1632_);
lean_ctor_set(v___x_1510_, 0, v_fst_1588_);
v___x_1634_ = v___x_1510_;
goto v_reusejp_1633_;
}
else
{
lean_object* v_reuseFailAlloc_1635_; 
v_reuseFailAlloc_1635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1635_, 0, v_fst_1588_);
lean_ctor_set(v_reuseFailAlloc_1635_, 1, v___x_1632_);
v___x_1634_ = v_reuseFailAlloc_1635_;
goto v_reusejp_1633_;
}
v_reusejp_1633_:
{
v_a_1497_ = v___x_1634_;
goto v___jp_1496_;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
v___jp_1496_:
{
lean_object* v___x_1498_; lean_object* v___x_1499_; 
v___x_1498_ = lean_nat_add(v_i_1493_, v_step_1495_);
v___x_1499_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14_spec__20___redArg(v_a_1484_, v_a_1483_, v_F_1485_, v_P_1486_, v___x_1487_, v_n_1488_, v___x_1489_, v___x_1490_, v_range_1491_, v_a_1497_, v___x_1498_);
return v___x_1499_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14___redArg___boxed(lean_object* v_a_1678_, lean_object* v_a_1679_, lean_object* v_F_1680_, lean_object* v_P_1681_, lean_object* v___x_1682_, lean_object* v_n_1683_, lean_object* v___x_1684_, lean_object* v___x_1685_, lean_object* v_range_1686_, lean_object* v_b_1687_, lean_object* v_i_1688_){
_start:
{
lean_object* v_res_1689_; 
v_res_1689_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14___redArg(v_a_1678_, v_a_1679_, v_F_1680_, v_P_1681_, v___x_1682_, v_n_1683_, v___x_1684_, v___x_1685_, v_range_1686_, v_b_1687_, v_i_1688_);
lean_dec(v_i_1688_);
lean_dec_ref(v_range_1686_);
lean_dec_ref(v___x_1685_);
lean_dec_ref(v___x_1684_);
lean_dec(v_n_1683_);
lean_dec_ref(v___x_1682_);
lean_dec(v_P_1681_);
lean_dec_ref(v_F_1680_);
lean_dec(v_a_1679_);
lean_dec(v_a_1678_);
return v_res_1689_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__15___redArg(lean_object* v_a_1690_, lean_object* v_F_1691_, lean_object* v_P_1692_, lean_object* v___x_1693_, lean_object* v_n_1694_, lean_object* v___x_1695_, lean_object* v___x_1696_, lean_object* v_range_1697_, lean_object* v_b_1698_, lean_object* v_i_1699_){
_start:
{
lean_object* v_stop_1700_; lean_object* v_step_1701_; uint8_t v___x_1702_; 
v_stop_1700_ = lean_ctor_get(v_range_1697_, 1);
v_step_1701_ = lean_ctor_get(v_range_1697_, 2);
v___x_1702_ = lean_nat_dec_lt(v_i_1699_, v_stop_1700_);
if (v___x_1702_ == 0)
{
lean_dec(v_i_1699_);
return v_b_1698_;
}
else
{
lean_object* v_snd_1703_; lean_object* v_snd_1704_; lean_object* v_snd_1705_; lean_object* v_snd_1706_; lean_object* v_snd_1707_; lean_object* v_snd_1708_; lean_object* v_snd_1709_; lean_object* v_fst_1710_; lean_object* v___x_1712_; uint8_t v_isShared_1713_; uint8_t v_isSharedCheck_1863_; 
v_snd_1703_ = lean_ctor_get(v_b_1698_, 1);
lean_inc(v_snd_1703_);
v_snd_1704_ = lean_ctor_get(v_snd_1703_, 1);
lean_inc(v_snd_1704_);
v_snd_1705_ = lean_ctor_get(v_snd_1704_, 1);
lean_inc(v_snd_1705_);
v_snd_1706_ = lean_ctor_get(v_snd_1705_, 1);
lean_inc(v_snd_1706_);
v_snd_1707_ = lean_ctor_get(v_snd_1706_, 1);
lean_inc(v_snd_1707_);
v_snd_1708_ = lean_ctor_get(v_snd_1707_, 1);
lean_inc(v_snd_1708_);
v_snd_1709_ = lean_ctor_get(v_snd_1708_, 1);
lean_inc(v_snd_1709_);
v_fst_1710_ = lean_ctor_get(v_b_1698_, 0);
v_isSharedCheck_1863_ = !lean_is_exclusive(v_b_1698_);
if (v_isSharedCheck_1863_ == 0)
{
lean_object* v_unused_1864_; 
v_unused_1864_ = lean_ctor_get(v_b_1698_, 1);
lean_dec(v_unused_1864_);
v___x_1712_ = v_b_1698_;
v_isShared_1713_ = v_isSharedCheck_1863_;
goto v_resetjp_1711_;
}
else
{
lean_inc(v_fst_1710_);
lean_dec(v_b_1698_);
v___x_1712_ = lean_box(0);
v_isShared_1713_ = v_isSharedCheck_1863_;
goto v_resetjp_1711_;
}
v_resetjp_1711_:
{
lean_object* v_fst_1714_; lean_object* v___x_1716_; uint8_t v_isShared_1717_; uint8_t v_isSharedCheck_1861_; 
v_fst_1714_ = lean_ctor_get(v_snd_1703_, 0);
v_isSharedCheck_1861_ = !lean_is_exclusive(v_snd_1703_);
if (v_isSharedCheck_1861_ == 0)
{
lean_object* v_unused_1862_; 
v_unused_1862_ = lean_ctor_get(v_snd_1703_, 1);
lean_dec(v_unused_1862_);
v___x_1716_ = v_snd_1703_;
v_isShared_1717_ = v_isSharedCheck_1861_;
goto v_resetjp_1715_;
}
else
{
lean_inc(v_fst_1714_);
lean_dec(v_snd_1703_);
v___x_1716_ = lean_box(0);
v_isShared_1717_ = v_isSharedCheck_1861_;
goto v_resetjp_1715_;
}
v_resetjp_1715_:
{
lean_object* v_fst_1718_; lean_object* v___x_1720_; uint8_t v_isShared_1721_; uint8_t v_isSharedCheck_1859_; 
v_fst_1718_ = lean_ctor_get(v_snd_1704_, 0);
v_isSharedCheck_1859_ = !lean_is_exclusive(v_snd_1704_);
if (v_isSharedCheck_1859_ == 0)
{
lean_object* v_unused_1860_; 
v_unused_1860_ = lean_ctor_get(v_snd_1704_, 1);
lean_dec(v_unused_1860_);
v___x_1720_ = v_snd_1704_;
v_isShared_1721_ = v_isSharedCheck_1859_;
goto v_resetjp_1719_;
}
else
{
lean_inc(v_fst_1718_);
lean_dec(v_snd_1704_);
v___x_1720_ = lean_box(0);
v_isShared_1721_ = v_isSharedCheck_1859_;
goto v_resetjp_1719_;
}
v_resetjp_1719_:
{
lean_object* v_fst_1722_; lean_object* v___x_1724_; uint8_t v_isShared_1725_; uint8_t v_isSharedCheck_1857_; 
v_fst_1722_ = lean_ctor_get(v_snd_1705_, 0);
v_isSharedCheck_1857_ = !lean_is_exclusive(v_snd_1705_);
if (v_isSharedCheck_1857_ == 0)
{
lean_object* v_unused_1858_; 
v_unused_1858_ = lean_ctor_get(v_snd_1705_, 1);
lean_dec(v_unused_1858_);
v___x_1724_ = v_snd_1705_;
v_isShared_1725_ = v_isSharedCheck_1857_;
goto v_resetjp_1723_;
}
else
{
lean_inc(v_fst_1722_);
lean_dec(v_snd_1705_);
v___x_1724_ = lean_box(0);
v_isShared_1725_ = v_isSharedCheck_1857_;
goto v_resetjp_1723_;
}
v_resetjp_1723_:
{
lean_object* v_fst_1726_; lean_object* v___x_1728_; uint8_t v_isShared_1729_; uint8_t v_isSharedCheck_1855_; 
v_fst_1726_ = lean_ctor_get(v_snd_1706_, 0);
v_isSharedCheck_1855_ = !lean_is_exclusive(v_snd_1706_);
if (v_isSharedCheck_1855_ == 0)
{
lean_object* v_unused_1856_; 
v_unused_1856_ = lean_ctor_get(v_snd_1706_, 1);
lean_dec(v_unused_1856_);
v___x_1728_ = v_snd_1706_;
v_isShared_1729_ = v_isSharedCheck_1855_;
goto v_resetjp_1727_;
}
else
{
lean_inc(v_fst_1726_);
lean_dec(v_snd_1706_);
v___x_1728_ = lean_box(0);
v_isShared_1729_ = v_isSharedCheck_1855_;
goto v_resetjp_1727_;
}
v_resetjp_1727_:
{
lean_object* v_fst_1730_; lean_object* v___x_1732_; uint8_t v_isShared_1733_; uint8_t v_isSharedCheck_1853_; 
v_fst_1730_ = lean_ctor_get(v_snd_1707_, 0);
v_isSharedCheck_1853_ = !lean_is_exclusive(v_snd_1707_);
if (v_isSharedCheck_1853_ == 0)
{
lean_object* v_unused_1854_; 
v_unused_1854_ = lean_ctor_get(v_snd_1707_, 1);
lean_dec(v_unused_1854_);
v___x_1732_ = v_snd_1707_;
v_isShared_1733_ = v_isSharedCheck_1853_;
goto v_resetjp_1731_;
}
else
{
lean_inc(v_fst_1730_);
lean_dec(v_snd_1707_);
v___x_1732_ = lean_box(0);
v_isShared_1733_ = v_isSharedCheck_1853_;
goto v_resetjp_1731_;
}
v_resetjp_1731_:
{
lean_object* v_fst_1734_; lean_object* v___x_1736_; uint8_t v_isShared_1737_; uint8_t v_isSharedCheck_1851_; 
v_fst_1734_ = lean_ctor_get(v_snd_1708_, 0);
v_isSharedCheck_1851_ = !lean_is_exclusive(v_snd_1708_);
if (v_isSharedCheck_1851_ == 0)
{
lean_object* v_unused_1852_; 
v_unused_1852_ = lean_ctor_get(v_snd_1708_, 1);
lean_dec(v_unused_1852_);
v___x_1736_ = v_snd_1708_;
v_isShared_1737_ = v_isSharedCheck_1851_;
goto v_resetjp_1735_;
}
else
{
lean_inc(v_fst_1734_);
lean_dec(v_snd_1708_);
v___x_1736_ = lean_box(0);
v_isShared_1737_ = v_isSharedCheck_1851_;
goto v_resetjp_1735_;
}
v_resetjp_1735_:
{
lean_object* v_fst_1738_; lean_object* v_snd_1739_; lean_object* v___x_1741_; uint8_t v_isShared_1742_; uint8_t v_isSharedCheck_1850_; 
v_fst_1738_ = lean_ctor_get(v_snd_1709_, 0);
v_snd_1739_ = lean_ctor_get(v_snd_1709_, 1);
v_isSharedCheck_1850_ = !lean_is_exclusive(v_snd_1709_);
if (v_isSharedCheck_1850_ == 0)
{
v___x_1741_ = v_snd_1709_;
v_isShared_1742_ = v_isSharedCheck_1850_;
goto v_resetjp_1740_;
}
else
{
lean_inc(v_snd_1739_);
lean_inc(v_fst_1738_);
lean_dec(v_snd_1709_);
v___x_1741_ = lean_box(0);
v_isShared_1742_ = v_isSharedCheck_1850_;
goto v_resetjp_1740_;
}
v_resetjp_1740_:
{
lean_object* v_nH_1743_; lean_object* v___x_1745_; 
v_nH_1743_ = lean_unsigned_to_nat(0u);
if (v_isShared_1742_ == 0)
{
v___x_1745_ = v___x_1741_;
goto v_reusejp_1744_;
}
else
{
lean_object* v_reuseFailAlloc_1849_; 
v_reuseFailAlloc_1849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1849_, 0, v_fst_1738_);
lean_ctor_set(v_reuseFailAlloc_1849_, 1, v_snd_1739_);
v___x_1745_ = v_reuseFailAlloc_1849_;
goto v_reusejp_1744_;
}
v_reusejp_1744_:
{
lean_object* v___x_1747_; 
if (v_isShared_1737_ == 0)
{
lean_ctor_set(v___x_1736_, 1, v___x_1745_);
v___x_1747_ = v___x_1736_;
goto v_reusejp_1746_;
}
else
{
lean_object* v_reuseFailAlloc_1848_; 
v_reuseFailAlloc_1848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1848_, 0, v_fst_1734_);
lean_ctor_set(v_reuseFailAlloc_1848_, 1, v___x_1745_);
v___x_1747_ = v_reuseFailAlloc_1848_;
goto v_reusejp_1746_;
}
v_reusejp_1746_:
{
lean_object* v___x_1749_; 
if (v_isShared_1733_ == 0)
{
lean_ctor_set(v___x_1732_, 1, v___x_1747_);
v___x_1749_ = v___x_1732_;
goto v_reusejp_1748_;
}
else
{
lean_object* v_reuseFailAlloc_1847_; 
v_reuseFailAlloc_1847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1847_, 0, v_fst_1730_);
lean_ctor_set(v_reuseFailAlloc_1847_, 1, v___x_1747_);
v___x_1749_ = v_reuseFailAlloc_1847_;
goto v_reusejp_1748_;
}
v_reusejp_1748_:
{
lean_object* v___x_1751_; 
if (v_isShared_1729_ == 0)
{
lean_ctor_set(v___x_1728_, 1, v___x_1749_);
v___x_1751_ = v___x_1728_;
goto v_reusejp_1750_;
}
else
{
lean_object* v_reuseFailAlloc_1846_; 
v_reuseFailAlloc_1846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1846_, 0, v_fst_1726_);
lean_ctor_set(v_reuseFailAlloc_1846_, 1, v___x_1749_);
v___x_1751_ = v_reuseFailAlloc_1846_;
goto v_reusejp_1750_;
}
v_reusejp_1750_:
{
lean_object* v___x_1753_; 
if (v_isShared_1725_ == 0)
{
lean_ctor_set(v___x_1724_, 1, v___x_1751_);
v___x_1753_ = v___x_1724_;
goto v_reusejp_1752_;
}
else
{
lean_object* v_reuseFailAlloc_1845_; 
v_reuseFailAlloc_1845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1845_, 0, v_fst_1722_);
lean_ctor_set(v_reuseFailAlloc_1845_, 1, v___x_1751_);
v___x_1753_ = v_reuseFailAlloc_1845_;
goto v_reusejp_1752_;
}
v_reusejp_1752_:
{
lean_object* v___x_1755_; 
if (v_isShared_1721_ == 0)
{
lean_ctor_set(v___x_1720_, 1, v___x_1753_);
v___x_1755_ = v___x_1720_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1844_; 
v_reuseFailAlloc_1844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1844_, 0, v_fst_1718_);
lean_ctor_set(v_reuseFailAlloc_1844_, 1, v___x_1753_);
v___x_1755_ = v_reuseFailAlloc_1844_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
lean_object* v___x_1757_; 
if (v_isShared_1717_ == 0)
{
lean_ctor_set(v___x_1716_, 1, v___x_1755_);
v___x_1757_ = v___x_1716_;
goto v_reusejp_1756_;
}
else
{
lean_object* v_reuseFailAlloc_1843_; 
v_reuseFailAlloc_1843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1843_, 0, v_fst_1714_);
lean_ctor_set(v_reuseFailAlloc_1843_, 1, v___x_1755_);
v___x_1757_ = v_reuseFailAlloc_1843_;
goto v_reusejp_1756_;
}
v_reusejp_1756_:
{
lean_object* v___x_1759_; 
if (v_isShared_1713_ == 0)
{
lean_ctor_set(v___x_1712_, 1, v___x_1757_);
v___x_1759_ = v___x_1712_;
goto v_reusejp_1758_;
}
else
{
lean_object* v_reuseFailAlloc_1842_; 
v_reuseFailAlloc_1842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1842_, 0, v_fst_1710_);
lean_ctor_set(v_reuseFailAlloc_1842_, 1, v___x_1757_);
v___x_1759_ = v_reuseFailAlloc_1842_;
goto v_reusejp_1758_;
}
v_reusejp_1758_:
{
lean_object* v___x_1760_; lean_object* v_snd_1761_; lean_object* v_snd_1762_; lean_object* v_snd_1763_; lean_object* v_snd_1764_; lean_object* v_snd_1765_; lean_object* v_snd_1766_; lean_object* v_snd_1767_; lean_object* v_fst_1768_; lean_object* v___x_1770_; uint8_t v_isShared_1771_; uint8_t v_isSharedCheck_1840_; 
v___x_1760_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14___redArg(v_i_1699_, v_a_1690_, v_F_1691_, v_P_1692_, v___x_1693_, v_n_1694_, v___x_1695_, v___x_1696_, v___x_1696_, v___x_1759_, v_nH_1743_);
v_snd_1761_ = lean_ctor_get(v___x_1760_, 1);
lean_inc(v_snd_1761_);
v_snd_1762_ = lean_ctor_get(v_snd_1761_, 1);
lean_inc(v_snd_1762_);
v_snd_1763_ = lean_ctor_get(v_snd_1762_, 1);
lean_inc(v_snd_1763_);
v_snd_1764_ = lean_ctor_get(v_snd_1763_, 1);
lean_inc(v_snd_1764_);
v_snd_1765_ = lean_ctor_get(v_snd_1764_, 1);
lean_inc(v_snd_1765_);
v_snd_1766_ = lean_ctor_get(v_snd_1765_, 1);
lean_inc(v_snd_1766_);
v_snd_1767_ = lean_ctor_get(v_snd_1766_, 1);
lean_inc(v_snd_1767_);
v_fst_1768_ = lean_ctor_get(v___x_1760_, 0);
v_isSharedCheck_1840_ = !lean_is_exclusive(v___x_1760_);
if (v_isSharedCheck_1840_ == 0)
{
lean_object* v_unused_1841_; 
v_unused_1841_ = lean_ctor_get(v___x_1760_, 1);
lean_dec(v_unused_1841_);
v___x_1770_ = v___x_1760_;
v_isShared_1771_ = v_isSharedCheck_1840_;
goto v_resetjp_1769_;
}
else
{
lean_inc(v_fst_1768_);
lean_dec(v___x_1760_);
v___x_1770_ = lean_box(0);
v_isShared_1771_ = v_isSharedCheck_1840_;
goto v_resetjp_1769_;
}
v_resetjp_1769_:
{
lean_object* v_fst_1772_; lean_object* v___x_1774_; uint8_t v_isShared_1775_; uint8_t v_isSharedCheck_1838_; 
v_fst_1772_ = lean_ctor_get(v_snd_1761_, 0);
v_isSharedCheck_1838_ = !lean_is_exclusive(v_snd_1761_);
if (v_isSharedCheck_1838_ == 0)
{
lean_object* v_unused_1839_; 
v_unused_1839_ = lean_ctor_get(v_snd_1761_, 1);
lean_dec(v_unused_1839_);
v___x_1774_ = v_snd_1761_;
v_isShared_1775_ = v_isSharedCheck_1838_;
goto v_resetjp_1773_;
}
else
{
lean_inc(v_fst_1772_);
lean_dec(v_snd_1761_);
v___x_1774_ = lean_box(0);
v_isShared_1775_ = v_isSharedCheck_1838_;
goto v_resetjp_1773_;
}
v_resetjp_1773_:
{
lean_object* v_fst_1776_; lean_object* v___x_1778_; uint8_t v_isShared_1779_; uint8_t v_isSharedCheck_1836_; 
v_fst_1776_ = lean_ctor_get(v_snd_1762_, 0);
v_isSharedCheck_1836_ = !lean_is_exclusive(v_snd_1762_);
if (v_isSharedCheck_1836_ == 0)
{
lean_object* v_unused_1837_; 
v_unused_1837_ = lean_ctor_get(v_snd_1762_, 1);
lean_dec(v_unused_1837_);
v___x_1778_ = v_snd_1762_;
v_isShared_1779_ = v_isSharedCheck_1836_;
goto v_resetjp_1777_;
}
else
{
lean_inc(v_fst_1776_);
lean_dec(v_snd_1762_);
v___x_1778_ = lean_box(0);
v_isShared_1779_ = v_isSharedCheck_1836_;
goto v_resetjp_1777_;
}
v_resetjp_1777_:
{
lean_object* v_fst_1780_; lean_object* v___x_1782_; uint8_t v_isShared_1783_; uint8_t v_isSharedCheck_1834_; 
v_fst_1780_ = lean_ctor_get(v_snd_1763_, 0);
v_isSharedCheck_1834_ = !lean_is_exclusive(v_snd_1763_);
if (v_isSharedCheck_1834_ == 0)
{
lean_object* v_unused_1835_; 
v_unused_1835_ = lean_ctor_get(v_snd_1763_, 1);
lean_dec(v_unused_1835_);
v___x_1782_ = v_snd_1763_;
v_isShared_1783_ = v_isSharedCheck_1834_;
goto v_resetjp_1781_;
}
else
{
lean_inc(v_fst_1780_);
lean_dec(v_snd_1763_);
v___x_1782_ = lean_box(0);
v_isShared_1783_ = v_isSharedCheck_1834_;
goto v_resetjp_1781_;
}
v_resetjp_1781_:
{
lean_object* v_fst_1784_; lean_object* v___x_1786_; uint8_t v_isShared_1787_; uint8_t v_isSharedCheck_1832_; 
v_fst_1784_ = lean_ctor_get(v_snd_1764_, 0);
v_isSharedCheck_1832_ = !lean_is_exclusive(v_snd_1764_);
if (v_isSharedCheck_1832_ == 0)
{
lean_object* v_unused_1833_; 
v_unused_1833_ = lean_ctor_get(v_snd_1764_, 1);
lean_dec(v_unused_1833_);
v___x_1786_ = v_snd_1764_;
v_isShared_1787_ = v_isSharedCheck_1832_;
goto v_resetjp_1785_;
}
else
{
lean_inc(v_fst_1784_);
lean_dec(v_snd_1764_);
v___x_1786_ = lean_box(0);
v_isShared_1787_ = v_isSharedCheck_1832_;
goto v_resetjp_1785_;
}
v_resetjp_1785_:
{
lean_object* v_fst_1788_; lean_object* v___x_1790_; uint8_t v_isShared_1791_; uint8_t v_isSharedCheck_1830_; 
v_fst_1788_ = lean_ctor_get(v_snd_1765_, 0);
v_isSharedCheck_1830_ = !lean_is_exclusive(v_snd_1765_);
if (v_isSharedCheck_1830_ == 0)
{
lean_object* v_unused_1831_; 
v_unused_1831_ = lean_ctor_get(v_snd_1765_, 1);
lean_dec(v_unused_1831_);
v___x_1790_ = v_snd_1765_;
v_isShared_1791_ = v_isSharedCheck_1830_;
goto v_resetjp_1789_;
}
else
{
lean_inc(v_fst_1788_);
lean_dec(v_snd_1765_);
v___x_1790_ = lean_box(0);
v_isShared_1791_ = v_isSharedCheck_1830_;
goto v_resetjp_1789_;
}
v_resetjp_1789_:
{
lean_object* v_fst_1792_; lean_object* v___x_1794_; uint8_t v_isShared_1795_; uint8_t v_isSharedCheck_1828_; 
v_fst_1792_ = lean_ctor_get(v_snd_1766_, 0);
v_isSharedCheck_1828_ = !lean_is_exclusive(v_snd_1766_);
if (v_isSharedCheck_1828_ == 0)
{
lean_object* v_unused_1829_; 
v_unused_1829_ = lean_ctor_get(v_snd_1766_, 1);
lean_dec(v_unused_1829_);
v___x_1794_ = v_snd_1766_;
v_isShared_1795_ = v_isSharedCheck_1828_;
goto v_resetjp_1793_;
}
else
{
lean_inc(v_fst_1792_);
lean_dec(v_snd_1766_);
v___x_1794_ = lean_box(0);
v_isShared_1795_ = v_isSharedCheck_1828_;
goto v_resetjp_1793_;
}
v_resetjp_1793_:
{
lean_object* v_fst_1796_; lean_object* v_snd_1797_; lean_object* v___x_1799_; uint8_t v_isShared_1800_; uint8_t v_isSharedCheck_1827_; 
v_fst_1796_ = lean_ctor_get(v_snd_1767_, 0);
v_snd_1797_ = lean_ctor_get(v_snd_1767_, 1);
v_isSharedCheck_1827_ = !lean_is_exclusive(v_snd_1767_);
if (v_isSharedCheck_1827_ == 0)
{
v___x_1799_ = v_snd_1767_;
v_isShared_1800_ = v_isSharedCheck_1827_;
goto v_resetjp_1798_;
}
else
{
lean_inc(v_snd_1797_);
lean_inc(v_fst_1796_);
lean_dec(v_snd_1767_);
v___x_1799_ = lean_box(0);
v_isShared_1800_ = v_isSharedCheck_1827_;
goto v_resetjp_1798_;
}
v_resetjp_1798_:
{
lean_object* v___x_1802_; 
if (v_isShared_1800_ == 0)
{
v___x_1802_ = v___x_1799_;
goto v_reusejp_1801_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v_fst_1796_);
lean_ctor_set(v_reuseFailAlloc_1826_, 1, v_snd_1797_);
v___x_1802_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1801_;
}
v_reusejp_1801_:
{
lean_object* v___x_1804_; 
if (v_isShared_1795_ == 0)
{
lean_ctor_set(v___x_1794_, 1, v___x_1802_);
v___x_1804_ = v___x_1794_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v_fst_1792_);
lean_ctor_set(v_reuseFailAlloc_1825_, 1, v___x_1802_);
v___x_1804_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
lean_object* v___x_1806_; 
if (v_isShared_1791_ == 0)
{
lean_ctor_set(v___x_1790_, 1, v___x_1804_);
v___x_1806_ = v___x_1790_;
goto v_reusejp_1805_;
}
else
{
lean_object* v_reuseFailAlloc_1824_; 
v_reuseFailAlloc_1824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1824_, 0, v_fst_1788_);
lean_ctor_set(v_reuseFailAlloc_1824_, 1, v___x_1804_);
v___x_1806_ = v_reuseFailAlloc_1824_;
goto v_reusejp_1805_;
}
v_reusejp_1805_:
{
lean_object* v___x_1808_; 
if (v_isShared_1787_ == 0)
{
lean_ctor_set(v___x_1786_, 1, v___x_1806_);
v___x_1808_ = v___x_1786_;
goto v_reusejp_1807_;
}
else
{
lean_object* v_reuseFailAlloc_1823_; 
v_reuseFailAlloc_1823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1823_, 0, v_fst_1784_);
lean_ctor_set(v_reuseFailAlloc_1823_, 1, v___x_1806_);
v___x_1808_ = v_reuseFailAlloc_1823_;
goto v_reusejp_1807_;
}
v_reusejp_1807_:
{
lean_object* v___x_1810_; 
if (v_isShared_1783_ == 0)
{
lean_ctor_set(v___x_1782_, 1, v___x_1808_);
v___x_1810_ = v___x_1782_;
goto v_reusejp_1809_;
}
else
{
lean_object* v_reuseFailAlloc_1822_; 
v_reuseFailAlloc_1822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1822_, 0, v_fst_1780_);
lean_ctor_set(v_reuseFailAlloc_1822_, 1, v___x_1808_);
v___x_1810_ = v_reuseFailAlloc_1822_;
goto v_reusejp_1809_;
}
v_reusejp_1809_:
{
lean_object* v___x_1812_; 
if (v_isShared_1779_ == 0)
{
lean_ctor_set(v___x_1778_, 1, v___x_1810_);
v___x_1812_ = v___x_1778_;
goto v_reusejp_1811_;
}
else
{
lean_object* v_reuseFailAlloc_1821_; 
v_reuseFailAlloc_1821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1821_, 0, v_fst_1776_);
lean_ctor_set(v_reuseFailAlloc_1821_, 1, v___x_1810_);
v___x_1812_ = v_reuseFailAlloc_1821_;
goto v_reusejp_1811_;
}
v_reusejp_1811_:
{
lean_object* v___x_1814_; 
if (v_isShared_1775_ == 0)
{
lean_ctor_set(v___x_1774_, 1, v___x_1812_);
v___x_1814_ = v___x_1774_;
goto v_reusejp_1813_;
}
else
{
lean_object* v_reuseFailAlloc_1820_; 
v_reuseFailAlloc_1820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1820_, 0, v_fst_1772_);
lean_ctor_set(v_reuseFailAlloc_1820_, 1, v___x_1812_);
v___x_1814_ = v_reuseFailAlloc_1820_;
goto v_reusejp_1813_;
}
v_reusejp_1813_:
{
lean_object* v___x_1816_; 
if (v_isShared_1771_ == 0)
{
lean_ctor_set(v___x_1770_, 1, v___x_1814_);
v___x_1816_ = v___x_1770_;
goto v_reusejp_1815_;
}
else
{
lean_object* v_reuseFailAlloc_1819_; 
v_reuseFailAlloc_1819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1819_, 0, v_fst_1768_);
lean_ctor_set(v_reuseFailAlloc_1819_, 1, v___x_1814_);
v___x_1816_ = v_reuseFailAlloc_1819_;
goto v_reusejp_1815_;
}
v_reusejp_1815_:
{
lean_object* v___x_1817_; 
v___x_1817_ = lean_nat_add(v_i_1699_, v_step_1701_);
lean_dec(v_i_1699_);
v_b_1698_ = v___x_1816_;
v_i_1699_ = v___x_1817_;
goto _start;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__15___redArg___boxed(lean_object* v_a_1865_, lean_object* v_F_1866_, lean_object* v_P_1867_, lean_object* v___x_1868_, lean_object* v_n_1869_, lean_object* v___x_1870_, lean_object* v___x_1871_, lean_object* v_range_1872_, lean_object* v_b_1873_, lean_object* v_i_1874_){
_start:
{
lean_object* v_res_1875_; 
v_res_1875_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__15___redArg(v_a_1865_, v_F_1866_, v_P_1867_, v___x_1868_, v_n_1869_, v___x_1870_, v___x_1871_, v_range_1872_, v_b_1873_, v_i_1874_);
lean_dec_ref(v_range_1872_);
lean_dec_ref(v___x_1871_);
lean_dec_ref(v___x_1870_);
lean_dec(v_n_1869_);
lean_dec_ref(v___x_1868_);
lean_dec(v_P_1867_);
lean_dec_ref(v_F_1866_);
lean_dec(v_a_1865_);
return v_res_1875_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__16___redArg(lean_object* v_ng_1876_, lean_object* v_F_1877_, lean_object* v_P_1878_, lean_object* v_n_1879_, lean_object* v___x_1880_, lean_object* v___x_1881_, lean_object* v_range_1882_, lean_object* v_b_1883_, lean_object* v_i_1884_){
_start:
{
lean_object* v_stop_1885_; lean_object* v_step_1886_; uint8_t v___x_1887_; 
v_stop_1885_ = lean_ctor_get(v_range_1882_, 1);
v_step_1886_ = lean_ctor_get(v_range_1882_, 2);
v___x_1887_ = lean_nat_dec_lt(v_i_1884_, v_stop_1885_);
if (v___x_1887_ == 0)
{
lean_dec(v_i_1884_);
lean_dec(v_ng_1876_);
return v_b_1883_;
}
else
{
lean_object* v_snd_1888_; lean_object* v_snd_1889_; lean_object* v_snd_1890_; lean_object* v_snd_1891_; lean_object* v_snd_1892_; lean_object* v_snd_1893_; lean_object* v_snd_1894_; lean_object* v_fst_1895_; lean_object* v___x_1897_; uint8_t v_isShared_1898_; uint8_t v_isSharedCheck_2050_; 
v_snd_1888_ = lean_ctor_get(v_b_1883_, 1);
lean_inc(v_snd_1888_);
v_snd_1889_ = lean_ctor_get(v_snd_1888_, 1);
lean_inc(v_snd_1889_);
v_snd_1890_ = lean_ctor_get(v_snd_1889_, 1);
lean_inc(v_snd_1890_);
v_snd_1891_ = lean_ctor_get(v_snd_1890_, 1);
lean_inc(v_snd_1891_);
v_snd_1892_ = lean_ctor_get(v_snd_1891_, 1);
lean_inc(v_snd_1892_);
v_snd_1893_ = lean_ctor_get(v_snd_1892_, 1);
lean_inc(v_snd_1893_);
v_snd_1894_ = lean_ctor_get(v_snd_1893_, 1);
lean_inc(v_snd_1894_);
v_fst_1895_ = lean_ctor_get(v_b_1883_, 0);
v_isSharedCheck_2050_ = !lean_is_exclusive(v_b_1883_);
if (v_isSharedCheck_2050_ == 0)
{
lean_object* v_unused_2051_; 
v_unused_2051_ = lean_ctor_get(v_b_1883_, 1);
lean_dec(v_unused_2051_);
v___x_1897_ = v_b_1883_;
v_isShared_1898_ = v_isSharedCheck_2050_;
goto v_resetjp_1896_;
}
else
{
lean_inc(v_fst_1895_);
lean_dec(v_b_1883_);
v___x_1897_ = lean_box(0);
v_isShared_1898_ = v_isSharedCheck_2050_;
goto v_resetjp_1896_;
}
v_resetjp_1896_:
{
lean_object* v_fst_1899_; lean_object* v___x_1901_; uint8_t v_isShared_1902_; uint8_t v_isSharedCheck_2048_; 
v_fst_1899_ = lean_ctor_get(v_snd_1888_, 0);
v_isSharedCheck_2048_ = !lean_is_exclusive(v_snd_1888_);
if (v_isSharedCheck_2048_ == 0)
{
lean_object* v_unused_2049_; 
v_unused_2049_ = lean_ctor_get(v_snd_1888_, 1);
lean_dec(v_unused_2049_);
v___x_1901_ = v_snd_1888_;
v_isShared_1902_ = v_isSharedCheck_2048_;
goto v_resetjp_1900_;
}
else
{
lean_inc(v_fst_1899_);
lean_dec(v_snd_1888_);
v___x_1901_ = lean_box(0);
v_isShared_1902_ = v_isSharedCheck_2048_;
goto v_resetjp_1900_;
}
v_resetjp_1900_:
{
lean_object* v_fst_1903_; lean_object* v___x_1905_; uint8_t v_isShared_1906_; uint8_t v_isSharedCheck_2046_; 
v_fst_1903_ = lean_ctor_get(v_snd_1889_, 0);
v_isSharedCheck_2046_ = !lean_is_exclusive(v_snd_1889_);
if (v_isSharedCheck_2046_ == 0)
{
lean_object* v_unused_2047_; 
v_unused_2047_ = lean_ctor_get(v_snd_1889_, 1);
lean_dec(v_unused_2047_);
v___x_1905_ = v_snd_1889_;
v_isShared_1906_ = v_isSharedCheck_2046_;
goto v_resetjp_1904_;
}
else
{
lean_inc(v_fst_1903_);
lean_dec(v_snd_1889_);
v___x_1905_ = lean_box(0);
v_isShared_1906_ = v_isSharedCheck_2046_;
goto v_resetjp_1904_;
}
v_resetjp_1904_:
{
lean_object* v_fst_1907_; lean_object* v___x_1909_; uint8_t v_isShared_1910_; uint8_t v_isSharedCheck_2044_; 
v_fst_1907_ = lean_ctor_get(v_snd_1890_, 0);
v_isSharedCheck_2044_ = !lean_is_exclusive(v_snd_1890_);
if (v_isSharedCheck_2044_ == 0)
{
lean_object* v_unused_2045_; 
v_unused_2045_ = lean_ctor_get(v_snd_1890_, 1);
lean_dec(v_unused_2045_);
v___x_1909_ = v_snd_1890_;
v_isShared_1910_ = v_isSharedCheck_2044_;
goto v_resetjp_1908_;
}
else
{
lean_inc(v_fst_1907_);
lean_dec(v_snd_1890_);
v___x_1909_ = lean_box(0);
v_isShared_1910_ = v_isSharedCheck_2044_;
goto v_resetjp_1908_;
}
v_resetjp_1908_:
{
lean_object* v_fst_1911_; lean_object* v___x_1913_; uint8_t v_isShared_1914_; uint8_t v_isSharedCheck_2042_; 
v_fst_1911_ = lean_ctor_get(v_snd_1891_, 0);
v_isSharedCheck_2042_ = !lean_is_exclusive(v_snd_1891_);
if (v_isSharedCheck_2042_ == 0)
{
lean_object* v_unused_2043_; 
v_unused_2043_ = lean_ctor_get(v_snd_1891_, 1);
lean_dec(v_unused_2043_);
v___x_1913_ = v_snd_1891_;
v_isShared_1914_ = v_isSharedCheck_2042_;
goto v_resetjp_1912_;
}
else
{
lean_inc(v_fst_1911_);
lean_dec(v_snd_1891_);
v___x_1913_ = lean_box(0);
v_isShared_1914_ = v_isSharedCheck_2042_;
goto v_resetjp_1912_;
}
v_resetjp_1912_:
{
lean_object* v_fst_1915_; lean_object* v___x_1917_; uint8_t v_isShared_1918_; uint8_t v_isSharedCheck_2040_; 
v_fst_1915_ = lean_ctor_get(v_snd_1892_, 0);
v_isSharedCheck_2040_ = !lean_is_exclusive(v_snd_1892_);
if (v_isSharedCheck_2040_ == 0)
{
lean_object* v_unused_2041_; 
v_unused_2041_ = lean_ctor_get(v_snd_1892_, 1);
lean_dec(v_unused_2041_);
v___x_1917_ = v_snd_1892_;
v_isShared_1918_ = v_isSharedCheck_2040_;
goto v_resetjp_1916_;
}
else
{
lean_inc(v_fst_1915_);
lean_dec(v_snd_1892_);
v___x_1917_ = lean_box(0);
v_isShared_1918_ = v_isSharedCheck_2040_;
goto v_resetjp_1916_;
}
v_resetjp_1916_:
{
lean_object* v_fst_1919_; lean_object* v___x_1921_; uint8_t v_isShared_1922_; uint8_t v_isSharedCheck_2038_; 
v_fst_1919_ = lean_ctor_get(v_snd_1893_, 0);
v_isSharedCheck_2038_ = !lean_is_exclusive(v_snd_1893_);
if (v_isSharedCheck_2038_ == 0)
{
lean_object* v_unused_2039_; 
v_unused_2039_ = lean_ctor_get(v_snd_1893_, 1);
lean_dec(v_unused_2039_);
v___x_1921_ = v_snd_1893_;
v_isShared_1922_ = v_isSharedCheck_2038_;
goto v_resetjp_1920_;
}
else
{
lean_inc(v_fst_1919_);
lean_dec(v_snd_1893_);
v___x_1921_ = lean_box(0);
v_isShared_1922_ = v_isSharedCheck_2038_;
goto v_resetjp_1920_;
}
v_resetjp_1920_:
{
lean_object* v_fst_1923_; lean_object* v_snd_1924_; lean_object* v___x_1926_; uint8_t v_isShared_1927_; uint8_t v_isSharedCheck_2037_; 
v_fst_1923_ = lean_ctor_get(v_snd_1894_, 0);
v_snd_1924_ = lean_ctor_get(v_snd_1894_, 1);
v_isSharedCheck_2037_ = !lean_is_exclusive(v_snd_1894_);
if (v_isSharedCheck_2037_ == 0)
{
v___x_1926_ = v_snd_1894_;
v_isShared_1927_ = v_isSharedCheck_2037_;
goto v_resetjp_1925_;
}
else
{
lean_inc(v_snd_1924_);
lean_inc(v_fst_1923_);
lean_dec(v_snd_1894_);
v___x_1926_ = lean_box(0);
v_isShared_1927_ = v_isSharedCheck_2037_;
goto v_resetjp_1925_;
}
v_resetjp_1925_:
{
lean_object* v_nH_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1932_; 
v_nH_1928_ = lean_unsigned_to_nat(0u);
v___x_1929_ = lean_unsigned_to_nat(1u);
lean_inc(v_ng_1876_);
v___x_1930_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1930_, 0, v_nH_1928_);
lean_ctor_set(v___x_1930_, 1, v_ng_1876_);
lean_ctor_set(v___x_1930_, 2, v___x_1929_);
if (v_isShared_1927_ == 0)
{
v___x_1932_ = v___x_1926_;
goto v_reusejp_1931_;
}
else
{
lean_object* v_reuseFailAlloc_2036_; 
v_reuseFailAlloc_2036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2036_, 0, v_fst_1923_);
lean_ctor_set(v_reuseFailAlloc_2036_, 1, v_snd_1924_);
v___x_1932_ = v_reuseFailAlloc_2036_;
goto v_reusejp_1931_;
}
v_reusejp_1931_:
{
lean_object* v___x_1934_; 
if (v_isShared_1922_ == 0)
{
lean_ctor_set(v___x_1921_, 1, v___x_1932_);
v___x_1934_ = v___x_1921_;
goto v_reusejp_1933_;
}
else
{
lean_object* v_reuseFailAlloc_2035_; 
v_reuseFailAlloc_2035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2035_, 0, v_fst_1919_);
lean_ctor_set(v_reuseFailAlloc_2035_, 1, v___x_1932_);
v___x_1934_ = v_reuseFailAlloc_2035_;
goto v_reusejp_1933_;
}
v_reusejp_1933_:
{
lean_object* v___x_1936_; 
if (v_isShared_1918_ == 0)
{
lean_ctor_set(v___x_1917_, 1, v___x_1934_);
v___x_1936_ = v___x_1917_;
goto v_reusejp_1935_;
}
else
{
lean_object* v_reuseFailAlloc_2034_; 
v_reuseFailAlloc_2034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2034_, 0, v_fst_1915_);
lean_ctor_set(v_reuseFailAlloc_2034_, 1, v___x_1934_);
v___x_1936_ = v_reuseFailAlloc_2034_;
goto v_reusejp_1935_;
}
v_reusejp_1935_:
{
lean_object* v___x_1938_; 
if (v_isShared_1914_ == 0)
{
lean_ctor_set(v___x_1913_, 1, v___x_1936_);
v___x_1938_ = v___x_1913_;
goto v_reusejp_1937_;
}
else
{
lean_object* v_reuseFailAlloc_2033_; 
v_reuseFailAlloc_2033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2033_, 0, v_fst_1911_);
lean_ctor_set(v_reuseFailAlloc_2033_, 1, v___x_1936_);
v___x_1938_ = v_reuseFailAlloc_2033_;
goto v_reusejp_1937_;
}
v_reusejp_1937_:
{
lean_object* v___x_1940_; 
if (v_isShared_1910_ == 0)
{
lean_ctor_set(v___x_1909_, 1, v___x_1938_);
v___x_1940_ = v___x_1909_;
goto v_reusejp_1939_;
}
else
{
lean_object* v_reuseFailAlloc_2032_; 
v_reuseFailAlloc_2032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2032_, 0, v_fst_1907_);
lean_ctor_set(v_reuseFailAlloc_2032_, 1, v___x_1938_);
v___x_1940_ = v_reuseFailAlloc_2032_;
goto v_reusejp_1939_;
}
v_reusejp_1939_:
{
lean_object* v___x_1942_; 
if (v_isShared_1906_ == 0)
{
lean_ctor_set(v___x_1905_, 1, v___x_1940_);
v___x_1942_ = v___x_1905_;
goto v_reusejp_1941_;
}
else
{
lean_object* v_reuseFailAlloc_2031_; 
v_reuseFailAlloc_2031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2031_, 0, v_fst_1903_);
lean_ctor_set(v_reuseFailAlloc_2031_, 1, v___x_1940_);
v___x_1942_ = v_reuseFailAlloc_2031_;
goto v_reusejp_1941_;
}
v_reusejp_1941_:
{
lean_object* v___x_1944_; 
if (v_isShared_1902_ == 0)
{
lean_ctor_set(v___x_1901_, 1, v___x_1942_);
v___x_1944_ = v___x_1901_;
goto v_reusejp_1943_;
}
else
{
lean_object* v_reuseFailAlloc_2030_; 
v_reuseFailAlloc_2030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2030_, 0, v_fst_1899_);
lean_ctor_set(v_reuseFailAlloc_2030_, 1, v___x_1942_);
v___x_1944_ = v_reuseFailAlloc_2030_;
goto v_reusejp_1943_;
}
v_reusejp_1943_:
{
lean_object* v___x_1946_; 
if (v_isShared_1898_ == 0)
{
lean_ctor_set(v___x_1897_, 1, v___x_1944_);
v___x_1946_ = v___x_1897_;
goto v_reusejp_1945_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v_fst_1895_);
lean_ctor_set(v_reuseFailAlloc_2029_, 1, v___x_1944_);
v___x_1946_ = v_reuseFailAlloc_2029_;
goto v_reusejp_1945_;
}
v_reusejp_1945_:
{
lean_object* v___x_1947_; lean_object* v_snd_1948_; lean_object* v_snd_1949_; lean_object* v_snd_1950_; lean_object* v_snd_1951_; lean_object* v_snd_1952_; lean_object* v_snd_1953_; lean_object* v_snd_1954_; lean_object* v_fst_1955_; lean_object* v___x_1957_; uint8_t v_isShared_1958_; uint8_t v_isSharedCheck_2027_; 
v___x_1947_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__15___redArg(v_i_1884_, v_F_1877_, v_P_1878_, v___x_1930_, v_n_1879_, v___x_1880_, v___x_1881_, v___x_1930_, v___x_1946_, v_nH_1928_);
lean_dec_ref_known(v___x_1930_, 3);
v_snd_1948_ = lean_ctor_get(v___x_1947_, 1);
lean_inc(v_snd_1948_);
v_snd_1949_ = lean_ctor_get(v_snd_1948_, 1);
lean_inc(v_snd_1949_);
v_snd_1950_ = lean_ctor_get(v_snd_1949_, 1);
lean_inc(v_snd_1950_);
v_snd_1951_ = lean_ctor_get(v_snd_1950_, 1);
lean_inc(v_snd_1951_);
v_snd_1952_ = lean_ctor_get(v_snd_1951_, 1);
lean_inc(v_snd_1952_);
v_snd_1953_ = lean_ctor_get(v_snd_1952_, 1);
lean_inc(v_snd_1953_);
v_snd_1954_ = lean_ctor_get(v_snd_1953_, 1);
lean_inc(v_snd_1954_);
v_fst_1955_ = lean_ctor_get(v___x_1947_, 0);
v_isSharedCheck_2027_ = !lean_is_exclusive(v___x_1947_);
if (v_isSharedCheck_2027_ == 0)
{
lean_object* v_unused_2028_; 
v_unused_2028_ = lean_ctor_get(v___x_1947_, 1);
lean_dec(v_unused_2028_);
v___x_1957_ = v___x_1947_;
v_isShared_1958_ = v_isSharedCheck_2027_;
goto v_resetjp_1956_;
}
else
{
lean_inc(v_fst_1955_);
lean_dec(v___x_1947_);
v___x_1957_ = lean_box(0);
v_isShared_1958_ = v_isSharedCheck_2027_;
goto v_resetjp_1956_;
}
v_resetjp_1956_:
{
lean_object* v_fst_1959_; lean_object* v___x_1961_; uint8_t v_isShared_1962_; uint8_t v_isSharedCheck_2025_; 
v_fst_1959_ = lean_ctor_get(v_snd_1948_, 0);
v_isSharedCheck_2025_ = !lean_is_exclusive(v_snd_1948_);
if (v_isSharedCheck_2025_ == 0)
{
lean_object* v_unused_2026_; 
v_unused_2026_ = lean_ctor_get(v_snd_1948_, 1);
lean_dec(v_unused_2026_);
v___x_1961_ = v_snd_1948_;
v_isShared_1962_ = v_isSharedCheck_2025_;
goto v_resetjp_1960_;
}
else
{
lean_inc(v_fst_1959_);
lean_dec(v_snd_1948_);
v___x_1961_ = lean_box(0);
v_isShared_1962_ = v_isSharedCheck_2025_;
goto v_resetjp_1960_;
}
v_resetjp_1960_:
{
lean_object* v_fst_1963_; lean_object* v___x_1965_; uint8_t v_isShared_1966_; uint8_t v_isSharedCheck_2023_; 
v_fst_1963_ = lean_ctor_get(v_snd_1949_, 0);
v_isSharedCheck_2023_ = !lean_is_exclusive(v_snd_1949_);
if (v_isSharedCheck_2023_ == 0)
{
lean_object* v_unused_2024_; 
v_unused_2024_ = lean_ctor_get(v_snd_1949_, 1);
lean_dec(v_unused_2024_);
v___x_1965_ = v_snd_1949_;
v_isShared_1966_ = v_isSharedCheck_2023_;
goto v_resetjp_1964_;
}
else
{
lean_inc(v_fst_1963_);
lean_dec(v_snd_1949_);
v___x_1965_ = lean_box(0);
v_isShared_1966_ = v_isSharedCheck_2023_;
goto v_resetjp_1964_;
}
v_resetjp_1964_:
{
lean_object* v_fst_1967_; lean_object* v___x_1969_; uint8_t v_isShared_1970_; uint8_t v_isSharedCheck_2021_; 
v_fst_1967_ = lean_ctor_get(v_snd_1950_, 0);
v_isSharedCheck_2021_ = !lean_is_exclusive(v_snd_1950_);
if (v_isSharedCheck_2021_ == 0)
{
lean_object* v_unused_2022_; 
v_unused_2022_ = lean_ctor_get(v_snd_1950_, 1);
lean_dec(v_unused_2022_);
v___x_1969_ = v_snd_1950_;
v_isShared_1970_ = v_isSharedCheck_2021_;
goto v_resetjp_1968_;
}
else
{
lean_inc(v_fst_1967_);
lean_dec(v_snd_1950_);
v___x_1969_ = lean_box(0);
v_isShared_1970_ = v_isSharedCheck_2021_;
goto v_resetjp_1968_;
}
v_resetjp_1968_:
{
lean_object* v_fst_1971_; lean_object* v___x_1973_; uint8_t v_isShared_1974_; uint8_t v_isSharedCheck_2019_; 
v_fst_1971_ = lean_ctor_get(v_snd_1951_, 0);
v_isSharedCheck_2019_ = !lean_is_exclusive(v_snd_1951_);
if (v_isSharedCheck_2019_ == 0)
{
lean_object* v_unused_2020_; 
v_unused_2020_ = lean_ctor_get(v_snd_1951_, 1);
lean_dec(v_unused_2020_);
v___x_1973_ = v_snd_1951_;
v_isShared_1974_ = v_isSharedCheck_2019_;
goto v_resetjp_1972_;
}
else
{
lean_inc(v_fst_1971_);
lean_dec(v_snd_1951_);
v___x_1973_ = lean_box(0);
v_isShared_1974_ = v_isSharedCheck_2019_;
goto v_resetjp_1972_;
}
v_resetjp_1972_:
{
lean_object* v_fst_1975_; lean_object* v___x_1977_; uint8_t v_isShared_1978_; uint8_t v_isSharedCheck_2017_; 
v_fst_1975_ = lean_ctor_get(v_snd_1952_, 0);
v_isSharedCheck_2017_ = !lean_is_exclusive(v_snd_1952_);
if (v_isSharedCheck_2017_ == 0)
{
lean_object* v_unused_2018_; 
v_unused_2018_ = lean_ctor_get(v_snd_1952_, 1);
lean_dec(v_unused_2018_);
v___x_1977_ = v_snd_1952_;
v_isShared_1978_ = v_isSharedCheck_2017_;
goto v_resetjp_1976_;
}
else
{
lean_inc(v_fst_1975_);
lean_dec(v_snd_1952_);
v___x_1977_ = lean_box(0);
v_isShared_1978_ = v_isSharedCheck_2017_;
goto v_resetjp_1976_;
}
v_resetjp_1976_:
{
lean_object* v_fst_1979_; lean_object* v___x_1981_; uint8_t v_isShared_1982_; uint8_t v_isSharedCheck_2015_; 
v_fst_1979_ = lean_ctor_get(v_snd_1953_, 0);
v_isSharedCheck_2015_ = !lean_is_exclusive(v_snd_1953_);
if (v_isSharedCheck_2015_ == 0)
{
lean_object* v_unused_2016_; 
v_unused_2016_ = lean_ctor_get(v_snd_1953_, 1);
lean_dec(v_unused_2016_);
v___x_1981_ = v_snd_1953_;
v_isShared_1982_ = v_isSharedCheck_2015_;
goto v_resetjp_1980_;
}
else
{
lean_inc(v_fst_1979_);
lean_dec(v_snd_1953_);
v___x_1981_ = lean_box(0);
v_isShared_1982_ = v_isSharedCheck_2015_;
goto v_resetjp_1980_;
}
v_resetjp_1980_:
{
lean_object* v_fst_1983_; lean_object* v_snd_1984_; lean_object* v___x_1986_; uint8_t v_isShared_1987_; uint8_t v_isSharedCheck_2014_; 
v_fst_1983_ = lean_ctor_get(v_snd_1954_, 0);
v_snd_1984_ = lean_ctor_get(v_snd_1954_, 1);
v_isSharedCheck_2014_ = !lean_is_exclusive(v_snd_1954_);
if (v_isSharedCheck_2014_ == 0)
{
v___x_1986_ = v_snd_1954_;
v_isShared_1987_ = v_isSharedCheck_2014_;
goto v_resetjp_1985_;
}
else
{
lean_inc(v_snd_1984_);
lean_inc(v_fst_1983_);
lean_dec(v_snd_1954_);
v___x_1986_ = lean_box(0);
v_isShared_1987_ = v_isSharedCheck_2014_;
goto v_resetjp_1985_;
}
v_resetjp_1985_:
{
lean_object* v___x_1989_; 
if (v_isShared_1987_ == 0)
{
v___x_1989_ = v___x_1986_;
goto v_reusejp_1988_;
}
else
{
lean_object* v_reuseFailAlloc_2013_; 
v_reuseFailAlloc_2013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2013_, 0, v_fst_1983_);
lean_ctor_set(v_reuseFailAlloc_2013_, 1, v_snd_1984_);
v___x_1989_ = v_reuseFailAlloc_2013_;
goto v_reusejp_1988_;
}
v_reusejp_1988_:
{
lean_object* v___x_1991_; 
if (v_isShared_1982_ == 0)
{
lean_ctor_set(v___x_1981_, 1, v___x_1989_);
v___x_1991_ = v___x_1981_;
goto v_reusejp_1990_;
}
else
{
lean_object* v_reuseFailAlloc_2012_; 
v_reuseFailAlloc_2012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2012_, 0, v_fst_1979_);
lean_ctor_set(v_reuseFailAlloc_2012_, 1, v___x_1989_);
v___x_1991_ = v_reuseFailAlloc_2012_;
goto v_reusejp_1990_;
}
v_reusejp_1990_:
{
lean_object* v___x_1993_; 
if (v_isShared_1978_ == 0)
{
lean_ctor_set(v___x_1977_, 1, v___x_1991_);
v___x_1993_ = v___x_1977_;
goto v_reusejp_1992_;
}
else
{
lean_object* v_reuseFailAlloc_2011_; 
v_reuseFailAlloc_2011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2011_, 0, v_fst_1975_);
lean_ctor_set(v_reuseFailAlloc_2011_, 1, v___x_1991_);
v___x_1993_ = v_reuseFailAlloc_2011_;
goto v_reusejp_1992_;
}
v_reusejp_1992_:
{
lean_object* v___x_1995_; 
if (v_isShared_1974_ == 0)
{
lean_ctor_set(v___x_1973_, 1, v___x_1993_);
v___x_1995_ = v___x_1973_;
goto v_reusejp_1994_;
}
else
{
lean_object* v_reuseFailAlloc_2010_; 
v_reuseFailAlloc_2010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2010_, 0, v_fst_1971_);
lean_ctor_set(v_reuseFailAlloc_2010_, 1, v___x_1993_);
v___x_1995_ = v_reuseFailAlloc_2010_;
goto v_reusejp_1994_;
}
v_reusejp_1994_:
{
lean_object* v___x_1997_; 
if (v_isShared_1970_ == 0)
{
lean_ctor_set(v___x_1969_, 1, v___x_1995_);
v___x_1997_ = v___x_1969_;
goto v_reusejp_1996_;
}
else
{
lean_object* v_reuseFailAlloc_2009_; 
v_reuseFailAlloc_2009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2009_, 0, v_fst_1967_);
lean_ctor_set(v_reuseFailAlloc_2009_, 1, v___x_1995_);
v___x_1997_ = v_reuseFailAlloc_2009_;
goto v_reusejp_1996_;
}
v_reusejp_1996_:
{
lean_object* v___x_1999_; 
if (v_isShared_1966_ == 0)
{
lean_ctor_set(v___x_1965_, 1, v___x_1997_);
v___x_1999_ = v___x_1965_;
goto v_reusejp_1998_;
}
else
{
lean_object* v_reuseFailAlloc_2008_; 
v_reuseFailAlloc_2008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2008_, 0, v_fst_1963_);
lean_ctor_set(v_reuseFailAlloc_2008_, 1, v___x_1997_);
v___x_1999_ = v_reuseFailAlloc_2008_;
goto v_reusejp_1998_;
}
v_reusejp_1998_:
{
lean_object* v___x_2001_; 
if (v_isShared_1962_ == 0)
{
lean_ctor_set(v___x_1961_, 1, v___x_1999_);
v___x_2001_ = v___x_1961_;
goto v_reusejp_2000_;
}
else
{
lean_object* v_reuseFailAlloc_2007_; 
v_reuseFailAlloc_2007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2007_, 0, v_fst_1959_);
lean_ctor_set(v_reuseFailAlloc_2007_, 1, v___x_1999_);
v___x_2001_ = v_reuseFailAlloc_2007_;
goto v_reusejp_2000_;
}
v_reusejp_2000_:
{
lean_object* v___x_2003_; 
if (v_isShared_1958_ == 0)
{
lean_ctor_set(v___x_1957_, 1, v___x_2001_);
v___x_2003_ = v___x_1957_;
goto v_reusejp_2002_;
}
else
{
lean_object* v_reuseFailAlloc_2006_; 
v_reuseFailAlloc_2006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2006_, 0, v_fst_1955_);
lean_ctor_set(v_reuseFailAlloc_2006_, 1, v___x_2001_);
v___x_2003_ = v_reuseFailAlloc_2006_;
goto v_reusejp_2002_;
}
v_reusejp_2002_:
{
lean_object* v___x_2004_; 
v___x_2004_ = lean_nat_add(v_i_1884_, v_step_1886_);
lean_dec(v_i_1884_);
v_b_1883_ = v___x_2003_;
v_i_1884_ = v___x_2004_;
goto _start;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__16___redArg___boxed(lean_object* v_ng_2052_, lean_object* v_F_2053_, lean_object* v_P_2054_, lean_object* v_n_2055_, lean_object* v___x_2056_, lean_object* v___x_2057_, lean_object* v_range_2058_, lean_object* v_b_2059_, lean_object* v_i_2060_){
_start:
{
lean_object* v_res_2061_; 
v_res_2061_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__16___redArg(v_ng_2052_, v_F_2053_, v_P_2054_, v_n_2055_, v___x_2056_, v___x_2057_, v_range_2058_, v_b_2059_, v_i_2060_);
lean_dec_ref(v_range_2058_);
lean_dec_ref(v___x_2057_);
lean_dec_ref(v___x_2056_);
lean_dec(v_n_2055_);
lean_dec(v_P_2054_);
lean_dec_ref(v_F_2053_);
return v_res_2061_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__8___redArg(lean_object* v___x_2062_, lean_object* v___x_2063_, lean_object* v___x_2064_, lean_object* v_a_2065_, lean_object* v_a_2066_, lean_object* v_F_2067_, lean_object* v_P_2068_, lean_object* v_range_2069_, lean_object* v_b_2070_, lean_object* v_i_2071_){
_start:
{
lean_object* v_stop_2072_; lean_object* v_step_2073_; lean_object* v_a_2075_; uint8_t v___x_2078_; 
v_stop_2072_ = lean_ctor_get(v_range_2069_, 1);
v_step_2073_ = lean_ctor_get(v_range_2069_, 2);
v___x_2078_ = lean_nat_dec_lt(v_i_2071_, v_stop_2072_);
if (v___x_2078_ == 0)
{
lean_dec(v_i_2071_);
return v_b_2070_;
}
else
{
lean_object* v_snd_2079_; lean_object* v_snd_2080_; lean_object* v_snd_2081_; lean_object* v_snd_2082_; lean_object* v_fst_2083_; lean_object* v___x_2085_; uint8_t v_isShared_2086_; uint8_t v_isSharedCheck_2172_; 
v_snd_2079_ = lean_ctor_get(v_b_2070_, 1);
lean_inc(v_snd_2079_);
v_snd_2080_ = lean_ctor_get(v_snd_2079_, 1);
lean_inc(v_snd_2080_);
v_snd_2081_ = lean_ctor_get(v_snd_2080_, 1);
lean_inc(v_snd_2081_);
v_snd_2082_ = lean_ctor_get(v_snd_2081_, 1);
lean_inc(v_snd_2082_);
v_fst_2083_ = lean_ctor_get(v_b_2070_, 0);
v_isSharedCheck_2172_ = !lean_is_exclusive(v_b_2070_);
if (v_isSharedCheck_2172_ == 0)
{
lean_object* v_unused_2173_; 
v_unused_2173_ = lean_ctor_get(v_b_2070_, 1);
lean_dec(v_unused_2173_);
v___x_2085_ = v_b_2070_;
v_isShared_2086_ = v_isSharedCheck_2172_;
goto v_resetjp_2084_;
}
else
{
lean_inc(v_fst_2083_);
lean_dec(v_b_2070_);
v___x_2085_ = lean_box(0);
v_isShared_2086_ = v_isSharedCheck_2172_;
goto v_resetjp_2084_;
}
v_resetjp_2084_:
{
lean_object* v_fst_2087_; lean_object* v___x_2089_; uint8_t v_isShared_2090_; uint8_t v_isSharedCheck_2170_; 
v_fst_2087_ = lean_ctor_get(v_snd_2079_, 0);
v_isSharedCheck_2170_ = !lean_is_exclusive(v_snd_2079_);
if (v_isSharedCheck_2170_ == 0)
{
lean_object* v_unused_2171_; 
v_unused_2171_ = lean_ctor_get(v_snd_2079_, 1);
lean_dec(v_unused_2171_);
v___x_2089_ = v_snd_2079_;
v_isShared_2090_ = v_isSharedCheck_2170_;
goto v_resetjp_2088_;
}
else
{
lean_inc(v_fst_2087_);
lean_dec(v_snd_2079_);
v___x_2089_ = lean_box(0);
v_isShared_2090_ = v_isSharedCheck_2170_;
goto v_resetjp_2088_;
}
v_resetjp_2088_:
{
lean_object* v_fst_2091_; lean_object* v___x_2093_; uint8_t v_isShared_2094_; uint8_t v_isSharedCheck_2168_; 
v_fst_2091_ = lean_ctor_get(v_snd_2080_, 0);
v_isSharedCheck_2168_ = !lean_is_exclusive(v_snd_2080_);
if (v_isSharedCheck_2168_ == 0)
{
lean_object* v_unused_2169_; 
v_unused_2169_ = lean_ctor_get(v_snd_2080_, 1);
lean_dec(v_unused_2169_);
v___x_2093_ = v_snd_2080_;
v_isShared_2094_ = v_isSharedCheck_2168_;
goto v_resetjp_2092_;
}
else
{
lean_inc(v_fst_2091_);
lean_dec(v_snd_2080_);
v___x_2093_ = lean_box(0);
v_isShared_2094_ = v_isSharedCheck_2168_;
goto v_resetjp_2092_;
}
v_resetjp_2092_:
{
lean_object* v_fst_2095_; lean_object* v___x_2097_; uint8_t v_isShared_2098_; uint8_t v_isSharedCheck_2166_; 
v_fst_2095_ = lean_ctor_get(v_snd_2081_, 0);
v_isSharedCheck_2166_ = !lean_is_exclusive(v_snd_2081_);
if (v_isSharedCheck_2166_ == 0)
{
lean_object* v_unused_2167_; 
v_unused_2167_ = lean_ctor_get(v_snd_2081_, 1);
lean_dec(v_unused_2167_);
v___x_2097_ = v_snd_2081_;
v_isShared_2098_ = v_isSharedCheck_2166_;
goto v_resetjp_2096_;
}
else
{
lean_inc(v_fst_2095_);
lean_dec(v_snd_2081_);
v___x_2097_ = lean_box(0);
v_isShared_2098_ = v_isSharedCheck_2166_;
goto v_resetjp_2096_;
}
v_resetjp_2096_:
{
lean_object* v_fst_2099_; lean_object* v_snd_2100_; lean_object* v___x_2102_; uint8_t v_isShared_2103_; uint8_t v_isSharedCheck_2165_; 
v_fst_2099_ = lean_ctor_get(v_snd_2082_, 0);
v_snd_2100_ = lean_ctor_get(v_snd_2082_, 1);
v_isSharedCheck_2165_ = !lean_is_exclusive(v_snd_2082_);
if (v_isSharedCheck_2165_ == 0)
{
v___x_2102_ = v_snd_2082_;
v_isShared_2103_ = v_isSharedCheck_2165_;
goto v_resetjp_2101_;
}
else
{
lean_inc(v_snd_2100_);
lean_inc(v_fst_2099_);
lean_dec(v_snd_2082_);
v___x_2102_ = lean_box(0);
v_isShared_2103_ = v_isSharedCheck_2165_;
goto v_resetjp_2101_;
}
v_resetjp_2101_:
{
lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v_cmap_2107_; lean_object* v_clo_2108_; lean_object* v_chi_2109_; lean_object* v_ci_2110_; uint8_t v___y_2147_; uint8_t v___x_2163_; 
v___x_2104_ = lean_unsigned_to_nat(0u);
v___x_2105_ = lean_unsigned_to_nat(1u);
v___x_2163_ = l_G2Num_StripS_admB(v_i_2071_, v___x_2063_, v_a_2066_);
if (v___x_2163_ == 0)
{
v___y_2147_ = v___x_2163_;
goto v___jp_2146_;
}
else
{
uint8_t v___x_2164_; 
v___x_2164_ = l_G2Num_StripS_admB(v_i_2071_, v_a_2065_, v___x_2064_);
v___y_2147_ = v___x_2164_;
goto v___jp_2146_;
}
v___jp_2106_:
{
lean_object* v___x_2111_; uint8_t v___x_2112_; 
v___x_2111_ = lean_array_get_borrowed(v___x_2104_, v_chi_2109_, v_ci_2110_);
v___x_2112_ = lean_nat_dec_lt(v___x_2104_, v___x_2111_);
if (v___x_2112_ == 0)
{
lean_object* v___x_2114_; 
lean_dec(v_ci_2110_);
if (v_isShared_2103_ == 0)
{
v___x_2114_ = v___x_2102_;
goto v_reusejp_2113_;
}
else
{
lean_object* v_reuseFailAlloc_2127_; 
v_reuseFailAlloc_2127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2127_, 0, v_fst_2099_);
lean_ctor_set(v_reuseFailAlloc_2127_, 1, v_snd_2100_);
v___x_2114_ = v_reuseFailAlloc_2127_;
goto v_reusejp_2113_;
}
v_reusejp_2113_:
{
lean_object* v___x_2116_; 
if (v_isShared_2098_ == 0)
{
lean_ctor_set(v___x_2097_, 1, v___x_2114_);
v___x_2116_ = v___x_2097_;
goto v_reusejp_2115_;
}
else
{
lean_object* v_reuseFailAlloc_2126_; 
v_reuseFailAlloc_2126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2126_, 0, v_fst_2095_);
lean_ctor_set(v_reuseFailAlloc_2126_, 1, v___x_2114_);
v___x_2116_ = v_reuseFailAlloc_2126_;
goto v_reusejp_2115_;
}
v_reusejp_2115_:
{
lean_object* v___x_2118_; 
if (v_isShared_2094_ == 0)
{
lean_ctor_set(v___x_2093_, 1, v___x_2116_);
lean_ctor_set(v___x_2093_, 0, v_chi_2109_);
v___x_2118_ = v___x_2093_;
goto v_reusejp_2117_;
}
else
{
lean_object* v_reuseFailAlloc_2125_; 
v_reuseFailAlloc_2125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2125_, 0, v_chi_2109_);
lean_ctor_set(v_reuseFailAlloc_2125_, 1, v___x_2116_);
v___x_2118_ = v_reuseFailAlloc_2125_;
goto v_reusejp_2117_;
}
v_reusejp_2117_:
{
lean_object* v___x_2120_; 
if (v_isShared_2090_ == 0)
{
lean_ctor_set(v___x_2089_, 1, v___x_2118_);
lean_ctor_set(v___x_2089_, 0, v_clo_2108_);
v___x_2120_ = v___x_2089_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2124_; 
v_reuseFailAlloc_2124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2124_, 0, v_clo_2108_);
lean_ctor_set(v_reuseFailAlloc_2124_, 1, v___x_2118_);
v___x_2120_ = v_reuseFailAlloc_2124_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
lean_object* v___x_2122_; 
if (v_isShared_2086_ == 0)
{
lean_ctor_set(v___x_2085_, 1, v___x_2120_);
lean_ctor_set(v___x_2085_, 0, v_cmap_2107_);
v___x_2122_ = v___x_2085_;
goto v_reusejp_2121_;
}
else
{
lean_object* v_reuseFailAlloc_2123_; 
v_reuseFailAlloc_2123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2123_, 0, v_cmap_2107_);
lean_ctor_set(v_reuseFailAlloc_2123_, 1, v___x_2120_);
v___x_2122_ = v_reuseFailAlloc_2123_;
goto v_reusejp_2121_;
}
v_reusejp_2121_:
{
v_a_2075_ = v___x_2122_;
goto v___jp_2074_;
}
}
}
}
}
}
else
{
lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2132_; 
lean_inc(v_i_2071_);
v___x_2128_ = lean_array_push(v_fst_2095_, v_i_2071_);
v___x_2129_ = lean_array_push(v_fst_2099_, v_ci_2110_);
v___x_2130_ = lean_nat_add(v_snd_2100_, v___x_2105_);
lean_dec(v_snd_2100_);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 1, v___x_2130_);
lean_ctor_set(v___x_2102_, 0, v___x_2129_);
v___x_2132_ = v___x_2102_;
goto v_reusejp_2131_;
}
else
{
lean_object* v_reuseFailAlloc_2145_; 
v_reuseFailAlloc_2145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2145_, 0, v___x_2129_);
lean_ctor_set(v_reuseFailAlloc_2145_, 1, v___x_2130_);
v___x_2132_ = v_reuseFailAlloc_2145_;
goto v_reusejp_2131_;
}
v_reusejp_2131_:
{
lean_object* v___x_2134_; 
if (v_isShared_2098_ == 0)
{
lean_ctor_set(v___x_2097_, 1, v___x_2132_);
lean_ctor_set(v___x_2097_, 0, v___x_2128_);
v___x_2134_ = v___x_2097_;
goto v_reusejp_2133_;
}
else
{
lean_object* v_reuseFailAlloc_2144_; 
v_reuseFailAlloc_2144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2144_, 0, v___x_2128_);
lean_ctor_set(v_reuseFailAlloc_2144_, 1, v___x_2132_);
v___x_2134_ = v_reuseFailAlloc_2144_;
goto v_reusejp_2133_;
}
v_reusejp_2133_:
{
lean_object* v___x_2136_; 
if (v_isShared_2094_ == 0)
{
lean_ctor_set(v___x_2093_, 1, v___x_2134_);
lean_ctor_set(v___x_2093_, 0, v_chi_2109_);
v___x_2136_ = v___x_2093_;
goto v_reusejp_2135_;
}
else
{
lean_object* v_reuseFailAlloc_2143_; 
v_reuseFailAlloc_2143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2143_, 0, v_chi_2109_);
lean_ctor_set(v_reuseFailAlloc_2143_, 1, v___x_2134_);
v___x_2136_ = v_reuseFailAlloc_2143_;
goto v_reusejp_2135_;
}
v_reusejp_2135_:
{
lean_object* v___x_2138_; 
if (v_isShared_2090_ == 0)
{
lean_ctor_set(v___x_2089_, 1, v___x_2136_);
lean_ctor_set(v___x_2089_, 0, v_clo_2108_);
v___x_2138_ = v___x_2089_;
goto v_reusejp_2137_;
}
else
{
lean_object* v_reuseFailAlloc_2142_; 
v_reuseFailAlloc_2142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2142_, 0, v_clo_2108_);
lean_ctor_set(v_reuseFailAlloc_2142_, 1, v___x_2136_);
v___x_2138_ = v_reuseFailAlloc_2142_;
goto v_reusejp_2137_;
}
v_reusejp_2137_:
{
lean_object* v___x_2140_; 
if (v_isShared_2086_ == 0)
{
lean_ctor_set(v___x_2085_, 1, v___x_2138_);
lean_ctor_set(v___x_2085_, 0, v_cmap_2107_);
v___x_2140_ = v___x_2085_;
goto v_reusejp_2139_;
}
else
{
lean_object* v_reuseFailAlloc_2141_; 
v_reuseFailAlloc_2141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2141_, 0, v_cmap_2107_);
lean_ctor_set(v_reuseFailAlloc_2141_, 1, v___x_2138_);
v___x_2140_ = v_reuseFailAlloc_2141_;
goto v_reusejp_2139_;
}
v_reusejp_2139_:
{
v_a_2075_ = v___x_2140_;
goto v___jp_2074_;
}
}
}
}
}
}
}
v___jp_2146_:
{
if (v___y_2147_ == 0)
{
lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; 
lean_del_object(v___x_2102_);
lean_del_object(v___x_2097_);
lean_del_object(v___x_2093_);
lean_del_object(v___x_2089_);
lean_del_object(v___x_2085_);
v___x_2148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2148_, 0, v_fst_2099_);
lean_ctor_set(v___x_2148_, 1, v_snd_2100_);
v___x_2149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2149_, 0, v_fst_2095_);
lean_ctor_set(v___x_2149_, 1, v___x_2148_);
v___x_2150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2150_, 0, v_fst_2091_);
lean_ctor_set(v___x_2150_, 1, v___x_2149_);
v___x_2151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2151_, 0, v_fst_2087_);
lean_ctor_set(v___x_2151_, 1, v___x_2150_);
v___x_2152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2152_, 0, v_fst_2083_);
lean_ctor_set(v___x_2152_, 1, v___x_2151_);
v_a_2075_ = v___x_2152_;
goto v___jp_2074_;
}
else
{
lean_object* v___x_2153_; lean_object* v___x_2154_; 
v___x_2153_ = l_G2Num_SixJ_canonKey(v___x_2062_, v___x_2063_, v___x_2064_, v_i_2071_, v_a_2065_, v_a_2066_);
v___x_2154_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6___redArg(v_fst_2083_, v___x_2153_);
if (lean_obj_tag(v___x_2154_) == 0)
{
lean_object* v___x_2155_; lean_object* v_fst_2156_; lean_object* v_snd_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; 
v___x_2155_ = l_G2Num_SixJ_sixjSqP(v_F_2067_, v_P_2068_, v___x_2062_, v___x_2063_, v___x_2064_, v_i_2071_, v_a_2065_, v_a_2066_);
v_fst_2156_ = lean_ctor_get(v___x_2155_, 0);
lean_inc(v_fst_2156_);
v_snd_2157_ = lean_ctor_get(v___x_2155_, 1);
lean_inc(v_snd_2157_);
lean_dec_ref(v___x_2155_);
v___x_2158_ = lean_array_get_size(v_fst_2087_);
v___x_2159_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7___redArg(v_fst_2083_, v___x_2153_, v___x_2158_);
v___x_2160_ = lean_array_push(v_fst_2087_, v_fst_2156_);
v___x_2161_ = lean_array_push(v_fst_2091_, v_snd_2157_);
v_cmap_2107_ = v___x_2159_;
v_clo_2108_ = v___x_2160_;
v_chi_2109_ = v___x_2161_;
v_ci_2110_ = v___x_2158_;
goto v___jp_2106_;
}
else
{
lean_object* v_val_2162_; 
lean_dec(v___x_2153_);
v_val_2162_ = lean_ctor_get(v___x_2154_, 0);
lean_inc(v_val_2162_);
lean_dec_ref_known(v___x_2154_, 1);
v_cmap_2107_ = v_fst_2083_;
v_clo_2108_ = v_fst_2087_;
v_chi_2109_ = v_fst_2091_;
v_ci_2110_ = v_val_2162_;
goto v___jp_2106_;
}
}
}
}
}
}
}
}
}
v___jp_2074_:
{
lean_object* v___x_2076_; 
v___x_2076_ = lean_nat_add(v_i_2071_, v_step_2073_);
lean_dec(v_i_2071_);
v_b_2070_ = v_a_2075_;
v_i_2071_ = v___x_2076_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__8___redArg___boxed(lean_object* v___x_2174_, lean_object* v___x_2175_, lean_object* v___x_2176_, lean_object* v_a_2177_, lean_object* v_a_2178_, lean_object* v_F_2179_, lean_object* v_P_2180_, lean_object* v_range_2181_, lean_object* v_b_2182_, lean_object* v_i_2183_){
_start:
{
lean_object* v_res_2184_; 
v_res_2184_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__8___redArg(v___x_2174_, v___x_2175_, v___x_2176_, v_a_2177_, v_a_2178_, v_F_2179_, v_P_2180_, v_range_2181_, v_b_2182_, v_i_2183_);
lean_dec_ref(v_range_2181_);
lean_dec(v_P_2180_);
lean_dec_ref(v_F_2179_);
lean_dec(v_a_2178_);
lean_dec(v_a_2177_);
lean_dec(v___x_2176_);
lean_dec(v___x_2175_);
lean_dec(v___x_2174_);
return v_res_2184_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9_spec__13___redArg(lean_object* v_a_2185_, lean_object* v___x_2186_, lean_object* v___x_2187_, lean_object* v___x_2188_, lean_object* v_F_2189_, lean_object* v_P_2190_, lean_object* v___x_2191_, lean_object* v_ng_2192_, lean_object* v_n_2193_, lean_object* v___x_2194_, lean_object* v_range_2195_, lean_object* v_b_2196_, lean_object* v_i_2197_){
_start:
{
lean_object* v_stop_2198_; lean_object* v_step_2199_; lean_object* v_a_2201_; uint8_t v___x_2204_; 
v_stop_2198_ = lean_ctor_get(v_range_2195_, 1);
v_step_2199_ = lean_ctor_get(v_range_2195_, 2);
v___x_2204_ = lean_nat_dec_lt(v_i_2197_, v_stop_2198_);
if (v___x_2204_ == 0)
{
lean_dec(v_i_2197_);
return v_b_2196_;
}
else
{
lean_object* v_snd_2205_; lean_object* v_snd_2206_; lean_object* v_snd_2207_; lean_object* v_snd_2208_; lean_object* v_snd_2209_; lean_object* v_fst_2210_; lean_object* v___x_2212_; uint8_t v_isShared_2213_; uint8_t v_isSharedCheck_2359_; 
v_snd_2205_ = lean_ctor_get(v_b_2196_, 1);
lean_inc(v_snd_2205_);
v_snd_2206_ = lean_ctor_get(v_snd_2205_, 1);
lean_inc(v_snd_2206_);
v_snd_2207_ = lean_ctor_get(v_snd_2206_, 1);
lean_inc(v_snd_2207_);
v_snd_2208_ = lean_ctor_get(v_snd_2207_, 1);
lean_inc(v_snd_2208_);
v_snd_2209_ = lean_ctor_get(v_snd_2208_, 1);
lean_inc(v_snd_2209_);
v_fst_2210_ = lean_ctor_get(v_b_2196_, 0);
v_isSharedCheck_2359_ = !lean_is_exclusive(v_b_2196_);
if (v_isSharedCheck_2359_ == 0)
{
lean_object* v_unused_2360_; 
v_unused_2360_ = lean_ctor_get(v_b_2196_, 1);
lean_dec(v_unused_2360_);
v___x_2212_ = v_b_2196_;
v_isShared_2213_ = v_isSharedCheck_2359_;
goto v_resetjp_2211_;
}
else
{
lean_inc(v_fst_2210_);
lean_dec(v_b_2196_);
v___x_2212_ = lean_box(0);
v_isShared_2213_ = v_isSharedCheck_2359_;
goto v_resetjp_2211_;
}
v_resetjp_2211_:
{
lean_object* v_fst_2214_; lean_object* v___x_2216_; uint8_t v_isShared_2217_; uint8_t v_isSharedCheck_2357_; 
v_fst_2214_ = lean_ctor_get(v_snd_2205_, 0);
v_isSharedCheck_2357_ = !lean_is_exclusive(v_snd_2205_);
if (v_isSharedCheck_2357_ == 0)
{
lean_object* v_unused_2358_; 
v_unused_2358_ = lean_ctor_get(v_snd_2205_, 1);
lean_dec(v_unused_2358_);
v___x_2216_ = v_snd_2205_;
v_isShared_2217_ = v_isSharedCheck_2357_;
goto v_resetjp_2215_;
}
else
{
lean_inc(v_fst_2214_);
lean_dec(v_snd_2205_);
v___x_2216_ = lean_box(0);
v_isShared_2217_ = v_isSharedCheck_2357_;
goto v_resetjp_2215_;
}
v_resetjp_2215_:
{
lean_object* v_fst_2218_; lean_object* v___x_2220_; uint8_t v_isShared_2221_; uint8_t v_isSharedCheck_2355_; 
v_fst_2218_ = lean_ctor_get(v_snd_2206_, 0);
v_isSharedCheck_2355_ = !lean_is_exclusive(v_snd_2206_);
if (v_isSharedCheck_2355_ == 0)
{
lean_object* v_unused_2356_; 
v_unused_2356_ = lean_ctor_get(v_snd_2206_, 1);
lean_dec(v_unused_2356_);
v___x_2220_ = v_snd_2206_;
v_isShared_2221_ = v_isSharedCheck_2355_;
goto v_resetjp_2219_;
}
else
{
lean_inc(v_fst_2218_);
lean_dec(v_snd_2206_);
v___x_2220_ = lean_box(0);
v_isShared_2221_ = v_isSharedCheck_2355_;
goto v_resetjp_2219_;
}
v_resetjp_2219_:
{
lean_object* v_fst_2222_; lean_object* v___x_2224_; uint8_t v_isShared_2225_; uint8_t v_isSharedCheck_2353_; 
v_fst_2222_ = lean_ctor_get(v_snd_2207_, 0);
v_isSharedCheck_2353_ = !lean_is_exclusive(v_snd_2207_);
if (v_isSharedCheck_2353_ == 0)
{
lean_object* v_unused_2354_; 
v_unused_2354_ = lean_ctor_get(v_snd_2207_, 1);
lean_dec(v_unused_2354_);
v___x_2224_ = v_snd_2207_;
v_isShared_2225_ = v_isSharedCheck_2353_;
goto v_resetjp_2223_;
}
else
{
lean_inc(v_fst_2222_);
lean_dec(v_snd_2207_);
v___x_2224_ = lean_box(0);
v_isShared_2225_ = v_isSharedCheck_2353_;
goto v_resetjp_2223_;
}
v_resetjp_2223_:
{
lean_object* v_fst_2226_; lean_object* v___x_2228_; uint8_t v_isShared_2229_; uint8_t v_isSharedCheck_2351_; 
v_fst_2226_ = lean_ctor_get(v_snd_2208_, 0);
v_isSharedCheck_2351_ = !lean_is_exclusive(v_snd_2208_);
if (v_isSharedCheck_2351_ == 0)
{
lean_object* v_unused_2352_; 
v_unused_2352_ = lean_ctor_get(v_snd_2208_, 1);
lean_dec(v_unused_2352_);
v___x_2228_ = v_snd_2208_;
v_isShared_2229_ = v_isSharedCheck_2351_;
goto v_resetjp_2227_;
}
else
{
lean_inc(v_fst_2226_);
lean_dec(v_snd_2208_);
v___x_2228_ = lean_box(0);
v_isShared_2229_ = v_isSharedCheck_2351_;
goto v_resetjp_2227_;
}
v_resetjp_2227_:
{
lean_object* v_fst_2230_; lean_object* v_snd_2231_; lean_object* v___x_2233_; uint8_t v_isShared_2234_; uint8_t v_isSharedCheck_2350_; 
v_fst_2230_ = lean_ctor_get(v_snd_2209_, 0);
v_snd_2231_ = lean_ctor_get(v_snd_2209_, 1);
v_isSharedCheck_2350_ = !lean_is_exclusive(v_snd_2209_);
if (v_isSharedCheck_2350_ == 0)
{
v___x_2233_ = v_snd_2209_;
v_isShared_2234_ = v_isSharedCheck_2350_;
goto v_resetjp_2232_;
}
else
{
lean_inc(v_snd_2231_);
lean_inc(v_fst_2230_);
lean_dec(v_snd_2209_);
v___x_2233_ = lean_box(0);
v_isShared_2234_ = v_isSharedCheck_2350_;
goto v_resetjp_2232_;
}
v_resetjp_2232_:
{
uint8_t v___x_2235_; 
v___x_2235_ = l_G2Num_StripS_admB(v_a_2185_, v_i_2197_, v___x_2186_);
if (v___x_2235_ == 0)
{
lean_object* v___x_2237_; 
if (v_isShared_2234_ == 0)
{
v___x_2237_ = v___x_2233_;
goto v_reusejp_2236_;
}
else
{
lean_object* v_reuseFailAlloc_2253_; 
v_reuseFailAlloc_2253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2253_, 0, v_fst_2230_);
lean_ctor_set(v_reuseFailAlloc_2253_, 1, v_snd_2231_);
v___x_2237_ = v_reuseFailAlloc_2253_;
goto v_reusejp_2236_;
}
v_reusejp_2236_:
{
lean_object* v___x_2239_; 
if (v_isShared_2229_ == 0)
{
lean_ctor_set(v___x_2228_, 1, v___x_2237_);
v___x_2239_ = v___x_2228_;
goto v_reusejp_2238_;
}
else
{
lean_object* v_reuseFailAlloc_2252_; 
v_reuseFailAlloc_2252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2252_, 0, v_fst_2226_);
lean_ctor_set(v_reuseFailAlloc_2252_, 1, v___x_2237_);
v___x_2239_ = v_reuseFailAlloc_2252_;
goto v_reusejp_2238_;
}
v_reusejp_2238_:
{
lean_object* v___x_2241_; 
if (v_isShared_2225_ == 0)
{
lean_ctor_set(v___x_2224_, 1, v___x_2239_);
v___x_2241_ = v___x_2224_;
goto v_reusejp_2240_;
}
else
{
lean_object* v_reuseFailAlloc_2251_; 
v_reuseFailAlloc_2251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2251_, 0, v_fst_2222_);
lean_ctor_set(v_reuseFailAlloc_2251_, 1, v___x_2239_);
v___x_2241_ = v_reuseFailAlloc_2251_;
goto v_reusejp_2240_;
}
v_reusejp_2240_:
{
lean_object* v___x_2243_; 
if (v_isShared_2221_ == 0)
{
lean_ctor_set(v___x_2220_, 1, v___x_2241_);
v___x_2243_ = v___x_2220_;
goto v_reusejp_2242_;
}
else
{
lean_object* v_reuseFailAlloc_2250_; 
v_reuseFailAlloc_2250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2250_, 0, v_fst_2218_);
lean_ctor_set(v_reuseFailAlloc_2250_, 1, v___x_2241_);
v___x_2243_ = v_reuseFailAlloc_2250_;
goto v_reusejp_2242_;
}
v_reusejp_2242_:
{
lean_object* v___x_2245_; 
if (v_isShared_2217_ == 0)
{
lean_ctor_set(v___x_2216_, 1, v___x_2243_);
v___x_2245_ = v___x_2216_;
goto v_reusejp_2244_;
}
else
{
lean_object* v_reuseFailAlloc_2249_; 
v_reuseFailAlloc_2249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2249_, 0, v_fst_2214_);
lean_ctor_set(v_reuseFailAlloc_2249_, 1, v___x_2243_);
v___x_2245_ = v_reuseFailAlloc_2249_;
goto v_reusejp_2244_;
}
v_reusejp_2244_:
{
lean_object* v___x_2247_; 
if (v_isShared_2213_ == 0)
{
lean_ctor_set(v___x_2212_, 1, v___x_2245_);
v___x_2247_ = v___x_2212_;
goto v_reusejp_2246_;
}
else
{
lean_object* v_reuseFailAlloc_2248_; 
v_reuseFailAlloc_2248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2248_, 0, v_fst_2210_);
lean_ctor_set(v_reuseFailAlloc_2248_, 1, v___x_2245_);
v___x_2247_ = v_reuseFailAlloc_2248_;
goto v_reusejp_2246_;
}
v_reusejp_2246_:
{
v_a_2201_ = v___x_2247_;
goto v___jp_2200_;
}
}
}
}
}
}
}
else
{
lean_object* v_nH_2254_; lean_object* v___x_2256_; 
v_nH_2254_ = lean_unsigned_to_nat(0u);
if (v_isShared_2234_ == 0)
{
lean_ctor_set(v___x_2233_, 1, v_nH_2254_);
lean_ctor_set(v___x_2233_, 0, v_snd_2231_);
v___x_2256_ = v___x_2233_;
goto v_reusejp_2255_;
}
else
{
lean_object* v_reuseFailAlloc_2349_; 
v_reuseFailAlloc_2349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2349_, 0, v_snd_2231_);
lean_ctor_set(v_reuseFailAlloc_2349_, 1, v_nH_2254_);
v___x_2256_ = v_reuseFailAlloc_2349_;
goto v_reusejp_2255_;
}
v_reusejp_2255_:
{
lean_object* v___x_2258_; 
if (v_isShared_2229_ == 0)
{
lean_ctor_set(v___x_2228_, 1, v___x_2256_);
lean_ctor_set(v___x_2228_, 0, v_fst_2230_);
v___x_2258_ = v___x_2228_;
goto v_reusejp_2257_;
}
else
{
lean_object* v_reuseFailAlloc_2348_; 
v_reuseFailAlloc_2348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2348_, 0, v_fst_2230_);
lean_ctor_set(v_reuseFailAlloc_2348_, 1, v___x_2256_);
v___x_2258_ = v_reuseFailAlloc_2348_;
goto v_reusejp_2257_;
}
v_reusejp_2257_:
{
lean_object* v___x_2260_; 
if (v_isShared_2225_ == 0)
{
lean_ctor_set(v___x_2224_, 1, v___x_2258_);
lean_ctor_set(v___x_2224_, 0, v_fst_2218_);
v___x_2260_ = v___x_2224_;
goto v_reusejp_2259_;
}
else
{
lean_object* v_reuseFailAlloc_2347_; 
v_reuseFailAlloc_2347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2347_, 0, v_fst_2218_);
lean_ctor_set(v_reuseFailAlloc_2347_, 1, v___x_2258_);
v___x_2260_ = v_reuseFailAlloc_2347_;
goto v_reusejp_2259_;
}
v_reusejp_2259_:
{
lean_object* v___x_2262_; 
if (v_isShared_2221_ == 0)
{
lean_ctor_set(v___x_2220_, 1, v___x_2260_);
lean_ctor_set(v___x_2220_, 0, v_fst_2214_);
v___x_2262_ = v___x_2220_;
goto v_reusejp_2261_;
}
else
{
lean_object* v_reuseFailAlloc_2346_; 
v_reuseFailAlloc_2346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2346_, 0, v_fst_2214_);
lean_ctor_set(v_reuseFailAlloc_2346_, 1, v___x_2260_);
v___x_2262_ = v_reuseFailAlloc_2346_;
goto v_reusejp_2261_;
}
v_reusejp_2261_:
{
lean_object* v___x_2264_; 
if (v_isShared_2217_ == 0)
{
lean_ctor_set(v___x_2216_, 1, v___x_2262_);
lean_ctor_set(v___x_2216_, 0, v_fst_2210_);
v___x_2264_ = v___x_2216_;
goto v_reusejp_2263_;
}
else
{
lean_object* v_reuseFailAlloc_2345_; 
v_reuseFailAlloc_2345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2345_, 0, v_fst_2210_);
lean_ctor_set(v_reuseFailAlloc_2345_, 1, v___x_2262_);
v___x_2264_ = v_reuseFailAlloc_2345_;
goto v_reusejp_2263_;
}
v_reusejp_2263_:
{
lean_object* v___x_2265_; lean_object* v_snd_2266_; lean_object* v_snd_2267_; lean_object* v_snd_2268_; lean_object* v_snd_2269_; lean_object* v_fst_2270_; lean_object* v___x_2272_; uint8_t v_isShared_2273_; uint8_t v_isSharedCheck_2343_; 
v___x_2265_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__8___redArg(v___x_2186_, v___x_2187_, v___x_2188_, v_a_2185_, v_i_2197_, v_F_2189_, v_P_2190_, v___x_2191_, v___x_2264_, v_nH_2254_);
v_snd_2266_ = lean_ctor_get(v___x_2265_, 1);
lean_inc(v_snd_2266_);
v_snd_2267_ = lean_ctor_get(v_snd_2266_, 1);
lean_inc(v_snd_2267_);
v_snd_2268_ = lean_ctor_get(v_snd_2267_, 1);
lean_inc(v_snd_2268_);
v_snd_2269_ = lean_ctor_get(v_snd_2268_, 1);
lean_inc(v_snd_2269_);
v_fst_2270_ = lean_ctor_get(v___x_2265_, 0);
v_isSharedCheck_2343_ = !lean_is_exclusive(v___x_2265_);
if (v_isSharedCheck_2343_ == 0)
{
lean_object* v_unused_2344_; 
v_unused_2344_ = lean_ctor_get(v___x_2265_, 1);
lean_dec(v_unused_2344_);
v___x_2272_ = v___x_2265_;
v_isShared_2273_ = v_isSharedCheck_2343_;
goto v_resetjp_2271_;
}
else
{
lean_inc(v_fst_2270_);
lean_dec(v___x_2265_);
v___x_2272_ = lean_box(0);
v_isShared_2273_ = v_isSharedCheck_2343_;
goto v_resetjp_2271_;
}
v_resetjp_2271_:
{
lean_object* v_fst_2274_; lean_object* v___x_2276_; uint8_t v_isShared_2277_; uint8_t v_isSharedCheck_2341_; 
v_fst_2274_ = lean_ctor_get(v_snd_2266_, 0);
v_isSharedCheck_2341_ = !lean_is_exclusive(v_snd_2266_);
if (v_isSharedCheck_2341_ == 0)
{
lean_object* v_unused_2342_; 
v_unused_2342_ = lean_ctor_get(v_snd_2266_, 1);
lean_dec(v_unused_2342_);
v___x_2276_ = v_snd_2266_;
v_isShared_2277_ = v_isSharedCheck_2341_;
goto v_resetjp_2275_;
}
else
{
lean_inc(v_fst_2274_);
lean_dec(v_snd_2266_);
v___x_2276_ = lean_box(0);
v_isShared_2277_ = v_isSharedCheck_2341_;
goto v_resetjp_2275_;
}
v_resetjp_2275_:
{
lean_object* v_fst_2278_; lean_object* v___x_2280_; uint8_t v_isShared_2281_; uint8_t v_isSharedCheck_2339_; 
v_fst_2278_ = lean_ctor_get(v_snd_2267_, 0);
v_isSharedCheck_2339_ = !lean_is_exclusive(v_snd_2267_);
if (v_isSharedCheck_2339_ == 0)
{
lean_object* v_unused_2340_; 
v_unused_2340_ = lean_ctor_get(v_snd_2267_, 1);
lean_dec(v_unused_2340_);
v___x_2280_ = v_snd_2267_;
v_isShared_2281_ = v_isSharedCheck_2339_;
goto v_resetjp_2279_;
}
else
{
lean_inc(v_fst_2278_);
lean_dec(v_snd_2267_);
v___x_2280_ = lean_box(0);
v_isShared_2281_ = v_isSharedCheck_2339_;
goto v_resetjp_2279_;
}
v_resetjp_2279_:
{
lean_object* v_fst_2282_; lean_object* v___x_2284_; uint8_t v_isShared_2285_; uint8_t v_isSharedCheck_2337_; 
v_fst_2282_ = lean_ctor_get(v_snd_2268_, 0);
v_isSharedCheck_2337_ = !lean_is_exclusive(v_snd_2268_);
if (v_isSharedCheck_2337_ == 0)
{
lean_object* v_unused_2338_; 
v_unused_2338_ = lean_ctor_get(v_snd_2268_, 1);
lean_dec(v_unused_2338_);
v___x_2284_ = v_snd_2268_;
v_isShared_2285_ = v_isSharedCheck_2337_;
goto v_resetjp_2283_;
}
else
{
lean_inc(v_fst_2282_);
lean_dec(v_snd_2268_);
v___x_2284_ = lean_box(0);
v_isShared_2285_ = v_isSharedCheck_2337_;
goto v_resetjp_2283_;
}
v_resetjp_2283_:
{
lean_object* v_fst_2286_; lean_object* v_snd_2287_; lean_object* v___x_2289_; uint8_t v_isShared_2290_; uint8_t v_isSharedCheck_2336_; 
v_fst_2286_ = lean_ctor_get(v_snd_2269_, 0);
v_snd_2287_ = lean_ctor_get(v_snd_2269_, 1);
v_isSharedCheck_2336_ = !lean_is_exclusive(v_snd_2269_);
if (v_isSharedCheck_2336_ == 0)
{
v___x_2289_ = v_snd_2269_;
v_isShared_2290_ = v_isSharedCheck_2336_;
goto v_resetjp_2288_;
}
else
{
lean_inc(v_snd_2287_);
lean_inc(v_fst_2286_);
lean_dec(v_snd_2269_);
v___x_2289_ = lean_box(0);
v_isShared_2290_ = v_isSharedCheck_2336_;
goto v_resetjp_2288_;
}
v_resetjp_2288_:
{
uint8_t v___x_2291_; 
v___x_2291_ = lean_nat_dec_lt(v_nH_2254_, v_snd_2287_);
lean_dec(v_snd_2287_);
if (v___x_2291_ == 0)
{
lean_object* v___x_2293_; 
if (v_isShared_2290_ == 0)
{
lean_ctor_set(v___x_2289_, 1, v_fst_2286_);
lean_ctor_set(v___x_2289_, 0, v_fst_2282_);
v___x_2293_ = v___x_2289_;
goto v_reusejp_2292_;
}
else
{
lean_object* v_reuseFailAlloc_2309_; 
v_reuseFailAlloc_2309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2309_, 0, v_fst_2282_);
lean_ctor_set(v_reuseFailAlloc_2309_, 1, v_fst_2286_);
v___x_2293_ = v_reuseFailAlloc_2309_;
goto v_reusejp_2292_;
}
v_reusejp_2292_:
{
lean_object* v___x_2295_; 
if (v_isShared_2285_ == 0)
{
lean_ctor_set(v___x_2284_, 1, v___x_2293_);
lean_ctor_set(v___x_2284_, 0, v_fst_2226_);
v___x_2295_ = v___x_2284_;
goto v_reusejp_2294_;
}
else
{
lean_object* v_reuseFailAlloc_2308_; 
v_reuseFailAlloc_2308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2308_, 0, v_fst_2226_);
lean_ctor_set(v_reuseFailAlloc_2308_, 1, v___x_2293_);
v___x_2295_ = v_reuseFailAlloc_2308_;
goto v_reusejp_2294_;
}
v_reusejp_2294_:
{
lean_object* v___x_2297_; 
if (v_isShared_2281_ == 0)
{
lean_ctor_set(v___x_2280_, 1, v___x_2295_);
lean_ctor_set(v___x_2280_, 0, v_fst_2222_);
v___x_2297_ = v___x_2280_;
goto v_reusejp_2296_;
}
else
{
lean_object* v_reuseFailAlloc_2307_; 
v_reuseFailAlloc_2307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2307_, 0, v_fst_2222_);
lean_ctor_set(v_reuseFailAlloc_2307_, 1, v___x_2295_);
v___x_2297_ = v_reuseFailAlloc_2307_;
goto v_reusejp_2296_;
}
v_reusejp_2296_:
{
lean_object* v___x_2299_; 
if (v_isShared_2277_ == 0)
{
lean_ctor_set(v___x_2276_, 1, v___x_2297_);
lean_ctor_set(v___x_2276_, 0, v_fst_2278_);
v___x_2299_ = v___x_2276_;
goto v_reusejp_2298_;
}
else
{
lean_object* v_reuseFailAlloc_2306_; 
v_reuseFailAlloc_2306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2306_, 0, v_fst_2278_);
lean_ctor_set(v_reuseFailAlloc_2306_, 1, v___x_2297_);
v___x_2299_ = v_reuseFailAlloc_2306_;
goto v_reusejp_2298_;
}
v_reusejp_2298_:
{
lean_object* v___x_2301_; 
if (v_isShared_2273_ == 0)
{
lean_ctor_set(v___x_2272_, 1, v___x_2299_);
lean_ctor_set(v___x_2272_, 0, v_fst_2274_);
v___x_2301_ = v___x_2272_;
goto v_reusejp_2300_;
}
else
{
lean_object* v_reuseFailAlloc_2305_; 
v_reuseFailAlloc_2305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2305_, 0, v_fst_2274_);
lean_ctor_set(v_reuseFailAlloc_2305_, 1, v___x_2299_);
v___x_2301_ = v_reuseFailAlloc_2305_;
goto v_reusejp_2300_;
}
v_reusejp_2300_:
{
lean_object* v___x_2303_; 
if (v_isShared_2213_ == 0)
{
lean_ctor_set(v___x_2212_, 1, v___x_2301_);
lean_ctor_set(v___x_2212_, 0, v_fst_2270_);
v___x_2303_ = v___x_2212_;
goto v_reusejp_2302_;
}
else
{
lean_object* v_reuseFailAlloc_2304_; 
v_reuseFailAlloc_2304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2304_, 0, v_fst_2270_);
lean_ctor_set(v_reuseFailAlloc_2304_, 1, v___x_2301_);
v___x_2303_ = v_reuseFailAlloc_2304_;
goto v_reusejp_2302_;
}
v_reusejp_2302_:
{
v_a_2201_ = v___x_2303_;
goto v___jp_2200_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2319_; 
v___x_2310_ = lean_nat_mul(v_a_2185_, v_ng_2192_);
v___x_2311_ = lean_nat_add(v___x_2310_, v_i_2197_);
lean_dec(v___x_2310_);
v___x_2312_ = lean_nat_mul(v___x_2311_, v_n_2193_);
lean_dec(v___x_2311_);
v___x_2313_ = lean_nat_add(v___x_2312_, v___x_2186_);
lean_dec(v___x_2312_);
v___x_2314_ = lean_array_get_borrowed(v_nH_2254_, v___x_2194_, v___x_2313_);
lean_dec(v___x_2313_);
lean_inc(v___x_2314_);
v___x_2315_ = lean_array_push(v_fst_2222_, v___x_2314_);
v___x_2316_ = lean_array_get_size(v_fst_2282_);
v___x_2317_ = lean_array_push(v_fst_2226_, v___x_2316_);
if (v_isShared_2290_ == 0)
{
lean_ctor_set(v___x_2289_, 1, v_fst_2286_);
lean_ctor_set(v___x_2289_, 0, v_fst_2282_);
v___x_2319_ = v___x_2289_;
goto v_reusejp_2318_;
}
else
{
lean_object* v_reuseFailAlloc_2335_; 
v_reuseFailAlloc_2335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2335_, 0, v_fst_2282_);
lean_ctor_set(v_reuseFailAlloc_2335_, 1, v_fst_2286_);
v___x_2319_ = v_reuseFailAlloc_2335_;
goto v_reusejp_2318_;
}
v_reusejp_2318_:
{
lean_object* v___x_2321_; 
if (v_isShared_2285_ == 0)
{
lean_ctor_set(v___x_2284_, 1, v___x_2319_);
lean_ctor_set(v___x_2284_, 0, v___x_2317_);
v___x_2321_ = v___x_2284_;
goto v_reusejp_2320_;
}
else
{
lean_object* v_reuseFailAlloc_2334_; 
v_reuseFailAlloc_2334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2334_, 0, v___x_2317_);
lean_ctor_set(v_reuseFailAlloc_2334_, 1, v___x_2319_);
v___x_2321_ = v_reuseFailAlloc_2334_;
goto v_reusejp_2320_;
}
v_reusejp_2320_:
{
lean_object* v___x_2323_; 
if (v_isShared_2281_ == 0)
{
lean_ctor_set(v___x_2280_, 1, v___x_2321_);
lean_ctor_set(v___x_2280_, 0, v___x_2315_);
v___x_2323_ = v___x_2280_;
goto v_reusejp_2322_;
}
else
{
lean_object* v_reuseFailAlloc_2333_; 
v_reuseFailAlloc_2333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2333_, 0, v___x_2315_);
lean_ctor_set(v_reuseFailAlloc_2333_, 1, v___x_2321_);
v___x_2323_ = v_reuseFailAlloc_2333_;
goto v_reusejp_2322_;
}
v_reusejp_2322_:
{
lean_object* v___x_2325_; 
if (v_isShared_2277_ == 0)
{
lean_ctor_set(v___x_2276_, 1, v___x_2323_);
lean_ctor_set(v___x_2276_, 0, v_fst_2278_);
v___x_2325_ = v___x_2276_;
goto v_reusejp_2324_;
}
else
{
lean_object* v_reuseFailAlloc_2332_; 
v_reuseFailAlloc_2332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2332_, 0, v_fst_2278_);
lean_ctor_set(v_reuseFailAlloc_2332_, 1, v___x_2323_);
v___x_2325_ = v_reuseFailAlloc_2332_;
goto v_reusejp_2324_;
}
v_reusejp_2324_:
{
lean_object* v___x_2327_; 
if (v_isShared_2273_ == 0)
{
lean_ctor_set(v___x_2272_, 1, v___x_2325_);
lean_ctor_set(v___x_2272_, 0, v_fst_2274_);
v___x_2327_ = v___x_2272_;
goto v_reusejp_2326_;
}
else
{
lean_object* v_reuseFailAlloc_2331_; 
v_reuseFailAlloc_2331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2331_, 0, v_fst_2274_);
lean_ctor_set(v_reuseFailAlloc_2331_, 1, v___x_2325_);
v___x_2327_ = v_reuseFailAlloc_2331_;
goto v_reusejp_2326_;
}
v_reusejp_2326_:
{
lean_object* v___x_2329_; 
if (v_isShared_2213_ == 0)
{
lean_ctor_set(v___x_2212_, 1, v___x_2327_);
lean_ctor_set(v___x_2212_, 0, v_fst_2270_);
v___x_2329_ = v___x_2212_;
goto v_reusejp_2328_;
}
else
{
lean_object* v_reuseFailAlloc_2330_; 
v_reuseFailAlloc_2330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2330_, 0, v_fst_2270_);
lean_ctor_set(v_reuseFailAlloc_2330_, 1, v___x_2327_);
v___x_2329_ = v_reuseFailAlloc_2330_;
goto v_reusejp_2328_;
}
v_reusejp_2328_:
{
v_a_2201_ = v___x_2329_;
goto v___jp_2200_;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
v___jp_2200_:
{
lean_object* v___x_2202_; 
v___x_2202_ = lean_nat_add(v_i_2197_, v_step_2199_);
lean_dec(v_i_2197_);
v_b_2196_ = v_a_2201_;
v_i_2197_ = v___x_2202_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9_spec__13___redArg___boxed(lean_object* v_a_2361_, lean_object* v___x_2362_, lean_object* v___x_2363_, lean_object* v___x_2364_, lean_object* v_F_2365_, lean_object* v_P_2366_, lean_object* v___x_2367_, lean_object* v_ng_2368_, lean_object* v_n_2369_, lean_object* v___x_2370_, lean_object* v_range_2371_, lean_object* v_b_2372_, lean_object* v_i_2373_){
_start:
{
lean_object* v_res_2374_; 
v_res_2374_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9_spec__13___redArg(v_a_2361_, v___x_2362_, v___x_2363_, v___x_2364_, v_F_2365_, v_P_2366_, v___x_2367_, v_ng_2368_, v_n_2369_, v___x_2370_, v_range_2371_, v_b_2372_, v_i_2373_);
lean_dec_ref(v_range_2371_);
lean_dec_ref(v___x_2370_);
lean_dec(v_n_2369_);
lean_dec(v_ng_2368_);
lean_dec_ref(v___x_2367_);
lean_dec(v_P_2366_);
lean_dec_ref(v_F_2365_);
lean_dec(v___x_2364_);
lean_dec(v___x_2363_);
lean_dec(v___x_2362_);
lean_dec(v_a_2361_);
return v_res_2374_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9___redArg(lean_object* v___x_2375_, lean_object* v___x_2376_, lean_object* v___x_2377_, lean_object* v_a_2378_, lean_object* v_F_2379_, lean_object* v_P_2380_, lean_object* v___x_2381_, lean_object* v_ng_2382_, lean_object* v_n_2383_, lean_object* v___x_2384_, lean_object* v_range_2385_, lean_object* v_b_2386_, lean_object* v_i_2387_){
_start:
{
lean_object* v_stop_2388_; lean_object* v_step_2389_; lean_object* v_a_2391_; uint8_t v___x_2394_; 
v_stop_2388_ = lean_ctor_get(v_range_2385_, 1);
v_step_2389_ = lean_ctor_get(v_range_2385_, 2);
v___x_2394_ = lean_nat_dec_lt(v_i_2387_, v_stop_2388_);
if (v___x_2394_ == 0)
{
return v_b_2386_;
}
else
{
lean_object* v_snd_2395_; lean_object* v_snd_2396_; lean_object* v_snd_2397_; lean_object* v_snd_2398_; lean_object* v_snd_2399_; lean_object* v_fst_2400_; lean_object* v___x_2402_; uint8_t v_isShared_2403_; uint8_t v_isSharedCheck_2549_; 
v_snd_2395_ = lean_ctor_get(v_b_2386_, 1);
lean_inc(v_snd_2395_);
v_snd_2396_ = lean_ctor_get(v_snd_2395_, 1);
lean_inc(v_snd_2396_);
v_snd_2397_ = lean_ctor_get(v_snd_2396_, 1);
lean_inc(v_snd_2397_);
v_snd_2398_ = lean_ctor_get(v_snd_2397_, 1);
lean_inc(v_snd_2398_);
v_snd_2399_ = lean_ctor_get(v_snd_2398_, 1);
lean_inc(v_snd_2399_);
v_fst_2400_ = lean_ctor_get(v_b_2386_, 0);
v_isSharedCheck_2549_ = !lean_is_exclusive(v_b_2386_);
if (v_isSharedCheck_2549_ == 0)
{
lean_object* v_unused_2550_; 
v_unused_2550_ = lean_ctor_get(v_b_2386_, 1);
lean_dec(v_unused_2550_);
v___x_2402_ = v_b_2386_;
v_isShared_2403_ = v_isSharedCheck_2549_;
goto v_resetjp_2401_;
}
else
{
lean_inc(v_fst_2400_);
lean_dec(v_b_2386_);
v___x_2402_ = lean_box(0);
v_isShared_2403_ = v_isSharedCheck_2549_;
goto v_resetjp_2401_;
}
v_resetjp_2401_:
{
lean_object* v_fst_2404_; lean_object* v___x_2406_; uint8_t v_isShared_2407_; uint8_t v_isSharedCheck_2547_; 
v_fst_2404_ = lean_ctor_get(v_snd_2395_, 0);
v_isSharedCheck_2547_ = !lean_is_exclusive(v_snd_2395_);
if (v_isSharedCheck_2547_ == 0)
{
lean_object* v_unused_2548_; 
v_unused_2548_ = lean_ctor_get(v_snd_2395_, 1);
lean_dec(v_unused_2548_);
v___x_2406_ = v_snd_2395_;
v_isShared_2407_ = v_isSharedCheck_2547_;
goto v_resetjp_2405_;
}
else
{
lean_inc(v_fst_2404_);
lean_dec(v_snd_2395_);
v___x_2406_ = lean_box(0);
v_isShared_2407_ = v_isSharedCheck_2547_;
goto v_resetjp_2405_;
}
v_resetjp_2405_:
{
lean_object* v_fst_2408_; lean_object* v___x_2410_; uint8_t v_isShared_2411_; uint8_t v_isSharedCheck_2545_; 
v_fst_2408_ = lean_ctor_get(v_snd_2396_, 0);
v_isSharedCheck_2545_ = !lean_is_exclusive(v_snd_2396_);
if (v_isSharedCheck_2545_ == 0)
{
lean_object* v_unused_2546_; 
v_unused_2546_ = lean_ctor_get(v_snd_2396_, 1);
lean_dec(v_unused_2546_);
v___x_2410_ = v_snd_2396_;
v_isShared_2411_ = v_isSharedCheck_2545_;
goto v_resetjp_2409_;
}
else
{
lean_inc(v_fst_2408_);
lean_dec(v_snd_2396_);
v___x_2410_ = lean_box(0);
v_isShared_2411_ = v_isSharedCheck_2545_;
goto v_resetjp_2409_;
}
v_resetjp_2409_:
{
lean_object* v_fst_2412_; lean_object* v___x_2414_; uint8_t v_isShared_2415_; uint8_t v_isSharedCheck_2543_; 
v_fst_2412_ = lean_ctor_get(v_snd_2397_, 0);
v_isSharedCheck_2543_ = !lean_is_exclusive(v_snd_2397_);
if (v_isSharedCheck_2543_ == 0)
{
lean_object* v_unused_2544_; 
v_unused_2544_ = lean_ctor_get(v_snd_2397_, 1);
lean_dec(v_unused_2544_);
v___x_2414_ = v_snd_2397_;
v_isShared_2415_ = v_isSharedCheck_2543_;
goto v_resetjp_2413_;
}
else
{
lean_inc(v_fst_2412_);
lean_dec(v_snd_2397_);
v___x_2414_ = lean_box(0);
v_isShared_2415_ = v_isSharedCheck_2543_;
goto v_resetjp_2413_;
}
v_resetjp_2413_:
{
lean_object* v_fst_2416_; lean_object* v___x_2418_; uint8_t v_isShared_2419_; uint8_t v_isSharedCheck_2541_; 
v_fst_2416_ = lean_ctor_get(v_snd_2398_, 0);
v_isSharedCheck_2541_ = !lean_is_exclusive(v_snd_2398_);
if (v_isSharedCheck_2541_ == 0)
{
lean_object* v_unused_2542_; 
v_unused_2542_ = lean_ctor_get(v_snd_2398_, 1);
lean_dec(v_unused_2542_);
v___x_2418_ = v_snd_2398_;
v_isShared_2419_ = v_isSharedCheck_2541_;
goto v_resetjp_2417_;
}
else
{
lean_inc(v_fst_2416_);
lean_dec(v_snd_2398_);
v___x_2418_ = lean_box(0);
v_isShared_2419_ = v_isSharedCheck_2541_;
goto v_resetjp_2417_;
}
v_resetjp_2417_:
{
lean_object* v_fst_2420_; lean_object* v_snd_2421_; lean_object* v___x_2423_; uint8_t v_isShared_2424_; uint8_t v_isSharedCheck_2540_; 
v_fst_2420_ = lean_ctor_get(v_snd_2399_, 0);
v_snd_2421_ = lean_ctor_get(v_snd_2399_, 1);
v_isSharedCheck_2540_ = !lean_is_exclusive(v_snd_2399_);
if (v_isSharedCheck_2540_ == 0)
{
v___x_2423_ = v_snd_2399_;
v_isShared_2424_ = v_isSharedCheck_2540_;
goto v_resetjp_2422_;
}
else
{
lean_inc(v_snd_2421_);
lean_inc(v_fst_2420_);
lean_dec(v_snd_2399_);
v___x_2423_ = lean_box(0);
v_isShared_2424_ = v_isSharedCheck_2540_;
goto v_resetjp_2422_;
}
v_resetjp_2422_:
{
uint8_t v___x_2425_; 
v___x_2425_ = l_G2Num_StripS_admB(v_a_2378_, v_i_2387_, v___x_2375_);
if (v___x_2425_ == 0)
{
lean_object* v___x_2427_; 
if (v_isShared_2424_ == 0)
{
v___x_2427_ = v___x_2423_;
goto v_reusejp_2426_;
}
else
{
lean_object* v_reuseFailAlloc_2443_; 
v_reuseFailAlloc_2443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2443_, 0, v_fst_2420_);
lean_ctor_set(v_reuseFailAlloc_2443_, 1, v_snd_2421_);
v___x_2427_ = v_reuseFailAlloc_2443_;
goto v_reusejp_2426_;
}
v_reusejp_2426_:
{
lean_object* v___x_2429_; 
if (v_isShared_2419_ == 0)
{
lean_ctor_set(v___x_2418_, 1, v___x_2427_);
v___x_2429_ = v___x_2418_;
goto v_reusejp_2428_;
}
else
{
lean_object* v_reuseFailAlloc_2442_; 
v_reuseFailAlloc_2442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2442_, 0, v_fst_2416_);
lean_ctor_set(v_reuseFailAlloc_2442_, 1, v___x_2427_);
v___x_2429_ = v_reuseFailAlloc_2442_;
goto v_reusejp_2428_;
}
v_reusejp_2428_:
{
lean_object* v___x_2431_; 
if (v_isShared_2415_ == 0)
{
lean_ctor_set(v___x_2414_, 1, v___x_2429_);
v___x_2431_ = v___x_2414_;
goto v_reusejp_2430_;
}
else
{
lean_object* v_reuseFailAlloc_2441_; 
v_reuseFailAlloc_2441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2441_, 0, v_fst_2412_);
lean_ctor_set(v_reuseFailAlloc_2441_, 1, v___x_2429_);
v___x_2431_ = v_reuseFailAlloc_2441_;
goto v_reusejp_2430_;
}
v_reusejp_2430_:
{
lean_object* v___x_2433_; 
if (v_isShared_2411_ == 0)
{
lean_ctor_set(v___x_2410_, 1, v___x_2431_);
v___x_2433_ = v___x_2410_;
goto v_reusejp_2432_;
}
else
{
lean_object* v_reuseFailAlloc_2440_; 
v_reuseFailAlloc_2440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2440_, 0, v_fst_2408_);
lean_ctor_set(v_reuseFailAlloc_2440_, 1, v___x_2431_);
v___x_2433_ = v_reuseFailAlloc_2440_;
goto v_reusejp_2432_;
}
v_reusejp_2432_:
{
lean_object* v___x_2435_; 
if (v_isShared_2407_ == 0)
{
lean_ctor_set(v___x_2406_, 1, v___x_2433_);
v___x_2435_ = v___x_2406_;
goto v_reusejp_2434_;
}
else
{
lean_object* v_reuseFailAlloc_2439_; 
v_reuseFailAlloc_2439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2439_, 0, v_fst_2404_);
lean_ctor_set(v_reuseFailAlloc_2439_, 1, v___x_2433_);
v___x_2435_ = v_reuseFailAlloc_2439_;
goto v_reusejp_2434_;
}
v_reusejp_2434_:
{
lean_object* v___x_2437_; 
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 1, v___x_2435_);
v___x_2437_ = v___x_2402_;
goto v_reusejp_2436_;
}
else
{
lean_object* v_reuseFailAlloc_2438_; 
v_reuseFailAlloc_2438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2438_, 0, v_fst_2400_);
lean_ctor_set(v_reuseFailAlloc_2438_, 1, v___x_2435_);
v___x_2437_ = v_reuseFailAlloc_2438_;
goto v_reusejp_2436_;
}
v_reusejp_2436_:
{
v_a_2391_ = v___x_2437_;
goto v___jp_2390_;
}
}
}
}
}
}
}
else
{
lean_object* v_nH_2444_; lean_object* v___x_2446_; 
v_nH_2444_ = lean_unsigned_to_nat(0u);
if (v_isShared_2424_ == 0)
{
lean_ctor_set(v___x_2423_, 1, v_nH_2444_);
lean_ctor_set(v___x_2423_, 0, v_snd_2421_);
v___x_2446_ = v___x_2423_;
goto v_reusejp_2445_;
}
else
{
lean_object* v_reuseFailAlloc_2539_; 
v_reuseFailAlloc_2539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2539_, 0, v_snd_2421_);
lean_ctor_set(v_reuseFailAlloc_2539_, 1, v_nH_2444_);
v___x_2446_ = v_reuseFailAlloc_2539_;
goto v_reusejp_2445_;
}
v_reusejp_2445_:
{
lean_object* v___x_2448_; 
if (v_isShared_2419_ == 0)
{
lean_ctor_set(v___x_2418_, 1, v___x_2446_);
lean_ctor_set(v___x_2418_, 0, v_fst_2420_);
v___x_2448_ = v___x_2418_;
goto v_reusejp_2447_;
}
else
{
lean_object* v_reuseFailAlloc_2538_; 
v_reuseFailAlloc_2538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2538_, 0, v_fst_2420_);
lean_ctor_set(v_reuseFailAlloc_2538_, 1, v___x_2446_);
v___x_2448_ = v_reuseFailAlloc_2538_;
goto v_reusejp_2447_;
}
v_reusejp_2447_:
{
lean_object* v___x_2450_; 
if (v_isShared_2415_ == 0)
{
lean_ctor_set(v___x_2414_, 1, v___x_2448_);
lean_ctor_set(v___x_2414_, 0, v_fst_2408_);
v___x_2450_ = v___x_2414_;
goto v_reusejp_2449_;
}
else
{
lean_object* v_reuseFailAlloc_2537_; 
v_reuseFailAlloc_2537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2537_, 0, v_fst_2408_);
lean_ctor_set(v_reuseFailAlloc_2537_, 1, v___x_2448_);
v___x_2450_ = v_reuseFailAlloc_2537_;
goto v_reusejp_2449_;
}
v_reusejp_2449_:
{
lean_object* v___x_2452_; 
if (v_isShared_2411_ == 0)
{
lean_ctor_set(v___x_2410_, 1, v___x_2450_);
lean_ctor_set(v___x_2410_, 0, v_fst_2404_);
v___x_2452_ = v___x_2410_;
goto v_reusejp_2451_;
}
else
{
lean_object* v_reuseFailAlloc_2536_; 
v_reuseFailAlloc_2536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2536_, 0, v_fst_2404_);
lean_ctor_set(v_reuseFailAlloc_2536_, 1, v___x_2450_);
v___x_2452_ = v_reuseFailAlloc_2536_;
goto v_reusejp_2451_;
}
v_reusejp_2451_:
{
lean_object* v___x_2454_; 
if (v_isShared_2407_ == 0)
{
lean_ctor_set(v___x_2406_, 1, v___x_2452_);
lean_ctor_set(v___x_2406_, 0, v_fst_2400_);
v___x_2454_ = v___x_2406_;
goto v_reusejp_2453_;
}
else
{
lean_object* v_reuseFailAlloc_2535_; 
v_reuseFailAlloc_2535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2535_, 0, v_fst_2400_);
lean_ctor_set(v_reuseFailAlloc_2535_, 1, v___x_2452_);
v___x_2454_ = v_reuseFailAlloc_2535_;
goto v_reusejp_2453_;
}
v_reusejp_2453_:
{
lean_object* v___x_2455_; lean_object* v_snd_2456_; lean_object* v_snd_2457_; lean_object* v_snd_2458_; lean_object* v_snd_2459_; lean_object* v_fst_2460_; lean_object* v___x_2462_; uint8_t v_isShared_2463_; uint8_t v_isSharedCheck_2533_; 
v___x_2455_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__8___redArg(v___x_2375_, v___x_2376_, v___x_2377_, v_a_2378_, v_i_2387_, v_F_2379_, v_P_2380_, v___x_2381_, v___x_2454_, v_nH_2444_);
v_snd_2456_ = lean_ctor_get(v___x_2455_, 1);
lean_inc(v_snd_2456_);
v_snd_2457_ = lean_ctor_get(v_snd_2456_, 1);
lean_inc(v_snd_2457_);
v_snd_2458_ = lean_ctor_get(v_snd_2457_, 1);
lean_inc(v_snd_2458_);
v_snd_2459_ = lean_ctor_get(v_snd_2458_, 1);
lean_inc(v_snd_2459_);
v_fst_2460_ = lean_ctor_get(v___x_2455_, 0);
v_isSharedCheck_2533_ = !lean_is_exclusive(v___x_2455_);
if (v_isSharedCheck_2533_ == 0)
{
lean_object* v_unused_2534_; 
v_unused_2534_ = lean_ctor_get(v___x_2455_, 1);
lean_dec(v_unused_2534_);
v___x_2462_ = v___x_2455_;
v_isShared_2463_ = v_isSharedCheck_2533_;
goto v_resetjp_2461_;
}
else
{
lean_inc(v_fst_2460_);
lean_dec(v___x_2455_);
v___x_2462_ = lean_box(0);
v_isShared_2463_ = v_isSharedCheck_2533_;
goto v_resetjp_2461_;
}
v_resetjp_2461_:
{
lean_object* v_fst_2464_; lean_object* v___x_2466_; uint8_t v_isShared_2467_; uint8_t v_isSharedCheck_2531_; 
v_fst_2464_ = lean_ctor_get(v_snd_2456_, 0);
v_isSharedCheck_2531_ = !lean_is_exclusive(v_snd_2456_);
if (v_isSharedCheck_2531_ == 0)
{
lean_object* v_unused_2532_; 
v_unused_2532_ = lean_ctor_get(v_snd_2456_, 1);
lean_dec(v_unused_2532_);
v___x_2466_ = v_snd_2456_;
v_isShared_2467_ = v_isSharedCheck_2531_;
goto v_resetjp_2465_;
}
else
{
lean_inc(v_fst_2464_);
lean_dec(v_snd_2456_);
v___x_2466_ = lean_box(0);
v_isShared_2467_ = v_isSharedCheck_2531_;
goto v_resetjp_2465_;
}
v_resetjp_2465_:
{
lean_object* v_fst_2468_; lean_object* v___x_2470_; uint8_t v_isShared_2471_; uint8_t v_isSharedCheck_2529_; 
v_fst_2468_ = lean_ctor_get(v_snd_2457_, 0);
v_isSharedCheck_2529_ = !lean_is_exclusive(v_snd_2457_);
if (v_isSharedCheck_2529_ == 0)
{
lean_object* v_unused_2530_; 
v_unused_2530_ = lean_ctor_get(v_snd_2457_, 1);
lean_dec(v_unused_2530_);
v___x_2470_ = v_snd_2457_;
v_isShared_2471_ = v_isSharedCheck_2529_;
goto v_resetjp_2469_;
}
else
{
lean_inc(v_fst_2468_);
lean_dec(v_snd_2457_);
v___x_2470_ = lean_box(0);
v_isShared_2471_ = v_isSharedCheck_2529_;
goto v_resetjp_2469_;
}
v_resetjp_2469_:
{
lean_object* v_fst_2472_; lean_object* v___x_2474_; uint8_t v_isShared_2475_; uint8_t v_isSharedCheck_2527_; 
v_fst_2472_ = lean_ctor_get(v_snd_2458_, 0);
v_isSharedCheck_2527_ = !lean_is_exclusive(v_snd_2458_);
if (v_isSharedCheck_2527_ == 0)
{
lean_object* v_unused_2528_; 
v_unused_2528_ = lean_ctor_get(v_snd_2458_, 1);
lean_dec(v_unused_2528_);
v___x_2474_ = v_snd_2458_;
v_isShared_2475_ = v_isSharedCheck_2527_;
goto v_resetjp_2473_;
}
else
{
lean_inc(v_fst_2472_);
lean_dec(v_snd_2458_);
v___x_2474_ = lean_box(0);
v_isShared_2475_ = v_isSharedCheck_2527_;
goto v_resetjp_2473_;
}
v_resetjp_2473_:
{
lean_object* v_fst_2476_; lean_object* v_snd_2477_; lean_object* v___x_2479_; uint8_t v_isShared_2480_; uint8_t v_isSharedCheck_2526_; 
v_fst_2476_ = lean_ctor_get(v_snd_2459_, 0);
v_snd_2477_ = lean_ctor_get(v_snd_2459_, 1);
v_isSharedCheck_2526_ = !lean_is_exclusive(v_snd_2459_);
if (v_isSharedCheck_2526_ == 0)
{
v___x_2479_ = v_snd_2459_;
v_isShared_2480_ = v_isSharedCheck_2526_;
goto v_resetjp_2478_;
}
else
{
lean_inc(v_snd_2477_);
lean_inc(v_fst_2476_);
lean_dec(v_snd_2459_);
v___x_2479_ = lean_box(0);
v_isShared_2480_ = v_isSharedCheck_2526_;
goto v_resetjp_2478_;
}
v_resetjp_2478_:
{
uint8_t v___x_2481_; 
v___x_2481_ = lean_nat_dec_lt(v_nH_2444_, v_snd_2477_);
lean_dec(v_snd_2477_);
if (v___x_2481_ == 0)
{
lean_object* v___x_2483_; 
if (v_isShared_2480_ == 0)
{
lean_ctor_set(v___x_2479_, 1, v_fst_2476_);
lean_ctor_set(v___x_2479_, 0, v_fst_2472_);
v___x_2483_ = v___x_2479_;
goto v_reusejp_2482_;
}
else
{
lean_object* v_reuseFailAlloc_2499_; 
v_reuseFailAlloc_2499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2499_, 0, v_fst_2472_);
lean_ctor_set(v_reuseFailAlloc_2499_, 1, v_fst_2476_);
v___x_2483_ = v_reuseFailAlloc_2499_;
goto v_reusejp_2482_;
}
v_reusejp_2482_:
{
lean_object* v___x_2485_; 
if (v_isShared_2475_ == 0)
{
lean_ctor_set(v___x_2474_, 1, v___x_2483_);
lean_ctor_set(v___x_2474_, 0, v_fst_2416_);
v___x_2485_ = v___x_2474_;
goto v_reusejp_2484_;
}
else
{
lean_object* v_reuseFailAlloc_2498_; 
v_reuseFailAlloc_2498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2498_, 0, v_fst_2416_);
lean_ctor_set(v_reuseFailAlloc_2498_, 1, v___x_2483_);
v___x_2485_ = v_reuseFailAlloc_2498_;
goto v_reusejp_2484_;
}
v_reusejp_2484_:
{
lean_object* v___x_2487_; 
if (v_isShared_2471_ == 0)
{
lean_ctor_set(v___x_2470_, 1, v___x_2485_);
lean_ctor_set(v___x_2470_, 0, v_fst_2412_);
v___x_2487_ = v___x_2470_;
goto v_reusejp_2486_;
}
else
{
lean_object* v_reuseFailAlloc_2497_; 
v_reuseFailAlloc_2497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2497_, 0, v_fst_2412_);
lean_ctor_set(v_reuseFailAlloc_2497_, 1, v___x_2485_);
v___x_2487_ = v_reuseFailAlloc_2497_;
goto v_reusejp_2486_;
}
v_reusejp_2486_:
{
lean_object* v___x_2489_; 
if (v_isShared_2467_ == 0)
{
lean_ctor_set(v___x_2466_, 1, v___x_2487_);
lean_ctor_set(v___x_2466_, 0, v_fst_2468_);
v___x_2489_ = v___x_2466_;
goto v_reusejp_2488_;
}
else
{
lean_object* v_reuseFailAlloc_2496_; 
v_reuseFailAlloc_2496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2496_, 0, v_fst_2468_);
lean_ctor_set(v_reuseFailAlloc_2496_, 1, v___x_2487_);
v___x_2489_ = v_reuseFailAlloc_2496_;
goto v_reusejp_2488_;
}
v_reusejp_2488_:
{
lean_object* v___x_2491_; 
if (v_isShared_2463_ == 0)
{
lean_ctor_set(v___x_2462_, 1, v___x_2489_);
lean_ctor_set(v___x_2462_, 0, v_fst_2464_);
v___x_2491_ = v___x_2462_;
goto v_reusejp_2490_;
}
else
{
lean_object* v_reuseFailAlloc_2495_; 
v_reuseFailAlloc_2495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2495_, 0, v_fst_2464_);
lean_ctor_set(v_reuseFailAlloc_2495_, 1, v___x_2489_);
v___x_2491_ = v_reuseFailAlloc_2495_;
goto v_reusejp_2490_;
}
v_reusejp_2490_:
{
lean_object* v___x_2493_; 
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 1, v___x_2491_);
lean_ctor_set(v___x_2402_, 0, v_fst_2460_);
v___x_2493_ = v___x_2402_;
goto v_reusejp_2492_;
}
else
{
lean_object* v_reuseFailAlloc_2494_; 
v_reuseFailAlloc_2494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2494_, 0, v_fst_2460_);
lean_ctor_set(v_reuseFailAlloc_2494_, 1, v___x_2491_);
v___x_2493_ = v_reuseFailAlloc_2494_;
goto v_reusejp_2492_;
}
v_reusejp_2492_:
{
v_a_2391_ = v___x_2493_;
goto v___jp_2390_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2509_; 
v___x_2500_ = lean_nat_mul(v_a_2378_, v_ng_2382_);
v___x_2501_ = lean_nat_add(v___x_2500_, v_i_2387_);
lean_dec(v___x_2500_);
v___x_2502_ = lean_nat_mul(v___x_2501_, v_n_2383_);
lean_dec(v___x_2501_);
v___x_2503_ = lean_nat_add(v___x_2502_, v___x_2375_);
lean_dec(v___x_2502_);
v___x_2504_ = lean_array_get_borrowed(v_nH_2444_, v___x_2384_, v___x_2503_);
lean_dec(v___x_2503_);
lean_inc(v___x_2504_);
v___x_2505_ = lean_array_push(v_fst_2412_, v___x_2504_);
v___x_2506_ = lean_array_get_size(v_fst_2472_);
v___x_2507_ = lean_array_push(v_fst_2416_, v___x_2506_);
if (v_isShared_2480_ == 0)
{
lean_ctor_set(v___x_2479_, 1, v_fst_2476_);
lean_ctor_set(v___x_2479_, 0, v_fst_2472_);
v___x_2509_ = v___x_2479_;
goto v_reusejp_2508_;
}
else
{
lean_object* v_reuseFailAlloc_2525_; 
v_reuseFailAlloc_2525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2525_, 0, v_fst_2472_);
lean_ctor_set(v_reuseFailAlloc_2525_, 1, v_fst_2476_);
v___x_2509_ = v_reuseFailAlloc_2525_;
goto v_reusejp_2508_;
}
v_reusejp_2508_:
{
lean_object* v___x_2511_; 
if (v_isShared_2475_ == 0)
{
lean_ctor_set(v___x_2474_, 1, v___x_2509_);
lean_ctor_set(v___x_2474_, 0, v___x_2507_);
v___x_2511_ = v___x_2474_;
goto v_reusejp_2510_;
}
else
{
lean_object* v_reuseFailAlloc_2524_; 
v_reuseFailAlloc_2524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2524_, 0, v___x_2507_);
lean_ctor_set(v_reuseFailAlloc_2524_, 1, v___x_2509_);
v___x_2511_ = v_reuseFailAlloc_2524_;
goto v_reusejp_2510_;
}
v_reusejp_2510_:
{
lean_object* v___x_2513_; 
if (v_isShared_2471_ == 0)
{
lean_ctor_set(v___x_2470_, 1, v___x_2511_);
lean_ctor_set(v___x_2470_, 0, v___x_2505_);
v___x_2513_ = v___x_2470_;
goto v_reusejp_2512_;
}
else
{
lean_object* v_reuseFailAlloc_2523_; 
v_reuseFailAlloc_2523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2523_, 0, v___x_2505_);
lean_ctor_set(v_reuseFailAlloc_2523_, 1, v___x_2511_);
v___x_2513_ = v_reuseFailAlloc_2523_;
goto v_reusejp_2512_;
}
v_reusejp_2512_:
{
lean_object* v___x_2515_; 
if (v_isShared_2467_ == 0)
{
lean_ctor_set(v___x_2466_, 1, v___x_2513_);
lean_ctor_set(v___x_2466_, 0, v_fst_2468_);
v___x_2515_ = v___x_2466_;
goto v_reusejp_2514_;
}
else
{
lean_object* v_reuseFailAlloc_2522_; 
v_reuseFailAlloc_2522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2522_, 0, v_fst_2468_);
lean_ctor_set(v_reuseFailAlloc_2522_, 1, v___x_2513_);
v___x_2515_ = v_reuseFailAlloc_2522_;
goto v_reusejp_2514_;
}
v_reusejp_2514_:
{
lean_object* v___x_2517_; 
if (v_isShared_2463_ == 0)
{
lean_ctor_set(v___x_2462_, 1, v___x_2515_);
lean_ctor_set(v___x_2462_, 0, v_fst_2464_);
v___x_2517_ = v___x_2462_;
goto v_reusejp_2516_;
}
else
{
lean_object* v_reuseFailAlloc_2521_; 
v_reuseFailAlloc_2521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2521_, 0, v_fst_2464_);
lean_ctor_set(v_reuseFailAlloc_2521_, 1, v___x_2515_);
v___x_2517_ = v_reuseFailAlloc_2521_;
goto v_reusejp_2516_;
}
v_reusejp_2516_:
{
lean_object* v___x_2519_; 
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 1, v___x_2517_);
lean_ctor_set(v___x_2402_, 0, v_fst_2460_);
v___x_2519_ = v___x_2402_;
goto v_reusejp_2518_;
}
else
{
lean_object* v_reuseFailAlloc_2520_; 
v_reuseFailAlloc_2520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2520_, 0, v_fst_2460_);
lean_ctor_set(v_reuseFailAlloc_2520_, 1, v___x_2517_);
v___x_2519_ = v_reuseFailAlloc_2520_;
goto v_reusejp_2518_;
}
v_reusejp_2518_:
{
v_a_2391_ = v___x_2519_;
goto v___jp_2390_;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
v___jp_2390_:
{
lean_object* v___x_2392_; lean_object* v___x_2393_; 
v___x_2392_ = lean_nat_add(v_i_2387_, v_step_2389_);
v___x_2393_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9_spec__13___redArg(v_a_2378_, v___x_2375_, v___x_2376_, v___x_2377_, v_F_2379_, v_P_2380_, v___x_2381_, v_ng_2382_, v_n_2383_, v___x_2384_, v_range_2385_, v_a_2391_, v___x_2392_);
return v___x_2393_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9___redArg___boxed(lean_object* v___x_2551_, lean_object* v___x_2552_, lean_object* v___x_2553_, lean_object* v_a_2554_, lean_object* v_F_2555_, lean_object* v_P_2556_, lean_object* v___x_2557_, lean_object* v_ng_2558_, lean_object* v_n_2559_, lean_object* v___x_2560_, lean_object* v_range_2561_, lean_object* v_b_2562_, lean_object* v_i_2563_){
_start:
{
lean_object* v_res_2564_; 
v_res_2564_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9___redArg(v___x_2551_, v___x_2552_, v___x_2553_, v_a_2554_, v_F_2555_, v_P_2556_, v___x_2557_, v_ng_2558_, v_n_2559_, v___x_2560_, v_range_2561_, v_b_2562_, v_i_2563_);
lean_dec(v_i_2563_);
lean_dec_ref(v_range_2561_);
lean_dec_ref(v___x_2560_);
lean_dec(v_n_2559_);
lean_dec(v_ng_2558_);
lean_dec_ref(v___x_2557_);
lean_dec(v_P_2556_);
lean_dec_ref(v_F_2555_);
lean_dec(v_a_2554_);
lean_dec(v___x_2553_);
lean_dec(v___x_2552_);
lean_dec(v___x_2551_);
return v_res_2564_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__10___redArg(lean_object* v_ng_2565_, lean_object* v___x_2566_, lean_object* v___x_2567_, lean_object* v___x_2568_, lean_object* v_F_2569_, lean_object* v_P_2570_, lean_object* v_n_2571_, lean_object* v___x_2572_, lean_object* v_range_2573_, lean_object* v_b_2574_, lean_object* v_i_2575_){
_start:
{
lean_object* v_stop_2576_; lean_object* v_step_2577_; uint8_t v___x_2578_; 
v_stop_2576_ = lean_ctor_get(v_range_2573_, 1);
v_step_2577_ = lean_ctor_get(v_range_2573_, 2);
v___x_2578_ = lean_nat_dec_lt(v_i_2575_, v_stop_2576_);
if (v___x_2578_ == 0)
{
lean_dec(v_i_2575_);
lean_dec(v_ng_2565_);
return v_b_2574_;
}
else
{
lean_object* v_snd_2579_; lean_object* v_snd_2580_; lean_object* v_snd_2581_; lean_object* v_snd_2582_; lean_object* v_snd_2583_; lean_object* v_fst_2584_; lean_object* v___x_2586_; uint8_t v_isShared_2587_; uint8_t v_isSharedCheck_2701_; 
v_snd_2579_ = lean_ctor_get(v_b_2574_, 1);
lean_inc(v_snd_2579_);
v_snd_2580_ = lean_ctor_get(v_snd_2579_, 1);
lean_inc(v_snd_2580_);
v_snd_2581_ = lean_ctor_get(v_snd_2580_, 1);
lean_inc(v_snd_2581_);
v_snd_2582_ = lean_ctor_get(v_snd_2581_, 1);
lean_inc(v_snd_2582_);
v_snd_2583_ = lean_ctor_get(v_snd_2582_, 1);
lean_inc(v_snd_2583_);
v_fst_2584_ = lean_ctor_get(v_b_2574_, 0);
v_isSharedCheck_2701_ = !lean_is_exclusive(v_b_2574_);
if (v_isSharedCheck_2701_ == 0)
{
lean_object* v_unused_2702_; 
v_unused_2702_ = lean_ctor_get(v_b_2574_, 1);
lean_dec(v_unused_2702_);
v___x_2586_ = v_b_2574_;
v_isShared_2587_ = v_isSharedCheck_2701_;
goto v_resetjp_2585_;
}
else
{
lean_inc(v_fst_2584_);
lean_dec(v_b_2574_);
v___x_2586_ = lean_box(0);
v_isShared_2587_ = v_isSharedCheck_2701_;
goto v_resetjp_2585_;
}
v_resetjp_2585_:
{
lean_object* v_fst_2588_; lean_object* v___x_2590_; uint8_t v_isShared_2591_; uint8_t v_isSharedCheck_2699_; 
v_fst_2588_ = lean_ctor_get(v_snd_2579_, 0);
v_isSharedCheck_2699_ = !lean_is_exclusive(v_snd_2579_);
if (v_isSharedCheck_2699_ == 0)
{
lean_object* v_unused_2700_; 
v_unused_2700_ = lean_ctor_get(v_snd_2579_, 1);
lean_dec(v_unused_2700_);
v___x_2590_ = v_snd_2579_;
v_isShared_2591_ = v_isSharedCheck_2699_;
goto v_resetjp_2589_;
}
else
{
lean_inc(v_fst_2588_);
lean_dec(v_snd_2579_);
v___x_2590_ = lean_box(0);
v_isShared_2591_ = v_isSharedCheck_2699_;
goto v_resetjp_2589_;
}
v_resetjp_2589_:
{
lean_object* v_fst_2592_; lean_object* v___x_2594_; uint8_t v_isShared_2595_; uint8_t v_isSharedCheck_2697_; 
v_fst_2592_ = lean_ctor_get(v_snd_2580_, 0);
v_isSharedCheck_2697_ = !lean_is_exclusive(v_snd_2580_);
if (v_isSharedCheck_2697_ == 0)
{
lean_object* v_unused_2698_; 
v_unused_2698_ = lean_ctor_get(v_snd_2580_, 1);
lean_dec(v_unused_2698_);
v___x_2594_ = v_snd_2580_;
v_isShared_2595_ = v_isSharedCheck_2697_;
goto v_resetjp_2593_;
}
else
{
lean_inc(v_fst_2592_);
lean_dec(v_snd_2580_);
v___x_2594_ = lean_box(0);
v_isShared_2595_ = v_isSharedCheck_2697_;
goto v_resetjp_2593_;
}
v_resetjp_2593_:
{
lean_object* v_fst_2596_; lean_object* v___x_2598_; uint8_t v_isShared_2599_; uint8_t v_isSharedCheck_2695_; 
v_fst_2596_ = lean_ctor_get(v_snd_2581_, 0);
v_isSharedCheck_2695_ = !lean_is_exclusive(v_snd_2581_);
if (v_isSharedCheck_2695_ == 0)
{
lean_object* v_unused_2696_; 
v_unused_2696_ = lean_ctor_get(v_snd_2581_, 1);
lean_dec(v_unused_2696_);
v___x_2598_ = v_snd_2581_;
v_isShared_2599_ = v_isSharedCheck_2695_;
goto v_resetjp_2597_;
}
else
{
lean_inc(v_fst_2596_);
lean_dec(v_snd_2581_);
v___x_2598_ = lean_box(0);
v_isShared_2599_ = v_isSharedCheck_2695_;
goto v_resetjp_2597_;
}
v_resetjp_2597_:
{
lean_object* v_fst_2600_; lean_object* v___x_2602_; uint8_t v_isShared_2603_; uint8_t v_isSharedCheck_2693_; 
v_fst_2600_ = lean_ctor_get(v_snd_2582_, 0);
v_isSharedCheck_2693_ = !lean_is_exclusive(v_snd_2582_);
if (v_isSharedCheck_2693_ == 0)
{
lean_object* v_unused_2694_; 
v_unused_2694_ = lean_ctor_get(v_snd_2582_, 1);
lean_dec(v_unused_2694_);
v___x_2602_ = v_snd_2582_;
v_isShared_2603_ = v_isSharedCheck_2693_;
goto v_resetjp_2601_;
}
else
{
lean_inc(v_fst_2600_);
lean_dec(v_snd_2582_);
v___x_2602_ = lean_box(0);
v_isShared_2603_ = v_isSharedCheck_2693_;
goto v_resetjp_2601_;
}
v_resetjp_2601_:
{
lean_object* v_fst_2604_; lean_object* v_snd_2605_; lean_object* v___x_2607_; uint8_t v_isShared_2608_; uint8_t v_isSharedCheck_2692_; 
v_fst_2604_ = lean_ctor_get(v_snd_2583_, 0);
v_snd_2605_ = lean_ctor_get(v_snd_2583_, 1);
v_isSharedCheck_2692_ = !lean_is_exclusive(v_snd_2583_);
if (v_isSharedCheck_2692_ == 0)
{
v___x_2607_ = v_snd_2583_;
v_isShared_2608_ = v_isSharedCheck_2692_;
goto v_resetjp_2606_;
}
else
{
lean_inc(v_snd_2605_);
lean_inc(v_fst_2604_);
lean_dec(v_snd_2583_);
v___x_2607_ = lean_box(0);
v_isShared_2608_ = v_isSharedCheck_2692_;
goto v_resetjp_2606_;
}
v_resetjp_2606_:
{
lean_object* v_nH_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2613_; 
v_nH_2609_ = lean_unsigned_to_nat(0u);
v___x_2610_ = lean_unsigned_to_nat(1u);
lean_inc(v_ng_2565_);
v___x_2611_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2611_, 0, v_nH_2609_);
lean_ctor_set(v___x_2611_, 1, v_ng_2565_);
lean_ctor_set(v___x_2611_, 2, v___x_2610_);
if (v_isShared_2608_ == 0)
{
v___x_2613_ = v___x_2607_;
goto v_reusejp_2612_;
}
else
{
lean_object* v_reuseFailAlloc_2691_; 
v_reuseFailAlloc_2691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2691_, 0, v_fst_2604_);
lean_ctor_set(v_reuseFailAlloc_2691_, 1, v_snd_2605_);
v___x_2613_ = v_reuseFailAlloc_2691_;
goto v_reusejp_2612_;
}
v_reusejp_2612_:
{
lean_object* v___x_2615_; 
if (v_isShared_2603_ == 0)
{
lean_ctor_set(v___x_2602_, 1, v___x_2613_);
v___x_2615_ = v___x_2602_;
goto v_reusejp_2614_;
}
else
{
lean_object* v_reuseFailAlloc_2690_; 
v_reuseFailAlloc_2690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2690_, 0, v_fst_2600_);
lean_ctor_set(v_reuseFailAlloc_2690_, 1, v___x_2613_);
v___x_2615_ = v_reuseFailAlloc_2690_;
goto v_reusejp_2614_;
}
v_reusejp_2614_:
{
lean_object* v___x_2617_; 
if (v_isShared_2599_ == 0)
{
lean_ctor_set(v___x_2598_, 1, v___x_2615_);
v___x_2617_ = v___x_2598_;
goto v_reusejp_2616_;
}
else
{
lean_object* v_reuseFailAlloc_2689_; 
v_reuseFailAlloc_2689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2689_, 0, v_fst_2596_);
lean_ctor_set(v_reuseFailAlloc_2689_, 1, v___x_2615_);
v___x_2617_ = v_reuseFailAlloc_2689_;
goto v_reusejp_2616_;
}
v_reusejp_2616_:
{
lean_object* v___x_2619_; 
if (v_isShared_2595_ == 0)
{
lean_ctor_set(v___x_2594_, 1, v___x_2617_);
v___x_2619_ = v___x_2594_;
goto v_reusejp_2618_;
}
else
{
lean_object* v_reuseFailAlloc_2688_; 
v_reuseFailAlloc_2688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2688_, 0, v_fst_2592_);
lean_ctor_set(v_reuseFailAlloc_2688_, 1, v___x_2617_);
v___x_2619_ = v_reuseFailAlloc_2688_;
goto v_reusejp_2618_;
}
v_reusejp_2618_:
{
lean_object* v___x_2621_; 
if (v_isShared_2591_ == 0)
{
lean_ctor_set(v___x_2590_, 1, v___x_2619_);
v___x_2621_ = v___x_2590_;
goto v_reusejp_2620_;
}
else
{
lean_object* v_reuseFailAlloc_2687_; 
v_reuseFailAlloc_2687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2687_, 0, v_fst_2588_);
lean_ctor_set(v_reuseFailAlloc_2687_, 1, v___x_2619_);
v___x_2621_ = v_reuseFailAlloc_2687_;
goto v_reusejp_2620_;
}
v_reusejp_2620_:
{
lean_object* v___x_2623_; 
if (v_isShared_2587_ == 0)
{
lean_ctor_set(v___x_2586_, 1, v___x_2621_);
v___x_2623_ = v___x_2586_;
goto v_reusejp_2622_;
}
else
{
lean_object* v_reuseFailAlloc_2686_; 
v_reuseFailAlloc_2686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2686_, 0, v_fst_2584_);
lean_ctor_set(v_reuseFailAlloc_2686_, 1, v___x_2621_);
v___x_2623_ = v_reuseFailAlloc_2686_;
goto v_reusejp_2622_;
}
v_reusejp_2622_:
{
lean_object* v___x_2624_; lean_object* v_snd_2625_; lean_object* v_snd_2626_; lean_object* v_snd_2627_; lean_object* v_snd_2628_; lean_object* v_snd_2629_; lean_object* v_fst_2630_; lean_object* v___x_2632_; uint8_t v_isShared_2633_; uint8_t v_isSharedCheck_2684_; 
v___x_2624_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9___redArg(v___x_2566_, v___x_2567_, v___x_2568_, v_i_2575_, v_F_2569_, v_P_2570_, v___x_2611_, v_ng_2565_, v_n_2571_, v___x_2572_, v___x_2611_, v___x_2623_, v_nH_2609_);
lean_dec_ref_known(v___x_2611_, 3);
v_snd_2625_ = lean_ctor_get(v___x_2624_, 1);
lean_inc(v_snd_2625_);
v_snd_2626_ = lean_ctor_get(v_snd_2625_, 1);
lean_inc(v_snd_2626_);
v_snd_2627_ = lean_ctor_get(v_snd_2626_, 1);
lean_inc(v_snd_2627_);
v_snd_2628_ = lean_ctor_get(v_snd_2627_, 1);
lean_inc(v_snd_2628_);
v_snd_2629_ = lean_ctor_get(v_snd_2628_, 1);
lean_inc(v_snd_2629_);
v_fst_2630_ = lean_ctor_get(v___x_2624_, 0);
v_isSharedCheck_2684_ = !lean_is_exclusive(v___x_2624_);
if (v_isSharedCheck_2684_ == 0)
{
lean_object* v_unused_2685_; 
v_unused_2685_ = lean_ctor_get(v___x_2624_, 1);
lean_dec(v_unused_2685_);
v___x_2632_ = v___x_2624_;
v_isShared_2633_ = v_isSharedCheck_2684_;
goto v_resetjp_2631_;
}
else
{
lean_inc(v_fst_2630_);
lean_dec(v___x_2624_);
v___x_2632_ = lean_box(0);
v_isShared_2633_ = v_isSharedCheck_2684_;
goto v_resetjp_2631_;
}
v_resetjp_2631_:
{
lean_object* v_fst_2634_; lean_object* v___x_2636_; uint8_t v_isShared_2637_; uint8_t v_isSharedCheck_2682_; 
v_fst_2634_ = lean_ctor_get(v_snd_2625_, 0);
v_isSharedCheck_2682_ = !lean_is_exclusive(v_snd_2625_);
if (v_isSharedCheck_2682_ == 0)
{
lean_object* v_unused_2683_; 
v_unused_2683_ = lean_ctor_get(v_snd_2625_, 1);
lean_dec(v_unused_2683_);
v___x_2636_ = v_snd_2625_;
v_isShared_2637_ = v_isSharedCheck_2682_;
goto v_resetjp_2635_;
}
else
{
lean_inc(v_fst_2634_);
lean_dec(v_snd_2625_);
v___x_2636_ = lean_box(0);
v_isShared_2637_ = v_isSharedCheck_2682_;
goto v_resetjp_2635_;
}
v_resetjp_2635_:
{
lean_object* v_fst_2638_; lean_object* v___x_2640_; uint8_t v_isShared_2641_; uint8_t v_isSharedCheck_2680_; 
v_fst_2638_ = lean_ctor_get(v_snd_2626_, 0);
v_isSharedCheck_2680_ = !lean_is_exclusive(v_snd_2626_);
if (v_isSharedCheck_2680_ == 0)
{
lean_object* v_unused_2681_; 
v_unused_2681_ = lean_ctor_get(v_snd_2626_, 1);
lean_dec(v_unused_2681_);
v___x_2640_ = v_snd_2626_;
v_isShared_2641_ = v_isSharedCheck_2680_;
goto v_resetjp_2639_;
}
else
{
lean_inc(v_fst_2638_);
lean_dec(v_snd_2626_);
v___x_2640_ = lean_box(0);
v_isShared_2641_ = v_isSharedCheck_2680_;
goto v_resetjp_2639_;
}
v_resetjp_2639_:
{
lean_object* v_fst_2642_; lean_object* v___x_2644_; uint8_t v_isShared_2645_; uint8_t v_isSharedCheck_2678_; 
v_fst_2642_ = lean_ctor_get(v_snd_2627_, 0);
v_isSharedCheck_2678_ = !lean_is_exclusive(v_snd_2627_);
if (v_isSharedCheck_2678_ == 0)
{
lean_object* v_unused_2679_; 
v_unused_2679_ = lean_ctor_get(v_snd_2627_, 1);
lean_dec(v_unused_2679_);
v___x_2644_ = v_snd_2627_;
v_isShared_2645_ = v_isSharedCheck_2678_;
goto v_resetjp_2643_;
}
else
{
lean_inc(v_fst_2642_);
lean_dec(v_snd_2627_);
v___x_2644_ = lean_box(0);
v_isShared_2645_ = v_isSharedCheck_2678_;
goto v_resetjp_2643_;
}
v_resetjp_2643_:
{
lean_object* v_fst_2646_; lean_object* v___x_2648_; uint8_t v_isShared_2649_; uint8_t v_isSharedCheck_2676_; 
v_fst_2646_ = lean_ctor_get(v_snd_2628_, 0);
v_isSharedCheck_2676_ = !lean_is_exclusive(v_snd_2628_);
if (v_isSharedCheck_2676_ == 0)
{
lean_object* v_unused_2677_; 
v_unused_2677_ = lean_ctor_get(v_snd_2628_, 1);
lean_dec(v_unused_2677_);
v___x_2648_ = v_snd_2628_;
v_isShared_2649_ = v_isSharedCheck_2676_;
goto v_resetjp_2647_;
}
else
{
lean_inc(v_fst_2646_);
lean_dec(v_snd_2628_);
v___x_2648_ = lean_box(0);
v_isShared_2649_ = v_isSharedCheck_2676_;
goto v_resetjp_2647_;
}
v_resetjp_2647_:
{
lean_object* v_fst_2650_; lean_object* v_snd_2651_; lean_object* v___x_2653_; uint8_t v_isShared_2654_; uint8_t v_isSharedCheck_2675_; 
v_fst_2650_ = lean_ctor_get(v_snd_2629_, 0);
v_snd_2651_ = lean_ctor_get(v_snd_2629_, 1);
v_isSharedCheck_2675_ = !lean_is_exclusive(v_snd_2629_);
if (v_isSharedCheck_2675_ == 0)
{
v___x_2653_ = v_snd_2629_;
v_isShared_2654_ = v_isSharedCheck_2675_;
goto v_resetjp_2652_;
}
else
{
lean_inc(v_snd_2651_);
lean_inc(v_fst_2650_);
lean_dec(v_snd_2629_);
v___x_2653_ = lean_box(0);
v_isShared_2654_ = v_isSharedCheck_2675_;
goto v_resetjp_2652_;
}
v_resetjp_2652_:
{
lean_object* v___x_2656_; 
if (v_isShared_2654_ == 0)
{
v___x_2656_ = v___x_2653_;
goto v_reusejp_2655_;
}
else
{
lean_object* v_reuseFailAlloc_2674_; 
v_reuseFailAlloc_2674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2674_, 0, v_fst_2650_);
lean_ctor_set(v_reuseFailAlloc_2674_, 1, v_snd_2651_);
v___x_2656_ = v_reuseFailAlloc_2674_;
goto v_reusejp_2655_;
}
v_reusejp_2655_:
{
lean_object* v___x_2658_; 
if (v_isShared_2649_ == 0)
{
lean_ctor_set(v___x_2648_, 1, v___x_2656_);
v___x_2658_ = v___x_2648_;
goto v_reusejp_2657_;
}
else
{
lean_object* v_reuseFailAlloc_2673_; 
v_reuseFailAlloc_2673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2673_, 0, v_fst_2646_);
lean_ctor_set(v_reuseFailAlloc_2673_, 1, v___x_2656_);
v___x_2658_ = v_reuseFailAlloc_2673_;
goto v_reusejp_2657_;
}
v_reusejp_2657_:
{
lean_object* v___x_2660_; 
if (v_isShared_2645_ == 0)
{
lean_ctor_set(v___x_2644_, 1, v___x_2658_);
v___x_2660_ = v___x_2644_;
goto v_reusejp_2659_;
}
else
{
lean_object* v_reuseFailAlloc_2672_; 
v_reuseFailAlloc_2672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2672_, 0, v_fst_2642_);
lean_ctor_set(v_reuseFailAlloc_2672_, 1, v___x_2658_);
v___x_2660_ = v_reuseFailAlloc_2672_;
goto v_reusejp_2659_;
}
v_reusejp_2659_:
{
lean_object* v___x_2662_; 
if (v_isShared_2641_ == 0)
{
lean_ctor_set(v___x_2640_, 1, v___x_2660_);
v___x_2662_ = v___x_2640_;
goto v_reusejp_2661_;
}
else
{
lean_object* v_reuseFailAlloc_2671_; 
v_reuseFailAlloc_2671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2671_, 0, v_fst_2638_);
lean_ctor_set(v_reuseFailAlloc_2671_, 1, v___x_2660_);
v___x_2662_ = v_reuseFailAlloc_2671_;
goto v_reusejp_2661_;
}
v_reusejp_2661_:
{
lean_object* v___x_2664_; 
if (v_isShared_2637_ == 0)
{
lean_ctor_set(v___x_2636_, 1, v___x_2662_);
v___x_2664_ = v___x_2636_;
goto v_reusejp_2663_;
}
else
{
lean_object* v_reuseFailAlloc_2670_; 
v_reuseFailAlloc_2670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2670_, 0, v_fst_2634_);
lean_ctor_set(v_reuseFailAlloc_2670_, 1, v___x_2662_);
v___x_2664_ = v_reuseFailAlloc_2670_;
goto v_reusejp_2663_;
}
v_reusejp_2663_:
{
lean_object* v___x_2666_; 
if (v_isShared_2633_ == 0)
{
lean_ctor_set(v___x_2632_, 1, v___x_2664_);
v___x_2666_ = v___x_2632_;
goto v_reusejp_2665_;
}
else
{
lean_object* v_reuseFailAlloc_2669_; 
v_reuseFailAlloc_2669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2669_, 0, v_fst_2630_);
lean_ctor_set(v_reuseFailAlloc_2669_, 1, v___x_2664_);
v___x_2666_ = v_reuseFailAlloc_2669_;
goto v_reusejp_2665_;
}
v_reusejp_2665_:
{
lean_object* v___x_2667_; 
v___x_2667_ = lean_nat_add(v_i_2575_, v_step_2577_);
lean_dec(v_i_2575_);
v_b_2574_ = v___x_2666_;
v_i_2575_ = v___x_2667_;
goto _start;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__10___redArg___boxed(lean_object* v_ng_2703_, lean_object* v___x_2704_, lean_object* v___x_2705_, lean_object* v___x_2706_, lean_object* v_F_2707_, lean_object* v_P_2708_, lean_object* v_n_2709_, lean_object* v___x_2710_, lean_object* v_range_2711_, lean_object* v_b_2712_, lean_object* v_i_2713_){
_start:
{
lean_object* v_res_2714_; 
v_res_2714_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__10___redArg(v_ng_2703_, v___x_2704_, v___x_2705_, v___x_2706_, v_F_2707_, v_P_2708_, v_n_2709_, v___x_2710_, v_range_2711_, v_b_2712_, v_i_2713_);
lean_dec_ref(v_range_2711_);
lean_dec_ref(v___x_2710_);
lean_dec(v_n_2709_);
lean_dec(v_P_2708_);
lean_dec_ref(v_F_2707_);
lean_dec(v___x_2706_);
lean_dec(v___x_2705_);
lean_dec(v___x_2704_);
return v_res_2714_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__17___redArg(lean_object* v___x_2715_, lean_object* v___x_2716_, lean_object* v___x_2717_, lean_object* v_ng_2718_, lean_object* v_F_2719_, lean_object* v_P_2720_, lean_object* v_n_2721_, lean_object* v___x_2722_, lean_object* v___x_2723_, lean_object* v_range_2724_, lean_object* v_b_2725_, lean_object* v_i_2726_){
_start:
{
lean_object* v_stop_2727_; lean_object* v_step_2728_; uint8_t v___x_2729_; 
v_stop_2727_ = lean_ctor_get(v_range_2724_, 1);
v_step_2728_ = lean_ctor_get(v_range_2724_, 2);
v___x_2729_ = lean_nat_dec_lt(v_i_2726_, v_stop_2727_);
if (v___x_2729_ == 0)
{
lean_dec(v_i_2726_);
lean_dec(v_ng_2718_);
return v_b_2725_;
}
else
{
lean_object* v_snd_2730_; lean_object* v_snd_2731_; lean_object* v_snd_2732_; lean_object* v_snd_2733_; lean_object* v_snd_2734_; lean_object* v_snd_2735_; lean_object* v_fst_2736_; lean_object* v___x_2738_; uint8_t v_isShared_2739_; uint8_t v_isSharedCheck_2865_; 
v_snd_2730_ = lean_ctor_get(v_b_2725_, 1);
lean_inc(v_snd_2730_);
v_snd_2731_ = lean_ctor_get(v_snd_2730_, 1);
lean_inc(v_snd_2731_);
v_snd_2732_ = lean_ctor_get(v_snd_2731_, 1);
lean_inc(v_snd_2732_);
v_snd_2733_ = lean_ctor_get(v_snd_2732_, 1);
lean_inc(v_snd_2733_);
v_snd_2734_ = lean_ctor_get(v_snd_2733_, 1);
lean_inc(v_snd_2734_);
v_snd_2735_ = lean_ctor_get(v_snd_2734_, 1);
lean_inc(v_snd_2735_);
v_fst_2736_ = lean_ctor_get(v_b_2725_, 0);
v_isSharedCheck_2865_ = !lean_is_exclusive(v_b_2725_);
if (v_isSharedCheck_2865_ == 0)
{
lean_object* v_unused_2866_; 
v_unused_2866_ = lean_ctor_get(v_b_2725_, 1);
lean_dec(v_unused_2866_);
v___x_2738_ = v_b_2725_;
v_isShared_2739_ = v_isSharedCheck_2865_;
goto v_resetjp_2737_;
}
else
{
lean_inc(v_fst_2736_);
lean_dec(v_b_2725_);
v___x_2738_ = lean_box(0);
v_isShared_2739_ = v_isSharedCheck_2865_;
goto v_resetjp_2737_;
}
v_resetjp_2737_:
{
lean_object* v_fst_2740_; lean_object* v___x_2742_; uint8_t v_isShared_2743_; uint8_t v_isSharedCheck_2863_; 
v_fst_2740_ = lean_ctor_get(v_snd_2730_, 0);
v_isSharedCheck_2863_ = !lean_is_exclusive(v_snd_2730_);
if (v_isSharedCheck_2863_ == 0)
{
lean_object* v_unused_2864_; 
v_unused_2864_ = lean_ctor_get(v_snd_2730_, 1);
lean_dec(v_unused_2864_);
v___x_2742_ = v_snd_2730_;
v_isShared_2743_ = v_isSharedCheck_2863_;
goto v_resetjp_2741_;
}
else
{
lean_inc(v_fst_2740_);
lean_dec(v_snd_2730_);
v___x_2742_ = lean_box(0);
v_isShared_2743_ = v_isSharedCheck_2863_;
goto v_resetjp_2741_;
}
v_resetjp_2741_:
{
lean_object* v_fst_2744_; lean_object* v___x_2746_; uint8_t v_isShared_2747_; uint8_t v_isSharedCheck_2861_; 
v_fst_2744_ = lean_ctor_get(v_snd_2731_, 0);
v_isSharedCheck_2861_ = !lean_is_exclusive(v_snd_2731_);
if (v_isSharedCheck_2861_ == 0)
{
lean_object* v_unused_2862_; 
v_unused_2862_ = lean_ctor_get(v_snd_2731_, 1);
lean_dec(v_unused_2862_);
v___x_2746_ = v_snd_2731_;
v_isShared_2747_ = v_isSharedCheck_2861_;
goto v_resetjp_2745_;
}
else
{
lean_inc(v_fst_2744_);
lean_dec(v_snd_2731_);
v___x_2746_ = lean_box(0);
v_isShared_2747_ = v_isSharedCheck_2861_;
goto v_resetjp_2745_;
}
v_resetjp_2745_:
{
lean_object* v_fst_2748_; lean_object* v___x_2750_; uint8_t v_isShared_2751_; uint8_t v_isSharedCheck_2859_; 
v_fst_2748_ = lean_ctor_get(v_snd_2732_, 0);
v_isSharedCheck_2859_ = !lean_is_exclusive(v_snd_2732_);
if (v_isSharedCheck_2859_ == 0)
{
lean_object* v_unused_2860_; 
v_unused_2860_ = lean_ctor_get(v_snd_2732_, 1);
lean_dec(v_unused_2860_);
v___x_2750_ = v_snd_2732_;
v_isShared_2751_ = v_isSharedCheck_2859_;
goto v_resetjp_2749_;
}
else
{
lean_inc(v_fst_2748_);
lean_dec(v_snd_2732_);
v___x_2750_ = lean_box(0);
v_isShared_2751_ = v_isSharedCheck_2859_;
goto v_resetjp_2749_;
}
v_resetjp_2749_:
{
lean_object* v_fst_2752_; lean_object* v___x_2754_; uint8_t v_isShared_2755_; uint8_t v_isSharedCheck_2857_; 
v_fst_2752_ = lean_ctor_get(v_snd_2733_, 0);
v_isSharedCheck_2857_ = !lean_is_exclusive(v_snd_2733_);
if (v_isSharedCheck_2857_ == 0)
{
lean_object* v_unused_2858_; 
v_unused_2858_ = lean_ctor_get(v_snd_2733_, 1);
lean_dec(v_unused_2858_);
v___x_2754_ = v_snd_2733_;
v_isShared_2755_ = v_isSharedCheck_2857_;
goto v_resetjp_2753_;
}
else
{
lean_inc(v_fst_2752_);
lean_dec(v_snd_2733_);
v___x_2754_ = lean_box(0);
v_isShared_2755_ = v_isSharedCheck_2857_;
goto v_resetjp_2753_;
}
v_resetjp_2753_:
{
lean_object* v_fst_2756_; lean_object* v___x_2758_; uint8_t v_isShared_2759_; uint8_t v_isSharedCheck_2855_; 
v_fst_2756_ = lean_ctor_get(v_snd_2734_, 0);
v_isSharedCheck_2855_ = !lean_is_exclusive(v_snd_2734_);
if (v_isSharedCheck_2855_ == 0)
{
lean_object* v_unused_2856_; 
v_unused_2856_ = lean_ctor_get(v_snd_2734_, 1);
lean_dec(v_unused_2856_);
v___x_2758_ = v_snd_2734_;
v_isShared_2759_ = v_isSharedCheck_2855_;
goto v_resetjp_2757_;
}
else
{
lean_inc(v_fst_2756_);
lean_dec(v_snd_2734_);
v___x_2758_ = lean_box(0);
v_isShared_2759_ = v_isSharedCheck_2855_;
goto v_resetjp_2757_;
}
v_resetjp_2757_:
{
lean_object* v_fst_2760_; lean_object* v_snd_2761_; lean_object* v___x_2763_; uint8_t v_isShared_2764_; uint8_t v_isSharedCheck_2854_; 
v_fst_2760_ = lean_ctor_get(v_snd_2735_, 0);
v_snd_2761_ = lean_ctor_get(v_snd_2735_, 1);
v_isSharedCheck_2854_ = !lean_is_exclusive(v_snd_2735_);
if (v_isSharedCheck_2854_ == 0)
{
v___x_2763_ = v_snd_2735_;
v_isShared_2764_ = v_isSharedCheck_2854_;
goto v_resetjp_2762_;
}
else
{
lean_inc(v_snd_2761_);
lean_inc(v_fst_2760_);
lean_dec(v_snd_2735_);
v___x_2763_ = lean_box(0);
v_isShared_2764_ = v_isSharedCheck_2854_;
goto v_resetjp_2762_;
}
v_resetjp_2762_:
{
lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2770_; 
v___x_2765_ = lean_unsigned_to_nat(0u);
v___x_2766_ = lean_array_get_borrowed(v___x_2765_, v___x_2715_, v_i_2726_);
v___x_2767_ = lean_array_get_borrowed(v___x_2765_, v___x_2716_, v_i_2726_);
v___x_2768_ = lean_array_get_borrowed(v___x_2765_, v___x_2717_, v_i_2726_);
if (v_isShared_2764_ == 0)
{
v___x_2770_ = v___x_2763_;
goto v_reusejp_2769_;
}
else
{
lean_object* v_reuseFailAlloc_2853_; 
v_reuseFailAlloc_2853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2853_, 0, v_fst_2760_);
lean_ctor_set(v_reuseFailAlloc_2853_, 1, v_snd_2761_);
v___x_2770_ = v_reuseFailAlloc_2853_;
goto v_reusejp_2769_;
}
v_reusejp_2769_:
{
lean_object* v___x_2772_; 
if (v_isShared_2759_ == 0)
{
lean_ctor_set(v___x_2758_, 1, v___x_2770_);
v___x_2772_ = v___x_2758_;
goto v_reusejp_2771_;
}
else
{
lean_object* v_reuseFailAlloc_2852_; 
v_reuseFailAlloc_2852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2852_, 0, v_fst_2756_);
lean_ctor_set(v_reuseFailAlloc_2852_, 1, v___x_2770_);
v___x_2772_ = v_reuseFailAlloc_2852_;
goto v_reusejp_2771_;
}
v_reusejp_2771_:
{
lean_object* v___x_2774_; 
if (v_isShared_2755_ == 0)
{
lean_ctor_set(v___x_2754_, 1, v___x_2772_);
v___x_2774_ = v___x_2754_;
goto v_reusejp_2773_;
}
else
{
lean_object* v_reuseFailAlloc_2851_; 
v_reuseFailAlloc_2851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2851_, 0, v_fst_2752_);
lean_ctor_set(v_reuseFailAlloc_2851_, 1, v___x_2772_);
v___x_2774_ = v_reuseFailAlloc_2851_;
goto v_reusejp_2773_;
}
v_reusejp_2773_:
{
lean_object* v___x_2776_; 
if (v_isShared_2751_ == 0)
{
lean_ctor_set(v___x_2750_, 1, v___x_2774_);
lean_ctor_set(v___x_2750_, 0, v_fst_2744_);
v___x_2776_ = v___x_2750_;
goto v_reusejp_2775_;
}
else
{
lean_object* v_reuseFailAlloc_2850_; 
v_reuseFailAlloc_2850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2850_, 0, v_fst_2744_);
lean_ctor_set(v_reuseFailAlloc_2850_, 1, v___x_2774_);
v___x_2776_ = v_reuseFailAlloc_2850_;
goto v_reusejp_2775_;
}
v_reusejp_2775_:
{
lean_object* v___x_2778_; 
if (v_isShared_2747_ == 0)
{
lean_ctor_set(v___x_2746_, 1, v___x_2776_);
lean_ctor_set(v___x_2746_, 0, v_fst_2740_);
v___x_2778_ = v___x_2746_;
goto v_reusejp_2777_;
}
else
{
lean_object* v_reuseFailAlloc_2849_; 
v_reuseFailAlloc_2849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2849_, 0, v_fst_2740_);
lean_ctor_set(v_reuseFailAlloc_2849_, 1, v___x_2776_);
v___x_2778_ = v_reuseFailAlloc_2849_;
goto v_reusejp_2777_;
}
v_reusejp_2777_:
{
lean_object* v___x_2780_; 
if (v_isShared_2743_ == 0)
{
lean_ctor_set(v___x_2742_, 1, v___x_2778_);
lean_ctor_set(v___x_2742_, 0, v_fst_2736_);
v___x_2780_ = v___x_2742_;
goto v_reusejp_2779_;
}
else
{
lean_object* v_reuseFailAlloc_2848_; 
v_reuseFailAlloc_2848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2848_, 0, v_fst_2736_);
lean_ctor_set(v_reuseFailAlloc_2848_, 1, v___x_2778_);
v___x_2780_ = v_reuseFailAlloc_2848_;
goto v_reusejp_2779_;
}
v_reusejp_2779_:
{
lean_object* v___x_2781_; lean_object* v_snd_2782_; lean_object* v_snd_2783_; lean_object* v_snd_2784_; lean_object* v_snd_2785_; lean_object* v_snd_2786_; lean_object* v_fst_2787_; lean_object* v___x_2789_; uint8_t v_isShared_2790_; uint8_t v_isSharedCheck_2846_; 
lean_inc(v_ng_2718_);
v___x_2781_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__10___redArg(v_ng_2718_, v___x_2766_, v___x_2767_, v___x_2768_, v_F_2719_, v_P_2720_, v_n_2721_, v___x_2722_, v___x_2723_, v___x_2780_, v___x_2765_);
v_snd_2782_ = lean_ctor_get(v___x_2781_, 1);
lean_inc(v_snd_2782_);
v_snd_2783_ = lean_ctor_get(v_snd_2782_, 1);
lean_inc(v_snd_2783_);
v_snd_2784_ = lean_ctor_get(v_snd_2783_, 1);
lean_inc(v_snd_2784_);
v_snd_2785_ = lean_ctor_get(v_snd_2784_, 1);
lean_inc(v_snd_2785_);
v_snd_2786_ = lean_ctor_get(v_snd_2785_, 1);
lean_inc(v_snd_2786_);
v_fst_2787_ = lean_ctor_get(v___x_2781_, 0);
v_isSharedCheck_2846_ = !lean_is_exclusive(v___x_2781_);
if (v_isSharedCheck_2846_ == 0)
{
lean_object* v_unused_2847_; 
v_unused_2847_ = lean_ctor_get(v___x_2781_, 1);
lean_dec(v_unused_2847_);
v___x_2789_ = v___x_2781_;
v_isShared_2790_ = v_isSharedCheck_2846_;
goto v_resetjp_2788_;
}
else
{
lean_inc(v_fst_2787_);
lean_dec(v___x_2781_);
v___x_2789_ = lean_box(0);
v_isShared_2790_ = v_isSharedCheck_2846_;
goto v_resetjp_2788_;
}
v_resetjp_2788_:
{
lean_object* v_fst_2791_; lean_object* v___x_2793_; uint8_t v_isShared_2794_; uint8_t v_isSharedCheck_2844_; 
v_fst_2791_ = lean_ctor_get(v_snd_2782_, 0);
v_isSharedCheck_2844_ = !lean_is_exclusive(v_snd_2782_);
if (v_isSharedCheck_2844_ == 0)
{
lean_object* v_unused_2845_; 
v_unused_2845_ = lean_ctor_get(v_snd_2782_, 1);
lean_dec(v_unused_2845_);
v___x_2793_ = v_snd_2782_;
v_isShared_2794_ = v_isSharedCheck_2844_;
goto v_resetjp_2792_;
}
else
{
lean_inc(v_fst_2791_);
lean_dec(v_snd_2782_);
v___x_2793_ = lean_box(0);
v_isShared_2794_ = v_isSharedCheck_2844_;
goto v_resetjp_2792_;
}
v_resetjp_2792_:
{
lean_object* v_fst_2795_; lean_object* v___x_2797_; uint8_t v_isShared_2798_; uint8_t v_isSharedCheck_2842_; 
v_fst_2795_ = lean_ctor_get(v_snd_2783_, 0);
v_isSharedCheck_2842_ = !lean_is_exclusive(v_snd_2783_);
if (v_isSharedCheck_2842_ == 0)
{
lean_object* v_unused_2843_; 
v_unused_2843_ = lean_ctor_get(v_snd_2783_, 1);
lean_dec(v_unused_2843_);
v___x_2797_ = v_snd_2783_;
v_isShared_2798_ = v_isSharedCheck_2842_;
goto v_resetjp_2796_;
}
else
{
lean_inc(v_fst_2795_);
lean_dec(v_snd_2783_);
v___x_2797_ = lean_box(0);
v_isShared_2798_ = v_isSharedCheck_2842_;
goto v_resetjp_2796_;
}
v_resetjp_2796_:
{
lean_object* v_fst_2799_; lean_object* v___x_2801_; uint8_t v_isShared_2802_; uint8_t v_isSharedCheck_2840_; 
v_fst_2799_ = lean_ctor_get(v_snd_2784_, 0);
v_isSharedCheck_2840_ = !lean_is_exclusive(v_snd_2784_);
if (v_isSharedCheck_2840_ == 0)
{
lean_object* v_unused_2841_; 
v_unused_2841_ = lean_ctor_get(v_snd_2784_, 1);
lean_dec(v_unused_2841_);
v___x_2801_ = v_snd_2784_;
v_isShared_2802_ = v_isSharedCheck_2840_;
goto v_resetjp_2800_;
}
else
{
lean_inc(v_fst_2799_);
lean_dec(v_snd_2784_);
v___x_2801_ = lean_box(0);
v_isShared_2802_ = v_isSharedCheck_2840_;
goto v_resetjp_2800_;
}
v_resetjp_2800_:
{
lean_object* v_fst_2803_; lean_object* v___x_2805_; uint8_t v_isShared_2806_; uint8_t v_isSharedCheck_2838_; 
v_fst_2803_ = lean_ctor_get(v_snd_2785_, 0);
v_isSharedCheck_2838_ = !lean_is_exclusive(v_snd_2785_);
if (v_isSharedCheck_2838_ == 0)
{
lean_object* v_unused_2839_; 
v_unused_2839_ = lean_ctor_get(v_snd_2785_, 1);
lean_dec(v_unused_2839_);
v___x_2805_ = v_snd_2785_;
v_isShared_2806_ = v_isSharedCheck_2838_;
goto v_resetjp_2804_;
}
else
{
lean_inc(v_fst_2803_);
lean_dec(v_snd_2785_);
v___x_2805_ = lean_box(0);
v_isShared_2806_ = v_isSharedCheck_2838_;
goto v_resetjp_2804_;
}
v_resetjp_2804_:
{
lean_object* v_fst_2807_; lean_object* v_snd_2808_; lean_object* v___x_2810_; uint8_t v_isShared_2811_; uint8_t v_isSharedCheck_2837_; 
v_fst_2807_ = lean_ctor_get(v_snd_2786_, 0);
v_snd_2808_ = lean_ctor_get(v_snd_2786_, 1);
v_isSharedCheck_2837_ = !lean_is_exclusive(v_snd_2786_);
if (v_isSharedCheck_2837_ == 0)
{
v___x_2810_ = v_snd_2786_;
v_isShared_2811_ = v_isSharedCheck_2837_;
goto v_resetjp_2809_;
}
else
{
lean_inc(v_snd_2808_);
lean_inc(v_fst_2807_);
lean_dec(v_snd_2786_);
v___x_2810_ = lean_box(0);
v_isShared_2811_ = v_isSharedCheck_2837_;
goto v_resetjp_2809_;
}
v_resetjp_2809_:
{
lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2815_; 
v___x_2812_ = lean_array_get_size(v_fst_2799_);
v___x_2813_ = lean_array_push(v_fst_2748_, v___x_2812_);
if (v_isShared_2811_ == 0)
{
v___x_2815_ = v___x_2810_;
goto v_reusejp_2814_;
}
else
{
lean_object* v_reuseFailAlloc_2836_; 
v_reuseFailAlloc_2836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2836_, 0, v_fst_2807_);
lean_ctor_set(v_reuseFailAlloc_2836_, 1, v_snd_2808_);
v___x_2815_ = v_reuseFailAlloc_2836_;
goto v_reusejp_2814_;
}
v_reusejp_2814_:
{
lean_object* v___x_2817_; 
if (v_isShared_2806_ == 0)
{
lean_ctor_set(v___x_2805_, 1, v___x_2815_);
v___x_2817_ = v___x_2805_;
goto v_reusejp_2816_;
}
else
{
lean_object* v_reuseFailAlloc_2835_; 
v_reuseFailAlloc_2835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2835_, 0, v_fst_2803_);
lean_ctor_set(v_reuseFailAlloc_2835_, 1, v___x_2815_);
v___x_2817_ = v_reuseFailAlloc_2835_;
goto v_reusejp_2816_;
}
v_reusejp_2816_:
{
lean_object* v___x_2819_; 
if (v_isShared_2802_ == 0)
{
lean_ctor_set(v___x_2801_, 1, v___x_2817_);
v___x_2819_ = v___x_2801_;
goto v_reusejp_2818_;
}
else
{
lean_object* v_reuseFailAlloc_2834_; 
v_reuseFailAlloc_2834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2834_, 0, v_fst_2799_);
lean_ctor_set(v_reuseFailAlloc_2834_, 1, v___x_2817_);
v___x_2819_ = v_reuseFailAlloc_2834_;
goto v_reusejp_2818_;
}
v_reusejp_2818_:
{
lean_object* v___x_2821_; 
if (v_isShared_2798_ == 0)
{
lean_ctor_set(v___x_2797_, 1, v___x_2819_);
lean_ctor_set(v___x_2797_, 0, v___x_2813_);
v___x_2821_ = v___x_2797_;
goto v_reusejp_2820_;
}
else
{
lean_object* v_reuseFailAlloc_2833_; 
v_reuseFailAlloc_2833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2833_, 0, v___x_2813_);
lean_ctor_set(v_reuseFailAlloc_2833_, 1, v___x_2819_);
v___x_2821_ = v_reuseFailAlloc_2833_;
goto v_reusejp_2820_;
}
v_reusejp_2820_:
{
lean_object* v___x_2823_; 
if (v_isShared_2794_ == 0)
{
lean_ctor_set(v___x_2793_, 1, v___x_2821_);
lean_ctor_set(v___x_2793_, 0, v_fst_2795_);
v___x_2823_ = v___x_2793_;
goto v_reusejp_2822_;
}
else
{
lean_object* v_reuseFailAlloc_2832_; 
v_reuseFailAlloc_2832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2832_, 0, v_fst_2795_);
lean_ctor_set(v_reuseFailAlloc_2832_, 1, v___x_2821_);
v___x_2823_ = v_reuseFailAlloc_2832_;
goto v_reusejp_2822_;
}
v_reusejp_2822_:
{
lean_object* v___x_2825_; 
if (v_isShared_2790_ == 0)
{
lean_ctor_set(v___x_2789_, 1, v___x_2823_);
lean_ctor_set(v___x_2789_, 0, v_fst_2791_);
v___x_2825_ = v___x_2789_;
goto v_reusejp_2824_;
}
else
{
lean_object* v_reuseFailAlloc_2831_; 
v_reuseFailAlloc_2831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2831_, 0, v_fst_2791_);
lean_ctor_set(v_reuseFailAlloc_2831_, 1, v___x_2823_);
v___x_2825_ = v_reuseFailAlloc_2831_;
goto v_reusejp_2824_;
}
v_reusejp_2824_:
{
lean_object* v___x_2827_; 
if (v_isShared_2739_ == 0)
{
lean_ctor_set(v___x_2738_, 1, v___x_2825_);
lean_ctor_set(v___x_2738_, 0, v_fst_2787_);
v___x_2827_ = v___x_2738_;
goto v_reusejp_2826_;
}
else
{
lean_object* v_reuseFailAlloc_2830_; 
v_reuseFailAlloc_2830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2830_, 0, v_fst_2787_);
lean_ctor_set(v_reuseFailAlloc_2830_, 1, v___x_2825_);
v___x_2827_ = v_reuseFailAlloc_2830_;
goto v_reusejp_2826_;
}
v_reusejp_2826_:
{
lean_object* v___x_2828_; 
v___x_2828_ = lean_nat_add(v_i_2726_, v_step_2728_);
lean_dec(v_i_2726_);
v_b_2725_ = v___x_2827_;
v_i_2726_ = v___x_2828_;
goto _start;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__17___redArg___boxed(lean_object* v___x_2867_, lean_object* v___x_2868_, lean_object* v___x_2869_, lean_object* v_ng_2870_, lean_object* v_F_2871_, lean_object* v_P_2872_, lean_object* v_n_2873_, lean_object* v___x_2874_, lean_object* v___x_2875_, lean_object* v_range_2876_, lean_object* v_b_2877_, lean_object* v_i_2878_){
_start:
{
lean_object* v_res_2879_; 
v_res_2879_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__17___redArg(v___x_2867_, v___x_2868_, v___x_2869_, v_ng_2870_, v_F_2871_, v_P_2872_, v_n_2873_, v___x_2874_, v___x_2875_, v_range_2876_, v_b_2877_, v_i_2878_);
lean_dec_ref(v_range_2876_);
lean_dec_ref(v___x_2875_);
lean_dec_ref(v___x_2874_);
lean_dec(v_n_2873_);
lean_dec(v_P_2872_);
lean_dec_ref(v_F_2871_);
lean_dec_ref(v___x_2869_);
lean_dec_ref(v___x_2868_);
lean_dec_ref(v___x_2867_);
return v_res_2879_;
}
}
static lean_object* _init_l_G2Num_StripS_buildStruct___closed__3(void){
_start:
{
lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; 
v___x_2887_ = lean_box(0);
v___x_2888_ = lean_unsigned_to_nat(16u);
v___x_2889_ = lean_mk_array(v___x_2888_, v___x_2887_);
return v___x_2889_;
}
}
static lean_object* _init_l_G2Num_StripS_buildStruct___closed__4(void){
_start:
{
lean_object* v___x_2890_; lean_object* v_nH_2891_; lean_object* v___x_2892_; 
v___x_2890_ = lean_obj_once(&l_G2Num_StripS_buildStruct___closed__3, &l_G2Num_StripS_buildStruct___closed__3_once, _init_l_G2Num_StripS_buildStruct___closed__3);
v_nH_2891_ = lean_unsigned_to_nat(0u);
v___x_2892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2892_, 0, v_nH_2891_);
lean_ctor_set(v___x_2892_, 1, v___x_2890_);
return v___x_2892_;
}
}
static lean_object* _init_l_G2Num_StripS_buildStruct___closed__11(void){
_start:
{
lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; 
v___x_2912_ = ((lean_object*)(l_G2Num_StripS_buildStruct___closed__10));
v___x_2913_ = lean_obj_once(&l_G2Num_StripS_buildStruct___closed__4, &l_G2Num_StripS_buildStruct___closed__4_once, _init_l_G2Num_StripS_buildStruct___closed__4);
v___x_2914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2914_, 0, v___x_2913_);
lean_ctor_set(v___x_2914_, 1, v___x_2912_);
return v___x_2914_;
}
}
LEAN_EXPORT lean_object* l_G2Num_StripS_buildStruct(lean_object* v_L_2924_, lean_object* v_P_2925_){
_start:
{
lean_object* v___x_2926_; lean_object* v_n_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v_ng_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; lean_object* v_nH_2933_; lean_object* v_sidx_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v_snd_2939_; lean_object* v_snd_2940_; lean_object* v_fst_2941_; lean_object* v_fst_2942_; lean_object* v_fst_2943_; lean_object* v_snd_2944_; lean_object* v___x_2946_; uint8_t v_isShared_2947_; uint8_t v_isSharedCheck_3024_; 
v___x_2926_ = lean_unsigned_to_nat(1u);
v_n_2927_ = lean_nat_add(v_L_2924_, v___x_2926_);
v___x_2928_ = lean_unsigned_to_nat(2u);
v___x_2929_ = lean_nat_mul(v___x_2928_, v_L_2924_);
v_ng_2930_ = lean_nat_add(v___x_2929_, v___x_2926_);
lean_dec(v___x_2929_);
v___x_2931_ = lean_nat_mul(v_n_2927_, v_n_2927_);
v___x_2932_ = lean_nat_mul(v___x_2931_, v_n_2927_);
lean_dec(v___x_2931_);
v_nH_2933_ = lean_unsigned_to_nat(0u);
v_sidx_2934_ = lean_mk_array(v___x_2932_, v_nH_2933_);
lean_inc(v_n_2927_);
v___x_2935_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2935_, 0, v_nH_2933_);
lean_ctor_set(v___x_2935_, 1, v_n_2927_);
lean_ctor_set(v___x_2935_, 2, v___x_2926_);
v___x_2936_ = ((lean_object*)(l_G2Num_StripS_buildStruct___closed__2));
v___x_2937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2937_, 0, v_sidx_2934_);
lean_ctor_set(v___x_2937_, 1, v___x_2936_);
v___x_2938_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__4___redArg(v_n_2927_, v___x_2935_, v___x_2935_, v___x_2937_, v_nH_2933_);
v_snd_2939_ = lean_ctor_get(v___x_2938_, 1);
lean_inc(v_snd_2939_);
v_snd_2940_ = lean_ctor_get(v_snd_2939_, 1);
lean_inc(v_snd_2940_);
v_fst_2941_ = lean_ctor_get(v___x_2938_, 0);
lean_inc(v_fst_2941_);
lean_dec_ref(v___x_2938_);
v_fst_2942_ = lean_ctor_get(v_snd_2939_, 0);
lean_inc(v_fst_2942_);
lean_dec(v_snd_2939_);
v_fst_2943_ = lean_ctor_get(v_snd_2940_, 0);
v_snd_2944_ = lean_ctor_get(v_snd_2940_, 1);
v_isSharedCheck_3024_ = !lean_is_exclusive(v_snd_2940_);
if (v_isSharedCheck_3024_ == 0)
{
v___x_2946_ = v_snd_2940_;
v_isShared_2947_ = v_isSharedCheck_3024_;
goto v_resetjp_2945_;
}
else
{
lean_inc(v_snd_2944_);
lean_inc(v_fst_2943_);
lean_dec(v_snd_2940_);
v___x_2946_ = lean_box(0);
v_isShared_2947_ = v_isSharedCheck_3024_;
goto v_resetjp_2945_;
}
v_resetjp_2945_:
{
lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2952_; 
v___x_2948_ = lean_nat_mul(v_n_2927_, v_ng_2930_);
v___x_2949_ = lean_nat_mul(v___x_2948_, v_n_2927_);
lean_dec(v___x_2948_);
v___x_2950_ = lean_mk_array(v___x_2949_, v_nH_2933_);
if (v_isShared_2947_ == 0)
{
lean_ctor_set(v___x_2946_, 1, v_nH_2933_);
lean_ctor_set(v___x_2946_, 0, v___x_2950_);
v___x_2952_ = v___x_2946_;
goto v_reusejp_2951_;
}
else
{
lean_object* v_reuseFailAlloc_3023_; 
v_reuseFailAlloc_3023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3023_, 0, v___x_2950_);
lean_ctor_set(v_reuseFailAlloc_3023_, 1, v_nH_2933_);
v___x_2952_ = v_reuseFailAlloc_3023_;
goto v_reusejp_2951_;
}
v_reusejp_2951_:
{
lean_object* v___x_2953_; lean_object* v_fst_2954_; lean_object* v_snd_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v_F_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v_snd_2962_; lean_object* v_snd_2963_; lean_object* v_snd_2964_; lean_object* v_snd_2965_; lean_object* v_snd_2966_; lean_object* v_snd_2967_; lean_object* v_snd_2968_; lean_object* v_fst_2969_; lean_object* v_fst_2970_; lean_object* v_fst_2971_; lean_object* v_fst_2972_; lean_object* v_fst_2973_; lean_object* v_fst_2974_; lean_object* v___x_2976_; uint8_t v_isShared_2977_; uint8_t v_isSharedCheck_3021_; 
lean_inc_n(v_ng_2930_, 2);
v___x_2953_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__5___redArg(v_ng_2930_, v_n_2927_, v___x_2935_, v___x_2935_, v___x_2952_, v_nH_2933_);
v_fst_2954_ = lean_ctor_get(v___x_2953_, 0);
lean_inc(v_fst_2954_);
v_snd_2955_ = lean_ctor_get(v___x_2953_, 1);
lean_inc(v_snd_2955_);
lean_dec_ref(v___x_2953_);
v___x_2956_ = lean_unsigned_to_nat(8u);
v___x_2957_ = lean_nat_mul(v___x_2956_, v_L_2924_);
v___x_2958_ = lean_nat_add(v___x_2957_, v___x_2928_);
lean_dec(v___x_2957_);
v_F_2959_ = l_G2Num_SixJ_factTable(v___x_2958_);
lean_dec(v___x_2958_);
v___x_2960_ = lean_obj_once(&l_G2Num_StripS_buildStruct___closed__11, &l_G2Num_StripS_buildStruct___closed__11_once, _init_l_G2Num_StripS_buildStruct___closed__11);
v___x_2961_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__16___redArg(v_ng_2930_, v_F_2959_, v_P_2925_, v_n_2927_, v_fst_2941_, v___x_2935_, v___x_2935_, v___x_2960_, v_nH_2933_);
lean_dec(v_fst_2941_);
v_snd_2962_ = lean_ctor_get(v___x_2961_, 1);
lean_inc(v_snd_2962_);
v_snd_2963_ = lean_ctor_get(v_snd_2962_, 1);
lean_inc(v_snd_2963_);
v_snd_2964_ = lean_ctor_get(v_snd_2963_, 1);
lean_inc(v_snd_2964_);
v_snd_2965_ = lean_ctor_get(v_snd_2964_, 1);
lean_inc(v_snd_2965_);
v_snd_2966_ = lean_ctor_get(v_snd_2965_, 1);
lean_inc(v_snd_2966_);
v_snd_2967_ = lean_ctor_get(v_snd_2966_, 1);
lean_inc(v_snd_2967_);
v_snd_2968_ = lean_ctor_get(v_snd_2967_, 1);
lean_inc(v_snd_2968_);
v_fst_2969_ = lean_ctor_get(v___x_2961_, 0);
lean_inc(v_fst_2969_);
lean_dec_ref(v___x_2961_);
v_fst_2970_ = lean_ctor_get(v_snd_2962_, 0);
lean_inc(v_fst_2970_);
lean_dec(v_snd_2962_);
v_fst_2971_ = lean_ctor_get(v_snd_2963_, 0);
lean_inc(v_fst_2971_);
lean_dec(v_snd_2963_);
v_fst_2972_ = lean_ctor_get(v_snd_2964_, 0);
lean_inc(v_fst_2972_);
lean_dec(v_snd_2964_);
v_fst_2973_ = lean_ctor_get(v_snd_2965_, 0);
lean_inc(v_fst_2973_);
lean_dec(v_snd_2965_);
v_fst_2974_ = lean_ctor_get(v_snd_2966_, 0);
v_isSharedCheck_3021_ = !lean_is_exclusive(v_snd_2966_);
if (v_isSharedCheck_3021_ == 0)
{
lean_object* v_unused_3022_; 
v_unused_3022_ = lean_ctor_get(v_snd_2966_, 1);
lean_dec(v_unused_3022_);
v___x_2976_ = v_snd_2966_;
v_isShared_2977_ = v_isSharedCheck_3021_;
goto v_resetjp_2975_;
}
else
{
lean_inc(v_fst_2974_);
lean_dec(v_snd_2966_);
v___x_2976_ = lean_box(0);
v_isShared_2977_ = v_isSharedCheck_3021_;
goto v_resetjp_2975_;
}
v_resetjp_2975_:
{
lean_object* v_fst_2978_; lean_object* v___x_2980_; uint8_t v_isShared_2981_; uint8_t v_isSharedCheck_3019_; 
v_fst_2978_ = lean_ctor_get(v_snd_2967_, 0);
v_isSharedCheck_3019_ = !lean_is_exclusive(v_snd_2967_);
if (v_isSharedCheck_3019_ == 0)
{
lean_object* v_unused_3020_; 
v_unused_3020_ = lean_ctor_get(v_snd_2967_, 1);
lean_dec(v_unused_3020_);
v___x_2980_ = v_snd_2967_;
v_isShared_2981_ = v_isSharedCheck_3019_;
goto v_resetjp_2979_;
}
else
{
lean_inc(v_fst_2978_);
lean_dec(v_snd_2967_);
v___x_2980_ = lean_box(0);
v_isShared_2981_ = v_isSharedCheck_3019_;
goto v_resetjp_2979_;
}
v_resetjp_2979_:
{
lean_object* v_fst_2982_; lean_object* v_snd_2983_; lean_object* v___x_2985_; uint8_t v_isShared_2986_; uint8_t v_isSharedCheck_3018_; 
v_fst_2982_ = lean_ctor_get(v_snd_2968_, 0);
v_snd_2983_ = lean_ctor_get(v_snd_2968_, 1);
v_isSharedCheck_3018_ = !lean_is_exclusive(v_snd_2968_);
if (v_isSharedCheck_3018_ == 0)
{
v___x_2985_ = v_snd_2968_;
v_isShared_2986_ = v_isSharedCheck_3018_;
goto v_resetjp_2984_;
}
else
{
lean_inc(v_snd_2983_);
lean_inc(v_fst_2982_);
lean_dec(v_snd_2968_);
v___x_2985_ = lean_box(0);
v_isShared_2986_ = v_isSharedCheck_3018_;
goto v_resetjp_2984_;
}
v_resetjp_2984_:
{
lean_object* v___x_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2991_; 
v___x_2987_ = lean_array_get_size(v_fst_2942_);
v___x_2988_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2988_, 0, v_nH_2933_);
lean_ctor_set(v___x_2988_, 1, v___x_2987_);
lean_ctor_set(v___x_2988_, 2, v___x_2926_);
v___x_2989_ = ((lean_object*)(l_G2Num_StripS_buildStruct___closed__14));
if (v_isShared_2986_ == 0)
{
lean_ctor_set(v___x_2985_, 1, v___x_2989_);
lean_ctor_set(v___x_2985_, 0, v_fst_2971_);
v___x_2991_ = v___x_2985_;
goto v_reusejp_2990_;
}
else
{
lean_object* v_reuseFailAlloc_3017_; 
v_reuseFailAlloc_3017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3017_, 0, v_fst_2971_);
lean_ctor_set(v_reuseFailAlloc_3017_, 1, v___x_2989_);
v___x_2991_ = v_reuseFailAlloc_3017_;
goto v_reusejp_2990_;
}
v_reusejp_2990_:
{
lean_object* v___x_2993_; 
if (v_isShared_2981_ == 0)
{
lean_ctor_set(v___x_2980_, 1, v___x_2991_);
lean_ctor_set(v___x_2980_, 0, v_fst_2970_);
v___x_2993_ = v___x_2980_;
goto v_reusejp_2992_;
}
else
{
lean_object* v_reuseFailAlloc_3016_; 
v_reuseFailAlloc_3016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3016_, 0, v_fst_2970_);
lean_ctor_set(v_reuseFailAlloc_3016_, 1, v___x_2991_);
v___x_2993_ = v_reuseFailAlloc_3016_;
goto v_reusejp_2992_;
}
v_reusejp_2992_:
{
lean_object* v___x_2995_; 
if (v_isShared_2977_ == 0)
{
lean_ctor_set(v___x_2976_, 1, v___x_2993_);
lean_ctor_set(v___x_2976_, 0, v_fst_2969_);
v___x_2995_ = v___x_2976_;
goto v_reusejp_2994_;
}
else
{
lean_object* v_reuseFailAlloc_3015_; 
v_reuseFailAlloc_3015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3015_, 0, v_fst_2969_);
lean_ctor_set(v_reuseFailAlloc_3015_, 1, v___x_2993_);
v___x_2995_ = v_reuseFailAlloc_3015_;
goto v_reusejp_2994_;
}
v_reusejp_2994_:
{
lean_object* v___x_2996_; lean_object* v_snd_2997_; lean_object* v_snd_2998_; lean_object* v_snd_2999_; lean_object* v_snd_3000_; lean_object* v_snd_3001_; lean_object* v_snd_3002_; lean_object* v_fst_3003_; lean_object* v_fst_3004_; lean_object* v_fst_3005_; lean_object* v_fst_3006_; lean_object* v_fst_3007_; lean_object* v_fst_3008_; lean_object* v_snd_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; 
v___x_2996_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__17___redArg(v_fst_2942_, v_fst_2943_, v_snd_2944_, v_ng_2930_, v_F_2959_, v_P_2925_, v_n_2927_, v_fst_2954_, v___x_2935_, v___x_2988_, v___x_2995_, v_nH_2933_);
lean_dec_ref_known(v___x_2988_, 3);
lean_dec_ref_known(v___x_2935_, 3);
lean_dec(v_fst_2954_);
lean_dec(v_n_2927_);
lean_dec_ref(v_F_2959_);
v_snd_2997_ = lean_ctor_get(v___x_2996_, 1);
lean_inc(v_snd_2997_);
lean_dec_ref(v___x_2996_);
v_snd_2998_ = lean_ctor_get(v_snd_2997_, 1);
lean_inc(v_snd_2998_);
v_snd_2999_ = lean_ctor_get(v_snd_2998_, 1);
lean_inc(v_snd_2999_);
v_snd_3000_ = lean_ctor_get(v_snd_2999_, 1);
lean_inc(v_snd_3000_);
v_snd_3001_ = lean_ctor_get(v_snd_3000_, 1);
lean_inc(v_snd_3001_);
v_snd_3002_ = lean_ctor_get(v_snd_3001_, 1);
lean_inc(v_snd_3002_);
v_fst_3003_ = lean_ctor_get(v_snd_2997_, 0);
lean_inc(v_fst_3003_);
lean_dec(v_snd_2997_);
v_fst_3004_ = lean_ctor_get(v_snd_2998_, 0);
lean_inc(v_fst_3004_);
lean_dec(v_snd_2998_);
v_fst_3005_ = lean_ctor_get(v_snd_2999_, 0);
lean_inc(v_fst_3005_);
lean_dec(v_snd_2999_);
v_fst_3006_ = lean_ctor_get(v_snd_3000_, 0);
lean_inc(v_fst_3006_);
lean_dec(v_snd_3000_);
v_fst_3007_ = lean_ctor_get(v_snd_3001_, 0);
lean_inc(v_fst_3007_);
lean_dec(v_snd_3001_);
v_fst_3008_ = lean_ctor_get(v_snd_3002_, 0);
lean_inc(v_fst_3008_);
v_snd_3009_ = lean_ctor_get(v_snd_3002_, 1);
lean_inc(v_snd_3009_);
lean_dec(v_snd_3002_);
v___x_3010_ = lean_array_get_size(v_fst_3008_);
v___x_3011_ = lean_mk_array(v___x_3010_, v___x_2926_);
lean_inc(v_snd_2955_);
v___x_3012_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_3012_, 0, v_snd_2955_);
lean_ctor_set(v___x_3012_, 1, v_fst_2972_);
lean_ctor_set(v___x_3012_, 2, v_fst_2973_);
lean_ctor_set(v___x_3012_, 3, v_fst_2974_);
lean_ctor_set(v___x_3012_, 4, v_fst_2978_);
lean_ctor_set(v___x_3012_, 5, v_fst_2982_);
lean_ctor_set(v___x_3012_, 6, v_snd_2983_);
v___x_3013_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_3013_, 0, v___x_2987_);
lean_ctor_set(v___x_3013_, 1, v_fst_3005_);
lean_ctor_set(v___x_3013_, 2, v_fst_3006_);
lean_ctor_set(v___x_3013_, 3, v_fst_3007_);
lean_ctor_set(v___x_3013_, 4, v_fst_3008_);
lean_ctor_set(v___x_3013_, 5, v_snd_3009_);
lean_ctor_set(v___x_3013_, 6, v___x_3011_);
v___x_3014_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3014_, 0, v_L_2924_);
lean_ctor_set(v___x_3014_, 1, v___x_2987_);
lean_ctor_set(v___x_3014_, 2, v_snd_2955_);
lean_ctor_set(v___x_3014_, 3, v_fst_2942_);
lean_ctor_set(v___x_3014_, 4, v_fst_2943_);
lean_ctor_set(v___x_3014_, 5, v_snd_2944_);
lean_ctor_set(v___x_3014_, 6, v___x_3012_);
lean_ctor_set(v___x_3014_, 7, v___x_3013_);
lean_ctor_set(v___x_3014_, 8, v_fst_3003_);
lean_ctor_set(v___x_3014_, 9, v_fst_3004_);
return v___x_3014_;
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_StripS_buildStruct___boxed(lean_object* v_L_3025_, lean_object* v_P_3026_){
_start:
{
lean_object* v_res_3027_; 
v_res_3027_ = l_G2Num_StripS_buildStruct(v_L_3025_, v_P_3026_);
lean_dec(v_P_3026_);
return v_res_3027_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__0(lean_object* v_a_3028_, lean_object* v_a_3029_, lean_object* v_n_3030_, lean_object* v_range_3031_, lean_object* v_b_3032_, lean_object* v_i_3033_, lean_object* v_hs_3034_, lean_object* v_hl_3035_){
_start:
{
lean_object* v___x_3036_; 
v___x_3036_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__0___redArg(v_a_3028_, v_a_3029_, v_n_3030_, v_range_3031_, v_b_3032_, v_i_3033_);
return v___x_3036_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__0___boxed(lean_object* v_a_3037_, lean_object* v_a_3038_, lean_object* v_n_3039_, lean_object* v_range_3040_, lean_object* v_b_3041_, lean_object* v_i_3042_, lean_object* v_hs_3043_, lean_object* v_hl_3044_){
_start:
{
lean_object* v_res_3045_; 
v_res_3045_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__0(v_a_3037_, v_a_3038_, v_n_3039_, v_range_3040_, v_b_3041_, v_i_3042_, v_hs_3043_, v_hl_3044_);
lean_dec_ref(v_range_3040_);
lean_dec(v_n_3039_);
return v_res_3045_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__1(lean_object* v_a_3046_, lean_object* v_n_3047_, lean_object* v___x_3048_, lean_object* v_range_3049_, lean_object* v_b_3050_, lean_object* v_i_3051_, lean_object* v_hs_3052_, lean_object* v_hl_3053_){
_start:
{
lean_object* v___x_3054_; 
v___x_3054_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__1___redArg(v_a_3046_, v_n_3047_, v___x_3048_, v_range_3049_, v_b_3050_, v_i_3051_);
return v___x_3054_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__1___boxed(lean_object* v_a_3055_, lean_object* v_n_3056_, lean_object* v___x_3057_, lean_object* v_range_3058_, lean_object* v_b_3059_, lean_object* v_i_3060_, lean_object* v_hs_3061_, lean_object* v_hl_3062_){
_start:
{
lean_object* v_res_3063_; 
v_res_3063_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__1(v_a_3055_, v_n_3056_, v___x_3057_, v_range_3058_, v_b_3059_, v_i_3060_, v_hs_3061_, v_hl_3062_);
lean_dec_ref(v_range_3058_);
lean_dec_ref(v___x_3057_);
lean_dec(v_n_3056_);
return v_res_3063_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__2(lean_object* v_a_3064_, lean_object* v_a_3065_, lean_object* v_ng_3066_, lean_object* v_n_3067_, lean_object* v_range_3068_, lean_object* v_b_3069_, lean_object* v_i_3070_, lean_object* v_hs_3071_, lean_object* v_hl_3072_){
_start:
{
lean_object* v___x_3073_; 
v___x_3073_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__2___redArg(v_a_3064_, v_a_3065_, v_ng_3066_, v_n_3067_, v_range_3068_, v_b_3069_, v_i_3070_);
return v___x_3073_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__2___boxed(lean_object* v_a_3074_, lean_object* v_a_3075_, lean_object* v_ng_3076_, lean_object* v_n_3077_, lean_object* v_range_3078_, lean_object* v_b_3079_, lean_object* v_i_3080_, lean_object* v_hs_3081_, lean_object* v_hl_3082_){
_start:
{
lean_object* v_res_3083_; 
v_res_3083_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__2(v_a_3074_, v_a_3075_, v_ng_3076_, v_n_3077_, v_range_3078_, v_b_3079_, v_i_3080_, v_hs_3081_, v_hl_3082_);
lean_dec_ref(v_range_3078_);
lean_dec(v_n_3077_);
lean_dec(v_ng_3076_);
lean_dec(v_a_3075_);
lean_dec(v_a_3074_);
return v_res_3083_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__3(lean_object* v_a_3084_, lean_object* v_ng_3085_, lean_object* v_n_3086_, lean_object* v___x_3087_, lean_object* v_range_3088_, lean_object* v_b_3089_, lean_object* v_i_3090_, lean_object* v_hs_3091_, lean_object* v_hl_3092_){
_start:
{
lean_object* v___x_3093_; 
v___x_3093_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__3___redArg(v_a_3084_, v_ng_3085_, v_n_3086_, v___x_3087_, v_range_3088_, v_b_3089_, v_i_3090_);
return v___x_3093_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__3___boxed(lean_object* v_a_3094_, lean_object* v_ng_3095_, lean_object* v_n_3096_, lean_object* v___x_3097_, lean_object* v_range_3098_, lean_object* v_b_3099_, lean_object* v_i_3100_, lean_object* v_hs_3101_, lean_object* v_hl_3102_){
_start:
{
lean_object* v_res_3103_; 
v_res_3103_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__3(v_a_3094_, v_ng_3095_, v_n_3096_, v___x_3097_, v_range_3098_, v_b_3099_, v_i_3100_, v_hs_3101_, v_hl_3102_);
lean_dec_ref(v_range_3098_);
lean_dec_ref(v___x_3097_);
lean_dec(v_n_3096_);
lean_dec(v_ng_3095_);
lean_dec(v_a_3094_);
return v_res_3103_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__4(lean_object* v_n_3104_, lean_object* v___x_3105_, lean_object* v_range_3106_, lean_object* v_b_3107_, lean_object* v_i_3108_, lean_object* v_hs_3109_, lean_object* v_hl_3110_){
_start:
{
lean_object* v___x_3111_; 
v___x_3111_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__4___redArg(v_n_3104_, v___x_3105_, v_range_3106_, v_b_3107_, v_i_3108_);
return v___x_3111_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__4___boxed(lean_object* v_n_3112_, lean_object* v___x_3113_, lean_object* v_range_3114_, lean_object* v_b_3115_, lean_object* v_i_3116_, lean_object* v_hs_3117_, lean_object* v_hl_3118_){
_start:
{
lean_object* v_res_3119_; 
v_res_3119_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__4(v_n_3112_, v___x_3113_, v_range_3114_, v_b_3115_, v_i_3116_, v_hs_3117_, v_hl_3118_);
lean_dec_ref(v_range_3114_);
lean_dec_ref(v___x_3113_);
lean_dec(v_n_3112_);
return v_res_3119_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__5(lean_object* v_ng_3120_, lean_object* v_n_3121_, lean_object* v___x_3122_, lean_object* v_range_3123_, lean_object* v_b_3124_, lean_object* v_i_3125_, lean_object* v_hs_3126_, lean_object* v_hl_3127_){
_start:
{
lean_object* v___x_3128_; 
v___x_3128_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__5___redArg(v_ng_3120_, v_n_3121_, v___x_3122_, v_range_3123_, v_b_3124_, v_i_3125_);
return v___x_3128_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__5___boxed(lean_object* v_ng_3129_, lean_object* v_n_3130_, lean_object* v___x_3131_, lean_object* v_range_3132_, lean_object* v_b_3133_, lean_object* v_i_3134_, lean_object* v_hs_3135_, lean_object* v_hl_3136_){
_start:
{
lean_object* v_res_3137_; 
v_res_3137_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__5(v_ng_3129_, v_n_3130_, v___x_3131_, v_range_3132_, v_b_3133_, v_i_3134_, v_hs_3135_, v_hl_3136_);
lean_dec_ref(v_range_3132_);
lean_dec_ref(v___x_3131_);
lean_dec(v_n_3130_);
return v_res_3137_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6(lean_object* v_00_u03b2_3138_, lean_object* v_m_3139_, lean_object* v_a_3140_){
_start:
{
lean_object* v___x_3141_; 
v___x_3141_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6___redArg(v_m_3139_, v_a_3140_);
return v___x_3141_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6___boxed(lean_object* v_00_u03b2_3142_, lean_object* v_m_3143_, lean_object* v_a_3144_){
_start:
{
lean_object* v_res_3145_; 
v_res_3145_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6(v_00_u03b2_3142_, v_m_3143_, v_a_3144_);
lean_dec(v_a_3144_);
lean_dec_ref(v_m_3143_);
return v_res_3145_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7(lean_object* v_00_u03b2_3146_, lean_object* v_m_3147_, lean_object* v_a_3148_, lean_object* v_b_3149_){
_start:
{
lean_object* v___x_3150_; 
v___x_3150_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7___redArg(v_m_3147_, v_a_3148_, v_b_3149_);
return v___x_3150_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__8(lean_object* v___x_3151_, lean_object* v___x_3152_, lean_object* v___x_3153_, lean_object* v_a_3154_, lean_object* v_a_3155_, lean_object* v_F_3156_, lean_object* v_P_3157_, lean_object* v_range_3158_, lean_object* v_b_3159_, lean_object* v_i_3160_, lean_object* v_hs_3161_, lean_object* v_hl_3162_){
_start:
{
lean_object* v___x_3163_; 
v___x_3163_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__8___redArg(v___x_3151_, v___x_3152_, v___x_3153_, v_a_3154_, v_a_3155_, v_F_3156_, v_P_3157_, v_range_3158_, v_b_3159_, v_i_3160_);
return v___x_3163_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__8___boxed(lean_object* v___x_3164_, lean_object* v___x_3165_, lean_object* v___x_3166_, lean_object* v_a_3167_, lean_object* v_a_3168_, lean_object* v_F_3169_, lean_object* v_P_3170_, lean_object* v_range_3171_, lean_object* v_b_3172_, lean_object* v_i_3173_, lean_object* v_hs_3174_, lean_object* v_hl_3175_){
_start:
{
lean_object* v_res_3176_; 
v_res_3176_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__8(v___x_3164_, v___x_3165_, v___x_3166_, v_a_3167_, v_a_3168_, v_F_3169_, v_P_3170_, v_range_3171_, v_b_3172_, v_i_3173_, v_hs_3174_, v_hl_3175_);
lean_dec_ref(v_range_3171_);
lean_dec(v_P_3170_);
lean_dec_ref(v_F_3169_);
lean_dec(v_a_3168_);
lean_dec(v_a_3167_);
lean_dec(v___x_3166_);
lean_dec(v___x_3165_);
lean_dec(v___x_3164_);
return v_res_3176_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9(lean_object* v___x_3177_, lean_object* v___x_3178_, lean_object* v___x_3179_, lean_object* v_a_3180_, lean_object* v_F_3181_, lean_object* v_P_3182_, lean_object* v___x_3183_, lean_object* v_ng_3184_, lean_object* v_n_3185_, lean_object* v___x_3186_, lean_object* v_range_3187_, lean_object* v_b_3188_, lean_object* v_i_3189_, lean_object* v_hs_3190_, lean_object* v_hl_3191_){
_start:
{
lean_object* v___x_3192_; 
v___x_3192_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9___redArg(v___x_3177_, v___x_3178_, v___x_3179_, v_a_3180_, v_F_3181_, v_P_3182_, v___x_3183_, v_ng_3184_, v_n_3185_, v___x_3186_, v_range_3187_, v_b_3188_, v_i_3189_);
return v___x_3192_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9___boxed(lean_object* v___x_3193_, lean_object* v___x_3194_, lean_object* v___x_3195_, lean_object* v_a_3196_, lean_object* v_F_3197_, lean_object* v_P_3198_, lean_object* v___x_3199_, lean_object* v_ng_3200_, lean_object* v_n_3201_, lean_object* v___x_3202_, lean_object* v_range_3203_, lean_object* v_b_3204_, lean_object* v_i_3205_, lean_object* v_hs_3206_, lean_object* v_hl_3207_){
_start:
{
lean_object* v_res_3208_; 
v_res_3208_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9(v___x_3193_, v___x_3194_, v___x_3195_, v_a_3196_, v_F_3197_, v_P_3198_, v___x_3199_, v_ng_3200_, v_n_3201_, v___x_3202_, v_range_3203_, v_b_3204_, v_i_3205_, v_hs_3206_, v_hl_3207_);
lean_dec(v_i_3205_);
lean_dec_ref(v_range_3203_);
lean_dec_ref(v___x_3202_);
lean_dec(v_n_3201_);
lean_dec(v_ng_3200_);
lean_dec_ref(v___x_3199_);
lean_dec(v_P_3198_);
lean_dec_ref(v_F_3197_);
lean_dec(v_a_3196_);
lean_dec(v___x_3195_);
lean_dec(v___x_3194_);
lean_dec(v___x_3193_);
return v_res_3208_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__10(lean_object* v_ng_3209_, lean_object* v___x_3210_, lean_object* v___x_3211_, lean_object* v___x_3212_, lean_object* v_F_3213_, lean_object* v_P_3214_, lean_object* v_n_3215_, lean_object* v___x_3216_, lean_object* v_range_3217_, lean_object* v_b_3218_, lean_object* v_i_3219_, lean_object* v_hs_3220_, lean_object* v_hl_3221_){
_start:
{
lean_object* v___x_3222_; 
v___x_3222_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__10___redArg(v_ng_3209_, v___x_3210_, v___x_3211_, v___x_3212_, v_F_3213_, v_P_3214_, v_n_3215_, v___x_3216_, v_range_3217_, v_b_3218_, v_i_3219_);
return v___x_3222_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__10___boxed(lean_object* v_ng_3223_, lean_object* v___x_3224_, lean_object* v___x_3225_, lean_object* v___x_3226_, lean_object* v_F_3227_, lean_object* v_P_3228_, lean_object* v_n_3229_, lean_object* v___x_3230_, lean_object* v_range_3231_, lean_object* v_b_3232_, lean_object* v_i_3233_, lean_object* v_hs_3234_, lean_object* v_hl_3235_){
_start:
{
lean_object* v_res_3236_; 
v_res_3236_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__10(v_ng_3223_, v___x_3224_, v___x_3225_, v___x_3226_, v_F_3227_, v_P_3228_, v_n_3229_, v___x_3230_, v_range_3231_, v_b_3232_, v_i_3233_, v_hs_3234_, v_hl_3235_);
lean_dec_ref(v_range_3231_);
lean_dec_ref(v___x_3230_);
lean_dec(v_n_3229_);
lean_dec(v_P_3228_);
lean_dec_ref(v_F_3227_);
lean_dec(v___x_3226_);
lean_dec(v___x_3225_);
lean_dec(v___x_3224_);
return v_res_3236_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__11(lean_object* v_a_3237_, lean_object* v_a_3238_, lean_object* v_a_3239_, lean_object* v_a_3240_, lean_object* v_a_3241_, lean_object* v_F_3242_, lean_object* v_P_3243_, lean_object* v_range_3244_, lean_object* v_b_3245_, lean_object* v_i_3246_, lean_object* v_hs_3247_, lean_object* v_hl_3248_){
_start:
{
lean_object* v___x_3249_; 
v___x_3249_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__11___redArg(v_a_3237_, v_a_3238_, v_a_3239_, v_a_3240_, v_a_3241_, v_F_3242_, v_P_3243_, v_range_3244_, v_b_3245_, v_i_3246_);
return v___x_3249_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__11___boxed(lean_object* v_a_3250_, lean_object* v_a_3251_, lean_object* v_a_3252_, lean_object* v_a_3253_, lean_object* v_a_3254_, lean_object* v_F_3255_, lean_object* v_P_3256_, lean_object* v_range_3257_, lean_object* v_b_3258_, lean_object* v_i_3259_, lean_object* v_hs_3260_, lean_object* v_hl_3261_){
_start:
{
lean_object* v_res_3262_; 
v_res_3262_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__11(v_a_3250_, v_a_3251_, v_a_3252_, v_a_3253_, v_a_3254_, v_F_3255_, v_P_3256_, v_range_3257_, v_b_3258_, v_i_3259_, v_hs_3260_, v_hl_3261_);
lean_dec_ref(v_range_3257_);
lean_dec(v_P_3256_);
lean_dec_ref(v_F_3255_);
lean_dec(v_a_3254_);
lean_dec(v_a_3253_);
lean_dec(v_a_3252_);
lean_dec(v_a_3251_);
lean_dec(v_a_3250_);
return v_res_3262_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12(lean_object* v_a_3263_, lean_object* v_a_3264_, lean_object* v_a_3265_, lean_object* v_a_3266_, lean_object* v_F_3267_, lean_object* v_P_3268_, lean_object* v___x_3269_, lean_object* v_n_3270_, lean_object* v___x_3271_, lean_object* v_range_3272_, lean_object* v_b_3273_, lean_object* v_i_3274_, lean_object* v_hs_3275_, lean_object* v_hl_3276_){
_start:
{
lean_object* v___x_3277_; 
v___x_3277_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12___redArg(v_a_3263_, v_a_3264_, v_a_3265_, v_a_3266_, v_F_3267_, v_P_3268_, v___x_3269_, v_n_3270_, v___x_3271_, v_range_3272_, v_b_3273_, v_i_3274_);
return v___x_3277_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12___boxed(lean_object* v_a_3278_, lean_object* v_a_3279_, lean_object* v_a_3280_, lean_object* v_a_3281_, lean_object* v_F_3282_, lean_object* v_P_3283_, lean_object* v___x_3284_, lean_object* v_n_3285_, lean_object* v___x_3286_, lean_object* v_range_3287_, lean_object* v_b_3288_, lean_object* v_i_3289_, lean_object* v_hs_3290_, lean_object* v_hl_3291_){
_start:
{
lean_object* v_res_3292_; 
v_res_3292_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12(v_a_3278_, v_a_3279_, v_a_3280_, v_a_3281_, v_F_3282_, v_P_3283_, v___x_3284_, v_n_3285_, v___x_3286_, v_range_3287_, v_b_3288_, v_i_3289_, v_hs_3290_, v_hl_3291_);
lean_dec(v_i_3289_);
lean_dec_ref(v_range_3287_);
lean_dec_ref(v___x_3286_);
lean_dec(v_n_3285_);
lean_dec_ref(v___x_3284_);
lean_dec(v_P_3283_);
lean_dec_ref(v_F_3282_);
lean_dec(v_a_3281_);
lean_dec(v_a_3280_);
lean_dec(v_a_3279_);
lean_dec(v_a_3278_);
return v_res_3292_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__13(lean_object* v_a_3293_, lean_object* v_a_3294_, lean_object* v_a_3295_, lean_object* v_F_3296_, lean_object* v_P_3297_, lean_object* v___x_3298_, lean_object* v_n_3299_, lean_object* v___x_3300_, lean_object* v___x_3301_, lean_object* v_range_3302_, lean_object* v_b_3303_, lean_object* v_i_3304_, lean_object* v_hs_3305_, lean_object* v_hl_3306_){
_start:
{
lean_object* v___x_3307_; 
v___x_3307_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__13___redArg(v_a_3293_, v_a_3294_, v_a_3295_, v_F_3296_, v_P_3297_, v___x_3298_, v_n_3299_, v___x_3300_, v___x_3301_, v_range_3302_, v_b_3303_, v_i_3304_);
return v___x_3307_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__13___boxed(lean_object* v_a_3308_, lean_object* v_a_3309_, lean_object* v_a_3310_, lean_object* v_F_3311_, lean_object* v_P_3312_, lean_object* v___x_3313_, lean_object* v_n_3314_, lean_object* v___x_3315_, lean_object* v___x_3316_, lean_object* v_range_3317_, lean_object* v_b_3318_, lean_object* v_i_3319_, lean_object* v_hs_3320_, lean_object* v_hl_3321_){
_start:
{
lean_object* v_res_3322_; 
v_res_3322_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__13(v_a_3308_, v_a_3309_, v_a_3310_, v_F_3311_, v_P_3312_, v___x_3313_, v_n_3314_, v___x_3315_, v___x_3316_, v_range_3317_, v_b_3318_, v_i_3319_, v_hs_3320_, v_hl_3321_);
lean_dec_ref(v_range_3317_);
lean_dec_ref(v___x_3316_);
lean_dec_ref(v___x_3315_);
lean_dec(v_n_3314_);
lean_dec_ref(v___x_3313_);
lean_dec(v_P_3312_);
lean_dec_ref(v_F_3311_);
lean_dec(v_a_3310_);
lean_dec(v_a_3309_);
lean_dec(v_a_3308_);
return v_res_3322_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14(lean_object* v_a_3323_, lean_object* v_a_3324_, lean_object* v_F_3325_, lean_object* v_P_3326_, lean_object* v___x_3327_, lean_object* v_n_3328_, lean_object* v___x_3329_, lean_object* v___x_3330_, lean_object* v_range_3331_, lean_object* v_b_3332_, lean_object* v_i_3333_, lean_object* v_hs_3334_, lean_object* v_hl_3335_){
_start:
{
lean_object* v___x_3336_; 
v___x_3336_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14___redArg(v_a_3323_, v_a_3324_, v_F_3325_, v_P_3326_, v___x_3327_, v_n_3328_, v___x_3329_, v___x_3330_, v_range_3331_, v_b_3332_, v_i_3333_);
return v___x_3336_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14___boxed(lean_object* v_a_3337_, lean_object* v_a_3338_, lean_object* v_F_3339_, lean_object* v_P_3340_, lean_object* v___x_3341_, lean_object* v_n_3342_, lean_object* v___x_3343_, lean_object* v___x_3344_, lean_object* v_range_3345_, lean_object* v_b_3346_, lean_object* v_i_3347_, lean_object* v_hs_3348_, lean_object* v_hl_3349_){
_start:
{
lean_object* v_res_3350_; 
v_res_3350_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14(v_a_3337_, v_a_3338_, v_F_3339_, v_P_3340_, v___x_3341_, v_n_3342_, v___x_3343_, v___x_3344_, v_range_3345_, v_b_3346_, v_i_3347_, v_hs_3348_, v_hl_3349_);
lean_dec(v_i_3347_);
lean_dec_ref(v_range_3345_);
lean_dec_ref(v___x_3344_);
lean_dec_ref(v___x_3343_);
lean_dec(v_n_3342_);
lean_dec_ref(v___x_3341_);
lean_dec(v_P_3340_);
lean_dec_ref(v_F_3339_);
lean_dec(v_a_3338_);
lean_dec(v_a_3337_);
return v_res_3350_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__15(lean_object* v_a_3351_, lean_object* v_F_3352_, lean_object* v_P_3353_, lean_object* v___x_3354_, lean_object* v_n_3355_, lean_object* v___x_3356_, lean_object* v___x_3357_, lean_object* v_range_3358_, lean_object* v_b_3359_, lean_object* v_i_3360_, lean_object* v_hs_3361_, lean_object* v_hl_3362_){
_start:
{
lean_object* v___x_3363_; 
v___x_3363_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__15___redArg(v_a_3351_, v_F_3352_, v_P_3353_, v___x_3354_, v_n_3355_, v___x_3356_, v___x_3357_, v_range_3358_, v_b_3359_, v_i_3360_);
return v___x_3363_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__15___boxed(lean_object* v_a_3364_, lean_object* v_F_3365_, lean_object* v_P_3366_, lean_object* v___x_3367_, lean_object* v_n_3368_, lean_object* v___x_3369_, lean_object* v___x_3370_, lean_object* v_range_3371_, lean_object* v_b_3372_, lean_object* v_i_3373_, lean_object* v_hs_3374_, lean_object* v_hl_3375_){
_start:
{
lean_object* v_res_3376_; 
v_res_3376_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__15(v_a_3364_, v_F_3365_, v_P_3366_, v___x_3367_, v_n_3368_, v___x_3369_, v___x_3370_, v_range_3371_, v_b_3372_, v_i_3373_, v_hs_3374_, v_hl_3375_);
lean_dec_ref(v_range_3371_);
lean_dec_ref(v___x_3370_);
lean_dec_ref(v___x_3369_);
lean_dec(v_n_3368_);
lean_dec_ref(v___x_3367_);
lean_dec(v_P_3366_);
lean_dec_ref(v_F_3365_);
lean_dec(v_a_3364_);
return v_res_3376_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__16(lean_object* v_ng_3377_, lean_object* v_F_3378_, lean_object* v_P_3379_, lean_object* v_n_3380_, lean_object* v___x_3381_, lean_object* v___x_3382_, lean_object* v_range_3383_, lean_object* v_b_3384_, lean_object* v_i_3385_, lean_object* v_hs_3386_, lean_object* v_hl_3387_){
_start:
{
lean_object* v___x_3388_; 
v___x_3388_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__16___redArg(v_ng_3377_, v_F_3378_, v_P_3379_, v_n_3380_, v___x_3381_, v___x_3382_, v_range_3383_, v_b_3384_, v_i_3385_);
return v___x_3388_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__16___boxed(lean_object* v_ng_3389_, lean_object* v_F_3390_, lean_object* v_P_3391_, lean_object* v_n_3392_, lean_object* v___x_3393_, lean_object* v___x_3394_, lean_object* v_range_3395_, lean_object* v_b_3396_, lean_object* v_i_3397_, lean_object* v_hs_3398_, lean_object* v_hl_3399_){
_start:
{
lean_object* v_res_3400_; 
v_res_3400_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__16(v_ng_3389_, v_F_3390_, v_P_3391_, v_n_3392_, v___x_3393_, v___x_3394_, v_range_3395_, v_b_3396_, v_i_3397_, v_hs_3398_, v_hl_3399_);
lean_dec_ref(v_range_3395_);
lean_dec_ref(v___x_3394_);
lean_dec_ref(v___x_3393_);
lean_dec(v_n_3392_);
lean_dec(v_P_3391_);
lean_dec_ref(v_F_3390_);
return v_res_3400_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__17(lean_object* v___x_3401_, lean_object* v___x_3402_, lean_object* v___x_3403_, lean_object* v_ng_3404_, lean_object* v_F_3405_, lean_object* v_P_3406_, lean_object* v_n_3407_, lean_object* v___x_3408_, lean_object* v___x_3409_, lean_object* v_range_3410_, lean_object* v_b_3411_, lean_object* v_i_3412_, lean_object* v_hs_3413_, lean_object* v_hl_3414_){
_start:
{
lean_object* v___x_3415_; 
v___x_3415_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__17___redArg(v___x_3401_, v___x_3402_, v___x_3403_, v_ng_3404_, v_F_3405_, v_P_3406_, v_n_3407_, v___x_3408_, v___x_3409_, v_range_3410_, v_b_3411_, v_i_3412_);
return v___x_3415_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__17___boxed(lean_object* v___x_3416_, lean_object* v___x_3417_, lean_object* v___x_3418_, lean_object* v_ng_3419_, lean_object* v_F_3420_, lean_object* v_P_3421_, lean_object* v_n_3422_, lean_object* v___x_3423_, lean_object* v___x_3424_, lean_object* v_range_3425_, lean_object* v_b_3426_, lean_object* v_i_3427_, lean_object* v_hs_3428_, lean_object* v_hl_3429_){
_start:
{
lean_object* v_res_3430_; 
v_res_3430_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__17(v___x_3416_, v___x_3417_, v___x_3418_, v_ng_3419_, v_F_3420_, v_P_3421_, v_n_3422_, v___x_3423_, v___x_3424_, v_range_3425_, v_b_3426_, v_i_3427_, v_hs_3428_, v_hl_3429_);
lean_dec_ref(v_range_3425_);
lean_dec_ref(v___x_3424_);
lean_dec_ref(v___x_3423_);
lean_dec(v_n_3422_);
lean_dec(v_P_3421_);
lean_dec_ref(v_F_3420_);
lean_dec_ref(v___x_3418_);
lean_dec_ref(v___x_3417_);
lean_dec_ref(v___x_3416_);
return v_res_3430_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6_spec__6(lean_object* v_00_u03b2_3431_, lean_object* v_a_3432_, lean_object* v_x_3433_){
_start:
{
lean_object* v___x_3434_; 
v___x_3434_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6_spec__6___redArg(v_a_3432_, v_x_3433_);
return v___x_3434_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6_spec__6___boxed(lean_object* v_00_u03b2_3435_, lean_object* v_a_3436_, lean_object* v_x_3437_){
_start:
{
lean_object* v_res_3438_; 
v_res_3438_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00G2Num_StripS_buildStruct_spec__6_spec__6(v_00_u03b2_3435_, v_a_3436_, v_x_3437_);
lean_dec(v_x_3437_);
lean_dec(v_a_3436_);
return v_res_3438_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__8(lean_object* v_00_u03b2_3439_, lean_object* v_a_3440_, lean_object* v_x_3441_){
_start:
{
uint8_t v___x_3442_; 
v___x_3442_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__8___redArg(v_a_3440_, v_x_3441_);
return v___x_3442_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__8___boxed(lean_object* v_00_u03b2_3443_, lean_object* v_a_3444_, lean_object* v_x_3445_){
_start:
{
uint8_t v_res_3446_; lean_object* v_r_3447_; 
v_res_3446_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__8(v_00_u03b2_3443_, v_a_3444_, v_x_3445_);
lean_dec(v_x_3445_);
lean_dec(v_a_3444_);
v_r_3447_ = lean_box(v_res_3446_);
return v_r_3447_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9(lean_object* v_00_u03b2_3448_, lean_object* v_data_3449_){
_start:
{
lean_object* v___x_3450_; 
v___x_3450_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9___redArg(v_data_3449_);
return v___x_3450_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__10(lean_object* v_00_u03b2_3451_, lean_object* v_a_3452_, lean_object* v_b_3453_, lean_object* v_x_3454_){
_start:
{
lean_object* v___x_3455_; 
v___x_3455_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__10___redArg(v_a_3452_, v_b_3453_, v_x_3454_);
return v___x_3455_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9_spec__13(lean_object* v_a_3456_, lean_object* v___x_3457_, lean_object* v___x_3458_, lean_object* v___x_3459_, lean_object* v_F_3460_, lean_object* v_P_3461_, lean_object* v___x_3462_, lean_object* v_ng_3463_, lean_object* v_n_3464_, lean_object* v___x_3465_, lean_object* v_range_3466_, lean_object* v_b_3467_, lean_object* v_i_3468_, lean_object* v_hs_3469_, lean_object* v_hl_3470_){
_start:
{
lean_object* v___x_3471_; 
v___x_3471_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9_spec__13___redArg(v_a_3456_, v___x_3457_, v___x_3458_, v___x_3459_, v_F_3460_, v_P_3461_, v___x_3462_, v_ng_3463_, v_n_3464_, v___x_3465_, v_range_3466_, v_b_3467_, v_i_3468_);
return v___x_3471_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9_spec__13___boxed(lean_object* v_a_3472_, lean_object* v___x_3473_, lean_object* v___x_3474_, lean_object* v___x_3475_, lean_object* v_F_3476_, lean_object* v_P_3477_, lean_object* v___x_3478_, lean_object* v_ng_3479_, lean_object* v_n_3480_, lean_object* v___x_3481_, lean_object* v_range_3482_, lean_object* v_b_3483_, lean_object* v_i_3484_, lean_object* v_hs_3485_, lean_object* v_hl_3486_){
_start:
{
lean_object* v_res_3487_; 
v_res_3487_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__9_spec__13(v_a_3472_, v___x_3473_, v___x_3474_, v___x_3475_, v_F_3476_, v_P_3477_, v___x_3478_, v_ng_3479_, v_n_3480_, v___x_3481_, v_range_3482_, v_b_3483_, v_i_3484_, v_hs_3485_, v_hl_3486_);
lean_dec_ref(v_range_3482_);
lean_dec_ref(v___x_3481_);
lean_dec(v_n_3480_);
lean_dec(v_ng_3479_);
lean_dec_ref(v___x_3478_);
lean_dec(v_P_3477_);
lean_dec_ref(v_F_3476_);
lean_dec(v___x_3475_);
lean_dec(v___x_3474_);
lean_dec(v___x_3473_);
lean_dec(v_a_3472_);
return v_res_3487_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12_spec__17(lean_object* v_a_3488_, lean_object* v_a_3489_, lean_object* v_a_3490_, lean_object* v_a_3491_, lean_object* v_F_3492_, lean_object* v_P_3493_, lean_object* v___x_3494_, lean_object* v_n_3495_, lean_object* v___x_3496_, lean_object* v_range_3497_, lean_object* v_b_3498_, lean_object* v_i_3499_, lean_object* v_hs_3500_, lean_object* v_hl_3501_){
_start:
{
lean_object* v___x_3502_; 
v___x_3502_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12_spec__17___redArg(v_a_3488_, v_a_3489_, v_a_3490_, v_a_3491_, v_F_3492_, v_P_3493_, v___x_3494_, v_n_3495_, v___x_3496_, v_range_3497_, v_b_3498_, v_i_3499_);
return v___x_3502_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12_spec__17___boxed(lean_object* v_a_3503_, lean_object* v_a_3504_, lean_object* v_a_3505_, lean_object* v_a_3506_, lean_object* v_F_3507_, lean_object* v_P_3508_, lean_object* v___x_3509_, lean_object* v_n_3510_, lean_object* v___x_3511_, lean_object* v_range_3512_, lean_object* v_b_3513_, lean_object* v_i_3514_, lean_object* v_hs_3515_, lean_object* v_hl_3516_){
_start:
{
lean_object* v_res_3517_; 
v_res_3517_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__12_spec__17(v_a_3503_, v_a_3504_, v_a_3505_, v_a_3506_, v_F_3507_, v_P_3508_, v___x_3509_, v_n_3510_, v___x_3511_, v_range_3512_, v_b_3513_, v_i_3514_, v_hs_3515_, v_hl_3516_);
lean_dec_ref(v_range_3512_);
lean_dec_ref(v___x_3511_);
lean_dec(v_n_3510_);
lean_dec_ref(v___x_3509_);
lean_dec(v_P_3508_);
lean_dec_ref(v_F_3507_);
lean_dec(v_a_3506_);
lean_dec(v_a_3505_);
lean_dec(v_a_3504_);
lean_dec(v_a_3503_);
return v_res_3517_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14_spec__20(lean_object* v_a_3518_, lean_object* v_a_3519_, lean_object* v_F_3520_, lean_object* v_P_3521_, lean_object* v___x_3522_, lean_object* v_n_3523_, lean_object* v___x_3524_, lean_object* v___x_3525_, lean_object* v_range_3526_, lean_object* v_b_3527_, lean_object* v_i_3528_, lean_object* v_hs_3529_, lean_object* v_hl_3530_){
_start:
{
lean_object* v___x_3531_; 
v___x_3531_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14_spec__20___redArg(v_a_3518_, v_a_3519_, v_F_3520_, v_P_3521_, v___x_3522_, v_n_3523_, v___x_3524_, v___x_3525_, v_range_3526_, v_b_3527_, v_i_3528_);
return v___x_3531_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14_spec__20___boxed(lean_object* v_a_3532_, lean_object* v_a_3533_, lean_object* v_F_3534_, lean_object* v_P_3535_, lean_object* v___x_3536_, lean_object* v_n_3537_, lean_object* v___x_3538_, lean_object* v___x_3539_, lean_object* v_range_3540_, lean_object* v_b_3541_, lean_object* v_i_3542_, lean_object* v_hs_3543_, lean_object* v_hl_3544_){
_start:
{
lean_object* v_res_3545_; 
v_res_3545_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_StripS_buildStruct_spec__14_spec__20(v_a_3532_, v_a_3533_, v_F_3534_, v_P_3535_, v___x_3536_, v_n_3537_, v___x_3538_, v___x_3539_, v_range_3540_, v_b_3541_, v_i_3542_, v_hs_3543_, v_hl_3544_);
lean_dec_ref(v_range_3540_);
lean_dec_ref(v___x_3539_);
lean_dec_ref(v___x_3538_);
lean_dec(v_n_3537_);
lean_dec_ref(v___x_3536_);
lean_dec(v_P_3535_);
lean_dec_ref(v_F_3534_);
lean_dec(v_a_3533_);
lean_dec(v_a_3532_);
return v_res_3545_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9_spec__10(lean_object* v_00_u03b2_3546_, lean_object* v_i_3547_, lean_object* v_source_3548_, lean_object* v_target_3549_){
_start:
{
lean_object* v___x_3550_; 
v___x_3550_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9_spec__10___redArg(v_i_3547_, v_source_3548_, v_target_3549_);
return v___x_3550_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9_spec__10_spec__21(lean_object* v_00_u03b2_3551_, lean_object* v_x_3552_, lean_object* v_x_3553_){
_start:
{
lean_object* v___x_3554_; 
v___x_3554_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00G2Num_StripS_buildStruct_spec__7_spec__9_spec__10_spec__21___redArg(v_x_3552_, v_x_3553_);
return v___x_3554_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Std_Data_HashMap(uint8_t builtin);
lean_object* initialize_G2Num_SixJCore(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_G2Num_StripStructN4(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize_runtime_module();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_G2Num_SixJCore(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
