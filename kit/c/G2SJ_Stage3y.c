// Lean compiler output
// Module: G2SJ.Stage3y
// Imports: public import Init public meta import Init public import G2Num.PilotSmallJ3c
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
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_G2Num_PilotS3c_TM_rangePos(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
extern lean_object* l_G2Num_PilotS3c_instInhabitedTM_default;
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
extern lean_object* l_G2Num_PilotS3c_SQ;
lean_object* lean_int_ediv(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_TM_mul(lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_sideOf(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_TM_add(lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_TM_lower(lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_TM_sub(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_SI_ofInt(lean_object*);
lean_object* l_G2Num_PilotS3c_TM_ofSI(lean_object*);
extern lean_object* l_G2Num_PilotS3c_instInhabitedCData_default;
lean_object* l_G2Num_PilotS3c_vnorm(lean_object*, lean_object*);
extern lean_object* l_Int_instInhabited;
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
extern lean_object* l_G2Num_PilotS3c_SI_one;
lean_object* l_G2Num_PilotS3c_SI_mul(lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_SI_div(lean_object*, lean_object*);
extern lean_object* l_G2Num_PilotS3c_instInhabitedVT_default;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_vsmul(lean_object*, lean_object*, lean_object*);
lean_object* l_List_range_x27TR_go(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_vdot(lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_TM_addball(lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_vtmv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_G2Num_PilotS3c_TM_rangeNZ(lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_TM_inv(lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_TM_mid(lean_object*);
extern lean_object* l_G2Num_PilotS3c_SI_zero;
lean_object* l_G2Num_PilotS3c_TM_upper(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
extern lean_object* l_G2Num_PilotS3c_instInhabitedSI_default;
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Array_range(lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
extern lean_object* l_G2Num_PilotS3c_instInhabitedDTM_default;
lean_object* l_G2Num_PilotS3c_SI_sqrt(lean_object*);
lean_object* l_G2Num_PilotS3c_vdm(lean_object*, lean_object*, lean_object*);
extern lean_object* l_G2Num_PilotS3c_SI_BIG;
lean_object* l_G2Num_PilotS3c_SI_smulN(lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_SI_divN(lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_SI_mag(lean_object*);
lean_object* l_G2Num_PilotS3c_expPt(lean_object*);
lean_object* l_G2Num_SixJ_gFacP(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* l_G2Num_StripS3v_buildStruct3V(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_unpackI(lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_besselTab(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_statesOf3(lean_object*);
lean_object* l_G2Num_PilotS3c_structOf3(lean_object*);
lean_object* l_G2Num_PilotS3c_mkCtx(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__1(lean_object*, size_t, size_t, lean_object*);
lean_object* l_G2Num_PilotS3c_Cfg_AE(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__8(lean_object*, size_t, size_t, lean_object*);
lean_object* l_G2Num_PilotS3c_buildPT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_G2Num_PilotS3c_buildBL(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_G2Num_PilotS3c_IVec_zero(lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_TM_midTM(lean_object*);
lean_object* l_G2Num_PilotS3c_VT_sub(lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_normUpQ(lean_object*);
lean_object* l_G2Num_PilotS3c_pointMinMax(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__9(lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__10(size_t, size_t, lean_object*);
lean_object* l_G2Num_PilotS3c_truncConstsOp3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_TM_smulN(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__19(lean_object*, size_t, size_t, lean_object*);
lean_object* l_G2Num_PilotS3c_VT_perm(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__50(lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00G2Num_PilotS3c_checkInterval_spec__52(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__20(lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__27(lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_PilotS3c_pointMinMax_spec__28(lean_object*, size_t, size_t, lean_object*);
lean_object* l_G2Num_SixJ_factTable(lean_object*);
lean_object* l_G2Num_PilotS3c_ivecOfSI(lean_object*);
lean_object* l_G2Num_PilotS3c_IVec_absMax(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__17(lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_PilotS3c_checkInterval_spec__18___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_PilotS3c_IVec_sub_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_PilotS3c_IVec_add_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__31(size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__32(size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__33(size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__34(size_t, size_t, lean_object*);
lean_object* l_G2Num_PilotS3c_SI_magI(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_G2Num_PilotS3c_TM_sqrt(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__42(lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_PilotS3c_checkInterval_spec__28___redArg(lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_PilotS3c_checkInterval_spec__69(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_pairsSI_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_pairsSI_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_pairsSI(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_pairsSI___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_G2Num_CertSJ3Y_setupS___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_setupS___closed__0;
static lean_once_cell_t l_G2Num_CertSJ3Y_setupS___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l_G2Num_CertSJ3Y_setupS___closed__1;
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_setupS(lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0;
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0(uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_setupOkR(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_setupOkR___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__7(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_frameS(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_frameOkR_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_frameOkR_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_frameOkR(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_frameOkR___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_pointS_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_pointS_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_pointS(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_pointS___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_sepfC(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_sepfC___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_gapsS_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_gapsS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_CertSJ3Y_gapsS_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_CertSJ3Y_gapsS_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_CertSJ3Y_gapsS_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_CertSJ3Y_gapsS_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_gapsS(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_gapsS___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_gapsOkR_spec__0(uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_gapsOkR_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_gapsOkR_spec__1(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_gapsOkR_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_gapsOkR(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_gapsOkR___boxed(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_truncS(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_schurS_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_schurS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_G2Num_CertSJ3Y_schurS___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_schurS___closed__0;
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_schurS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_schurS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_schurOk1R_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_schurOk1R_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_schurOk1R(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_schurOk1R___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_schurOk2R(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_schurOk2R___boxed(lean_object*);
static lean_once_cell_t l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__0;
static lean_once_cell_t l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__1;
static lean_once_cell_t l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__2;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_anglesS_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_anglesS_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__5(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_G2Num_CertSJ3Y_anglesS___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_anglesS___closed__0;
static lean_once_cell_t l_G2Num_CertSJ3Y_anglesS___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_anglesS___closed__1;
static lean_once_cell_t l_G2Num_CertSJ3Y_anglesS___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_G2Num_CertSJ3Y_anglesS___closed__2;
static lean_once_cell_t l_G2Num_CertSJ3Y_anglesS___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_G2Num_CertSJ3Y_anglesS___closed__3;
static lean_once_cell_t l_G2Num_CertSJ3Y_anglesS___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l_G2Num_CertSJ3Y_anglesS___closed__4;
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_anglesS(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_anglesS___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_angleOkR(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_angleOkR___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_boundS___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_boundS___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___closed__0;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_boundS_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_boundS_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_boundS(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_qpolyC(lean_object*, lean_object*);
static const lean_array_object l_G2Num_CertSJ3Y_kinds4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 246}, .m_size = 4, .m_capacity = 4, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l_G2Num_CertSJ3Y_kinds4___closed__0 = (const lean_object*)&l_G2Num_CertSJ3Y_kinds4___closed__0_value;
LEAN_EXPORT const lean_object* l_G2Num_CertSJ3Y_kinds4 = (const lean_object*)&l_G2Num_CertSJ3Y_kinds4___closed__0_value;
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_phi0S(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_phi0S___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_iterStep(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_iterStep___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_CertSJ3Y_iterS_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_CertSJ3Y_iterS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_G2Num_CertSJ3Y_iterS___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_iterS___closed__0;
static lean_once_cell_t l_G2Num_CertSJ3Y_iterS___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_iterS___closed__1;
static lean_once_cell_t l_G2Num_CertSJ3Y_iterS___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_iterS___closed__2;
static const lean_array_object l_G2Num_CertSJ3Y_iterS___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_G2Num_CertSJ3Y_iterS___closed__3 = (const lean_object*)&l_G2Num_CertSJ3Y_iterS___closed__3_value;
static lean_once_cell_t l_G2Num_CertSJ3Y_iterS___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_iterS___closed__4;
static lean_once_cell_t l_G2Num_CertSJ3Y_iterS___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_iterS___closed__5;
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_iterS(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_iterS___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00G2Num_CertSJ3Y_clsS_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00G2Num_CertSJ3Y_clsS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00G2Num_CertSJ3Y_clsS_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00G2Num_CertSJ3Y_clsS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_G2Num_CertSJ3Y_clsS___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_clsS___closed__0;
static const lean_array_object l_G2Num_CertSJ3Y_clsS___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_G2Num_CertSJ3Y_clsS___closed__1 = (const lean_object*)&l_G2Num_CertSJ3Y_clsS___closed__1_value;
static const lean_ctor_object l_G2Num_CertSJ3Y_clsS___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_G2Num_CertSJ3Y_clsS___closed__2 = (const lean_object*)&l_G2Num_CertSJ3Y_clsS___closed__2_value;
static const lean_ctor_object l_G2Num_CertSJ3Y_clsS___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_G2Num_CertSJ3Y_clsS___closed__3 = (const lean_object*)&l_G2Num_CertSJ3Y_clsS___closed__3_value;
static const lean_ctor_object l_G2Num_CertSJ3Y_clsS___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_G2Num_CertSJ3Y_clsS___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_G2Num_CertSJ3Y_clsS___closed__4 = (const lean_object*)&l_G2Num_CertSJ3Y_clsS___closed__4_value;
static const lean_ctor_object l_G2Num_CertSJ3Y_clsS___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_G2Num_CertSJ3Y_clsS___closed__2_value),((lean_object*)&l_G2Num_CertSJ3Y_clsS___closed__4_value)}};
static const lean_object* l_G2Num_CertSJ3Y_clsS___closed__5 = (const lean_object*)&l_G2Num_CertSJ3Y_clsS___closed__5_value;
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_clsS(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_clsS___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_G2Num_CertSJ3Y_sq2C___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_sq2C___closed__0;
static lean_once_cell_t l_G2Num_CertSJ3Y_sq2C___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_sq2C___closed__1;
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_sq2C;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_classDataS_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_classDataS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_classDataS_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_classDataS_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_classDataS_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_classDataS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_G2Num_CertSJ3Y_classDataS___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l_G2Num_CertSJ3Y_classDataS___closed__0;
static lean_once_cell_t l_G2Num_CertSJ3Y_classDataS___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_classDataS___closed__1;
static lean_once_cell_t l_G2Num_CertSJ3Y_classDataS___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_G2Num_CertSJ3Y_classDataS___closed__2;
static lean_once_cell_t l_G2Num_CertSJ3Y_classDataS___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_G2Num_CertSJ3Y_classDataS___closed__3;
static lean_once_cell_t l_G2Num_CertSJ3Y_classDataS___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l_G2Num_CertSJ3Y_classDataS___closed__4;
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_classDataS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_classDataS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_data0S_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_data0S_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_data0S(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_data0S___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_r21PS_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_r21PS_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_r21PS(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_r21PS___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_r21PS_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_r21PS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_geoG(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_geoG___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_classTruncS___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_classTruncS___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__3___closed__0 = (const lean_object*)&l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__3___closed__0_value;
static lean_once_cell_t l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__3___closed__1;
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_classTruncS_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_classTruncS_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_classTruncS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_classTruncS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_truncClassOkR(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_truncClassOkR___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_vertNormOkR(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_vertNormOkR___boxed(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_deepS(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_deepS___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_CertSJ3Y_deepFoldS_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_CertSJ3Y_deepFoldS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_G2Num_CertSJ3Y_deepFoldS___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_deepFoldS___closed__0;
static lean_once_cell_t l_G2Num_CertSJ3Y_deepFoldS___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_deepFoldS___closed__1;
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_deepFoldS(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_deepFoldS___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_dRyS(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_dRyS___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_dataFS_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_dataFS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_dataFS_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_dataFS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_dataFS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_dataFS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_G2Num_CertSJ3Y_sgnC___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_sgnC___closed__0;
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_sgnC(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_sgnC___boxed(lean_object*);
static const lean_ctor_object l_G2Num_CertSJ3Y_findCOf___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_G2Num_CertSJ3Y_findCOf___closed__0 = (const lean_object*)&l_G2Num_CertSJ3Y_findCOf___closed__0_value;
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_findCOf(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_findCOf___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_mLoopC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_mLoopC___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_pairS(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_pairS___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_pairLoopS_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_pairLoopS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_pairLoopS_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_pairLoopS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_G2Num_CertSJ3Y_pairLoopS___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_G2Num_CertSJ3Y_pairLoopS___closed__0 = (const lean_object*)&l_G2Num_CertSJ3Y_pairLoopS___closed__0_value;
static const lean_ctor_object l_G2Num_CertSJ3Y_pairLoopS___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_G2Num_CertSJ3Y_pairLoopS___closed__0_value)}};
static const lean_object* l_G2Num_CertSJ3Y_pairLoopS___closed__1 = (const lean_object*)&l_G2Num_CertSJ3Y_pairLoopS___closed__1_value;
static lean_once_cell_t l_G2Num_CertSJ3Y_pairLoopS___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_pairLoopS___closed__2;
static lean_once_cell_t l_G2Num_CertSJ3Y_pairLoopS___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_pairLoopS___closed__3;
static lean_once_cell_t l_G2Num_CertSJ3Y_pairLoopS___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_pairLoopS___closed__4;
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_pairLoopS(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_pairLoopS___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_signsOkS(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_signsOkS___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_devS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_devS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_c6StepS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_c6StepS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_CertSJ3Y_c6S_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_CertSJ3Y_c6S_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_CertSJ3Y_c6S_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_CertSJ3Y_c6S_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_c6S_spec__2(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_c6S_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_c6S(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_c6S___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_negcS_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_negcS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_negcS(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_negcS___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_parS(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_parS___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_parityOkS(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_parityOkS___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_verdictOf(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_verdictOf___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_pairsSI_spec__0(lean_object* v_a_1_, size_t v_sz_2_, size_t v_i_3_, lean_object* v_bs_4_){
_start:
{
uint8_t v___x_5_; 
v___x_5_ = lean_usize_dec_lt(v_i_3_, v_sz_2_);
if (v___x_5_ == 0)
{
return v_bs_4_;
}
else
{
lean_object* v___x_6_; lean_object* v_v_7_; lean_object* v___x_8_; lean_object* v_bs_x27_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; size_t v___x_17_; size_t v___x_18_; lean_object* v___x_19_; 
v___x_6_ = l_Int_instInhabited;
v_v_7_ = lean_array_uget(v_bs_4_, v_i_3_);
v___x_8_ = lean_unsigned_to_nat(0u);
v_bs_x27_9_ = lean_array_uset(v_bs_4_, v_i_3_, v___x_8_);
v___x_10_ = lean_unsigned_to_nat(2u);
v___x_11_ = lean_nat_mul(v___x_10_, v_v_7_);
lean_dec(v_v_7_);
v___x_12_ = lean_array_get_borrowed(v___x_6_, v_a_1_, v___x_11_);
v___x_13_ = lean_unsigned_to_nat(1u);
v___x_14_ = lean_nat_add(v___x_11_, v___x_13_);
lean_dec(v___x_11_);
v___x_15_ = lean_array_get_borrowed(v___x_6_, v_a_1_, v___x_14_);
lean_dec(v___x_14_);
lean_inc(v___x_15_);
lean_inc(v___x_12_);
v___x_16_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_16_, 0, v___x_12_);
lean_ctor_set(v___x_16_, 1, v___x_15_);
v___x_17_ = ((size_t)1ULL);
v___x_18_ = lean_usize_add(v_i_3_, v___x_17_);
v___x_19_ = lean_array_uset(v_bs_x27_9_, v_i_3_, v___x_16_);
v_i_3_ = v___x_18_;
v_bs_4_ = v___x_19_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_pairsSI_spec__0___boxed(lean_object* v_a_21_, lean_object* v_sz_22_, lean_object* v_i_23_, lean_object* v_bs_24_){
_start:
{
size_t v_sz_boxed_25_; size_t v_i_boxed_26_; lean_object* v_res_27_; 
v_sz_boxed_25_ = lean_unbox_usize(v_sz_22_);
lean_dec(v_sz_22_);
v_i_boxed_26_ = lean_unbox_usize(v_i_23_);
lean_dec(v_i_23_);
v_res_27_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_pairsSI_spec__0(v_a_21_, v_sz_boxed_25_, v_i_boxed_26_, v_bs_24_);
lean_dec_ref(v_a_21_);
return v_res_27_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_pairsSI(lean_object* v_d_28_){
_start:
{
lean_object* v_a_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; size_t v_sz_34_; size_t v___x_35_; lean_object* v___x_36_; 
v_a_29_ = l_G2Num_PilotS3c_unpackI(v_d_28_);
v___x_30_ = lean_array_get_size(v_a_29_);
v___x_31_ = lean_unsigned_to_nat(1u);
v___x_32_ = lean_nat_shiftr(v___x_30_, v___x_31_);
v___x_33_ = l_Array_range(v___x_32_);
v_sz_34_ = lean_array_size(v___x_33_);
v___x_35_ = ((size_t)0ULL);
v___x_36_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_pairsSI_spec__0(v_a_29_, v_sz_34_, v___x_35_, v___x_33_);
lean_dec_ref(v_a_29_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_pairsSI___boxed(lean_object* v_d_37_){
_start:
{
lean_object* v_res_38_; 
v_res_38_ = l_G2Num_CertSJ3Y_pairsSI(v_d_37_);
lean_dec_ref(v_d_37_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__1(lean_object* v___x_39_, lean_object* v_vA_40_, size_t v_sz_41_, size_t v_i_42_, lean_object* v_bs_43_){
_start:
{
uint8_t v___x_44_; 
v___x_44_ = lean_usize_dec_lt(v_i_42_, v_sz_41_);
if (v___x_44_ == 0)
{
return v_bs_43_;
}
else
{
lean_object* v_v_45_; lean_object* v___x_46_; lean_object* v_bs_x27_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; size_t v___x_53_; size_t v___x_54_; lean_object* v___x_55_; 
v_v_45_ = lean_array_uget(v_bs_43_, v_i_42_);
v___x_46_ = lean_unsigned_to_nat(0u);
v_bs_x27_47_ = lean_array_uset(v_bs_43_, v_i_42_, v___x_46_);
v___x_48_ = lean_nat_mul(v_v_45_, v___x_39_);
v___x_49_ = lean_unsigned_to_nat(1u);
v___x_50_ = lean_nat_add(v_v_45_, v___x_49_);
lean_dec(v_v_45_);
v___x_51_ = lean_nat_mul(v___x_50_, v___x_39_);
lean_dec(v___x_50_);
v___x_52_ = l_Array_extract___redArg(v_vA_40_, v___x_48_, v___x_51_);
v___x_53_ = ((size_t)1ULL);
v___x_54_ = lean_usize_add(v_i_42_, v___x_53_);
v___x_55_ = lean_array_uset(v_bs_x27_47_, v_i_42_, v___x_52_);
v_i_42_ = v___x_54_;
v_bs_43_ = v___x_55_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__1___boxed(lean_object* v___x_57_, lean_object* v_vA_58_, lean_object* v_sz_59_, lean_object* v_i_60_, lean_object* v_bs_61_){
_start:
{
size_t v_sz_boxed_62_; size_t v_i_boxed_63_; lean_object* v_res_64_; 
v_sz_boxed_62_ = lean_unbox_usize(v_sz_59_);
lean_dec(v_sz_59_);
v_i_boxed_63_ = lean_unbox_usize(v_i_60_);
lean_dec(v_i_60_);
v_res_64_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__1(v___x_57_, v_vA_58_, v_sz_boxed_62_, v_i_boxed_63_, v_bs_61_);
lean_dec_ref(v_vA_58_);
lean_dec(v___x_57_);
return v_res_64_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0___closed__0(void){
_start:
{
lean_object* v___x_65_; 
v___x_65_ = l_Array_instInhabited___redArg();
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0(lean_object* v___x_66_, size_t v_sz_67_, size_t v_i_68_, lean_object* v_bs_69_){
_start:
{
uint8_t v___x_70_; 
v___x_70_ = lean_usize_dec_lt(v_i_68_, v_sz_67_);
if (v___x_70_ == 0)
{
lean_dec(v___x_66_);
return v_bs_69_;
}
else
{
lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v_v_73_; lean_object* v___x_74_; lean_object* v_bs_x27_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; size_t v___x_85_; size_t v___x_86_; lean_object* v___x_87_; 
v___x_71_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0___closed__0);
v___x_72_ = lean_unsigned_to_nat(2u);
v_v_73_ = lean_array_uget(v_bs_69_, v_i_68_);
v___x_74_ = lean_unsigned_to_nat(0u);
v_bs_x27_75_ = lean_array_uset(v_bs_69_, v_i_68_, v___x_74_);
v___x_76_ = lean_array_get_borrowed(v___x_71_, v_v_73_, v___x_74_);
lean_inc_n(v___x_76_, 2);
v___x_77_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_77_, 0, v___x_76_);
lean_ctor_set(v___x_77_, 1, v___x_76_);
v___x_78_ = lean_unsigned_to_nat(1u);
v___x_79_ = lean_array_get_borrowed(v___x_71_, v_v_73_, v___x_78_);
lean_inc_n(v___x_79_, 2);
v___x_80_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_80_, 0, v___x_79_);
lean_ctor_set(v___x_80_, 1, v___x_79_);
v___x_81_ = lean_array_get(v___x_71_, v_v_73_, v___x_72_);
lean_dec(v_v_73_);
lean_inc(v___x_81_);
v___x_82_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_82_, 0, v___x_81_);
lean_ctor_set(v___x_82_, 1, v___x_81_);
lean_inc(v___x_66_);
v___x_83_ = l_G2Num_PilotS3c_IVec_zero(v___x_66_);
v___x_84_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_84_, 0, v___x_77_);
lean_ctor_set(v___x_84_, 1, v___x_80_);
lean_ctor_set(v___x_84_, 2, v___x_82_);
lean_ctor_set(v___x_84_, 3, v___x_83_);
v___x_85_ = ((size_t)1ULL);
v___x_86_ = lean_usize_add(v_i_68_, v___x_85_);
v___x_87_ = lean_array_uset(v_bs_x27_75_, v_i_68_, v___x_84_);
v_i_68_ = v___x_86_;
v_bs_69_ = v___x_87_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0___boxed(lean_object* v___x_89_, lean_object* v_sz_90_, lean_object* v_i_91_, lean_object* v_bs_92_){
_start:
{
size_t v_sz_boxed_93_; size_t v_i_boxed_94_; lean_object* v_res_95_; 
v_sz_boxed_93_ = lean_unbox_usize(v_sz_90_);
lean_dec(v_sz_90_);
v_i_boxed_94_ = lean_unbox_usize(v_i_91_);
lean_dec(v_i_91_);
v_res_95_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0(v___x_89_, v_sz_boxed_93_, v_i_boxed_94_, v_bs_92_);
return v_res_95_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_setupS___closed__0(void){
_start:
{
lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_96_ = lean_unsigned_to_nat(4u);
v___x_97_ = l_Array_range(v___x_96_);
return v___x_97_;
}
}
static size_t _init_l_G2Num_CertSJ3Y_setupS___closed__1(void){
_start:
{
lean_object* v___x_98_; size_t v_sz_99_; 
v___x_98_ = lean_obj_once(&l_G2Num_CertSJ3Y_setupS___closed__0, &l_G2Num_CertSJ3Y_setupS___closed__0_once, _init_l_G2Num_CertSJ3Y_setupS___closed__0);
v_sz_99_ = lean_array_size(v___x_98_);
return v_sz_99_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_setupS(lean_object* v_iv_100_){
_start:
{
lean_object* v_model_101_; lean_object* v_L_102_; lean_object* v_II_103_; lean_object* v_j0Num_104_; lean_object* v_j0Exp_105_; lean_object* v_hNum_106_; lean_object* v_hExp_107_; lean_object* v_kapQ_108_; lean_object* v_cwQ_109_; lean_object* v_kbQ_110_; lean_object* v_iLo_111_; lean_object* v_iHi_112_; lean_object* v_iMid_113_; lean_object* v_frames_114_; lean_object* v_m_115_; lean_object* v_vecs_116_; lean_object* v_lamv_117_; lean_object* v___x_118_; lean_object* v_SL_119_; lean_object* v_nS_120_; lean_object* v_nH_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v_J0_128_; lean_object* v_kap_129_; lean_object* v_cw_130_; lean_object* v_Imid_131_; lean_object* v_B0_132_; lean_object* v_k_133_; lean_object* v_W_134_; lean_object* v_r_135_; lean_object* v_r1_136_; lean_object* v_r2_137_; lean_object* v_r3_138_; lean_object* v_st_139_; lean_object* v_cf_140_; lean_object* v_S_141_; lean_object* v___x_142_; uint8_t v_swp_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v_hq_148_; lean_object* v_c_149_; lean_object* v_Ilo_150_; lean_object* v_Ihi_151_; size_t v_sz_152_; size_t v___x_153_; lean_object* v___x_154_; lean_object* v_B0s_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v_BI_159_; lean_object* v_Ja_160_; lean_object* v_fr_161_; lean_object* v___x_162_; size_t v_sz_163_; lean_object* v_V_164_; lean_object* v_vA_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; size_t v_sz_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; size_t v_sz_175_; lean_object* v___x_176_; lean_object* v___x_177_; size_t v_sz_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v_model_101_ = lean_ctor_get(v_iv_100_, 1);
lean_inc(v_model_101_);
v_L_102_ = lean_ctor_get(v_iv_100_, 2);
lean_inc_n(v_L_102_, 2);
v_II_103_ = lean_ctor_get(v_iv_100_, 3);
lean_inc(v_II_103_);
v_j0Num_104_ = lean_ctor_get(v_iv_100_, 4);
lean_inc(v_j0Num_104_);
v_j0Exp_105_ = lean_ctor_get(v_iv_100_, 5);
lean_inc(v_j0Exp_105_);
v_hNum_106_ = lean_ctor_get(v_iv_100_, 6);
lean_inc(v_hNum_106_);
v_hExp_107_ = lean_ctor_get(v_iv_100_, 7);
lean_inc(v_hExp_107_);
v_kapQ_108_ = lean_ctor_get(v_iv_100_, 8);
lean_inc_n(v_kapQ_108_, 2);
v_cwQ_109_ = lean_ctor_get(v_iv_100_, 10);
lean_inc_n(v_cwQ_109_, 2);
v_kbQ_110_ = lean_ctor_get(v_iv_100_, 11);
lean_inc_n(v_kbQ_110_, 2);
v_iLo_111_ = lean_ctor_get(v_iv_100_, 12);
lean_inc_ref(v_iLo_111_);
v_iHi_112_ = lean_ctor_get(v_iv_100_, 13);
lean_inc_ref(v_iHi_112_);
v_iMid_113_ = lean_ctor_get(v_iv_100_, 14);
lean_inc_ref(v_iMid_113_);
v_frames_114_ = lean_ctor_get(v_iv_100_, 15);
lean_inc_ref(v_frames_114_);
v_m_115_ = lean_ctor_get(v_iv_100_, 16);
lean_inc(v_m_115_);
v_vecs_116_ = lean_ctor_get(v_iv_100_, 17);
lean_inc_ref(v_vecs_116_);
v_lamv_117_ = lean_ctor_get(v_iv_100_, 18);
lean_inc_ref(v_lamv_117_);
lean_dec_ref(v_iv_100_);
v___x_118_ = lean_unsigned_to_nat(128u);
v_SL_119_ = l_G2Num_StripS3v_buildStruct3V(v_L_102_, v_L_102_, v___x_118_);
v_nS_120_ = lean_ctor_get(v_SL_119_, 1);
lean_inc_n(v_nS_120_, 3);
v_nH_121_ = lean_ctor_get(v_SL_119_, 2);
lean_inc(v_nH_121_);
v___x_122_ = lean_nat_to_int(v_j0Num_104_);
v___x_123_ = lean_unsigned_to_nat(2u);
v___x_124_ = lean_unsigned_to_nat(512u);
v___x_125_ = lean_nat_sub(v___x_124_, v_j0Exp_105_);
lean_dec(v_j0Exp_105_);
v___x_126_ = lean_nat_pow(v___x_123_, v___x_125_);
lean_dec(v___x_125_);
v___x_127_ = lean_nat_to_int(v___x_126_);
v_J0_128_ = lean_int_mul(v___x_122_, v___x_127_);
lean_dec(v___x_127_);
lean_dec(v___x_122_);
v_kap_129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_kap_129_, 0, v_kapQ_108_);
lean_ctor_set(v_kap_129_, 1, v_kapQ_108_);
v_cw_130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_cw_130_, 0, v_cwQ_109_);
lean_ctor_set(v_cw_130_, 1, v_cwQ_109_);
v_Imid_131_ = l_G2Num_CertSJ3Y_pairsSI(v_iMid_113_);
lean_dec_ref(v_iMid_113_);
lean_inc_n(v_J0_128_, 2);
v_B0_132_ = l_G2Num_PilotS3c_besselTab(v_model_101_, v_J0_128_, v_J0_128_, v_Imid_131_, v_Imid_131_, v_L_102_);
v_k_133_ = lean_ctor_get(v_B0_132_, 0);
lean_inc_ref(v_k_133_);
v_W_134_ = lean_ctor_get(v_B0_132_, 1);
lean_inc_ref(v_W_134_);
v_r_135_ = lean_ctor_get(v_B0_132_, 2);
lean_inc_ref(v_r_135_);
v_r1_136_ = lean_ctor_get(v_B0_132_, 3);
lean_inc_ref(v_r1_136_);
v_r2_137_ = lean_ctor_get(v_B0_132_, 4);
lean_inc_ref(v_r2_137_);
v_r3_138_ = lean_ctor_get(v_B0_132_, 5);
lean_inc_ref(v_r3_138_);
v_st_139_ = l_G2Num_PilotS3c_statesOf3(v_SL_119_);
v_cf_140_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_cf_140_, 0, v_L_102_);
lean_ctor_set(v_cf_140_, 1, v_nS_120_);
lean_ctor_set(v_cf_140_, 2, v_nH_121_);
lean_inc_ref(v_SL_119_);
v_S_141_ = l_G2Num_PilotS3c_structOf3(v_SL_119_);
v___x_142_ = lean_unsigned_to_nat(3u);
v_swp_143_ = lean_nat_dec_eq(v_model_101_, v___x_142_);
v___x_144_ = lean_nat_to_int(v_hNum_106_);
v___x_145_ = lean_nat_sub(v___x_124_, v_hExp_107_);
lean_dec(v_hExp_107_);
v___x_146_ = lean_nat_pow(v___x_123_, v___x_145_);
lean_dec(v___x_145_);
v___x_147_ = lean_nat_to_int(v___x_146_);
v_hq_148_ = lean_int_mul(v___x_144_, v___x_147_);
lean_dec(v___x_147_);
lean_dec(v___x_144_);
lean_inc(v_hq_148_);
v_c_149_ = l_G2Num_PilotS3c_mkCtx(v_hq_148_);
v_Ilo_150_ = l_G2Num_CertSJ3Y_pairsSI(v_iLo_111_);
lean_dec_ref(v_iLo_111_);
v_Ihi_151_ = l_G2Num_CertSJ3Y_pairsSI(v_iHi_112_);
lean_dec_ref(v_iHi_112_);
v_sz_152_ = lean_array_size(v_W_134_);
v___x_153_ = ((size_t)0ULL);
lean_inc_ref(v_cw_130_);
v___x_154_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__1(v_cw_130_, v_sz_152_, v___x_153_, v_W_134_);
v_B0s_155_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_B0s_155_, 0, v_k_133_);
lean_ctor_set(v_B0s_155_, 1, v___x_154_);
lean_ctor_set(v_B0s_155_, 2, v_r_135_);
lean_ctor_set(v_B0s_155_, 3, v_r1_136_);
lean_ctor_set(v_B0s_155_, 4, v_r2_137_);
lean_ctor_set(v_B0s_155_, 5, v_r3_138_);
v___x_156_ = lean_int_sub(v_J0_128_, v_hq_148_);
v___x_157_ = lean_int_add(v_J0_128_, v_hq_148_);
v___x_158_ = l_G2Num_PilotS3c_Cfg_AE(v_cf_140_);
lean_inc_n(v___x_157_, 2);
lean_inc_n(v___x_156_, 2);
v_BI_159_ = l_G2Num_PilotS3c_besselTab(v_model_101_, v___x_156_, v___x_157_, v_Ilo_150_, v_Ihi_151_, v___x_158_);
v_Ja_160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_Ja_160_, 0, v___x_157_);
lean_ctor_set(v_Ja_160_, 1, v___x_157_);
v_fr_161_ = l_G2Num_PilotS3c_unpackI(v_frames_114_);
lean_dec_ref(v_frames_114_);
v___x_162_ = lean_obj_once(&l_G2Num_CertSJ3Y_setupS___closed__0, &l_G2Num_CertSJ3Y_setupS___closed__0_once, _init_l_G2Num_CertSJ3Y_setupS___closed__0);
v_sz_163_ = lean_usize_once(&l_G2Num_CertSJ3Y_setupS___closed__1, &l_G2Num_CertSJ3Y_setupS___closed__1_once, _init_l_G2Num_CertSJ3Y_setupS___closed__1);
v_V_164_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__3(v_nS_120_, v_fr_161_, v_sz_163_, v___x_153_, v___x_162_);
lean_dec_ref(v_fr_161_);
v_vA_165_ = l_G2Num_PilotS3c_unpackI(v_vecs_116_);
lean_dec_ref(v_vecs_116_);
v___x_166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_166_, 0, v_kbQ_110_);
lean_ctor_set(v___x_166_, 1, v_kbQ_110_);
v___x_167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_167_, 0, v___x_156_);
lean_ctor_set(v___x_167_, 1, v___x_156_);
v___x_168_ = lean_nat_add(v___x_158_, v___x_123_);
lean_dec(v___x_158_);
v___x_169_ = l_Array_range(v___x_168_);
v_sz_170_ = lean_array_size(v___x_169_);
v___x_171_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__8(v_Ihi_151_, v_sz_170_, v___x_153_, v___x_169_);
v___x_172_ = l_G2Num_PilotS3c_SI_one;
lean_inc_ref_n(v_kap_129_, 2);
v___x_173_ = l_G2Num_PilotS3c_buildPT(v_cf_140_, v_S_141_, v_st_139_, v_B0s_155_, v_kap_129_, v___x_172_, v_swp_143_);
v___x_174_ = l_G2Num_PilotS3c_buildBL(v_cf_140_, v_S_141_, v_st_139_, v_c_149_, v_B0s_155_, v_BI_159_, v_kap_129_, v___x_172_, v_swp_143_);
lean_dec_ref_known(v_B0s_155_, 6);
v_sz_175_ = lean_array_size(v_V_164_);
lean_inc_ref(v_V_164_);
v___x_176_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0(v_nS_120_, v_sz_175_, v___x_153_, v_V_164_);
v___x_177_ = l_Array_range(v_m_115_);
v_sz_178_ = lean_array_size(v___x_177_);
v___x_179_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__1(v_nS_120_, v_vA_165_, v_sz_178_, v___x_153_, v___x_177_);
lean_dec_ref(v_vA_165_);
lean_dec(v_nS_120_);
v___x_180_ = l_G2Num_PilotS3c_unpackI(v_lamv_117_);
lean_dec_ref(v_lamv_117_);
v___x_181_ = lean_alloc_ctor(0, 26, 0);
lean_ctor_set(v___x_181_, 0, v_SL_119_);
lean_ctor_set(v___x_181_, 1, v_cf_140_);
lean_ctor_set(v___x_181_, 2, v_st_139_);
lean_ctor_set(v___x_181_, 3, v_S_141_);
lean_ctor_set(v___x_181_, 4, v_c_149_);
lean_ctor_set(v___x_181_, 5, v_J0_128_);
lean_ctor_set(v___x_181_, 6, v_hq_148_);
lean_ctor_set(v___x_181_, 7, v_kap_129_);
lean_ctor_set(v___x_181_, 8, v_cw_130_);
lean_ctor_set(v___x_181_, 9, v___x_166_);
lean_ctor_set(v___x_181_, 10, v_Ilo_150_);
lean_ctor_set(v___x_181_, 11, v_Ihi_151_);
lean_ctor_set(v___x_181_, 12, v_Imid_131_);
lean_ctor_set(v___x_181_, 13, v_B0_132_);
lean_ctor_set(v___x_181_, 14, v_BI_159_);
lean_ctor_set(v___x_181_, 15, v_Ja_160_);
lean_ctor_set(v___x_181_, 16, v___x_167_);
lean_ctor_set(v___x_181_, 17, v___x_171_);
lean_ctor_set(v___x_181_, 18, v___x_173_);
lean_ctor_set(v___x_181_, 19, v___x_174_);
lean_ctor_set(v___x_181_, 20, v_V_164_);
lean_ctor_set(v___x_181_, 21, v___x_176_);
lean_ctor_set(v___x_181_, 22, v___x_179_);
lean_ctor_set(v___x_181_, 23, v___x_180_);
lean_ctor_set(v___x_181_, 24, v_II_103_);
lean_ctor_set(v___x_181_, 25, v_model_101_);
return v___x_181_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0(void){
_start:
{
lean_object* v___x_182_; lean_object* v___x_183_; 
v___x_182_ = lean_unsigned_to_nat(0u);
v___x_183_ = lean_nat_to_int(v___x_182_);
return v___x_183_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0(uint8_t v___y_184_, lean_object* v_as_185_, size_t v_i_186_, size_t v_stop_187_){
_start:
{
uint8_t v___x_192_; 
v___x_192_ = lean_usize_dec_eq(v_i_186_, v_stop_187_);
if (v___x_192_ == 0)
{
lean_object* v___x_193_; lean_object* v_lo_194_; lean_object* v___x_195_; uint8_t v___x_196_; 
v___x_193_ = lean_array_uget_borrowed(v_as_185_, v_i_186_);
v_lo_194_ = lean_ctor_get(v___x_193_, 0);
v___x_195_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_196_ = lean_int_dec_lt(v___x_195_, v_lo_194_);
if (v___x_196_ == 0)
{
if (v___y_184_ == 0)
{
goto v___jp_188_;
}
else
{
return v___y_184_;
}
}
else
{
goto v___jp_188_;
}
}
else
{
uint8_t v___x_197_; 
v___x_197_ = 0;
return v___x_197_;
}
v___jp_188_:
{
size_t v___x_189_; size_t v___x_190_; 
v___x_189_ = ((size_t)1ULL);
v___x_190_ = lean_usize_add(v_i_186_, v___x_189_);
v_i_186_ = v___x_190_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___boxed(lean_object* v___y_198_, lean_object* v_as_199_, lean_object* v_i_200_, lean_object* v_stop_201_){
_start:
{
uint8_t v___y_1441__boxed_202_; size_t v_i_boxed_203_; size_t v_stop_boxed_204_; uint8_t v_res_205_; lean_object* v_r_206_; 
v___y_1441__boxed_202_ = lean_unbox(v___y_198_);
v_i_boxed_203_ = lean_unbox_usize(v_i_200_);
lean_dec(v_i_200_);
v_stop_boxed_204_ = lean_unbox_usize(v_stop_201_);
lean_dec(v_stop_201_);
v_res_205_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0(v___y_1441__boxed_202_, v_as_199_, v_i_boxed_203_, v_stop_boxed_204_);
lean_dec_ref(v_as_199_);
v_r_206_ = lean_box(v_res_205_);
return v_r_206_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__1(lean_object* v___x_207_, lean_object* v___x_208_, lean_object* v_as_209_, size_t v_i_210_, size_t v_stop_211_){
_start:
{
uint8_t v___x_216_; 
v___x_216_ = lean_usize_dec_eq(v_i_210_, v_stop_211_);
if (v___x_216_ == 0)
{
lean_object* v___x_217_; lean_object* v_lo_218_; lean_object* v___x_219_; uint8_t v___x_220_; 
v___x_217_ = lean_array_uget_borrowed(v_as_209_, v_i_210_);
v_lo_218_ = lean_ctor_get(v___x_217_, 0);
v___x_219_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_220_ = lean_int_dec_lt(v___x_219_, v_lo_218_);
if (v___x_220_ == 0)
{
uint8_t v___x_221_; 
v___x_221_ = lean_nat_dec_eq(v___x_207_, v___x_208_);
if (v___x_221_ == 0)
{
goto v___jp_212_;
}
else
{
return v___x_221_;
}
}
else
{
goto v___jp_212_;
}
}
else
{
uint8_t v___x_222_; 
v___x_222_ = 0;
return v___x_222_;
}
v___jp_212_:
{
size_t v___x_213_; size_t v___x_214_; 
v___x_213_ = ((size_t)1ULL);
v___x_214_ = lean_usize_add(v_i_210_, v___x_213_);
v_i_210_ = v___x_214_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__1___boxed(lean_object* v___x_223_, lean_object* v___x_224_, lean_object* v_as_225_, lean_object* v_i_226_, lean_object* v_stop_227_){
_start:
{
size_t v_i_boxed_228_; size_t v_stop_boxed_229_; uint8_t v_res_230_; lean_object* v_r_231_; 
v_i_boxed_228_ = lean_unbox_usize(v_i_226_);
lean_dec(v_i_226_);
v_stop_boxed_229_ = lean_unbox_usize(v_stop_227_);
lean_dec(v_stop_227_);
v_res_230_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__1(v___x_223_, v___x_224_, v_as_225_, v_i_boxed_228_, v_stop_boxed_229_);
lean_dec_ref(v_as_225_);
lean_dec(v___x_224_);
lean_dec(v___x_223_);
v_r_231_ = lean_box(v_res_230_);
return v_r_231_;
}
}
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_setupOkR(lean_object* v_iv_232_, lean_object* v_r_233_){
_start:
{
lean_object* v_model_234_; lean_object* v_II_235_; lean_object* v_j0Exp_236_; lean_object* v_hExp_237_; lean_object* v_frames_238_; lean_object* v___x_239_; uint8_t v___x_240_; 
v_model_234_ = lean_ctor_get(v_iv_232_, 1);
v_II_235_ = lean_ctor_get(v_iv_232_, 3);
v_j0Exp_236_ = lean_ctor_get(v_iv_232_, 5);
v_hExp_237_ = lean_ctor_get(v_iv_232_, 7);
v_frames_238_ = lean_ctor_get(v_iv_232_, 15);
v___x_239_ = lean_unsigned_to_nat(3u);
v___x_240_ = lean_nat_dec_eq(v_model_234_, v___x_239_);
if (v___x_240_ == 0)
{
return v___x_240_;
}
else
{
lean_object* v___x_241_; uint8_t v___x_242_; 
v___x_241_ = lean_unsigned_to_nat(1u);
v___x_242_ = lean_nat_dec_le(v___x_241_, v_II_235_);
if (v___x_242_ == 0)
{
return v___x_242_;
}
else
{
lean_object* v_cf_243_; lean_object* v_J0_244_; lean_object* v_hq_245_; lean_object* v_Ilo_246_; lean_object* v_Ihi_247_; lean_object* v_Imid_248_; uint8_t v___y_254_; uint8_t v___y_263_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; uint8_t v___x_274_; 
v_cf_243_ = lean_ctor_get(v_r_233_, 1);
v_J0_244_ = lean_ctor_get(v_r_233_, 5);
v_hq_245_ = lean_ctor_get(v_r_233_, 6);
v_Ilo_246_ = lean_ctor_get(v_r_233_, 10);
v_Ihi_247_ = lean_ctor_get(v_r_233_, 11);
v_Imid_248_ = lean_ctor_get(v_r_233_, 12);
v___x_271_ = l_G2Num_PilotS3c_Cfg_AE(v_cf_243_);
v___x_272_ = lean_nat_add(v___x_271_, v___x_239_);
lean_dec(v___x_271_);
v___x_273_ = lean_array_get_size(v_Ilo_246_);
v___x_274_ = lean_nat_dec_le(v___x_272_, v___x_273_);
if (v___x_274_ == 0)
{
lean_dec(v___x_272_);
return v___x_274_;
}
else
{
lean_object* v___x_275_; uint8_t v___x_276_; 
v___x_275_ = lean_array_get_size(v_Ihi_247_);
v___x_276_ = lean_nat_dec_le(v___x_272_, v___x_275_);
lean_dec(v___x_272_);
if (v___x_276_ == 0)
{
return v___x_276_;
}
else
{
lean_object* v_L_277_; lean_object* v_nS_278_; lean_object* v___x_279_; lean_object* v___x_280_; uint8_t v___x_281_; 
v_L_277_ = lean_ctor_get(v_cf_243_, 0);
v_nS_278_ = lean_ctor_get(v_cf_243_, 1);
v___x_279_ = lean_nat_add(v_L_277_, v___x_239_);
v___x_280_ = lean_array_get_size(v_Imid_248_);
v___x_281_ = lean_nat_dec_le(v___x_279_, v___x_280_);
lean_dec(v___x_279_);
if (v___x_281_ == 0)
{
return v___x_281_;
}
else
{
lean_object* v___x_282_; uint8_t v___x_283_; 
v___x_282_ = lean_unsigned_to_nat(512u);
v___x_283_ = lean_nat_dec_le(v_j0Exp_236_, v___x_282_);
if (v___x_283_ == 0)
{
return v___x_283_;
}
else
{
uint8_t v___x_284_; 
v___x_284_ = lean_nat_dec_le(v_hExp_237_, v___x_282_);
if (v___x_284_ == 0)
{
return v___x_284_;
}
else
{
lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; uint8_t v___x_289_; 
v___x_285_ = l_G2Num_PilotS3c_unpackI(v_frames_238_);
v___x_286_ = lean_array_get_size(v___x_285_);
lean_dec_ref(v___x_285_);
v___x_287_ = lean_unsigned_to_nat(12u);
v___x_288_ = lean_nat_mul(v___x_287_, v_nS_278_);
v___x_289_ = lean_nat_dec_eq(v___x_286_, v___x_288_);
if (v___x_289_ == 0)
{
lean_dec(v___x_288_);
return v___x_289_;
}
else
{
lean_object* v___x_290_; uint8_t v___x_291_; 
v___x_290_ = lean_unsigned_to_nat(0u);
v___x_291_ = lean_nat_dec_lt(v___x_290_, v___x_273_);
if (v___x_291_ == 0)
{
lean_dec(v___x_288_);
v___y_263_ = v___x_289_;
goto v___jp_262_;
}
else
{
if (v___x_291_ == 0)
{
lean_dec(v___x_288_);
v___y_263_ = v___x_289_;
goto v___jp_262_;
}
else
{
size_t v___x_292_; size_t v___x_293_; uint8_t v___x_294_; 
v___x_292_ = ((size_t)0ULL);
v___x_293_ = lean_usize_of_nat(v___x_273_);
v___x_294_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__1(v___x_286_, v___x_288_, v_Ilo_246_, v___x_292_, v___x_293_);
lean_dec(v___x_288_);
if (v___x_294_ == 0)
{
v___y_263_ = v___x_291_;
goto v___jp_262_;
}
else
{
uint8_t v___x_295_; 
v___x_295_ = 0;
return v___x_295_;
}
}
}
}
}
}
}
}
}
v___jp_249_:
{
lean_object* v___x_250_; lean_object* v___x_251_; uint8_t v___x_252_; 
v___x_250_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_251_ = lean_int_sub(v_J0_244_, v_hq_245_);
v___x_252_ = lean_int_dec_lt(v___x_250_, v___x_251_);
lean_dec(v___x_251_);
return v___x_252_;
}
v___jp_253_:
{
lean_object* v___x_255_; lean_object* v___x_256_; uint8_t v___x_257_; 
v___x_255_ = lean_unsigned_to_nat(0u);
v___x_256_ = lean_array_get_size(v_Imid_248_);
v___x_257_ = lean_nat_dec_lt(v___x_255_, v___x_256_);
if (v___x_257_ == 0)
{
goto v___jp_249_;
}
else
{
if (v___x_257_ == 0)
{
goto v___jp_249_;
}
else
{
size_t v___x_258_; size_t v___x_259_; uint8_t v___x_260_; 
v___x_258_ = ((size_t)0ULL);
v___x_259_ = lean_usize_of_nat(v___x_256_);
v___x_260_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0(v___y_254_, v_Imid_248_, v___x_258_, v___x_259_);
if (v___x_260_ == 0)
{
goto v___jp_249_;
}
else
{
uint8_t v___x_261_; 
v___x_261_ = 0;
return v___x_261_;
}
}
}
}
v___jp_262_:
{
lean_object* v___x_264_; lean_object* v___x_265_; uint8_t v___x_266_; 
v___x_264_ = lean_unsigned_to_nat(0u);
v___x_265_ = lean_array_get_size(v_Ihi_247_);
v___x_266_ = lean_nat_dec_lt(v___x_264_, v___x_265_);
if (v___x_266_ == 0)
{
v___y_254_ = v___y_263_;
goto v___jp_253_;
}
else
{
if (v___x_266_ == 0)
{
v___y_254_ = v___y_263_;
goto v___jp_253_;
}
else
{
size_t v___x_267_; size_t v___x_268_; uint8_t v___x_269_; 
v___x_267_ = ((size_t)0ULL);
v___x_268_ = lean_usize_of_nat(v___x_265_);
v___x_269_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0(v___y_263_, v_Ihi_247_, v___x_267_, v___x_268_);
if (v___x_269_ == 0)
{
v___y_254_ = v___x_266_;
goto v___jp_253_;
}
else
{
uint8_t v___x_270_; 
v___x_270_ = 0;
return v___x_270_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_setupOkR___boxed(lean_object* v_iv_296_, lean_object* v_r_297_){
_start:
{
uint8_t v_res_298_; lean_object* v_r_299_; 
v_res_298_ = l_G2Num_CertSJ3Y_setupOkR(v_iv_296_, v_r_297_);
lean_dec_ref(v_r_297_);
lean_dec_ref(v_iv_296_);
v_r_299_ = lean_box(v_res_298_);
return v_r_299_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__6(size_t v_sz_300_, size_t v_i_301_, lean_object* v_bs_302_){
_start:
{
uint8_t v___x_303_; 
v___x_303_ = lean_usize_dec_lt(v_i_301_, v_sz_300_);
if (v___x_303_ == 0)
{
return v_bs_302_;
}
else
{
lean_object* v_v_304_; lean_object* v_c0_305_; lean_object* v___x_306_; lean_object* v_bs_x27_307_; lean_object* v___x_308_; size_t v___x_309_; size_t v___x_310_; lean_object* v___x_311_; 
v_v_304_ = lean_array_uget_borrowed(v_bs_302_, v_i_301_);
v_c0_305_ = lean_ctor_get(v_v_304_, 0);
lean_inc_ref(v_c0_305_);
v___x_306_ = lean_unsigned_to_nat(0u);
v_bs_x27_307_ = lean_array_uset(v_bs_302_, v_i_301_, v___x_306_);
v___x_308_ = l_G2Num_PilotS3c_normUpQ(v_c0_305_);
lean_dec_ref(v_c0_305_);
v___x_309_ = ((size_t)1ULL);
v___x_310_ = lean_usize_add(v_i_301_, v___x_309_);
v___x_311_ = lean_array_uset(v_bs_x27_307_, v_i_301_, v___x_308_);
v_i_301_ = v___x_310_;
v_bs_302_ = v___x_311_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__6___boxed(lean_object* v_sz_313_, lean_object* v_i_314_, lean_object* v_bs_315_){
_start:
{
size_t v_sz_boxed_316_; size_t v_i_boxed_317_; lean_object* v_res_318_; 
v_sz_boxed_316_ = lean_unbox_usize(v_sz_313_);
lean_dec(v_sz_313_);
v_i_boxed_317_ = lean_unbox_usize(v_i_314_);
lean_dec(v_i_314_);
v_res_318_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__6(v_sz_boxed_316_, v_i_boxed_317_, v_bs_315_);
return v_res_318_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__1(size_t v_sz_319_, size_t v_i_320_, lean_object* v_bs_321_){
_start:
{
uint8_t v___x_322_; 
v___x_322_ = lean_usize_dec_lt(v_i_320_, v_sz_319_);
if (v___x_322_ == 0)
{
return v_bs_321_;
}
else
{
lean_object* v_v_323_; lean_object* v_snd_324_; lean_object* v_snd_325_; lean_object* v___x_326_; lean_object* v_bs_x27_327_; size_t v___x_328_; size_t v___x_329_; lean_object* v___x_330_; 
v_v_323_ = lean_array_uget_borrowed(v_bs_321_, v_i_320_);
v_snd_324_ = lean_ctor_get(v_v_323_, 1);
v_snd_325_ = lean_ctor_get(v_snd_324_, 1);
lean_inc(v_snd_325_);
v___x_326_ = lean_unsigned_to_nat(0u);
v_bs_x27_327_ = lean_array_uset(v_bs_321_, v_i_320_, v___x_326_);
v___x_328_ = ((size_t)1ULL);
v___x_329_ = lean_usize_add(v_i_320_, v___x_328_);
v___x_330_ = lean_array_uset(v_bs_x27_327_, v_i_320_, v_snd_325_);
v_i_320_ = v___x_329_;
v_bs_321_ = v___x_330_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__1___boxed(lean_object* v_sz_332_, lean_object* v_i_333_, lean_object* v_bs_334_){
_start:
{
size_t v_sz_boxed_335_; size_t v_i_boxed_336_; lean_object* v_res_337_; 
v_sz_boxed_335_ = lean_unbox_usize(v_sz_332_);
lean_dec(v_sz_332_);
v_i_boxed_336_ = lean_unbox_usize(v_i_333_);
lean_dec(v_i_333_);
v_res_337_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__1(v_sz_boxed_335_, v_i_boxed_336_, v_bs_334_);
return v_res_337_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__2(size_t v_sz_338_, size_t v_i_339_, lean_object* v_bs_340_){
_start:
{
uint8_t v___x_341_; 
v___x_341_ = lean_usize_dec_lt(v_i_339_, v_sz_338_);
if (v___x_341_ == 0)
{
return v_bs_340_;
}
else
{
lean_object* v_v_342_; lean_object* v_fst_343_; lean_object* v___x_344_; lean_object* v_bs_x27_345_; size_t v___x_346_; size_t v___x_347_; lean_object* v___x_348_; 
v_v_342_ = lean_array_uget_borrowed(v_bs_340_, v_i_339_);
v_fst_343_ = lean_ctor_get(v_v_342_, 0);
lean_inc(v_fst_343_);
v___x_344_ = lean_unsigned_to_nat(0u);
v_bs_x27_345_ = lean_array_uset(v_bs_340_, v_i_339_, v___x_344_);
v___x_346_ = ((size_t)1ULL);
v___x_347_ = lean_usize_add(v_i_339_, v___x_346_);
v___x_348_ = lean_array_uset(v_bs_x27_345_, v_i_339_, v_fst_343_);
v_i_339_ = v___x_347_;
v_bs_340_ = v___x_348_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__2___boxed(lean_object* v_sz_350_, lean_object* v_i_351_, lean_object* v_bs_352_){
_start:
{
size_t v_sz_boxed_353_; size_t v_i_boxed_354_; lean_object* v_res_355_; 
v_sz_boxed_353_ = lean_unbox_usize(v_sz_350_);
lean_dec(v_sz_350_);
v_i_boxed_354_ = lean_unbox_usize(v_i_351_);
lean_dec(v_i_351_);
v_res_355_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__2(v_sz_boxed_353_, v_i_boxed_354_, v_bs_352_);
return v_res_355_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__3(size_t v_sz_356_, size_t v_i_357_, lean_object* v_bs_358_){
_start:
{
uint8_t v___x_359_; 
v___x_359_ = lean_usize_dec_lt(v_i_357_, v_sz_356_);
if (v___x_359_ == 0)
{
return v_bs_358_;
}
else
{
lean_object* v_v_360_; lean_object* v_snd_361_; lean_object* v_fst_362_; lean_object* v___x_363_; lean_object* v_bs_x27_364_; size_t v___x_365_; size_t v___x_366_; lean_object* v___x_367_; 
v_v_360_ = lean_array_uget_borrowed(v_bs_358_, v_i_357_);
v_snd_361_ = lean_ctor_get(v_v_360_, 1);
v_fst_362_ = lean_ctor_get(v_snd_361_, 0);
lean_inc(v_fst_362_);
v___x_363_ = lean_unsigned_to_nat(0u);
v_bs_x27_364_ = lean_array_uset(v_bs_358_, v_i_357_, v___x_363_);
v___x_365_ = ((size_t)1ULL);
v___x_366_ = lean_usize_add(v_i_357_, v___x_365_);
v___x_367_ = lean_array_uset(v_bs_x27_364_, v_i_357_, v_fst_362_);
v_i_357_ = v___x_366_;
v_bs_358_ = v___x_367_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__3___boxed(lean_object* v_sz_369_, lean_object* v_i_370_, lean_object* v_bs_371_){
_start:
{
size_t v_sz_boxed_372_; size_t v_i_boxed_373_; lean_object* v_res_374_; 
v_sz_boxed_372_ = lean_unbox_usize(v_sz_369_);
lean_dec(v_sz_369_);
v_i_boxed_373_ = lean_unbox_usize(v_i_370_);
lean_dec(v_i_370_);
v_res_374_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__3(v_sz_boxed_372_, v_i_boxed_373_, v_bs_371_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__4(lean_object* v_c_375_, size_t v_sz_376_, size_t v_i_377_, lean_object* v_bs_378_){
_start:
{
uint8_t v___x_379_; 
v___x_379_ = lean_usize_dec_lt(v_i_377_, v_sz_376_);
if (v___x_379_ == 0)
{
return v_bs_378_;
}
else
{
lean_object* v_v_380_; lean_object* v_c0_381_; lean_object* v_c1_382_; lean_object* v_c2_383_; lean_object* v_R_384_; lean_object* v_h_385_; lean_object* v_H2_386_; lean_object* v_H3_387_; lean_object* v___x_388_; lean_object* v_bs_x27_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; size_t v___x_410_; size_t v___x_411_; lean_object* v___x_412_; 
v_v_380_ = lean_array_uget_borrowed(v_bs_378_, v_i_377_);
v_c0_381_ = lean_ctor_get(v_v_380_, 0);
lean_inc_ref(v_c0_381_);
v_c1_382_ = lean_ctor_get(v_v_380_, 1);
lean_inc_ref(v_c1_382_);
v_c2_383_ = lean_ctor_get(v_v_380_, 2);
lean_inc_ref(v_c2_383_);
v_R_384_ = lean_ctor_get(v_v_380_, 3);
lean_inc_ref(v_R_384_);
v_h_385_ = lean_ctor_get(v_c_375_, 0);
v_H2_386_ = lean_ctor_get(v_c_375_, 1);
v_H3_387_ = lean_ctor_get(v_c_375_, 2);
v___x_388_ = lean_unsigned_to_nat(0u);
v_bs_x27_389_ = lean_array_uset(v_bs_378_, v_i_377_, v___x_388_);
v___x_390_ = l_G2Num_PilotS3c_normUpQ(v_c0_381_);
lean_dec_ref(v_c0_381_);
v___x_391_ = l_G2Num_PilotS3c_normUpQ(v_c1_382_);
lean_dec_ref(v_c1_382_);
v___x_392_ = lean_int_mul(v_h_385_, v___x_391_);
lean_dec(v___x_391_);
v___x_393_ = lean_int_neg(v___x_392_);
lean_dec(v___x_392_);
v___x_394_ = l_G2Num_PilotS3c_SQ;
v___x_395_ = lean_int_ediv(v___x_393_, v___x_394_);
lean_dec(v___x_393_);
v___x_396_ = lean_int_neg(v___x_395_);
lean_dec(v___x_395_);
v___x_397_ = lean_int_add(v___x_390_, v___x_396_);
lean_dec(v___x_396_);
lean_dec(v___x_390_);
v___x_398_ = l_G2Num_PilotS3c_normUpQ(v_c2_383_);
lean_dec_ref(v_c2_383_);
v___x_399_ = lean_int_mul(v_H2_386_, v___x_398_);
lean_dec(v___x_398_);
v___x_400_ = lean_int_neg(v___x_399_);
lean_dec(v___x_399_);
v___x_401_ = lean_int_ediv(v___x_400_, v___x_394_);
lean_dec(v___x_400_);
v___x_402_ = lean_int_neg(v___x_401_);
lean_dec(v___x_401_);
v___x_403_ = lean_int_add(v___x_397_, v___x_402_);
lean_dec(v___x_402_);
lean_dec(v___x_397_);
v___x_404_ = l_G2Num_PilotS3c_normUpQ(v_R_384_);
lean_dec_ref(v_R_384_);
v___x_405_ = lean_int_mul(v_H3_387_, v___x_404_);
lean_dec(v___x_404_);
v___x_406_ = lean_int_neg(v___x_405_);
lean_dec(v___x_405_);
v___x_407_ = lean_int_ediv(v___x_406_, v___x_394_);
lean_dec(v___x_406_);
v___x_408_ = lean_int_neg(v___x_407_);
lean_dec(v___x_407_);
v___x_409_ = lean_int_add(v___x_403_, v___x_408_);
lean_dec(v___x_408_);
lean_dec(v___x_403_);
v___x_410_ = ((size_t)1ULL);
v___x_411_ = lean_usize_add(v_i_377_, v___x_410_);
v___x_412_ = lean_array_uset(v_bs_x27_389_, v_i_377_, v___x_409_);
v_i_377_ = v___x_411_;
v_bs_378_ = v___x_412_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__4___boxed(lean_object* v_c_414_, lean_object* v_sz_415_, lean_object* v_i_416_, lean_object* v_bs_417_){
_start:
{
size_t v_sz_boxed_418_; size_t v_i_boxed_419_; lean_object* v_res_420_; 
v_sz_boxed_418_ = lean_unbox_usize(v_sz_415_);
lean_dec(v_sz_415_);
v_i_boxed_419_ = lean_unbox_usize(v_i_416_);
lean_dec(v_i_416_);
v_res_420_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__4(v_c_414_, v_sz_boxed_418_, v_i_boxed_419_, v_bs_417_);
lean_dec_ref(v_c_414_);
return v_res_420_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__0(lean_object* v_r_426_, lean_object* v_c_427_, size_t v_sz_428_, size_t v_i_429_, lean_object* v_bs_430_){
_start:
{
uint8_t v___x_431_; 
v___x_431_ = lean_usize_dec_lt(v_i_429_, v_sz_428_);
if (v___x_431_ == 0)
{
lean_dec_ref(v_c_427_);
return v_bs_430_;
}
else
{
lean_object* v_PT_432_; lean_object* v_BL_433_; lean_object* v_VF_434_; lean_object* v_v_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v_fst_440_; lean_object* v___x_442_; uint8_t v_isShared_443_; uint8_t v_isSharedCheck_462_; 
v_PT_432_ = lean_ctor_get(v_r_426_, 18);
v_BL_433_ = lean_ctor_get(v_r_426_, 19);
v_VF_434_ = lean_ctor_get(v_r_426_, 21);
v_v_435_ = lean_array_uget_borrowed(v_bs_430_, v_i_429_);
v___x_436_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_437_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__0___closed__0));
v___x_438_ = lean_array_get_borrowed(v___x_436_, v_VF_434_, v_v_435_);
lean_inc(v___x_438_);
v___x_439_ = l_G2Num_PilotS3c_vtmv(v_c_427_, v_PT_432_, v_BL_433_, v___x_437_, v___x_438_);
v_fst_440_ = lean_ctor_get(v___x_439_, 0);
v_isSharedCheck_462_ = !lean_is_exclusive(v___x_439_);
if (v_isSharedCheck_462_ == 0)
{
lean_object* v_unused_463_; 
v_unused_463_ = lean_ctor_get(v___x_439_, 1);
lean_dec(v_unused_463_);
v___x_442_ = v___x_439_;
v_isShared_443_ = v_isSharedCheck_462_;
goto v_resetjp_441_;
}
else
{
lean_inc(v_fst_440_);
lean_dec(v___x_439_);
v___x_442_ = lean_box(0);
v_isShared_443_ = v_isSharedCheck_462_;
goto v_resetjp_441_;
}
v_resetjp_441_:
{
lean_object* v___x_444_; lean_object* v_bs_x27_445_; lean_object* v_Sv_446_; lean_object* v_den_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v_rho_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_455_; 
v___x_444_ = lean_unsigned_to_nat(0u);
v_bs_x27_445_ = lean_array_uset(v_bs_430_, v_i_429_, v___x_444_);
v_Sv_446_ = lean_array_get(v___x_436_, v_fst_440_, v___x_444_);
lean_dec(v_fst_440_);
lean_inc_n(v___x_438_, 4);
v_den_447_ = l_G2Num_PilotS3c_vdot(v_c_427_, v___x_438_, v___x_438_);
lean_inc(v_Sv_446_);
v___x_448_ = l_G2Num_PilotS3c_vdot(v_c_427_, v___x_438_, v_Sv_446_);
lean_inc_ref(v_den_447_);
lean_inc_ref_n(v_c_427_, 3);
v___x_449_ = l_G2Num_PilotS3c_TM_inv(v_c_427_, v_den_447_);
v_rho_450_ = l_G2Num_PilotS3c_TM_mul(v_c_427_, v___x_448_, v___x_449_);
lean_inc_ref(v_rho_450_);
v___x_451_ = l_G2Num_PilotS3c_TM_midTM(v_rho_450_);
v___x_452_ = l_G2Num_PilotS3c_vsmul(v_c_427_, v___x_451_, v___x_438_);
v___x_453_ = l_G2Num_PilotS3c_VT_sub(v_Sv_446_, v___x_452_);
lean_dec(v_Sv_446_);
if (v_isShared_443_ == 0)
{
lean_ctor_set(v___x_442_, 1, v___x_453_);
lean_ctor_set(v___x_442_, 0, v_den_447_);
v___x_455_ = v___x_442_;
goto v_reusejp_454_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v_den_447_);
lean_ctor_set(v_reuseFailAlloc_461_, 1, v___x_453_);
v___x_455_ = v_reuseFailAlloc_461_;
goto v_reusejp_454_;
}
v_reusejp_454_:
{
lean_object* v___x_456_; size_t v___x_457_; size_t v___x_458_; lean_object* v___x_459_; 
v___x_456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_456_, 0, v_rho_450_);
lean_ctor_set(v___x_456_, 1, v___x_455_);
v___x_457_ = ((size_t)1ULL);
v___x_458_ = lean_usize_add(v_i_429_, v___x_457_);
v___x_459_ = lean_array_uset(v_bs_x27_445_, v_i_429_, v___x_456_);
v_i_429_ = v___x_458_;
v_bs_430_ = v___x_459_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__0___boxed(lean_object* v_r_464_, lean_object* v_c_465_, lean_object* v_sz_466_, lean_object* v_i_467_, lean_object* v_bs_468_){
_start:
{
size_t v_sz_boxed_469_; size_t v_i_boxed_470_; lean_object* v_res_471_; 
v_sz_boxed_469_ = lean_unbox_usize(v_sz_466_);
lean_dec(v_sz_466_);
v_i_boxed_470_ = lean_unbox_usize(v_i_467_);
lean_dec(v_i_467_);
v_res_471_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__0(v_r_464_, v_c_465_, v_sz_boxed_469_, v_i_boxed_470_, v_bs_468_);
lean_dec_ref(v_r_464_);
return v_res_471_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__5(size_t v_sz_472_, size_t v_i_473_, lean_object* v_bs_474_){
_start:
{
uint8_t v___x_475_; 
v___x_475_ = lean_usize_dec_lt(v_i_473_, v_sz_472_);
if (v___x_475_ == 0)
{
return v_bs_474_;
}
else
{
lean_object* v_v_476_; lean_object* v_fst_477_; lean_object* v_a0_478_; lean_object* v___x_479_; lean_object* v_bs_x27_480_; lean_object* v___x_481_; size_t v___x_482_; size_t v___x_483_; lean_object* v___x_484_; 
v_v_476_ = lean_array_uget_borrowed(v_bs_474_, v_i_473_);
v_fst_477_ = lean_ctor_get(v_v_476_, 0);
v_a0_478_ = lean_ctor_get(v_fst_477_, 0);
lean_inc_ref(v_a0_478_);
v___x_479_ = lean_unsigned_to_nat(0u);
v_bs_x27_480_ = lean_array_uset(v_bs_474_, v_i_473_, v___x_479_);
v___x_481_ = l_G2Num_PilotS3c_TM_mid(v_a0_478_);
lean_dec_ref(v_a0_478_);
v___x_482_ = ((size_t)1ULL);
v___x_483_ = lean_usize_add(v_i_473_, v___x_482_);
v___x_484_ = lean_array_uset(v_bs_x27_480_, v_i_473_, v___x_481_);
v_i_473_ = v___x_483_;
v_bs_474_ = v___x_484_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__5___boxed(lean_object* v_sz_486_, lean_object* v_i_487_, lean_object* v_bs_488_){
_start:
{
size_t v_sz_boxed_489_; size_t v_i_boxed_490_; lean_object* v_res_491_; 
v_sz_boxed_489_ = lean_unbox_usize(v_sz_486_);
lean_dec(v_sz_486_);
v_i_boxed_490_ = lean_unbox_usize(v_i_487_);
lean_dec(v_i_487_);
v_res_491_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__5(v_sz_boxed_489_, v_i_boxed_490_, v_bs_488_);
return v_res_491_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__7(size_t v_sz_492_, size_t v_i_493_, lean_object* v_bs_494_){
_start:
{
uint8_t v___x_495_; 
v___x_495_ = lean_usize_dec_lt(v_i_493_, v_sz_492_);
if (v___x_495_ == 0)
{
return v_bs_494_;
}
else
{
lean_object* v_v_496_; lean_object* v_snd_497_; lean_object* v_fst_498_; lean_object* v_a0_499_; lean_object* v_lo_500_; lean_object* v___x_501_; lean_object* v_bs_x27_502_; size_t v___x_503_; size_t v___x_504_; lean_object* v___x_505_; 
v_v_496_ = lean_array_uget_borrowed(v_bs_494_, v_i_493_);
v_snd_497_ = lean_ctor_get(v_v_496_, 1);
v_fst_498_ = lean_ctor_get(v_snd_497_, 0);
v_a0_499_ = lean_ctor_get(v_fst_498_, 0);
v_lo_500_ = lean_ctor_get(v_a0_499_, 0);
lean_inc(v_lo_500_);
v___x_501_ = lean_unsigned_to_nat(0u);
v_bs_x27_502_ = lean_array_uset(v_bs_494_, v_i_493_, v___x_501_);
v___x_503_ = ((size_t)1ULL);
v___x_504_ = lean_usize_add(v_i_493_, v___x_503_);
v___x_505_ = lean_array_uset(v_bs_x27_502_, v_i_493_, v_lo_500_);
v_i_493_ = v___x_504_;
v_bs_494_ = v___x_505_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__7___boxed(lean_object* v_sz_507_, lean_object* v_i_508_, lean_object* v_bs_509_){
_start:
{
size_t v_sz_boxed_510_; size_t v_i_boxed_511_; lean_object* v_res_512_; 
v_sz_boxed_510_ = lean_unbox_usize(v_sz_507_);
lean_dec(v_sz_507_);
v_i_boxed_511_ = lean_unbox_usize(v_i_508_);
lean_dec(v_i_508_);
v_res_512_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__7(v_sz_boxed_510_, v_i_boxed_511_, v_bs_509_);
return v_res_512_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_frameS(lean_object* v_r_513_){
_start:
{
lean_object* v_c_514_; lean_object* v___x_515_; size_t v_sz_516_; size_t v___x_517_; lean_object* v_fs_518_; size_t v_sz_519_; lean_object* v_res_520_; lean_object* v___x_521_; lean_object* v___x_522_; size_t v_sz_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; 
v_c_514_ = lean_ctor_get(v_r_513_, 4);
lean_inc_ref_n(v_c_514_, 2);
v___x_515_ = lean_obj_once(&l_G2Num_CertSJ3Y_setupS___closed__0, &l_G2Num_CertSJ3Y_setupS___closed__0_once, _init_l_G2Num_CertSJ3Y_setupS___closed__0);
v_sz_516_ = lean_usize_once(&l_G2Num_CertSJ3Y_setupS___closed__1, &l_G2Num_CertSJ3Y_setupS___closed__1_once, _init_l_G2Num_CertSJ3Y_setupS___closed__1);
v___x_517_ = ((size_t)0ULL);
v_fs_518_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__0(v_r_513_, v_c_514_, v_sz_516_, v___x_517_, v___x_515_);
lean_dec_ref(v_r_513_);
v_sz_519_ = lean_array_size(v_fs_518_);
lean_inc_ref_n(v_fs_518_, 4);
v_res_520_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__1(v_sz_519_, v___x_517_, v_fs_518_);
v___x_521_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__2(v_sz_519_, v___x_517_, v_fs_518_);
v___x_522_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__3(v_sz_519_, v___x_517_, v_fs_518_);
v_sz_523_ = lean_array_size(v_res_520_);
lean_inc_ref_n(v_res_520_, 2);
v___x_524_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__4(v_c_514_, v_sz_523_, v___x_517_, v_res_520_);
lean_dec_ref(v_c_514_);
v___x_525_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__5(v_sz_519_, v___x_517_, v_fs_518_);
v___x_526_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__6(v_sz_523_, v___x_517_, v_res_520_);
v___x_527_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__7(v_sz_519_, v___x_517_, v_fs_518_);
v___x_528_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_528_, 0, v___x_521_);
lean_ctor_set(v___x_528_, 1, v___x_522_);
lean_ctor_set(v___x_528_, 2, v_res_520_);
lean_ctor_set(v___x_528_, 3, v___x_524_);
lean_ctor_set(v___x_528_, 4, v___x_525_);
lean_ctor_set(v___x_528_, 5, v___x_526_);
lean_ctor_set(v___x_528_, 6, v___x_527_);
return v___x_528_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_frameOkR_spec__0(lean_object* v___x_529_, lean_object* v___x_530_, lean_object* v_as_531_, size_t v_i_532_, size_t v_stop_533_){
_start:
{
uint8_t v___x_538_; 
v___x_538_ = lean_usize_dec_eq(v_i_532_, v_stop_533_);
if (v___x_538_ == 0)
{
lean_object* v___x_539_; uint8_t v___x_540_; 
v___x_539_ = lean_array_uget_borrowed(v_as_531_, v_i_532_);
lean_inc_ref(v___x_529_);
v___x_540_ = l_G2Num_PilotS3c_TM_rangePos(v___x_529_, v___x_539_);
if (v___x_540_ == 0)
{
lean_object* v___x_541_; uint8_t v___x_542_; 
v___x_541_ = lean_unsigned_to_nat(0u);
v___x_542_ = lean_nat_dec_lt(v___x_541_, v___x_530_);
if (v___x_542_ == 0)
{
goto v___jp_534_;
}
else
{
lean_dec_ref(v___x_529_);
return v___x_542_;
}
}
else
{
goto v___jp_534_;
}
}
else
{
uint8_t v___x_543_; 
lean_dec_ref(v___x_529_);
v___x_543_ = 0;
return v___x_543_;
}
v___jp_534_:
{
size_t v___x_535_; size_t v___x_536_; 
v___x_535_ = ((size_t)1ULL);
v___x_536_ = lean_usize_add(v_i_532_, v___x_535_);
v_i_532_ = v___x_536_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_frameOkR_spec__0___boxed(lean_object* v___x_544_, lean_object* v___x_545_, lean_object* v_as_546_, lean_object* v_i_547_, lean_object* v_stop_548_){
_start:
{
size_t v_i_boxed_549_; size_t v_stop_boxed_550_; uint8_t v_res_551_; lean_object* v_r_552_; 
v_i_boxed_549_ = lean_unbox_usize(v_i_547_);
lean_dec(v_i_547_);
v_stop_boxed_550_ = lean_unbox_usize(v_stop_548_);
lean_dec(v_stop_548_);
v_res_551_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_frameOkR_spec__0(v___x_544_, v___x_545_, v_as_546_, v_i_boxed_549_, v_stop_boxed_550_);
lean_dec_ref(v_as_546_);
lean_dec(v___x_545_);
v_r_552_ = lean_box(v_res_551_);
return v_r_552_;
}
}
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_frameOkR(lean_object* v_r_553_, lean_object* v_f_554_){
_start:
{
lean_object* v_dens_555_; lean_object* v___x_556_; lean_object* v___x_557_; uint8_t v___x_558_; 
v_dens_555_ = lean_ctor_get(v_f_554_, 1);
v___x_556_ = lean_unsigned_to_nat(0u);
v___x_557_ = lean_array_get_size(v_dens_555_);
v___x_558_ = lean_nat_dec_lt(v___x_556_, v___x_557_);
if (v___x_558_ == 0)
{
uint8_t v___x_559_; 
lean_dec_ref(v_r_553_);
v___x_559_ = 1;
return v___x_559_;
}
else
{
if (v___x_558_ == 0)
{
lean_dec_ref(v_r_553_);
return v___x_558_;
}
else
{
lean_object* v_c_560_; size_t v___x_561_; size_t v___x_562_; uint8_t v___x_563_; 
v_c_560_ = lean_ctor_get(v_r_553_, 4);
lean_inc_ref(v_c_560_);
lean_dec_ref(v_r_553_);
v___x_561_ = ((size_t)0ULL);
v___x_562_ = lean_usize_of_nat(v___x_557_);
v___x_563_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_frameOkR_spec__0(v_c_560_, v___x_557_, v_dens_555_, v___x_561_, v___x_562_);
if (v___x_563_ == 0)
{
return v___x_558_;
}
else
{
uint8_t v___x_564_; 
v___x_564_ = 0;
return v___x_564_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_frameOkR___boxed(lean_object* v_r_565_, lean_object* v_f_566_){
_start:
{
uint8_t v_res_567_; lean_object* v_r_568_; 
v_res_567_ = l_G2Num_CertSJ3Y_frameOkR(v_r_565_, v_f_566_);
lean_dec_ref(v_f_566_);
v_r_568_ = lean_box(v_res_567_);
return v_r_568_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_pointS_spec__0(size_t v_sz_569_, size_t v_i_570_, lean_object* v_bs_571_){
_start:
{
uint8_t v___x_572_; 
v___x_572_ = lean_usize_dec_lt(v_i_570_, v_sz_569_);
if (v___x_572_ == 0)
{
return v_bs_571_;
}
else
{
lean_object* v___x_573_; lean_object* v_v_574_; lean_object* v___x_575_; lean_object* v_bs_x27_576_; lean_object* v___x_577_; size_t v___x_578_; size_t v___x_579_; lean_object* v___x_580_; 
v___x_573_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0___closed__0);
v_v_574_ = lean_array_uget(v_bs_571_, v_i_570_);
v___x_575_ = lean_unsigned_to_nat(0u);
v_bs_x27_576_ = lean_array_uset(v_bs_571_, v_i_570_, v___x_575_);
v___x_577_ = lean_array_get(v___x_573_, v_v_574_, v___x_575_);
lean_dec(v_v_574_);
v___x_578_ = ((size_t)1ULL);
v___x_579_ = lean_usize_add(v_i_570_, v___x_578_);
v___x_580_ = lean_array_uset(v_bs_x27_576_, v_i_570_, v___x_577_);
v_i_570_ = v___x_579_;
v_bs_571_ = v___x_580_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_pointS_spec__0___boxed(lean_object* v_sz_582_, lean_object* v_i_583_, lean_object* v_bs_584_){
_start:
{
size_t v_sz_boxed_585_; size_t v_i_boxed_586_; lean_object* v_res_587_; 
v_sz_boxed_585_ = lean_unbox_usize(v_sz_582_);
lean_dec(v_sz_582_);
v_i_boxed_586_ = lean_unbox_usize(v_i_583_);
lean_dec(v_i_583_);
v_res_587_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_pointS_spec__0(v_sz_boxed_585_, v_i_boxed_586_, v_bs_584_);
return v_res_587_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_pointS(lean_object* v_r_588_, lean_object* v_f_589_){
_start:
{
lean_object* v_cf_590_; lean_object* v_c_591_; lean_object* v_PT_592_; lean_object* v_BL_593_; lean_object* v_V_594_; lean_object* v_Vm_595_; lean_object* v_Lam_596_; lean_object* v_mus_597_; lean_object* v_r0s_598_; lean_object* v_den0s_599_; size_t v_sz_600_; size_t v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; 
v_cf_590_ = lean_ctor_get(v_r_588_, 1);
lean_inc_ref(v_cf_590_);
v_c_591_ = lean_ctor_get(v_r_588_, 4);
lean_inc_ref(v_c_591_);
v_PT_592_ = lean_ctor_get(v_r_588_, 18);
lean_inc_ref(v_PT_592_);
v_BL_593_ = lean_ctor_get(v_r_588_, 19);
lean_inc_ref(v_BL_593_);
v_V_594_ = lean_ctor_get(v_r_588_, 20);
lean_inc_ref(v_V_594_);
v_Vm_595_ = lean_ctor_get(v_r_588_, 22);
lean_inc_ref(v_Vm_595_);
v_Lam_596_ = lean_ctor_get(v_r_588_, 23);
lean_inc_ref(v_Lam_596_);
lean_dec_ref(v_r_588_);
v_mus_597_ = lean_ctor_get(v_f_589_, 4);
v_r0s_598_ = lean_ctor_get(v_f_589_, 5);
v_den0s_599_ = lean_ctor_get(v_f_589_, 6);
v_sz_600_ = lean_array_size(v_V_594_);
v___x_601_ = ((size_t)0ULL);
v___x_602_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_pointS_spec__0(v_sz_600_, v___x_601_, v_V_594_);
v___x_603_ = l_G2Num_PilotS3c_pointMinMax(v_cf_590_, v_c_591_, v_PT_592_, v_BL_593_, v___x_602_, v_Vm_595_, v_Lam_596_, v_mus_597_, v_r0s_598_, v_den0s_599_);
lean_dec_ref(v_BL_593_);
lean_dec_ref(v_PT_592_);
lean_dec_ref(v_c_591_);
return v___x_603_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_pointS___boxed(lean_object* v_r_604_, lean_object* v_f_605_){
_start:
{
lean_object* v_res_606_; 
v_res_606_ = l_G2Num_CertSJ3Y_pointS(v_r_604_, v_f_605_);
lean_dec_ref(v_f_605_);
return v_res_606_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_sepfC(lean_object* v_c_607_, lean_object* v_a_608_, lean_object* v_b_609_){
_start:
{
lean_object* v_d_610_; lean_object* v_lo_611_; lean_object* v_hi_612_; lean_object* v___x_619_; uint8_t v___x_623_; 
v_d_610_ = l_G2Num_PilotS3c_TM_sub(v_a_608_, v_b_609_);
lean_inc_ref(v_d_610_);
v_lo_611_ = l_G2Num_PilotS3c_TM_lower(v_c_607_, v_d_610_);
v_hi_612_ = l_G2Num_PilotS3c_TM_upper(v_c_607_, v_d_610_);
v___x_619_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_623_ = lean_int_dec_lt(v___x_619_, v_lo_611_);
if (v___x_623_ == 0)
{
goto v___jp_620_;
}
else
{
uint8_t v___x_624_; 
v___x_624_ = lean_int_dec_lt(v___x_619_, v_hi_612_);
if (v___x_624_ == 0)
{
goto v___jp_620_;
}
else
{
goto v___jp_613_;
}
}
v___jp_613_:
{
lean_object* v___x_614_; lean_object* v___x_615_; uint8_t v___x_616_; 
v___x_614_ = lean_nat_abs(v_lo_611_);
lean_dec(v_lo_611_);
v___x_615_ = lean_nat_abs(v_hi_612_);
lean_dec(v_hi_612_);
v___x_616_ = lean_nat_dec_le(v___x_614_, v___x_615_);
if (v___x_616_ == 0)
{
lean_object* v___x_617_; 
lean_dec(v___x_614_);
v___x_617_ = lean_nat_to_int(v___x_615_);
return v___x_617_;
}
else
{
lean_object* v___x_618_; 
lean_dec(v___x_615_);
v___x_618_ = lean_nat_to_int(v___x_614_);
return v___x_618_;
}
}
v___jp_620_:
{
uint8_t v___x_621_; 
v___x_621_ = lean_int_dec_lt(v_lo_611_, v___x_619_);
if (v___x_621_ == 0)
{
lean_dec(v_hi_612_);
lean_dec(v_lo_611_);
return v___x_619_;
}
else
{
uint8_t v___x_622_; 
v___x_622_ = lean_int_dec_lt(v_hi_612_, v___x_619_);
if (v___x_622_ == 0)
{
lean_dec(v_hi_612_);
lean_dec(v_lo_611_);
return v___x_619_;
}
else
{
goto v___jp_613_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_sepfC___boxed(lean_object* v_c_625_, lean_object* v_a_626_, lean_object* v_b_627_){
_start:
{
lean_object* v_res_628_; 
v_res_628_ = l_G2Num_CertSJ3Y_sepfC(v_c_625_, v_a_626_, v_b_627_);
lean_dec_ref(v_c_625_);
return v_res_628_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_gapsS_spec__1(lean_object* v_x_629_, lean_object* v_f_630_, lean_object* v_c_631_, lean_object* v_rr_632_, lean_object* v_x_633_, lean_object* v_x_634_){
_start:
{
if (lean_obj_tag(v_x_634_) == 0)
{
return v_x_633_;
}
else
{
lean_object* v_head_635_; lean_object* v_tail_636_; uint8_t v___x_637_; 
v_head_635_ = lean_ctor_get(v_x_634_, 0);
v_tail_636_ = lean_ctor_get(v_x_634_, 1);
v___x_637_ = lean_nat_dec_eq(v_head_635_, v_x_629_);
if (v___x_637_ == 0)
{
lean_object* v_rhos_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; uint8_t v___x_646_; 
v_rhos_638_ = lean_ctor_get(v_f_630_, 0);
v___x_639_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_640_ = l_Int_instInhabited;
v___x_641_ = lean_array_get_borrowed(v___x_639_, v_rhos_638_, v_x_629_);
v___x_642_ = lean_array_get_borrowed(v___x_639_, v_rhos_638_, v_head_635_);
lean_inc(v___x_642_);
lean_inc(v___x_641_);
v___x_643_ = l_G2Num_CertSJ3Y_sepfC(v_c_631_, v___x_641_, v___x_642_);
v___x_644_ = lean_array_get_borrowed(v___x_640_, v_rr_632_, v_head_635_);
v___x_645_ = lean_int_sub(v___x_643_, v___x_644_);
lean_dec(v___x_643_);
v___x_646_ = lean_int_dec_le(v_x_633_, v___x_645_);
if (v___x_646_ == 0)
{
lean_dec(v_x_633_);
v_x_633_ = v___x_645_;
v_x_634_ = v_tail_636_;
goto _start;
}
else
{
lean_dec(v___x_645_);
v_x_634_ = v_tail_636_;
goto _start;
}
}
else
{
v_x_634_ = v_tail_636_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_gapsS_spec__1___boxed(lean_object* v_x_650_, lean_object* v_f_651_, lean_object* v_c_652_, lean_object* v_rr_653_, lean_object* v_x_654_, lean_object* v_x_655_){
_start:
{
lean_object* v_res_656_; 
v_res_656_ = l_List_foldl___at___00G2Num_CertSJ3Y_gapsS_spec__1(v_x_650_, v_f_651_, v_c_652_, v_rr_653_, v_x_654_, v_x_655_);
lean_dec(v_x_655_);
lean_dec_ref(v_rr_653_);
lean_dec_ref(v_c_652_);
lean_dec_ref(v_f_651_);
lean_dec(v_x_650_);
return v_res_656_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2___closed__0(void){
_start:
{
lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_657_ = lean_box(0);
v___x_658_ = lean_unsigned_to_nat(4u);
v___x_659_ = lean_unsigned_to_nat(1u);
v___x_660_ = l_List_range_x27TR_go(v___x_659_, v___x_658_, v___x_658_, v___x_657_);
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2(lean_object* v_f_661_, lean_object* v_c_662_, lean_object* v_rr_663_, lean_object* v_lam5_664_, size_t v_sz_665_, size_t v_i_666_, lean_object* v_bs_667_){
_start:
{
uint8_t v___x_668_; 
v___x_668_ = lean_usize_dec_lt(v_i_666_, v_sz_665_);
if (v___x_668_ == 0)
{
return v_bs_667_;
}
else
{
lean_object* v___x_669_; lean_object* v_rhos_670_; lean_object* v_rkh_671_; lean_object* v_v_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v_bs_x27_676_; lean_object* v___y_678_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; uint8_t v___x_690_; 
v___x_669_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2___closed__0);
v_rhos_670_ = lean_ctor_get(v_f_661_, 0);
v_rkh_671_ = lean_ctor_get(v_f_661_, 3);
v_v_672_ = lean_array_uget(v_bs_667_, v_i_666_);
v___x_673_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_674_ = l_Int_instInhabited;
v___x_675_ = lean_unsigned_to_nat(0u);
v_bs_x27_676_ = lean_array_uset(v_bs_667_, v_i_666_, v___x_675_);
v___x_683_ = l_G2Num_PilotS3c_SI_BIG;
v___x_684_ = l_List_foldl___at___00G2Num_CertSJ3Y_gapsS_spec__1(v_v_672_, v_f_661_, v_c_662_, v_rr_663_, v___x_683_, v___x_669_);
v___x_685_ = lean_array_get_borrowed(v___x_673_, v_rhos_670_, v_v_672_);
lean_inc(v___x_685_);
v___x_686_ = l_G2Num_PilotS3c_TM_lower(v_c_662_, v___x_685_);
v___x_687_ = lean_array_get_borrowed(v___x_674_, v_rkh_671_, v_v_672_);
lean_dec(v_v_672_);
v___x_688_ = lean_int_sub(v___x_686_, v___x_687_);
lean_dec(v___x_686_);
v___x_689_ = lean_int_sub(v___x_688_, v_lam5_664_);
lean_dec(v___x_688_);
v___x_690_ = lean_int_dec_le(v___x_684_, v___x_689_);
if (v___x_690_ == 0)
{
lean_dec(v___x_684_);
v___y_678_ = v___x_689_;
goto v___jp_677_;
}
else
{
lean_dec(v___x_689_);
v___y_678_ = v___x_684_;
goto v___jp_677_;
}
v___jp_677_:
{
size_t v___x_679_; size_t v___x_680_; lean_object* v___x_681_; 
v___x_679_ = ((size_t)1ULL);
v___x_680_ = lean_usize_add(v_i_666_, v___x_679_);
v___x_681_ = lean_array_uset(v_bs_x27_676_, v_i_666_, v___y_678_);
v_i_666_ = v___x_680_;
v_bs_667_ = v___x_681_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2___boxed(lean_object* v_f_691_, lean_object* v_c_692_, lean_object* v_rr_693_, lean_object* v_lam5_694_, lean_object* v_sz_695_, lean_object* v_i_696_, lean_object* v_bs_697_){
_start:
{
size_t v_sz_boxed_698_; size_t v_i_boxed_699_; lean_object* v_res_700_; 
v_sz_boxed_698_ = lean_unbox_usize(v_sz_695_);
lean_dec(v_sz_695_);
v_i_boxed_699_ = lean_unbox_usize(v_i_696_);
lean_dec(v_i_696_);
v_res_700_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2(v_f_691_, v_c_692_, v_rr_693_, v_lam5_694_, v_sz_boxed_698_, v_i_boxed_699_, v_bs_697_);
lean_dec(v_lam5_694_);
lean_dec_ref(v_rr_693_);
lean_dec_ref(v_c_692_);
lean_dec_ref(v_f_691_);
return v_res_700_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__0(lean_object* v_f_701_, lean_object* v_sqd_702_, size_t v_sz_703_, size_t v_i_704_, lean_object* v_bs_705_){
_start:
{
uint8_t v___x_706_; 
v___x_706_ = lean_usize_dec_lt(v_i_704_, v_sz_703_);
if (v___x_706_ == 0)
{
return v_bs_705_;
}
else
{
lean_object* v_rkh_707_; lean_object* v_v_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v_hi_715_; lean_object* v___x_716_; lean_object* v_bs_x27_717_; size_t v___x_718_; size_t v___x_719_; lean_object* v___x_720_; 
v_rkh_707_ = lean_ctor_get(v_f_701_, 3);
v_v_708_ = lean_array_uget_borrowed(v_bs_705_, v_i_704_);
v___x_709_ = l_Int_instInhabited;
v___x_710_ = l_G2Num_PilotS3c_instInhabitedSI_default;
v___x_711_ = lean_array_get_borrowed(v___x_709_, v_rkh_707_, v_v_708_);
lean_inc_n(v___x_711_, 2);
v___x_712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_712_, 0, v___x_711_);
lean_ctor_set(v___x_712_, 1, v___x_711_);
v___x_713_ = lean_array_get_borrowed(v___x_710_, v_sqd_702_, v_v_708_);
lean_inc(v___x_713_);
v___x_714_ = l_G2Num_PilotS3c_SI_div(v___x_712_, v___x_713_);
v_hi_715_ = lean_ctor_get(v___x_714_, 1);
lean_inc(v_hi_715_);
lean_dec_ref(v___x_714_);
v___x_716_ = lean_unsigned_to_nat(0u);
v_bs_x27_717_ = lean_array_uset(v_bs_705_, v_i_704_, v___x_716_);
v___x_718_ = ((size_t)1ULL);
v___x_719_ = lean_usize_add(v_i_704_, v___x_718_);
v___x_720_ = lean_array_uset(v_bs_x27_717_, v_i_704_, v_hi_715_);
v_i_704_ = v___x_719_;
v_bs_705_ = v___x_720_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__0___boxed(lean_object* v_f_722_, lean_object* v_sqd_723_, lean_object* v_sz_724_, lean_object* v_i_725_, lean_object* v_bs_726_){
_start:
{
size_t v_sz_boxed_727_; size_t v_i_boxed_728_; lean_object* v_res_729_; 
v_sz_boxed_727_ = lean_unbox_usize(v_sz_724_);
lean_dec(v_sz_724_);
v_i_boxed_728_ = lean_unbox_usize(v_i_725_);
lean_dec(v_i_725_);
v_res_729_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__0(v_f_722_, v_sqd_723_, v_sz_boxed_727_, v_i_boxed_728_, v_bs_726_);
lean_dec_ref(v_sqd_723_);
lean_dec_ref(v_f_722_);
return v_res_729_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_CertSJ3Y_gapsS_spec__3(lean_object* v_rr_730_, lean_object* v_k_731_, lean_object* v_f_732_, lean_object* v_c_733_, lean_object* v_x_734_){
_start:
{
if (lean_obj_tag(v_x_734_) == 0)
{
uint8_t v___x_735_; 
v___x_735_ = 1;
return v___x_735_;
}
else
{
lean_object* v_head_736_; lean_object* v_tail_737_; lean_object* v_rhos_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; uint8_t v___x_747_; 
v_head_736_ = lean_ctor_get(v_x_734_, 0);
v_tail_737_ = lean_ctor_get(v_x_734_, 1);
v_rhos_738_ = lean_ctor_get(v_f_732_, 0);
v___x_739_ = l_Int_instInhabited;
v___x_740_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_741_ = lean_array_get_borrowed(v___x_739_, v_rr_730_, v_k_731_);
v___x_742_ = lean_array_get_borrowed(v___x_739_, v_rr_730_, v_head_736_);
v___x_743_ = lean_int_add(v___x_741_, v___x_742_);
v___x_744_ = lean_array_get_borrowed(v___x_740_, v_rhos_738_, v_k_731_);
v___x_745_ = lean_array_get_borrowed(v___x_740_, v_rhos_738_, v_head_736_);
lean_inc(v___x_745_);
lean_inc(v___x_744_);
v___x_746_ = l_G2Num_CertSJ3Y_sepfC(v_c_733_, v___x_744_, v___x_745_);
v___x_747_ = lean_int_dec_lt(v___x_743_, v___x_746_);
lean_dec(v___x_746_);
lean_dec(v___x_743_);
if (v___x_747_ == 0)
{
return v___x_747_;
}
else
{
v_x_734_ = v_tail_737_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_CertSJ3Y_gapsS_spec__3___boxed(lean_object* v_rr_749_, lean_object* v_k_750_, lean_object* v_f_751_, lean_object* v_c_752_, lean_object* v_x_753_){
_start:
{
uint8_t v_res_754_; lean_object* v_r_755_; 
v_res_754_ = l_List_all___at___00G2Num_CertSJ3Y_gapsS_spec__3(v_rr_749_, v_k_750_, v_f_751_, v_c_752_, v_x_753_);
lean_dec(v_x_753_);
lean_dec_ref(v_c_752_);
lean_dec_ref(v_f_751_);
lean_dec(v_k_750_);
lean_dec_ref(v_rr_749_);
v_r_755_ = lean_box(v_res_754_);
return v_r_755_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_CertSJ3Y_gapsS_spec__4(lean_object* v_rr_756_, lean_object* v_f_757_, lean_object* v_c_758_, lean_object* v_x_759_){
_start:
{
if (lean_obj_tag(v_x_759_) == 0)
{
uint8_t v___x_760_; 
v___x_760_ = 1;
return v___x_760_;
}
else
{
lean_object* v_head_761_; lean_object* v_tail_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; uint8_t v___x_770_; 
v_head_761_ = lean_ctor_get(v_x_759_, 0);
v_tail_762_ = lean_ctor_get(v_x_759_, 1);
v___x_763_ = lean_unsigned_to_nat(1u);
v___x_764_ = lean_nat_add(v_head_761_, v___x_763_);
v___x_765_ = lean_unsigned_to_nat(3u);
v___x_766_ = lean_nat_sub(v___x_765_, v_head_761_);
v___x_767_ = lean_nat_add(v___x_764_, v___x_766_);
lean_dec(v___x_764_);
v___x_768_ = lean_box(0);
v___x_769_ = l_List_range_x27TR_go(v___x_763_, v___x_766_, v___x_767_, v___x_768_);
v___x_770_ = l_List_all___at___00G2Num_CertSJ3Y_gapsS_spec__3(v_rr_756_, v_head_761_, v_f_757_, v_c_758_, v___x_769_);
lean_dec(v___x_769_);
if (v___x_770_ == 0)
{
return v___x_770_;
}
else
{
v_x_759_ = v_tail_762_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_CertSJ3Y_gapsS_spec__4___boxed(lean_object* v_rr_772_, lean_object* v_f_773_, lean_object* v_c_774_, lean_object* v_x_775_){
_start:
{
uint8_t v_res_776_; lean_object* v_r_777_; 
v_res_776_ = l_List_all___at___00G2Num_CertSJ3Y_gapsS_spec__4(v_rr_772_, v_f_773_, v_c_774_, v_x_775_);
lean_dec(v_x_775_);
lean_dec_ref(v_c_774_);
lean_dec_ref(v_f_773_);
lean_dec_ref(v_rr_772_);
v_r_777_ = lean_box(v_res_776_);
return v_r_777_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_gapsS(lean_object* v_r_778_, lean_object* v_f_779_, lean_object* v_lam5_780_){
_start:
{
lean_object* v_c_781_; lean_object* v_dens_782_; size_t v_sz_783_; size_t v___x_784_; lean_object* v_denlo_785_; size_t v_sz_786_; lean_object* v_sqd_787_; lean_object* v___x_788_; size_t v_sz_789_; lean_object* v_rr_790_; lean_object* v___x_791_; lean_object* v___x_792_; uint8_t v___x_793_; lean_object* v___x_794_; 
v_c_781_ = lean_ctor_get(v_r_778_, 4);
v_dens_782_ = lean_ctor_get(v_f_779_, 1);
v_sz_783_ = lean_array_size(v_dens_782_);
v___x_784_ = ((size_t)0ULL);
lean_inc_ref(v_dens_782_);
v_denlo_785_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__9(v_c_781_, v_sz_783_, v___x_784_, v_dens_782_);
v_sz_786_ = lean_array_size(v_denlo_785_);
lean_inc_ref(v_denlo_785_);
v_sqd_787_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__10(v_sz_786_, v___x_784_, v_denlo_785_);
v___x_788_ = lean_obj_once(&l_G2Num_CertSJ3Y_setupS___closed__0, &l_G2Num_CertSJ3Y_setupS___closed__0_once, _init_l_G2Num_CertSJ3Y_setupS___closed__0);
v_sz_789_ = lean_usize_once(&l_G2Num_CertSJ3Y_setupS___closed__1, &l_G2Num_CertSJ3Y_setupS___closed__1_once, _init_l_G2Num_CertSJ3Y_setupS___closed__1);
v_rr_790_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__0(v_f_779_, v_sqd_787_, v_sz_789_, v___x_784_, v___x_788_);
v___x_791_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2(v_f_779_, v_c_781_, v_rr_790_, v_lam5_780_, v_sz_789_, v___x_784_, v___x_788_);
v___x_792_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2___closed__0);
v___x_793_ = l_List_all___at___00G2Num_CertSJ3Y_gapsS_spec__4(v_rr_790_, v_f_779_, v_c_781_, v___x_792_);
lean_dec_ref(v_f_779_);
v___x_794_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_794_, 0, v_denlo_785_);
lean_ctor_set(v___x_794_, 1, v_sqd_787_);
lean_ctor_set(v___x_794_, 2, v_rr_790_);
lean_ctor_set(v___x_794_, 3, v___x_791_);
lean_ctor_set_uint8(v___x_794_, sizeof(void*)*4, v___x_793_);
return v___x_794_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_gapsS___boxed(lean_object* v_r_795_, lean_object* v_f_796_, lean_object* v_lam5_797_){
_start:
{
lean_object* v_res_798_; 
v_res_798_ = l_G2Num_CertSJ3Y_gapsS(v_r_795_, v_f_796_, v_lam5_797_);
lean_dec(v_lam5_797_);
lean_dec_ref(v_r_795_);
return v_res_798_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_gapsOkR_spec__0(uint8_t v___y_799_, lean_object* v_as_800_, size_t v_i_801_, size_t v_stop_802_){
_start:
{
uint8_t v___x_807_; 
v___x_807_ = lean_usize_dec_eq(v_i_801_, v_stop_802_);
if (v___x_807_ == 0)
{
lean_object* v___x_808_; lean_object* v___x_809_; uint8_t v___x_810_; 
v___x_808_ = lean_array_uget_borrowed(v_as_800_, v_i_801_);
v___x_809_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_810_ = lean_int_dec_lt(v___x_809_, v___x_808_);
if (v___x_810_ == 0)
{
if (v___y_799_ == 0)
{
goto v___jp_803_;
}
else
{
return v___y_799_;
}
}
else
{
goto v___jp_803_;
}
}
else
{
uint8_t v___x_811_; 
v___x_811_ = 0;
return v___x_811_;
}
v___jp_803_:
{
size_t v___x_804_; size_t v___x_805_; 
v___x_804_ = ((size_t)1ULL);
v___x_805_ = lean_usize_add(v_i_801_, v___x_804_);
v_i_801_ = v___x_805_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_gapsOkR_spec__0___boxed(lean_object* v___y_812_, lean_object* v_as_813_, lean_object* v_i_814_, lean_object* v_stop_815_){
_start:
{
uint8_t v___y_580__boxed_816_; size_t v_i_boxed_817_; size_t v_stop_boxed_818_; uint8_t v_res_819_; lean_object* v_r_820_; 
v___y_580__boxed_816_ = lean_unbox(v___y_812_);
v_i_boxed_817_ = lean_unbox_usize(v_i_814_);
lean_dec(v_i_814_);
v_stop_boxed_818_ = lean_unbox_usize(v_stop_815_);
lean_dec(v_stop_815_);
v_res_819_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_gapsOkR_spec__0(v___y_580__boxed_816_, v_as_813_, v_i_boxed_817_, v_stop_boxed_818_);
lean_dec_ref(v_as_813_);
v_r_820_ = lean_box(v_res_819_);
return v_r_820_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_gapsOkR_spec__1(lean_object* v_as_821_, size_t v_i_822_, size_t v_stop_823_){
_start:
{
uint8_t v___x_824_; 
v___x_824_ = lean_usize_dec_eq(v_i_822_, v_stop_823_);
if (v___x_824_ == 0)
{
lean_object* v___x_825_; lean_object* v___x_826_; uint8_t v___x_827_; 
v___x_825_ = lean_array_uget_borrowed(v_as_821_, v_i_822_);
v___x_826_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_827_ = lean_int_dec_lt(v___x_826_, v___x_825_);
if (v___x_827_ == 0)
{
uint8_t v___x_828_; 
v___x_828_ = 1;
return v___x_828_;
}
else
{
size_t v___x_829_; size_t v___x_830_; 
v___x_829_ = ((size_t)1ULL);
v___x_830_ = lean_usize_add(v_i_822_, v___x_829_);
v_i_822_ = v___x_830_;
goto _start;
}
}
else
{
uint8_t v___x_832_; 
v___x_832_ = 0;
return v___x_832_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_gapsOkR_spec__1___boxed(lean_object* v_as_833_, lean_object* v_i_834_, lean_object* v_stop_835_){
_start:
{
size_t v_i_boxed_836_; size_t v_stop_boxed_837_; uint8_t v_res_838_; lean_object* v_r_839_; 
v_i_boxed_836_ = lean_unbox_usize(v_i_834_);
lean_dec(v_i_834_);
v_stop_boxed_837_ = lean_unbox_usize(v_stop_835_);
lean_dec(v_stop_835_);
v_res_838_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_gapsOkR_spec__1(v_as_833_, v_i_boxed_836_, v_stop_boxed_837_);
lean_dec_ref(v_as_833_);
v_r_839_ = lean_box(v_res_838_);
return v_r_839_;
}
}
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_gapsOkR(lean_object* v_g_840_){
_start:
{
lean_object* v_denlo_841_; lean_object* v_gaps_842_; uint8_t v_disjoint_843_; uint8_t v___y_845_; lean_object* v___x_853_; lean_object* v___x_854_; uint8_t v___x_855_; 
v_denlo_841_ = lean_ctor_get(v_g_840_, 0);
v_gaps_842_ = lean_ctor_get(v_g_840_, 3);
v_disjoint_843_ = lean_ctor_get_uint8(v_g_840_, sizeof(void*)*4);
v___x_853_ = lean_unsigned_to_nat(0u);
v___x_854_ = lean_array_get_size(v_denlo_841_);
v___x_855_ = lean_nat_dec_lt(v___x_853_, v___x_854_);
if (v___x_855_ == 0)
{
uint8_t v___x_856_; 
v___x_856_ = 1;
v___y_845_ = v___x_856_;
goto v___jp_844_;
}
else
{
if (v___x_855_ == 0)
{
v___y_845_ = v___x_855_;
goto v___jp_844_;
}
else
{
size_t v___x_857_; size_t v___x_858_; uint8_t v___x_859_; 
v___x_857_ = ((size_t)0ULL);
v___x_858_ = lean_usize_of_nat(v___x_854_);
v___x_859_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_gapsOkR_spec__1(v_denlo_841_, v___x_857_, v___x_858_);
if (v___x_859_ == 0)
{
v___y_845_ = v___x_855_;
goto v___jp_844_;
}
else
{
uint8_t v___x_860_; 
v___x_860_ = 0;
return v___x_860_;
}
}
}
v___jp_844_:
{
lean_object* v___x_846_; lean_object* v___x_847_; uint8_t v___x_848_; 
v___x_846_ = lean_unsigned_to_nat(0u);
v___x_847_ = lean_array_get_size(v_gaps_842_);
v___x_848_ = lean_nat_dec_lt(v___x_846_, v___x_847_);
if (v___x_848_ == 0)
{
return v_disjoint_843_;
}
else
{
if (v___x_848_ == 0)
{
return v_disjoint_843_;
}
else
{
size_t v___x_849_; size_t v___x_850_; uint8_t v___x_851_; 
v___x_849_ = ((size_t)0ULL);
v___x_850_ = lean_usize_of_nat(v___x_847_);
v___x_851_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_gapsOkR_spec__0(v___y_845_, v_gaps_842_, v___x_849_, v___x_850_);
if (v___x_851_ == 0)
{
return v_disjoint_843_;
}
else
{
uint8_t v___x_852_; 
v___x_852_ = 0;
return v___x_852_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_gapsOkR___boxed(lean_object* v_g_861_){
_start:
{
uint8_t v_res_862_; lean_object* v_r_863_; 
v_res_862_ = l_G2Num_CertSJ3Y_gapsOkR(v_g_861_);
lean_dec_ref(v_g_861_);
v_r_863_ = lean_box(v_res_862_);
return v_r_863_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_truncS(lean_object* v_r_864_){
_start:
{
lean_object* v_cf_865_; lean_object* v_BI_866_; lean_object* v_Ja_867_; lean_object* v_Jl_868_; lean_object* v_ks_869_; lean_object* v___x_870_; 
v_cf_865_ = lean_ctor_get(v_r_864_, 1);
lean_inc_ref(v_cf_865_);
v_BI_866_ = lean_ctor_get(v_r_864_, 14);
lean_inc_ref(v_BI_866_);
v_Ja_867_ = lean_ctor_get(v_r_864_, 15);
lean_inc_ref(v_Ja_867_);
v_Jl_868_ = lean_ctor_get(v_r_864_, 16);
lean_inc_ref(v_Jl_868_);
v_ks_869_ = lean_ctor_get(v_r_864_, 17);
lean_inc_ref(v_ks_869_);
lean_dec_ref(v_r_864_);
v___x_870_ = l_G2Num_PilotS3c_truncConstsOp3(v_cf_865_, v_ks_869_, v_BI_866_, v_Ja_867_, v_Jl_868_);
lean_dec_ref(v_BI_866_);
return v___x_870_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_schurS_spec__0(lean_object* v___x_871_, lean_object* v___x_872_, lean_object* v___x_873_, lean_object* v_rlo_874_, lean_object* v_taus_875_, lean_object* v_cQ2_876_, lean_object* v_epsVs_877_, lean_object* v___x_878_, size_t v_sz_879_, size_t v_i_880_, lean_object* v_bs_881_){
_start:
{
uint8_t v___x_882_; 
v___x_882_ = lean_usize_dec_lt(v_i_880_, v_sz_879_);
if (v___x_882_ == 0)
{
lean_dec_ref(v_cQ2_876_);
return v_bs_881_;
}
else
{
lean_object* v___x_883_; lean_object* v_v_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v_hi_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v_kt_898_; lean_object* v_hi_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v_bs_x27_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; size_t v___x_907_; size_t v___x_908_; lean_object* v___x_909_; 
v___x_883_ = l_Int_instInhabited;
v_v_884_ = lean_array_uget(v_bs_881_, v_i_880_);
v___x_885_ = lean_array_get_borrowed(v___x_883_, v___x_871_, v_v_884_);
lean_inc_n(v___x_885_, 2);
v___x_886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_886_, 0, v___x_885_);
lean_ctor_set(v___x_886_, 1, v___x_885_);
v___x_887_ = lean_array_get_borrowed(v___x_883_, v___x_872_, v_v_884_);
lean_inc_n(v___x_887_, 2);
v___x_888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_888_, 0, v___x_887_);
lean_ctor_set(v___x_888_, 1, v___x_887_);
v___x_889_ = lean_array_get_borrowed(v___x_883_, v___x_873_, v_v_884_);
lean_inc_n(v___x_889_, 2);
v___x_890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_890_, 0, v___x_889_);
lean_ctor_set(v___x_890_, 1, v___x_889_);
v___x_891_ = lean_array_get_borrowed(v___x_883_, v_rlo_874_, v_v_884_);
v___x_892_ = lean_int_sub(v___x_891_, v_taus_875_);
lean_inc(v___x_892_);
v___x_893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_893_, 0, v___x_892_);
lean_ctor_set(v___x_893_, 1, v___x_892_);
lean_inc_ref(v_cQ2_876_);
v___x_894_ = l_G2Num_PilotS3c_SI_div(v_cQ2_876_, v___x_893_);
v_hi_895_ = lean_ctor_get(v___x_894_, 1);
lean_inc(v_hi_895_);
lean_dec_ref(v___x_894_);
lean_inc_ref(v___x_886_);
v___x_896_ = l_G2Num_PilotS3c_SI_mul(v___x_886_, v___x_886_);
lean_dec_ref_known(v___x_886_, 2);
v___x_897_ = l_G2Num_PilotS3c_SI_div(v___x_896_, v___x_888_);
v_kt_898_ = l_G2Num_PilotS3c_SI_div(v___x_897_, v___x_890_);
v_hi_899_ = lean_ctor_get(v_kt_898_, 1);
lean_inc(v_hi_899_);
lean_dec_ref(v_kt_898_);
v___x_900_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_901_ = lean_unsigned_to_nat(0u);
v_bs_x27_902_ = lean_array_uset(v_bs_881_, v_i_880_, v___x_901_);
v___x_903_ = lean_int_add(v_epsVs_877_, v_hi_895_);
lean_dec(v_hi_895_);
v___x_904_ = lean_array_get_borrowed(v___x_900_, v___x_878_, v_v_884_);
lean_dec(v_v_884_);
v___x_905_ = lean_int_add(v_hi_899_, v___x_903_);
lean_dec(v___x_903_);
lean_dec(v_hi_899_);
lean_inc(v___x_904_);
v___x_906_ = l_G2Num_PilotS3c_TM_addball(v___x_904_, v___x_905_);
lean_dec(v___x_905_);
v___x_907_ = ((size_t)1ULL);
v___x_908_ = lean_usize_add(v_i_880_, v___x_907_);
v___x_909_ = lean_array_uset(v_bs_x27_902_, v_i_880_, v___x_906_);
v_i_880_ = v___x_908_;
v_bs_881_ = v___x_909_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_schurS_spec__0___boxed(lean_object* v___x_911_, lean_object* v___x_912_, lean_object* v___x_913_, lean_object* v_rlo_914_, lean_object* v_taus_915_, lean_object* v_cQ2_916_, lean_object* v_epsVs_917_, lean_object* v___x_918_, lean_object* v_sz_919_, lean_object* v_i_920_, lean_object* v_bs_921_){
_start:
{
size_t v_sz_boxed_922_; size_t v_i_boxed_923_; lean_object* v_res_924_; 
v_sz_boxed_922_ = lean_unbox_usize(v_sz_919_);
lean_dec(v_sz_919_);
v_i_boxed_923_ = lean_unbox_usize(v_i_920_);
lean_dec(v_i_920_);
v_res_924_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_schurS_spec__0(v___x_911_, v___x_912_, v___x_913_, v_rlo_914_, v_taus_915_, v_cQ2_916_, v_epsVs_917_, v___x_918_, v_sz_boxed_922_, v_i_boxed_923_, v_bs_921_);
lean_dec_ref(v___x_918_);
lean_dec(v_epsVs_917_);
lean_dec(v_taus_915_);
lean_dec_ref(v_rlo_914_);
lean_dec_ref(v___x_913_);
lean_dec_ref(v___x_912_);
lean_dec_ref(v___x_911_);
return v_res_924_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_schurS___closed__0(void){
_start:
{
lean_object* v___x_925_; lean_object* v___x_926_; 
v___x_925_ = lean_unsigned_to_nat(2u);
v___x_926_ = lean_nat_to_int(v___x_925_);
return v___x_926_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_schurS(lean_object* v_r_927_, lean_object* v_f_928_, lean_object* v_lam5_929_, lean_object* v_g_930_, lean_object* v_tc_931_){
_start:
{
lean_object* v_c_932_; lean_object* v_hq_933_; lean_object* v_kap_934_; lean_object* v_cw_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v_hi_943_; lean_object* v___x_945_; uint8_t v_isShared_946_; uint8_t v_isSharedCheck_1082_; 
v_c_932_ = lean_ctor_get(v_r_927_, 4);
lean_inc_ref(v_c_932_);
v_hq_933_ = lean_ctor_get(v_r_927_, 6);
lean_inc(v_hq_933_);
v_kap_934_ = lean_ctor_get(v_r_927_, 7);
lean_inc_ref(v_kap_934_);
v_cw_935_ = lean_ctor_get(v_r_927_, 8);
lean_inc_ref(v_cw_935_);
lean_dec_ref(v_r_927_);
v___x_936_ = l_G2Num_PilotS3c_SI_mag(v_kap_934_);
lean_dec_ref(v_kap_934_);
v___x_937_ = lean_int_mul(v___x_936_, v_hq_933_);
lean_dec(v_hq_933_);
lean_dec(v___x_936_);
v___x_938_ = lean_int_neg(v___x_937_);
lean_dec(v___x_937_);
v___x_939_ = l_G2Num_PilotS3c_SQ;
v___x_940_ = lean_int_ediv(v___x_938_, v___x_939_);
lean_dec(v___x_938_);
v___x_941_ = lean_int_neg(v___x_940_);
lean_dec(v___x_940_);
v___x_942_ = l_G2Num_PilotS3c_expPt(v___x_941_);
lean_dec(v___x_941_);
v_hi_943_ = lean_ctor_get(v___x_942_, 1);
v_isSharedCheck_1082_ = !lean_is_exclusive(v___x_942_);
if (v_isSharedCheck_1082_ == 0)
{
lean_object* v_unused_1083_; 
v_unused_1083_ = lean_ctor_get(v___x_942_, 0);
lean_dec(v_unused_1083_);
v___x_945_ = v___x_942_;
v_isShared_946_ = v_isSharedCheck_1082_;
goto v_resetjp_944_;
}
else
{
lean_inc(v_hi_943_);
lean_dec(v___x_942_);
v___x_945_ = lean_box(0);
v_isShared_946_ = v_isSharedCheck_1082_;
goto v_resetjp_944_;
}
v_resetjp_944_:
{
lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_952_; 
lean_inc_ref_n(v_cw_935_, 3);
v___x_947_ = l_G2Num_PilotS3c_SI_mul(v_cw_935_, v_cw_935_);
v___x_948_ = l_G2Num_PilotS3c_SI_mul(v___x_947_, v_cw_935_);
lean_dec_ref(v___x_947_);
v___x_949_ = l_G2Num_PilotS3c_SI_mul(v___x_948_, v_cw_935_);
lean_dec_ref(v___x_948_);
v___x_950_ = l_G2Num_PilotS3c_SI_mul(v___x_949_, v_cw_935_);
lean_dec_ref(v___x_949_);
lean_inc(v_hi_943_);
if (v_isShared_946_ == 0)
{
lean_ctor_set(v___x_945_, 0, v_hi_943_);
v___x_952_ = v___x_945_;
goto v_reusejp_951_;
}
else
{
lean_object* v_reuseFailAlloc_1081_; 
v_reuseFailAlloc_1081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1081_, 0, v_hi_943_);
lean_ctor_set(v_reuseFailAlloc_1081_, 1, v_hi_943_);
v___x_952_ = v_reuseFailAlloc_1081_;
goto v_reusejp_951_;
}
v_reusejp_951_:
{
lean_object* v___x_953_; lean_object* v_hi_954_; lean_object* v___x_956_; uint8_t v_isShared_957_; uint8_t v_isSharedCheck_1079_; 
v___x_953_ = l_G2Num_PilotS3c_SI_mul(v___x_950_, v___x_952_);
lean_dec_ref(v___x_950_);
v_hi_954_ = lean_ctor_get(v___x_953_, 1);
v_isSharedCheck_1079_ = !lean_is_exclusive(v___x_953_);
if (v_isSharedCheck_1079_ == 0)
{
lean_object* v_unused_1080_; 
v_unused_1080_ = lean_ctor_get(v___x_953_, 0);
lean_dec(v_unused_1080_);
v___x_956_ = v___x_953_;
v_isShared_957_ = v_isSharedCheck_1079_;
goto v_resetjp_955_;
}
else
{
lean_inc(v_hi_954_);
lean_dec(v___x_953_);
v___x_956_ = lean_box(0);
v_isShared_957_ = v_isSharedCheck_1079_;
goto v_resetjp_955_;
}
v_resetjp_955_:
{
lean_object* v_epsV_958_; lean_object* v_dTX_959_; lean_object* v_dTXY_960_; lean_object* v_tauInf_961_; lean_object* v_cQ_962_; lean_object* v_rhos_963_; lean_object* v_rkh_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_969_; 
v_epsV_958_ = lean_ctor_get(v_tc_931_, 0);
v_dTX_959_ = lean_ctor_get(v_tc_931_, 1);
v_dTXY_960_ = lean_ctor_get(v_tc_931_, 2);
v_tauInf_961_ = lean_ctor_get(v_tc_931_, 3);
v_cQ_962_ = lean_ctor_get(v_tc_931_, 4);
v_rhos_963_ = lean_ctor_get(v_f_928_, 0);
lean_inc_ref(v_rhos_963_);
v_rkh_964_ = lean_ctor_get(v_f_928_, 3);
lean_inc_ref(v_rkh_964_);
lean_dec_ref(v_f_928_);
v___x_965_ = l_Int_instInhabited;
v___x_966_ = lean_unsigned_to_nat(0u);
v___x_967_ = lean_array_get_borrowed(v___x_965_, v_rkh_964_, v___x_966_);
lean_inc_n(v___x_967_, 2);
if (v_isShared_957_ == 0)
{
lean_ctor_set(v___x_956_, 1, v___x_967_);
lean_ctor_set(v___x_956_, 0, v___x_967_);
v___x_969_ = v___x_956_;
goto v_reusejp_968_;
}
else
{
lean_object* v_reuseFailAlloc_1078_; 
v_reuseFailAlloc_1078_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1078_, 0, v___x_967_);
lean_ctor_set(v_reuseFailAlloc_1078_, 1, v___x_967_);
v___x_969_ = v_reuseFailAlloc_1078_;
goto v_reusejp_968_;
}
v_reusejp_968_:
{
lean_object* v_denlo_970_; lean_object* v_gaps_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v_hi_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_1076_; 
v_denlo_970_ = lean_ctor_get(v_g_930_, 0);
v_gaps_971_ = lean_ctor_get(v_g_930_, 3);
lean_inc_ref(v___x_969_);
v___x_972_ = l_G2Num_PilotS3c_SI_mul(v___x_969_, v___x_969_);
lean_dec_ref(v___x_969_);
v___x_973_ = lean_array_get_borrowed(v___x_965_, v_gaps_971_, v___x_966_);
lean_inc_n(v___x_973_, 2);
v___x_974_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_974_, 0, v___x_973_);
lean_ctor_set(v___x_974_, 1, v___x_973_);
v___x_975_ = l_G2Num_PilotS3c_SI_div(v___x_972_, v___x_974_);
v___x_976_ = lean_array_get_borrowed(v___x_965_, v_denlo_970_, v___x_966_);
lean_inc_n(v___x_976_, 2);
v___x_977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_977_, 0, v___x_976_);
lean_ctor_set(v___x_977_, 1, v___x_976_);
v___x_978_ = l_G2Num_PilotS3c_SI_div(v___x_975_, v___x_977_);
v_hi_979_ = lean_ctor_get(v___x_978_, 1);
v_isSharedCheck_1076_ = !lean_is_exclusive(v___x_978_);
if (v_isSharedCheck_1076_ == 0)
{
lean_object* v_unused_1077_; 
v_unused_1077_ = lean_ctor_get(v___x_978_, 0);
lean_dec(v_unused_1077_);
v___x_981_ = v___x_978_;
v_isShared_982_ = v_isSharedCheck_1076_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_hi_979_);
lean_dec(v___x_978_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_1076_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v_taus_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v_epsVs_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v_lam1Sup_994_; lean_object* v___x_995_; lean_object* v___x_997_; 
v___x_983_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_984_ = lean_int_mul(v_tauInf_961_, v_hi_954_);
v___x_985_ = lean_int_neg(v___x_984_);
lean_dec(v___x_984_);
v___x_986_ = lean_int_ediv(v___x_985_, v___x_939_);
lean_dec(v___x_985_);
v_taus_987_ = lean_int_neg(v___x_986_);
lean_dec(v___x_986_);
v___x_988_ = lean_int_mul(v_epsV_958_, v_hi_954_);
v___x_989_ = lean_int_neg(v___x_988_);
lean_dec(v___x_988_);
v___x_990_ = lean_int_ediv(v___x_989_, v___x_939_);
lean_dec(v___x_989_);
v_epsVs_991_ = lean_int_neg(v___x_990_);
lean_dec(v___x_990_);
v___x_992_ = lean_array_get_borrowed(v___x_983_, v_rhos_963_, v___x_966_);
lean_inc(v___x_992_);
v___x_993_ = l_G2Num_PilotS3c_TM_upper(v_c_932_, v___x_992_);
v_lam1Sup_994_ = lean_int_add(v___x_993_, v_hi_979_);
lean_dec(v_hi_979_);
lean_dec(v___x_993_);
v___x_995_ = lean_int_add(v_lam1Sup_994_, v_epsVs_991_);
lean_dec(v_lam1Sup_994_);
lean_inc(v___x_995_);
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 1, v___x_995_);
lean_ctor_set(v___x_981_, 0, v___x_995_);
v___x_997_ = v___x_981_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_1075_; 
v_reuseFailAlloc_1075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1075_, 0, v___x_995_);
lean_ctor_set(v_reuseFailAlloc_1075_, 1, v___x_995_);
v___x_997_ = v_reuseFailAlloc_1075_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v_hi_1001_; lean_object* v___x_1003_; uint8_t v_isShared_1004_; uint8_t v_isSharedCheck_1073_; 
lean_inc_n(v_taus_987_, 2);
v___x_998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_998_, 0, v_taus_987_);
lean_ctor_set(v___x_998_, 1, v_taus_987_);
v___x_999_ = l_G2Num_PilotS3c_SI_mul(v___x_997_, v___x_998_);
lean_dec_ref(v___x_997_);
v___x_1000_ = l_G2Num_PilotS3c_SI_sqrt(v___x_999_);
lean_dec_ref(v___x_999_);
v_hi_1001_ = lean_ctor_get(v___x_1000_, 1);
v_isSharedCheck_1073_ = !lean_is_exclusive(v___x_1000_);
if (v_isSharedCheck_1073_ == 0)
{
lean_object* v_unused_1074_; 
v_unused_1074_ = lean_ctor_get(v___x_1000_, 0);
lean_dec(v_unused_1074_);
v___x_1003_ = v___x_1000_;
v_isShared_1004_ = v_isSharedCheck_1073_;
goto v_resetjp_1002_;
}
else
{
lean_inc(v_hi_1001_);
lean_dec(v___x_1000_);
v___x_1003_ = lean_box(0);
v_isShared_1004_ = v_isSharedCheck_1073_;
goto v_resetjp_1002_;
}
v_resetjp_1002_:
{
size_t v_sz_1005_; size_t v___x_1006_; lean_object* v_rlo_1007_; lean_object* v___y_1009_; lean_object* v___y_1010_; lean_object* v___y_1011_; lean_object* v___y_1012_; lean_object* v___y_1053_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; uint8_t v___x_1072_; 
v_sz_1005_ = lean_array_size(v_rhos_963_);
v___x_1006_ = ((size_t)0ULL);
lean_inc_ref(v_rhos_963_);
v_rlo_1007_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__9(v_c_932_, v_sz_1005_, v___x_1006_, v_rhos_963_);
v___x_1068_ = lean_int_mul(v_cQ_962_, v_hi_954_);
v___x_1069_ = lean_int_neg(v___x_1068_);
lean_dec(v___x_1068_);
v___x_1070_ = lean_int_ediv(v___x_1069_, v___x_939_);
lean_dec(v___x_1069_);
v___x_1071_ = lean_int_neg(v___x_1070_);
lean_dec(v___x_1070_);
v___x_1072_ = lean_int_dec_le(v___x_1071_, v_hi_1001_);
if (v___x_1072_ == 0)
{
lean_dec(v___x_1071_);
v___y_1053_ = v_hi_1001_;
goto v___jp_1052_;
}
else
{
lean_dec(v_hi_1001_);
v___y_1053_ = v___x_1071_;
goto v___jp_1052_;
}
v___jp_1008_:
{
size_t v_sz_1013_; lean_object* v_llo_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; uint8_t v___x_1039_; 
v_sz_1013_ = lean_array_size(v___y_1011_);
lean_inc_ref_n(v___y_1011_, 2);
v_llo_1014_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__9(v_c_932_, v_sz_1013_, v___x_1006_, v___y_1011_);
v___x_1015_ = lean_int_mul(v_dTX_959_, v_hi_954_);
v___x_1016_ = lean_int_neg(v___x_1015_);
lean_dec(v___x_1015_);
v___x_1017_ = lean_int_ediv(v___x_1016_, v___x_939_);
lean_dec(v___x_1016_);
v___x_1018_ = lean_int_neg(v___x_1017_);
lean_dec(v___x_1017_);
v___x_1019_ = lean_int_mul(v_dTXY_960_, v_hi_954_);
v___x_1020_ = lean_int_neg(v___x_1019_);
lean_dec(v___x_1019_);
v___x_1021_ = lean_int_ediv(v___x_1020_, v___x_939_);
lean_dec(v___x_1020_);
v___x_1022_ = lean_int_neg(v___x_1021_);
lean_dec(v___x_1021_);
v___x_1023_ = lean_unsigned_to_nat(1u);
v___x_1024_ = lean_array_get_borrowed(v___x_983_, v___y_1011_, v___x_1023_);
v___x_1025_ = lean_unsigned_to_nat(3u);
v___x_1026_ = lean_array_get_borrowed(v___x_983_, v___y_1011_, v___x_1025_);
lean_inc(v___x_1026_);
lean_inc_n(v___x_1024_, 2);
v___x_1027_ = l_G2Num_PilotS3c_TM_add(v___x_1024_, v___x_1026_);
v___x_1028_ = lean_unsigned_to_nat(2u);
v___x_1029_ = lean_obj_once(&l_G2Num_CertSJ3Y_schurS___closed__0, &l_G2Num_CertSJ3Y_schurS___closed__0_once, _init_l_G2Num_CertSJ3Y_schurS___closed__0);
v___x_1030_ = lean_array_get_borrowed(v___x_983_, v___y_1011_, v___x_1028_);
lean_inc(v___x_1030_);
v___x_1031_ = l_G2Num_PilotS3c_TM_smulN(v___x_1029_, v___x_1030_);
v___x_1032_ = l_G2Num_PilotS3c_TM_sub(v___x_1027_, v___x_1031_);
v___x_1033_ = l_G2Num_PilotS3c_TM_lower(v_c_932_, v___x_1032_);
v___x_1034_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__19(v_c_932_, v_sz_1013_, v___x_1006_, v___y_1011_);
v___x_1035_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_1036_ = lean_array_get_borrowed(v___x_983_, v___y_1011_, v___x_966_);
lean_inc(v___x_1036_);
v___x_1037_ = l_G2Num_PilotS3c_TM_sub(v___x_1036_, v___x_1024_);
v___x_1038_ = l_G2Num_PilotS3c_TM_lower(v_c_932_, v___x_1037_);
v___x_1039_ = lean_int_dec_lt(v___x_1035_, v___x_1038_);
lean_dec(v___x_1038_);
if (v___x_1039_ == 0)
{
lean_object* v___x_1040_; 
lean_dec_ref(v_c_932_);
v___x_1040_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v___x_1040_, 0, v_hi_954_);
lean_ctor_set(v___x_1040_, 1, v_taus_987_);
lean_ctor_set(v___x_1040_, 2, v_epsVs_991_);
lean_ctor_set(v___x_1040_, 3, v___x_1018_);
lean_ctor_set(v___x_1040_, 4, v___x_1022_);
lean_ctor_set(v___x_1040_, 5, v_rlo_1007_);
lean_ctor_set(v___x_1040_, 6, v___y_1009_);
lean_ctor_set(v___x_1040_, 7, v___y_1010_);
lean_ctor_set(v___x_1040_, 8, v___y_1011_);
lean_ctor_set(v___x_1040_, 9, v___y_1012_);
lean_ctor_set(v___x_1040_, 10, v___x_1033_);
lean_ctor_set(v___x_1040_, 11, v_llo_1014_);
lean_ctor_set(v___x_1040_, 12, v___x_1034_);
lean_ctor_set_uint8(v___x_1040_, sizeof(void*)*13, v___x_1039_);
return v___x_1040_;
}
else
{
lean_object* v___x_1041_; lean_object* v___x_1042_; uint8_t v___x_1043_; 
lean_inc(v___x_1030_);
lean_inc(v___x_1024_);
v___x_1041_ = l_G2Num_PilotS3c_TM_sub(v___x_1024_, v___x_1030_);
v___x_1042_ = l_G2Num_PilotS3c_TM_lower(v_c_932_, v___x_1041_);
v___x_1043_ = lean_int_dec_lt(v___x_1035_, v___x_1042_);
lean_dec(v___x_1042_);
if (v___x_1043_ == 0)
{
lean_object* v___x_1044_; 
lean_dec_ref(v_c_932_);
v___x_1044_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v___x_1044_, 0, v_hi_954_);
lean_ctor_set(v___x_1044_, 1, v_taus_987_);
lean_ctor_set(v___x_1044_, 2, v_epsVs_991_);
lean_ctor_set(v___x_1044_, 3, v___x_1018_);
lean_ctor_set(v___x_1044_, 4, v___x_1022_);
lean_ctor_set(v___x_1044_, 5, v_rlo_1007_);
lean_ctor_set(v___x_1044_, 6, v___y_1009_);
lean_ctor_set(v___x_1044_, 7, v___y_1010_);
lean_ctor_set(v___x_1044_, 8, v___y_1011_);
lean_ctor_set(v___x_1044_, 9, v___y_1012_);
lean_ctor_set(v___x_1044_, 10, v___x_1033_);
lean_ctor_set(v___x_1044_, 11, v_llo_1014_);
lean_ctor_set(v___x_1044_, 12, v___x_1034_);
lean_ctor_set_uint8(v___x_1044_, sizeof(void*)*13, v___x_1043_);
return v___x_1044_;
}
else
{
lean_object* v___x_1045_; lean_object* v___x_1046_; uint8_t v___x_1047_; 
lean_inc(v___x_1026_);
lean_inc(v___x_1030_);
v___x_1045_ = l_G2Num_PilotS3c_TM_sub(v___x_1030_, v___x_1026_);
v___x_1046_ = l_G2Num_PilotS3c_TM_lower(v_c_932_, v___x_1045_);
lean_dec_ref(v_c_932_);
v___x_1047_ = lean_int_dec_lt(v___x_1035_, v___x_1046_);
lean_dec(v___x_1046_);
if (v___x_1047_ == 0)
{
lean_object* v___x_1048_; 
v___x_1048_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v___x_1048_, 0, v_hi_954_);
lean_ctor_set(v___x_1048_, 1, v_taus_987_);
lean_ctor_set(v___x_1048_, 2, v_epsVs_991_);
lean_ctor_set(v___x_1048_, 3, v___x_1018_);
lean_ctor_set(v___x_1048_, 4, v___x_1022_);
lean_ctor_set(v___x_1048_, 5, v_rlo_1007_);
lean_ctor_set(v___x_1048_, 6, v___y_1009_);
lean_ctor_set(v___x_1048_, 7, v___y_1010_);
lean_ctor_set(v___x_1048_, 8, v___y_1011_);
lean_ctor_set(v___x_1048_, 9, v___y_1012_);
lean_ctor_set(v___x_1048_, 10, v___x_1033_);
lean_ctor_set(v___x_1048_, 11, v_llo_1014_);
lean_ctor_set(v___x_1048_, 12, v___x_1034_);
lean_ctor_set_uint8(v___x_1048_, sizeof(void*)*13, v___x_1047_);
return v___x_1048_;
}
else
{
lean_object* v___x_1049_; uint8_t v___x_1050_; lean_object* v___x_1051_; 
v___x_1049_ = lean_array_get(v___x_965_, v_llo_1014_, v___x_1025_);
v___x_1050_ = lean_int_dec_lt(v___y_1012_, v___x_1049_);
lean_dec(v___x_1049_);
v___x_1051_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v___x_1051_, 0, v_hi_954_);
lean_ctor_set(v___x_1051_, 1, v_taus_987_);
lean_ctor_set(v___x_1051_, 2, v_epsVs_991_);
lean_ctor_set(v___x_1051_, 3, v___x_1018_);
lean_ctor_set(v___x_1051_, 4, v___x_1022_);
lean_ctor_set(v___x_1051_, 5, v_rlo_1007_);
lean_ctor_set(v___x_1051_, 6, v___y_1009_);
lean_ctor_set(v___x_1051_, 7, v___y_1010_);
lean_ctor_set(v___x_1051_, 8, v___y_1011_);
lean_ctor_set(v___x_1051_, 9, v___y_1012_);
lean_ctor_set(v___x_1051_, 10, v___x_1033_);
lean_ctor_set(v___x_1051_, 11, v_llo_1014_);
lean_ctor_set(v___x_1051_, 12, v___x_1034_);
lean_ctor_set_uint8(v___x_1051_, sizeof(void*)*13, v___x_1050_);
return v___x_1051_;
}
}
}
}
v___jp_1052_:
{
lean_object* v___x_1055_; 
lean_inc_n(v___y_1053_, 2);
if (v_isShared_1004_ == 0)
{
lean_ctor_set(v___x_1003_, 1, v___y_1053_);
lean_ctor_set(v___x_1003_, 0, v___y_1053_);
v___x_1055_ = v___x_1003_;
goto v_reusejp_1054_;
}
else
{
lean_object* v_reuseFailAlloc_1067_; 
v_reuseFailAlloc_1067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1067_, 0, v___y_1053_);
lean_ctor_set(v_reuseFailAlloc_1067_, 1, v___y_1053_);
v___x_1055_ = v_reuseFailAlloc_1067_;
goto v_reusejp_1054_;
}
v_reusejp_1054_:
{
lean_object* v_cQ2_1056_; lean_object* v___x_1057_; size_t v_sz_1058_; lean_object* v_lamT_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v_hi_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; uint8_t v___x_1066_; 
lean_inc_ref(v___x_1055_);
v_cQ2_1056_ = l_G2Num_PilotS3c_SI_mul(v___x_1055_, v___x_1055_);
lean_dec_ref(v___x_1055_);
v___x_1057_ = lean_obj_once(&l_G2Num_CertSJ3Y_setupS___closed__0, &l_G2Num_CertSJ3Y_setupS___closed__0_once, _init_l_G2Num_CertSJ3Y_setupS___closed__0);
v_sz_1058_ = lean_usize_once(&l_G2Num_CertSJ3Y_setupS___closed__1, &l_G2Num_CertSJ3Y_setupS___closed__1_once, _init_l_G2Num_CertSJ3Y_setupS___closed__1);
lean_inc_ref_n(v_cQ2_1056_, 2);
v_lamT_1059_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_schurS_spec__0(v_rkh_964_, v_gaps_971_, v_denlo_970_, v_rlo_1007_, v_taus_987_, v_cQ2_1056_, v_epsVs_991_, v_rhos_963_, v_sz_1058_, v___x_1006_, v___x_1057_);
lean_dec_ref(v_rhos_963_);
lean_dec_ref(v_rkh_964_);
v___x_1060_ = lean_int_sub(v_lam5_929_, v_taus_987_);
lean_inc(v___x_1060_);
v___x_1061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1061_, 0, v___x_1060_);
lean_ctor_set(v___x_1061_, 1, v___x_1060_);
v___x_1062_ = l_G2Num_PilotS3c_SI_div(v_cQ2_1056_, v___x_1061_);
v_hi_1063_ = lean_ctor_get(v___x_1062_, 1);
lean_inc(v_hi_1063_);
lean_dec_ref(v___x_1062_);
v___x_1064_ = lean_int_add(v_lam5_929_, v_epsVs_991_);
v___x_1065_ = lean_int_add(v___x_1064_, v_hi_1063_);
lean_dec(v_hi_1063_);
lean_dec(v___x_1064_);
v___x_1066_ = lean_int_dec_le(v___x_1065_, v_taus_987_);
if (v___x_1066_ == 0)
{
v___y_1009_ = v___y_1053_;
v___y_1010_ = v_cQ2_1056_;
v___y_1011_ = v_lamT_1059_;
v___y_1012_ = v___x_1065_;
goto v___jp_1008_;
}
else
{
lean_dec(v___x_1065_);
lean_inc(v_taus_987_);
v___y_1009_ = v___y_1053_;
v___y_1010_ = v_cQ2_1056_;
v___y_1011_ = v_lamT_1059_;
v___y_1012_ = v_taus_987_;
goto v___jp_1008_;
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
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_schurS___boxed(lean_object* v_r_1084_, lean_object* v_f_1085_, lean_object* v_lam5_1086_, lean_object* v_g_1087_, lean_object* v_tc_1088_){
_start:
{
lean_object* v_res_1089_; 
v_res_1089_ = l_G2Num_CertSJ3Y_schurS(v_r_1084_, v_f_1085_, v_lam5_1086_, v_g_1087_, v_tc_1088_);
lean_dec_ref(v_tc_1088_);
lean_dec_ref(v_g_1087_);
lean_dec(v_lam5_1086_);
return v_res_1089_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_schurOk1R_spec__0(lean_object* v_s_1090_, lean_object* v_as_1091_, size_t v_i_1092_, size_t v_stop_1093_){
_start:
{
uint8_t v___x_1094_; 
v___x_1094_ = lean_usize_dec_eq(v_i_1092_, v_stop_1093_);
if (v___x_1094_ == 0)
{
lean_object* v_taus_1095_; lean_object* v___x_1096_; uint8_t v___x_1097_; 
v_taus_1095_ = lean_ctor_get(v_s_1090_, 1);
v___x_1096_ = lean_array_uget_borrowed(v_as_1091_, v_i_1092_);
v___x_1097_ = lean_int_dec_lt(v_taus_1095_, v___x_1096_);
if (v___x_1097_ == 0)
{
uint8_t v___x_1098_; 
v___x_1098_ = 1;
return v___x_1098_;
}
else
{
size_t v___x_1099_; size_t v___x_1100_; 
v___x_1099_ = ((size_t)1ULL);
v___x_1100_ = lean_usize_add(v_i_1092_, v___x_1099_);
v_i_1092_ = v___x_1100_;
goto _start;
}
}
else
{
uint8_t v___x_1102_; 
v___x_1102_ = 0;
return v___x_1102_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_schurOk1R_spec__0___boxed(lean_object* v_s_1103_, lean_object* v_as_1104_, lean_object* v_i_1105_, lean_object* v_stop_1106_){
_start:
{
size_t v_i_boxed_1107_; size_t v_stop_boxed_1108_; uint8_t v_res_1109_; lean_object* v_r_1110_; 
v_i_boxed_1107_ = lean_unbox_usize(v_i_1105_);
lean_dec(v_i_1105_);
v_stop_boxed_1108_ = lean_unbox_usize(v_stop_1106_);
lean_dec(v_stop_1106_);
v_res_1109_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_schurOk1R_spec__0(v_s_1103_, v_as_1104_, v_i_boxed_1107_, v_stop_boxed_1108_);
lean_dec_ref(v_as_1104_);
lean_dec_ref(v_s_1103_);
v_r_1110_ = lean_box(v_res_1109_);
return v_r_1110_;
}
}
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_schurOk1R(lean_object* v_lam5_1111_, lean_object* v_s_1112_){
_start:
{
lean_object* v_taus_1113_; lean_object* v_rlo_1114_; lean_object* v___x_1119_; lean_object* v___x_1120_; uint8_t v___x_1121_; 
v_taus_1113_ = lean_ctor_get(v_s_1112_, 1);
v_rlo_1114_ = lean_ctor_get(v_s_1112_, 5);
v___x_1119_ = lean_unsigned_to_nat(0u);
v___x_1120_ = lean_array_get_size(v_rlo_1114_);
v___x_1121_ = lean_nat_dec_lt(v___x_1119_, v___x_1120_);
if (v___x_1121_ == 0)
{
goto v___jp_1115_;
}
else
{
if (v___x_1121_ == 0)
{
goto v___jp_1115_;
}
else
{
size_t v___x_1122_; size_t v___x_1123_; uint8_t v___x_1124_; 
v___x_1122_ = ((size_t)0ULL);
v___x_1123_ = lean_usize_of_nat(v___x_1120_);
v___x_1124_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_schurOk1R_spec__0(v_s_1112_, v_rlo_1114_, v___x_1122_, v___x_1123_);
if (v___x_1124_ == 0)
{
goto v___jp_1115_;
}
else
{
uint8_t v___x_1125_; 
v___x_1125_ = 0;
return v___x_1125_;
}
}
}
v___jp_1115_:
{
uint8_t v___x_1116_; 
v___x_1116_ = lean_int_dec_lt(v_taus_1113_, v_lam5_1111_);
if (v___x_1116_ == 0)
{
return v___x_1116_;
}
else
{
lean_object* v___x_1117_; uint8_t v___x_1118_; 
v___x_1117_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_1118_ = lean_int_dec_le(v___x_1117_, v_taus_1113_);
return v___x_1118_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_schurOk1R___boxed(lean_object* v_lam5_1126_, lean_object* v_s_1127_){
_start:
{
uint8_t v_res_1128_; lean_object* v_r_1129_; 
v_res_1128_ = l_G2Num_CertSJ3Y_schurOk1R(v_lam5_1126_, v_s_1127_);
lean_dec_ref(v_s_1127_);
lean_dec(v_lam5_1126_);
v_r_1129_ = lean_box(v_res_1128_);
return v_r_1129_;
}
}
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_schurOk2R(lean_object* v_s_1130_){
_start:
{
lean_object* v_llo_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; uint8_t v___x_1134_; 
v_llo_1131_ = lean_ctor_get(v_s_1130_, 11);
v___x_1132_ = lean_unsigned_to_nat(0u);
v___x_1133_ = lean_array_get_size(v_llo_1131_);
v___x_1134_ = lean_nat_dec_lt(v___x_1132_, v___x_1133_);
if (v___x_1134_ == 0)
{
uint8_t v___x_1135_; 
v___x_1135_ = 1;
return v___x_1135_;
}
else
{
if (v___x_1134_ == 0)
{
return v___x_1134_;
}
else
{
size_t v___x_1136_; size_t v___x_1137_; uint8_t v___x_1138_; 
v___x_1136_ = ((size_t)0ULL);
v___x_1137_ = lean_usize_of_nat(v___x_1133_);
v___x_1138_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_schurOk1R_spec__0(v_s_1130_, v_llo_1131_, v___x_1136_, v___x_1137_);
if (v___x_1138_ == 0)
{
return v___x_1134_;
}
else
{
uint8_t v___x_1139_; 
v___x_1139_ = 0;
return v___x_1139_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_schurOk2R___boxed(lean_object* v_s_1140_){
_start:
{
uint8_t v_res_1141_; lean_object* v_r_1142_; 
v_res_1141_ = l_G2Num_CertSJ3Y_schurOk2R(v_s_1140_);
lean_dec_ref(v_s_1140_);
v_r_1142_ = lean_box(v_res_1141_);
return v_r_1142_;
}
}
static lean_object* _init_l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1143_; lean_object* v___x_1144_; 
v___x_1143_ = lean_unsigned_to_nat(1u);
v___x_1144_ = lean_nat_to_int(v___x_1143_);
return v___x_1144_;
}
}
static lean_object* _init_l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1145_; lean_object* v___x_1146_; 
v___x_1145_ = lean_obj_once(&l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__0, &l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__0_once, _init_l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__0);
v___x_1146_ = l_G2Num_PilotS3c_SI_ofInt(v___x_1145_);
return v___x_1146_;
}
}
static lean_object* _init_l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_1147_; lean_object* v___x_1148_; 
v___x_1147_ = lean_obj_once(&l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__1, &l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__1_once, _init_l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__1);
v___x_1148_ = l_G2Num_PilotS3c_TM_ofSI(v___x_1147_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0(lean_object* v_c_1149_, lean_object* v_r_1150_, lean_object* v_k_1151_, lean_object* v_nrm2_1152_, lean_object* v_x_1153_, lean_object* v_x_1154_){
_start:
{
if (lean_obj_tag(v_x_1154_) == 0)
{
lean_dec_ref(v_c_1149_);
return v_x_1153_;
}
else
{
lean_object* v_head_1155_; lean_object* v_tail_1156_; lean_object* v___y_1158_; lean_object* v___y_1168_; lean_object* v_VF_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v_g0_1183_; uint8_t v___x_1184_; 
v_head_1155_ = lean_ctor_get(v_x_1154_, 0);
v_tail_1156_ = lean_ctor_get(v_x_1154_, 1);
v_VF_1174_ = lean_ctor_get(v_r_1150_, 21);
v___x_1175_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_1176_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_1177_ = lean_array_get_borrowed(v___x_1175_, v_VF_1174_, v_k_1151_);
v___x_1178_ = lean_array_get_borrowed(v___x_1175_, v_VF_1174_, v_head_1155_);
lean_inc(v___x_1178_);
lean_inc(v___x_1177_);
v___x_1179_ = l_G2Num_PilotS3c_vdot(v_c_1149_, v___x_1177_, v___x_1178_);
v___x_1180_ = lean_array_get_borrowed(v___x_1176_, v_nrm2_1152_, v_k_1151_);
lean_inc(v___x_1180_);
lean_inc_ref_n(v_c_1149_, 2);
v___x_1181_ = l_G2Num_PilotS3c_TM_mul(v_c_1149_, v___x_1179_, v___x_1180_);
v___x_1182_ = lean_array_get_borrowed(v___x_1176_, v_nrm2_1152_, v_head_1155_);
lean_inc(v___x_1182_);
v_g0_1183_ = l_G2Num_PilotS3c_TM_mul(v_c_1149_, v___x_1181_, v___x_1182_);
v___x_1184_ = lean_nat_dec_eq(v_k_1151_, v_head_1155_);
if (v___x_1184_ == 0)
{
v___y_1168_ = v_g0_1183_;
goto v___jp_1167_;
}
else
{
lean_object* v___x_1185_; lean_object* v___x_1186_; 
v___x_1185_ = lean_obj_once(&l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__2, &l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__2_once, _init_l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__2);
v___x_1186_ = l_G2Num_PilotS3c_TM_sub(v_g0_1183_, v___x_1185_);
v___y_1168_ = v___x_1186_;
goto v___jp_1167_;
}
v___jp_1157_:
{
lean_object* v_mg_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; 
v_mg_1159_ = lean_nat_to_int(v___y_1158_);
v___x_1160_ = lean_int_mul(v_mg_1159_, v_mg_1159_);
lean_dec(v_mg_1159_);
v___x_1161_ = lean_int_neg(v___x_1160_);
lean_dec(v___x_1160_);
v___x_1162_ = l_G2Num_PilotS3c_SQ;
v___x_1163_ = lean_int_ediv(v___x_1161_, v___x_1162_);
lean_dec(v___x_1161_);
v___x_1164_ = lean_int_neg(v___x_1163_);
lean_dec(v___x_1163_);
v___x_1165_ = lean_int_add(v_x_1153_, v___x_1164_);
lean_dec(v___x_1164_);
lean_dec(v_x_1153_);
v_x_1153_ = v___x_1165_;
v_x_1154_ = v_tail_1156_;
goto _start;
}
v___jp_1167_:
{
lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; uint8_t v___x_1173_; 
lean_inc_ref(v___y_1168_);
v___x_1169_ = l_G2Num_PilotS3c_TM_lower(v_c_1149_, v___y_1168_);
v___x_1170_ = lean_nat_abs(v___x_1169_);
lean_dec(v___x_1169_);
v___x_1171_ = l_G2Num_PilotS3c_TM_upper(v_c_1149_, v___y_1168_);
v___x_1172_ = lean_nat_abs(v___x_1171_);
lean_dec(v___x_1171_);
v___x_1173_ = lean_nat_dec_le(v___x_1170_, v___x_1172_);
if (v___x_1173_ == 0)
{
lean_dec(v___x_1172_);
v___y_1158_ = v___x_1170_;
goto v___jp_1157_;
}
else
{
lean_dec(v___x_1170_);
v___y_1158_ = v___x_1172_;
goto v___jp_1157_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___boxed(lean_object* v_c_1187_, lean_object* v_r_1188_, lean_object* v_k_1189_, lean_object* v_nrm2_1190_, lean_object* v_x_1191_, lean_object* v_x_1192_){
_start:
{
lean_object* v_res_1193_; 
v_res_1193_ = l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0(v_c_1187_, v_r_1188_, v_k_1189_, v_nrm2_1190_, v_x_1191_, v_x_1192_);
lean_dec(v_x_1192_);
lean_dec_ref(v_nrm2_1190_);
lean_dec(v_k_1189_);
lean_dec_ref(v_r_1188_);
return v_res_1193_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0(lean_object* v_c_1194_, lean_object* v_r_1195_, lean_object* v_k_1196_, lean_object* v_nrm2_1197_, lean_object* v_x_1198_, lean_object* v_x_1199_){
_start:
{
if (lean_obj_tag(v_x_1199_) == 0)
{
lean_dec_ref(v_c_1194_);
lean_inc(v_x_1198_);
return v_x_1198_;
}
else
{
lean_object* v_head_1200_; lean_object* v_tail_1201_; lean_object* v___y_1203_; lean_object* v___y_1213_; lean_object* v_VF_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v_g0_1228_; uint8_t v___x_1229_; 
v_head_1200_ = lean_ctor_get(v_x_1199_, 0);
v_tail_1201_ = lean_ctor_get(v_x_1199_, 1);
v_VF_1219_ = lean_ctor_get(v_r_1195_, 21);
v___x_1220_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_1221_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_1222_ = lean_array_get_borrowed(v___x_1220_, v_VF_1219_, v_k_1196_);
v___x_1223_ = lean_array_get_borrowed(v___x_1220_, v_VF_1219_, v_head_1200_);
lean_inc(v___x_1223_);
lean_inc(v___x_1222_);
v___x_1224_ = l_G2Num_PilotS3c_vdot(v_c_1194_, v___x_1222_, v___x_1223_);
v___x_1225_ = lean_array_get_borrowed(v___x_1221_, v_nrm2_1197_, v_k_1196_);
lean_inc(v___x_1225_);
lean_inc_ref_n(v_c_1194_, 2);
v___x_1226_ = l_G2Num_PilotS3c_TM_mul(v_c_1194_, v___x_1224_, v___x_1225_);
v___x_1227_ = lean_array_get_borrowed(v___x_1221_, v_nrm2_1197_, v_head_1200_);
lean_inc(v___x_1227_);
v_g0_1228_ = l_G2Num_PilotS3c_TM_mul(v_c_1194_, v___x_1226_, v___x_1227_);
v___x_1229_ = lean_nat_dec_eq(v_k_1196_, v_head_1200_);
if (v___x_1229_ == 0)
{
v___y_1213_ = v_g0_1228_;
goto v___jp_1212_;
}
else
{
lean_object* v___x_1230_; lean_object* v___x_1231_; 
v___x_1230_ = lean_obj_once(&l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__2, &l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__2_once, _init_l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__2);
v___x_1231_ = l_G2Num_PilotS3c_TM_sub(v_g0_1228_, v___x_1230_);
v___y_1213_ = v___x_1231_;
goto v___jp_1212_;
}
v___jp_1202_:
{
lean_object* v_mg_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; 
v_mg_1204_ = lean_nat_to_int(v___y_1203_);
v___x_1205_ = lean_int_mul(v_mg_1204_, v_mg_1204_);
lean_dec(v_mg_1204_);
v___x_1206_ = lean_int_neg(v___x_1205_);
lean_dec(v___x_1205_);
v___x_1207_ = l_G2Num_PilotS3c_SQ;
v___x_1208_ = lean_int_ediv(v___x_1206_, v___x_1207_);
lean_dec(v___x_1206_);
v___x_1209_ = lean_int_neg(v___x_1208_);
lean_dec(v___x_1208_);
v___x_1210_ = lean_int_add(v_x_1198_, v___x_1209_);
lean_dec(v___x_1209_);
v___x_1211_ = l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0(v_c_1194_, v_r_1195_, v_k_1196_, v_nrm2_1197_, v___x_1210_, v_tail_1201_);
return v___x_1211_;
}
v___jp_1212_:
{
lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; uint8_t v___x_1218_; 
lean_inc_ref(v___y_1213_);
v___x_1214_ = l_G2Num_PilotS3c_TM_lower(v_c_1194_, v___y_1213_);
v___x_1215_ = lean_nat_abs(v___x_1214_);
lean_dec(v___x_1214_);
v___x_1216_ = l_G2Num_PilotS3c_TM_upper(v_c_1194_, v___y_1213_);
v___x_1217_ = lean_nat_abs(v___x_1216_);
lean_dec(v___x_1216_);
v___x_1218_ = lean_nat_dec_le(v___x_1215_, v___x_1217_);
if (v___x_1218_ == 0)
{
lean_dec(v___x_1217_);
v___y_1203_ = v___x_1215_;
goto v___jp_1202_;
}
else
{
lean_dec(v___x_1215_);
v___y_1203_ = v___x_1217_;
goto v___jp_1202_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0___boxed(lean_object* v_c_1232_, lean_object* v_r_1233_, lean_object* v_k_1234_, lean_object* v_nrm2_1235_, lean_object* v_x_1236_, lean_object* v_x_1237_){
_start:
{
lean_object* v_res_1238_; 
v_res_1238_ = l_List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0(v_c_1232_, v_r_1233_, v_k_1234_, v_nrm2_1235_, v_x_1236_, v_x_1237_);
lean_dec(v_x_1237_);
lean_dec(v_x_1236_);
lean_dec_ref(v_nrm2_1235_);
lean_dec(v_k_1234_);
lean_dec_ref(v_r_1233_);
return v_res_1238_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__1(lean_object* v_c_1239_, lean_object* v_r_1240_, lean_object* v_nrm2_1241_, lean_object* v_x_1242_, lean_object* v_x_1243_){
_start:
{
if (lean_obj_tag(v_x_1243_) == 0)
{
lean_dec_ref(v_c_1239_);
return v_x_1242_;
}
else
{
lean_object* v_head_1244_; lean_object* v_tail_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; 
v_head_1244_ = lean_ctor_get(v_x_1243_, 0);
v_tail_1245_ = lean_ctor_get(v_x_1243_, 1);
v___x_1246_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2___closed__0);
lean_inc_ref(v_c_1239_);
v___x_1247_ = l_List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0(v_c_1239_, v_r_1240_, v_head_1244_, v_nrm2_1241_, v_x_1242_, v___x_1246_);
lean_dec(v_x_1242_);
v_x_1242_ = v___x_1247_;
v_x_1243_ = v_tail_1245_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__1___boxed(lean_object* v_c_1249_, lean_object* v_r_1250_, lean_object* v_nrm2_1251_, lean_object* v_x_1252_, lean_object* v_x_1253_){
_start:
{
lean_object* v_res_1254_; 
v_res_1254_ = l_List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__1(v_c_1249_, v_r_1250_, v_nrm2_1251_, v_x_1252_, v_x_1253_);
lean_dec(v_x_1253_);
lean_dec_ref(v_nrm2_1251_);
lean_dec_ref(v_r_1250_);
return v_res_1254_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__4(lean_object* v_s_1255_, lean_object* v_schur_1256_, size_t v_sz_1257_, size_t v_i_1258_, lean_object* v_bs_1259_){
_start:
{
uint8_t v___x_1260_; 
v___x_1260_ = lean_usize_dec_lt(v_i_1258_, v_sz_1257_);
if (v___x_1260_ == 0)
{
return v_bs_1259_;
}
else
{
lean_object* v_taus_1261_; lean_object* v_cQs_1262_; lean_object* v_llo_1263_; lean_object* v_v_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v_hi_1271_; lean_object* v___x_1272_; lean_object* v_bs_x27_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; size_t v___x_1276_; size_t v___x_1277_; lean_object* v___x_1278_; 
v_taus_1261_ = lean_ctor_get(v_s_1255_, 1);
v_cQs_1262_ = lean_ctor_get(v_s_1255_, 6);
v_llo_1263_ = lean_ctor_get(v_s_1255_, 11);
v_v_1264_ = lean_array_uget(v_bs_1259_, v_i_1258_);
v___x_1265_ = l_Int_instInhabited;
lean_inc_n(v_cQs_1262_, 2);
v___x_1266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1266_, 0, v_cQs_1262_);
lean_ctor_set(v___x_1266_, 1, v_cQs_1262_);
v___x_1267_ = lean_array_get_borrowed(v___x_1265_, v_llo_1263_, v_v_1264_);
v___x_1268_ = lean_int_sub(v___x_1267_, v_taus_1261_);
lean_inc(v___x_1268_);
v___x_1269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1269_, 0, v___x_1268_);
lean_ctor_set(v___x_1269_, 1, v___x_1268_);
v___x_1270_ = l_G2Num_PilotS3c_SI_div(v___x_1266_, v___x_1269_);
v_hi_1271_ = lean_ctor_get(v___x_1270_, 1);
lean_inc(v_hi_1271_);
lean_dec_ref(v___x_1270_);
v___x_1272_ = lean_unsigned_to_nat(0u);
v_bs_x27_1273_ = lean_array_uset(v_bs_1259_, v_i_1258_, v___x_1272_);
v___x_1274_ = lean_array_get_borrowed(v___x_1265_, v_schur_1256_, v_v_1264_);
lean_dec(v_v_1264_);
v___x_1275_ = lean_int_add(v_hi_1271_, v___x_1274_);
lean_dec(v_hi_1271_);
v___x_1276_ = ((size_t)1ULL);
v___x_1277_ = lean_usize_add(v_i_1258_, v___x_1276_);
v___x_1278_ = lean_array_uset(v_bs_x27_1273_, v_i_1258_, v___x_1275_);
v_i_1258_ = v___x_1277_;
v_bs_1259_ = v___x_1278_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__4___boxed(lean_object* v_s_1280_, lean_object* v_schur_1281_, lean_object* v_sz_1282_, lean_object* v_i_1283_, lean_object* v_bs_1284_){
_start:
{
size_t v_sz_boxed_1285_; size_t v_i_boxed_1286_; lean_object* v_res_1287_; 
v_sz_boxed_1285_ = lean_unbox_usize(v_sz_1282_);
lean_dec(v_sz_1282_);
v_i_boxed_1286_ = lean_unbox_usize(v_i_1283_);
lean_dec(v_i_1283_);
v_res_1287_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__4(v_s_1280_, v_schur_1281_, v_sz_boxed_1285_, v_i_boxed_1286_, v_bs_1284_);
lean_dec_ref(v_schur_1281_);
lean_dec_ref(v_s_1280_);
return v_res_1287_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__2(lean_object* v_f_1288_, lean_object* v_g_1289_, size_t v_sz_1290_, size_t v_i_1291_, lean_object* v_bs_1292_){
_start:
{
uint8_t v___x_1293_; 
v___x_1293_ = lean_usize_dec_lt(v_i_1291_, v_sz_1290_);
if (v___x_1293_ == 0)
{
return v_bs_1292_;
}
else
{
lean_object* v_rkh_1294_; lean_object* v_v_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v_sqd_1299_; lean_object* v_gaps_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v_hi_1307_; lean_object* v___x_1308_; lean_object* v_bs_x27_1309_; size_t v___x_1310_; size_t v___x_1311_; lean_object* v___x_1312_; 
v_rkh_1294_ = lean_ctor_get(v_f_1288_, 3);
v_v_1295_ = lean_array_uget_borrowed(v_bs_1292_, v_i_1291_);
v___x_1296_ = l_Int_instInhabited;
v___x_1297_ = lean_array_get_borrowed(v___x_1296_, v_rkh_1294_, v_v_1295_);
lean_inc_n(v___x_1297_, 2);
v___x_1298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1298_, 0, v___x_1297_);
lean_ctor_set(v___x_1298_, 1, v___x_1297_);
v_sqd_1299_ = lean_ctor_get(v_g_1289_, 1);
v_gaps_1300_ = lean_ctor_get(v_g_1289_, 3);
v___x_1301_ = l_G2Num_PilotS3c_instInhabitedSI_default;
v___x_1302_ = lean_array_get_borrowed(v___x_1296_, v_gaps_1300_, v_v_1295_);
lean_inc_n(v___x_1302_, 2);
v___x_1303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1303_, 0, v___x_1302_);
lean_ctor_set(v___x_1303_, 1, v___x_1302_);
v___x_1304_ = l_G2Num_PilotS3c_SI_div(v___x_1298_, v___x_1303_);
v___x_1305_ = lean_array_get_borrowed(v___x_1301_, v_sqd_1299_, v_v_1295_);
lean_inc(v___x_1305_);
v___x_1306_ = l_G2Num_PilotS3c_SI_div(v___x_1304_, v___x_1305_);
v_hi_1307_ = lean_ctor_get(v___x_1306_, 1);
lean_inc(v_hi_1307_);
lean_dec_ref(v___x_1306_);
v___x_1308_ = lean_unsigned_to_nat(0u);
v_bs_x27_1309_ = lean_array_uset(v_bs_1292_, v_i_1291_, v___x_1308_);
v___x_1310_ = ((size_t)1ULL);
v___x_1311_ = lean_usize_add(v_i_1291_, v___x_1310_);
v___x_1312_ = lean_array_uset(v_bs_x27_1309_, v_i_1291_, v_hi_1307_);
v_i_1291_ = v___x_1311_;
v_bs_1292_ = v___x_1312_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__2___boxed(lean_object* v_f_1314_, lean_object* v_g_1315_, lean_object* v_sz_1316_, lean_object* v_i_1317_, lean_object* v_bs_1318_){
_start:
{
size_t v_sz_boxed_1319_; size_t v_i_boxed_1320_; lean_object* v_res_1321_; 
v_sz_boxed_1319_ = lean_unbox_usize(v_sz_1316_);
lean_dec(v_sz_1316_);
v_i_boxed_1320_ = lean_unbox_usize(v_i_1317_);
lean_dec(v_i_1317_);
v_res_1321_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__2(v_f_1314_, v_g_1315_, v_sz_boxed_1319_, v_i_boxed_1320_, v_bs_1318_);
lean_dec_ref(v_g_1315_);
lean_dec_ref(v_f_1314_);
return v_res_1321_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_anglesS_spec__6(lean_object* v_g_1322_, lean_object* v_as_1323_, size_t v_i_1324_, size_t v_stop_1325_, lean_object* v_b_1326_){
_start:
{
uint8_t v___x_1327_; 
v___x_1327_ = lean_usize_dec_eq(v_i_1324_, v_stop_1325_);
if (v___x_1327_ == 0)
{
lean_object* v_rr_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; size_t v___x_1340_; size_t v___x_1341_; 
v_rr_1328_ = lean_ctor_get(v_g_1322_, 2);
v___x_1329_ = lean_unsigned_to_nat(1u);
v___x_1330_ = l_Int_instInhabited;
v___x_1331_ = lean_array_uget_borrowed(v_as_1323_, v_i_1324_);
v___x_1332_ = lean_nat_add(v___x_1331_, v___x_1329_);
v___x_1333_ = lean_array_get_borrowed(v___x_1330_, v_rr_1328_, v___x_1332_);
lean_dec(v___x_1332_);
v___x_1334_ = lean_int_mul(v___x_1333_, v___x_1333_);
v___x_1335_ = lean_int_neg(v___x_1334_);
lean_dec(v___x_1334_);
v___x_1336_ = l_G2Num_PilotS3c_SQ;
v___x_1337_ = lean_int_ediv(v___x_1335_, v___x_1336_);
lean_dec(v___x_1335_);
v___x_1338_ = lean_int_neg(v___x_1337_);
lean_dec(v___x_1337_);
v___x_1339_ = lean_int_add(v_b_1326_, v___x_1338_);
lean_dec(v___x_1338_);
lean_dec(v_b_1326_);
v___x_1340_ = ((size_t)1ULL);
v___x_1341_ = lean_usize_add(v_i_1324_, v___x_1340_);
v_i_1324_ = v___x_1341_;
v_b_1326_ = v___x_1339_;
goto _start;
}
else
{
return v_b_1326_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_anglesS_spec__6___boxed(lean_object* v_g_1343_, lean_object* v_as_1344_, lean_object* v_i_1345_, lean_object* v_stop_1346_, lean_object* v_b_1347_){
_start:
{
size_t v_i_boxed_1348_; size_t v_stop_boxed_1349_; lean_object* v_res_1350_; 
v_i_boxed_1348_ = lean_unbox_usize(v_i_1345_);
lean_dec(v_i_1345_);
v_stop_boxed_1349_ = lean_unbox_usize(v_stop_1346_);
lean_dec(v_stop_1346_);
v_res_1350_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_anglesS_spec__6(v_g_1343_, v_as_1344_, v_i_boxed_1348_, v_stop_boxed_1349_, v_b_1347_);
lean_dec_ref(v_as_1344_);
lean_dec_ref(v_g_1343_);
return v_res_1350_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__5(lean_object* v_nrm2_1351_, lean_object* v_r_1352_, lean_object* v_c_1353_, size_t v_sz_1354_, size_t v_i_1355_, lean_object* v_bs_1356_){
_start:
{
uint8_t v___x_1357_; 
v___x_1357_ = lean_usize_dec_lt(v_i_1355_, v_sz_1354_);
if (v___x_1357_ == 0)
{
lean_dec_ref(v_c_1353_);
return v_bs_1356_;
}
else
{
lean_object* v_VF_1358_; lean_object* v_v_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v_bs_x27_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; size_t v___x_1367_; size_t v___x_1368_; lean_object* v___x_1369_; 
v_VF_1358_ = lean_ctor_get(v_r_1352_, 21);
v_v_1359_ = lean_array_uget(v_bs_1356_, v_i_1355_);
v___x_1360_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_1361_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_1362_ = lean_unsigned_to_nat(0u);
v_bs_x27_1363_ = lean_array_uset(v_bs_1356_, v_i_1355_, v___x_1362_);
v___x_1364_ = lean_array_get_borrowed(v___x_1360_, v_nrm2_1351_, v_v_1359_);
v___x_1365_ = lean_array_get_borrowed(v___x_1361_, v_VF_1358_, v_v_1359_);
lean_dec(v_v_1359_);
lean_inc(v___x_1365_);
lean_inc(v___x_1364_);
lean_inc_ref(v_c_1353_);
v___x_1366_ = l_G2Num_PilotS3c_vsmul(v_c_1353_, v___x_1364_, v___x_1365_);
v___x_1367_ = ((size_t)1ULL);
v___x_1368_ = lean_usize_add(v_i_1355_, v___x_1367_);
v___x_1369_ = lean_array_uset(v_bs_x27_1363_, v_i_1355_, v___x_1366_);
v_i_1355_ = v___x_1368_;
v_bs_1356_ = v___x_1369_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__5___boxed(lean_object* v_nrm2_1371_, lean_object* v_r_1372_, lean_object* v_c_1373_, lean_object* v_sz_1374_, lean_object* v_i_1375_, lean_object* v_bs_1376_){
_start:
{
size_t v_sz_boxed_1377_; size_t v_i_boxed_1378_; lean_object* v_res_1379_; 
v_sz_boxed_1377_ = lean_unbox_usize(v_sz_1374_);
lean_dec(v_sz_1374_);
v_i_boxed_1378_ = lean_unbox_usize(v_i_1375_);
lean_dec(v_i_1375_);
v_res_1379_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__5(v_nrm2_1371_, v_r_1372_, v_c_1373_, v_sz_boxed_1377_, v_i_boxed_1378_, v_bs_1376_);
lean_dec_ref(v_r_1372_);
lean_dec_ref(v_nrm2_1371_);
return v_res_1379_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__3(lean_object* v_s_1380_, lean_object* v_g_1381_, size_t v_sz_1382_, size_t v_i_1383_, lean_object* v_bs_1384_){
_start:
{
uint8_t v___x_1385_; 
v___x_1385_ = lean_usize_dec_lt(v_i_1383_, v_sz_1382_);
if (v___x_1385_ == 0)
{
lean_dec_ref(v_s_1380_);
return v_bs_1384_;
}
else
{
lean_object* v_taus_1386_; lean_object* v_epsVs_1387_; lean_object* v_cQ2_1388_; lean_object* v_llo_1389_; lean_object* v_v_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v_lo_1396_; lean_object* v_hi_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1417_; 
v_taus_1386_ = lean_ctor_get(v_s_1380_, 1);
v_epsVs_1387_ = lean_ctor_get(v_s_1380_, 2);
v_cQ2_1388_ = lean_ctor_get(v_s_1380_, 7);
v_llo_1389_ = lean_ctor_get(v_s_1380_, 11);
v_v_1390_ = lean_array_uget_borrowed(v_bs_1384_, v_i_1383_);
v___x_1391_ = l_Int_instInhabited;
v___x_1392_ = lean_array_get_borrowed(v___x_1391_, v_llo_1389_, v_v_1390_);
v___x_1393_ = lean_int_sub(v___x_1392_, v_taus_1386_);
lean_inc(v___x_1393_);
v___x_1394_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1394_, 0, v___x_1393_);
lean_ctor_set(v___x_1394_, 1, v___x_1393_);
lean_inc_ref(v_cQ2_1388_);
v___x_1395_ = l_G2Num_PilotS3c_SI_div(v_cQ2_1388_, v___x_1394_);
v_lo_1396_ = lean_ctor_get(v___x_1395_, 0);
v_hi_1397_ = lean_ctor_get(v___x_1395_, 1);
v_isSharedCheck_1417_ = !lean_is_exclusive(v___x_1395_);
if (v_isSharedCheck_1417_ == 0)
{
v___x_1399_ = v___x_1395_;
v_isShared_1400_ = v_isSharedCheck_1417_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_hi_1397_);
lean_inc(v_lo_1396_);
lean_dec(v___x_1395_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1417_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v_gaps_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1405_; 
v_gaps_1401_ = lean_ctor_get(v_g_1381_, 3);
v___x_1402_ = lean_int_add(v_epsVs_1387_, v_lo_1396_);
lean_dec(v_lo_1396_);
v___x_1403_ = lean_int_add(v_epsVs_1387_, v_hi_1397_);
lean_dec(v_hi_1397_);
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 1, v___x_1403_);
lean_ctor_set(v___x_1399_, 0, v___x_1402_);
v___x_1405_ = v___x_1399_;
goto v_reusejp_1404_;
}
else
{
lean_object* v_reuseFailAlloc_1416_; 
v_reuseFailAlloc_1416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1416_, 0, v___x_1402_);
lean_ctor_set(v_reuseFailAlloc_1416_, 1, v___x_1403_);
v___x_1405_ = v_reuseFailAlloc_1416_;
goto v_reusejp_1404_;
}
v_reusejp_1404_:
{
lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v_hi_1409_; lean_object* v___x_1410_; lean_object* v_bs_x27_1411_; size_t v___x_1412_; size_t v___x_1413_; lean_object* v___x_1414_; 
v___x_1406_ = lean_array_get_borrowed(v___x_1391_, v_gaps_1401_, v_v_1390_);
lean_inc_n(v___x_1406_, 2);
v___x_1407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1407_, 0, v___x_1406_);
lean_ctor_set(v___x_1407_, 1, v___x_1406_);
v___x_1408_ = l_G2Num_PilotS3c_SI_div(v___x_1405_, v___x_1407_);
v_hi_1409_ = lean_ctor_get(v___x_1408_, 1);
lean_inc(v_hi_1409_);
lean_dec_ref(v___x_1408_);
v___x_1410_ = lean_unsigned_to_nat(0u);
v_bs_x27_1411_ = lean_array_uset(v_bs_1384_, v_i_1383_, v___x_1410_);
v___x_1412_ = ((size_t)1ULL);
v___x_1413_ = lean_usize_add(v_i_1383_, v___x_1412_);
v___x_1414_ = lean_array_uset(v_bs_x27_1411_, v_i_1383_, v_hi_1409_);
v_i_1383_ = v___x_1413_;
v_bs_1384_ = v___x_1414_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__3___boxed(lean_object* v_s_1418_, lean_object* v_g_1419_, lean_object* v_sz_1420_, lean_object* v_i_1421_, lean_object* v_bs_1422_){
_start:
{
size_t v_sz_boxed_1423_; size_t v_i_boxed_1424_; lean_object* v_res_1425_; 
v_sz_boxed_1423_ = lean_unbox_usize(v_sz_1420_);
lean_dec(v_sz_1420_);
v_i_boxed_1424_ = lean_unbox_usize(v_i_1421_);
lean_dec(v_i_1421_);
v_res_1425_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__3(v_s_1418_, v_g_1419_, v_sz_boxed_1423_, v_i_boxed_1424_, v_bs_1422_);
lean_dec_ref(v_g_1419_);
return v_res_1425_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_anglesS___closed__0(void){
_start:
{
lean_object* v___x_1426_; lean_object* v___x_1427_; 
v___x_1426_ = lean_unsigned_to_nat(3u);
v___x_1427_ = l_Array_range(v___x_1426_);
return v___x_1427_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_anglesS___closed__1(void){
_start:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; 
v___x_1428_ = lean_obj_once(&l_G2Num_CertSJ3Y_anglesS___closed__0, &l_G2Num_CertSJ3Y_anglesS___closed__0_once, _init_l_G2Num_CertSJ3Y_anglesS___closed__0);
v___x_1429_ = lean_array_get_size(v___x_1428_);
return v___x_1429_;
}
}
static uint8_t _init_l_G2Num_CertSJ3Y_anglesS___closed__2(void){
_start:
{
lean_object* v___x_1430_; lean_object* v___x_1431_; uint8_t v___x_1432_; 
v___x_1430_ = lean_obj_once(&l_G2Num_CertSJ3Y_anglesS___closed__1, &l_G2Num_CertSJ3Y_anglesS___closed__1_once, _init_l_G2Num_CertSJ3Y_anglesS___closed__1);
v___x_1431_ = lean_unsigned_to_nat(0u);
v___x_1432_ = lean_nat_dec_lt(v___x_1431_, v___x_1430_);
return v___x_1432_;
}
}
static uint8_t _init_l_G2Num_CertSJ3Y_anglesS___closed__3(void){
_start:
{
lean_object* v___x_1433_; uint8_t v___x_1434_; 
v___x_1433_ = lean_obj_once(&l_G2Num_CertSJ3Y_anglesS___closed__1, &l_G2Num_CertSJ3Y_anglesS___closed__1_once, _init_l_G2Num_CertSJ3Y_anglesS___closed__1);
v___x_1434_ = lean_nat_dec_le(v___x_1433_, v___x_1433_);
return v___x_1434_;
}
}
static size_t _init_l_G2Num_CertSJ3Y_anglesS___closed__4(void){
_start:
{
lean_object* v___x_1435_; size_t v___x_1436_; 
v___x_1435_ = lean_obj_once(&l_G2Num_CertSJ3Y_anglesS___closed__1, &l_G2Num_CertSJ3Y_anglesS___closed__1_once, _init_l_G2Num_CertSJ3Y_anglesS___closed__1);
v___x_1436_ = lean_usize_of_nat(v___x_1435_);
return v___x_1436_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_anglesS(lean_object* v_r_1437_, lean_object* v_f_1438_, lean_object* v_g_1439_, lean_object* v_s_1440_){
_start:
{
lean_object* v_c_1441_; lean_object* v_dens_1442_; size_t v_sz_1443_; size_t v___x_1444_; lean_object* v_nrm2_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v_ef2_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v_hi_1453_; lean_object* v___x_1455_; uint8_t v_isShared_1456_; uint8_t v_isSharedCheck_1637_; 
v_c_1441_ = lean_ctor_get(v_r_1437_, 4);
lean_inc_ref_n(v_c_1441_, 3);
v_dens_1442_ = lean_ctor_get(v_f_1438_, 1);
v_sz_1443_ = lean_array_size(v_dens_1442_);
v___x_1444_ = ((size_t)0ULL);
lean_inc_ref(v_dens_1442_);
v_nrm2_1445_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__20(v_c_1441_, v_sz_1443_, v___x_1444_, v_dens_1442_);
v___x_1446_ = lean_unsigned_to_nat(0u);
v___x_1447_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_1448_ = lean_unsigned_to_nat(1u);
v___x_1449_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_gapsS_spec__2___closed__0);
v_ef2_1450_ = l_List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__1(v_c_1441_, v_r_1437_, v_nrm2_1445_, v___x_1447_, v___x_1449_);
lean_inc(v_ef2_1450_);
v___x_1451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1451_, 0, v_ef2_1450_);
lean_ctor_set(v___x_1451_, 1, v_ef2_1450_);
v___x_1452_ = l_G2Num_PilotS3c_SI_sqrt(v___x_1451_);
lean_dec_ref_known(v___x_1451_, 2);
v_hi_1453_ = lean_ctor_get(v___x_1452_, 1);
v_isSharedCheck_1637_ = !lean_is_exclusive(v___x_1452_);
if (v_isSharedCheck_1637_ == 0)
{
lean_object* v_unused_1638_; 
v_unused_1638_ = lean_ctor_get(v___x_1452_, 0);
lean_dec(v_unused_1638_);
v___x_1455_ = v___x_1452_;
v_isShared_1456_ = v_isSharedCheck_1637_;
goto v_resetjp_1454_;
}
else
{
lean_inc(v_hi_1453_);
lean_dec(v___x_1452_);
v___x_1455_ = lean_box(0);
v_isShared_1456_ = v_isSharedCheck_1637_;
goto v_resetjp_1454_;
}
v_resetjp_1454_:
{
lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; size_t v_sz_1460_; lean_object* v_thDK_1461_; lean_object* v_schur_1462_; lean_object* v_thTr_1463_; lean_object* v_theta_1464_; lean_object* v___y_1466_; lean_object* v___y_1467_; lean_object* v___y_1468_; lean_object* v___y_1469_; lean_object* v___y_1470_; lean_object* v___y_1471_; lean_object* v___y_1472_; lean_object* v___y_1473_; lean_object* v___y_1474_; lean_object* v___y_1475_; lean_object* v___y_1476_; lean_object* v___y_1525_; lean_object* v___y_1526_; lean_object* v___y_1527_; lean_object* v___y_1528_; lean_object* v___y_1529_; lean_object* v___y_1530_; lean_object* v___y_1531_; lean_object* v___y_1532_; lean_object* v___y_1533_; lean_object* v___y_1534_; lean_object* v___x_1609_; lean_object* v___y_1611_; lean_object* v___x_1630_; uint8_t v___x_1631_; 
v___x_1457_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_1458_ = l_Int_instInhabited;
v___x_1459_ = lean_obj_once(&l_G2Num_CertSJ3Y_setupS___closed__0, &l_G2Num_CertSJ3Y_setupS___closed__0_once, _init_l_G2Num_CertSJ3Y_setupS___closed__0);
v_sz_1460_ = lean_usize_once(&l_G2Num_CertSJ3Y_setupS___closed__1, &l_G2Num_CertSJ3Y_setupS___closed__1_once, _init_l_G2Num_CertSJ3Y_setupS___closed__1);
v_thDK_1461_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__2(v_f_1438_, v_g_1439_, v_sz_1460_, v___x_1444_, v___x_1459_);
lean_dec_ref(v_f_1438_);
lean_inc_ref(v_s_1440_);
v_schur_1462_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__3(v_s_1440_, v_g_1439_, v_sz_1460_, v___x_1444_, v___x_1459_);
v_thTr_1463_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__4(v_s_1440_, v_schur_1462_, v_sz_1460_, v___x_1444_, v___x_1459_);
lean_dec_ref(v_schur_1462_);
v_theta_1464_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__27(v_thDK_1461_, v_thTr_1463_, v_sz_1460_, v___x_1444_, v___x_1459_);
lean_dec_ref(v_thDK_1461_);
v___x_1609_ = lean_unsigned_to_nat(3u);
v___x_1630_ = lean_obj_once(&l_G2Num_CertSJ3Y_anglesS___closed__0, &l_G2Num_CertSJ3Y_anglesS___closed__0_once, _init_l_G2Num_CertSJ3Y_anglesS___closed__0);
v___x_1631_ = lean_uint8_once(&l_G2Num_CertSJ3Y_anglesS___closed__2, &l_G2Num_CertSJ3Y_anglesS___closed__2_once, _init_l_G2Num_CertSJ3Y_anglesS___closed__2);
if (v___x_1631_ == 0)
{
v___y_1611_ = v___x_1447_;
goto v___jp_1610_;
}
else
{
uint8_t v___x_1632_; 
v___x_1632_ = lean_uint8_once(&l_G2Num_CertSJ3Y_anglesS___closed__3, &l_G2Num_CertSJ3Y_anglesS___closed__3_once, _init_l_G2Num_CertSJ3Y_anglesS___closed__3);
if (v___x_1632_ == 0)
{
if (v___x_1631_ == 0)
{
v___y_1611_ = v___x_1447_;
goto v___jp_1610_;
}
else
{
size_t v___x_1633_; lean_object* v___x_1634_; 
v___x_1633_ = lean_usize_once(&l_G2Num_CertSJ3Y_anglesS___closed__4, &l_G2Num_CertSJ3Y_anglesS___closed__4_once, _init_l_G2Num_CertSJ3Y_anglesS___closed__4);
v___x_1634_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_anglesS_spec__6(v_g_1439_, v___x_1630_, v___x_1444_, v___x_1633_, v___x_1447_);
v___y_1611_ = v___x_1634_;
goto v___jp_1610_;
}
}
else
{
size_t v___x_1635_; lean_object* v___x_1636_; 
v___x_1635_ = lean_usize_once(&l_G2Num_CertSJ3Y_anglesS___closed__4, &l_G2Num_CertSJ3Y_anglesS___closed__4_once, _init_l_G2Num_CertSJ3Y_anglesS___closed__4);
v___x_1636_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_anglesS_spec__6(v_g_1439_, v___x_1630_, v___x_1444_, v___x_1635_, v___x_1447_);
v___y_1611_ = v___x_1636_;
goto v___jp_1610_;
}
}
v___jp_1465_:
{
lean_object* v___x_1478_; 
lean_inc(v___y_1476_);
if (v_isShared_1456_ == 0)
{
lean_ctor_set(v___x_1455_, 1, v___y_1476_);
lean_ctor_set(v___x_1455_, 0, v___y_1476_);
v___x_1478_ = v___x_1455_;
goto v_reusejp_1477_;
}
else
{
lean_object* v_reuseFailAlloc_1523_; 
v_reuseFailAlloc_1523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1523_, 0, v___y_1476_);
lean_ctor_set(v_reuseFailAlloc_1523_, 1, v___y_1476_);
v___x_1478_ = v_reuseFailAlloc_1523_;
goto v_reusejp_1477_;
}
v_reusejp_1477_:
{
lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v_hi_1481_; lean_object* v___x_1483_; uint8_t v_isShared_1484_; uint8_t v_isSharedCheck_1521_; 
v___x_1479_ = l_G2Num_PilotS3c_SI_sqrt(v___x_1478_);
lean_dec_ref(v___x_1478_);
lean_inc_ref(v___y_1468_);
v___x_1480_ = l_G2Num_PilotS3c_SI_div(v___x_1479_, v___y_1468_);
v_hi_1481_ = lean_ctor_get(v___x_1480_, 1);
v_isSharedCheck_1521_ = !lean_is_exclusive(v___x_1480_);
if (v_isSharedCheck_1521_ == 0)
{
lean_object* v_unused_1522_; 
v_unused_1522_ = lean_ctor_get(v___x_1480_, 0);
lean_dec(v_unused_1522_);
v___x_1483_ = v___x_1480_;
v_isShared_1484_ = v_isSharedCheck_1521_;
goto v_resetjp_1482_;
}
else
{
lean_inc(v_hi_1481_);
lean_dec(v___x_1480_);
v___x_1483_ = lean_box(0);
v_isShared_1484_ = v_isSharedCheck_1521_;
goto v_resetjp_1482_;
}
v_resetjp_1482_:
{
lean_object* v___x_1485_; lean_object* v___x_1487_; 
v___x_1485_ = lean_array_get(v___x_1458_, v___y_1472_, v___x_1448_);
lean_dec_ref(v___y_1472_);
lean_inc(v___x_1485_);
if (v_isShared_1484_ == 0)
{
lean_ctor_set(v___x_1483_, 1, v___x_1485_);
lean_ctor_set(v___x_1483_, 0, v___x_1485_);
v___x_1487_ = v___x_1483_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1520_; 
v_reuseFailAlloc_1520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1520_, 0, v___x_1485_);
lean_ctor_set(v_reuseFailAlloc_1520_, 1, v___x_1485_);
v___x_1487_ = v_reuseFailAlloc_1520_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v_hi_1491_; lean_object* v___x_1493_; uint8_t v_isShared_1494_; uint8_t v_isSharedCheck_1518_; 
v___x_1488_ = lean_array_get_borrowed(v___x_1458_, v___y_1471_, v___x_1446_);
lean_inc_n(v___x_1488_, 2);
v___x_1489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1489_, 0, v___x_1488_);
lean_ctor_set(v___x_1489_, 1, v___x_1488_);
lean_inc_ref(v___x_1489_);
lean_inc_ref(v___x_1487_);
v___x_1490_ = l_G2Num_PilotS3c_SI_div(v___x_1487_, v___x_1489_);
v_hi_1491_ = lean_ctor_get(v___x_1490_, 1);
v_isSharedCheck_1518_ = !lean_is_exclusive(v___x_1490_);
if (v_isSharedCheck_1518_ == 0)
{
lean_object* v_unused_1519_; 
v_unused_1519_ = lean_ctor_get(v___x_1490_, 0);
lean_dec(v_unused_1519_);
v___x_1493_ = v___x_1490_;
v_isShared_1494_ = v_isSharedCheck_1518_;
goto v_resetjp_1492_;
}
else
{
lean_inc(v_hi_1491_);
lean_dec(v___x_1490_);
v___x_1493_ = lean_box(0);
v_isShared_1494_ = v_isSharedCheck_1518_;
goto v_resetjp_1492_;
}
v_resetjp_1492_:
{
lean_object* v___x_1496_; 
lean_inc(v___y_1474_);
if (v_isShared_1494_ == 0)
{
lean_ctor_set(v___x_1493_, 1, v___y_1474_);
lean_ctor_set(v___x_1493_, 0, v___y_1474_);
v___x_1496_ = v___x_1493_;
goto v_reusejp_1495_;
}
else
{
lean_object* v_reuseFailAlloc_1517_; 
v_reuseFailAlloc_1517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1517_, 0, v___y_1474_);
lean_ctor_set(v_reuseFailAlloc_1517_, 1, v___y_1474_);
v___x_1496_ = v_reuseFailAlloc_1517_;
goto v_reusejp_1495_;
}
v_reusejp_1495_:
{
lean_object* v___x_1497_; lean_object* v_hi_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1515_; 
lean_inc_ref(v___y_1475_);
lean_inc_ref(v___x_1496_);
v___x_1497_ = l_G2Num_PilotS3c_SI_div(v___x_1496_, v___y_1475_);
v_hi_1498_ = lean_ctor_get(v___x_1497_, 1);
v_isSharedCheck_1515_ = !lean_is_exclusive(v___x_1497_);
if (v_isSharedCheck_1515_ == 0)
{
lean_object* v_unused_1516_; 
v_unused_1516_ = lean_ctor_get(v___x_1497_, 0);
lean_dec(v_unused_1516_);
v___x_1500_ = v___x_1497_;
v_isShared_1501_ = v_isSharedCheck_1515_;
goto v_resetjp_1499_;
}
else
{
lean_inc(v_hi_1498_);
lean_dec(v___x_1497_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1515_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v___x_1502_; lean_object* v___x_1504_; 
v___x_1502_ = lean_array_get(v___x_1458_, v___y_1471_, v___y_1467_);
lean_dec_ref(v___y_1471_);
lean_inc(v___x_1502_);
if (v_isShared_1501_ == 0)
{
lean_ctor_set(v___x_1500_, 1, v___x_1502_);
lean_ctor_set(v___x_1500_, 0, v___x_1502_);
v___x_1504_ = v___x_1500_;
goto v_reusejp_1503_;
}
else
{
lean_object* v_reuseFailAlloc_1514_; 
v_reuseFailAlloc_1514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1514_, 0, v___x_1502_);
lean_ctor_set(v_reuseFailAlloc_1514_, 1, v___x_1502_);
v___x_1504_ = v_reuseFailAlloc_1514_;
goto v_reusejp_1503_;
}
v_reusejp_1503_:
{
lean_object* v___x_1505_; lean_object* v_hi_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v_hi_1510_; lean_object* v___x_1511_; lean_object* v_hi_1512_; lean_object* v___x_1513_; 
lean_inc_ref(v___x_1504_);
v___x_1505_ = l_G2Num_PilotS3c_SI_div(v___x_1496_, v___x_1504_);
v_hi_1506_ = lean_ctor_get(v___x_1505_, 1);
lean_inc(v_hi_1506_);
lean_dec_ref(v___x_1505_);
lean_inc_ref(v___x_1487_);
v___x_1507_ = l_G2Num_PilotS3c_SI_mul(v___x_1487_, v___x_1487_);
lean_dec_ref(v___x_1487_);
v___x_1508_ = l_G2Num_PilotS3c_SI_div(v___x_1507_, v___x_1489_);
lean_inc_ref(v___x_1508_);
v___x_1509_ = l_G2Num_PilotS3c_SI_div(v___x_1508_, v___y_1475_);
v_hi_1510_ = lean_ctor_get(v___x_1509_, 1);
lean_inc(v_hi_1510_);
lean_dec_ref(v___x_1509_);
v___x_1511_ = l_G2Num_PilotS3c_SI_div(v___x_1508_, v___x_1504_);
v_hi_1512_ = lean_ctor_get(v___x_1511_, 1);
lean_inc(v_hi_1512_);
lean_dec_ref(v___x_1511_);
v___x_1513_ = lean_alloc_ctor(0, 15, 0);
lean_ctor_set(v___x_1513_, 0, v_nrm2_1445_);
lean_ctor_set(v___x_1513_, 1, v_hi_1453_);
lean_ctor_set(v___x_1513_, 2, v___y_1466_);
lean_ctor_set(v___x_1513_, 3, v_thTr_1463_);
lean_ctor_set(v___x_1513_, 4, v_theta_1464_);
lean_ctor_set(v___x_1513_, 5, v___y_1470_);
lean_ctor_set(v___x_1513_, 6, v___y_1468_);
lean_ctor_set(v___x_1513_, 7, v___y_1473_);
lean_ctor_set(v___x_1513_, 8, v___y_1469_);
lean_ctor_set(v___x_1513_, 9, v_hi_1481_);
lean_ctor_set(v___x_1513_, 10, v_hi_1491_);
lean_ctor_set(v___x_1513_, 11, v_hi_1498_);
lean_ctor_set(v___x_1513_, 12, v_hi_1506_);
lean_ctor_set(v___x_1513_, 13, v_hi_1510_);
lean_ctor_set(v___x_1513_, 14, v_hi_1512_);
return v___x_1513_;
}
}
}
}
}
}
}
}
v___jp_1524_:
{
lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v_lo_1537_; lean_object* v_hi_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v_deltaB_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v_s1ef_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v_hi_1551_; lean_object* v___x_1553_; uint8_t v_isShared_1554_; uint8_t v_isSharedCheck_1607_; 
v___x_1535_ = l_G2Num_PilotS3c_SI_one;
lean_inc_n(v_hi_1453_, 2);
v___x_1536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1536_, 0, v_hi_1453_);
lean_ctor_set(v___x_1536_, 1, v_hi_1453_);
v_lo_1537_ = lean_ctor_get(v___x_1535_, 0);
v_hi_1538_ = lean_ctor_get(v___x_1535_, 1);
v___x_1539_ = lean_unsigned_to_nat(2u);
v___x_1540_ = lean_obj_once(&l_G2Num_CertSJ3Y_schurS___closed__0, &l_G2Num_CertSJ3Y_schurS___closed__0_once, _init_l_G2Num_CertSJ3Y_schurS___closed__0);
v___x_1541_ = lean_int_mul(v___x_1540_, v___y_1530_);
v_deltaB_1542_ = lean_int_sub(v___y_1534_, v___x_1541_);
lean_dec(v___x_1541_);
lean_dec(v___y_1534_);
v___x_1543_ = lean_int_sub(v_lo_1537_, v_hi_1453_);
v___x_1544_ = lean_int_sub(v_hi_1538_, v_hi_1453_);
v___x_1545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1545_, 0, v___x_1543_);
lean_ctor_set(v___x_1545_, 1, v___x_1544_);
v_s1ef_1546_ = l_G2Num_PilotS3c_SI_sqrt(v___x_1545_);
lean_inc(v___y_1530_);
v___x_1547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1547_, 0, v___y_1530_);
lean_ctor_set(v___x_1547_, 1, v___y_1530_);
lean_inc_ref(v_s1ef_1546_);
v___x_1548_ = l_G2Num_PilotS3c_SI_div(v___x_1547_, v_s1ef_1546_);
lean_inc_n(v_deltaB_1542_, 2);
v___x_1549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1549_, 0, v_deltaB_1542_);
lean_ctor_set(v___x_1549_, 1, v_deltaB_1542_);
lean_inc_ref(v___x_1549_);
v___x_1550_ = l_G2Num_PilotS3c_SI_div(v___x_1548_, v___x_1549_);
v_hi_1551_ = lean_ctor_get(v___x_1550_, 1);
v_isSharedCheck_1607_ = !lean_is_exclusive(v___x_1550_);
if (v_isSharedCheck_1607_ == 0)
{
lean_object* v_unused_1608_; 
v_unused_1608_ = lean_ctor_get(v___x_1550_, 0);
lean_dec(v_unused_1608_);
v___x_1553_ = v___x_1550_;
v_isShared_1554_ = v_isSharedCheck_1607_;
goto v_resetjp_1552_;
}
else
{
lean_inc(v_hi_1551_);
lean_dec(v___x_1550_);
v___x_1553_ = lean_box(0);
v_isShared_1554_ = v_isSharedCheck_1607_;
goto v_resetjp_1552_;
}
v_resetjp_1552_:
{
lean_object* v___x_1556_; 
lean_inc_n(v___y_1525_, 2);
if (v_isShared_1554_ == 0)
{
lean_ctor_set(v___x_1553_, 1, v___y_1525_);
lean_ctor_set(v___x_1553_, 0, v___y_1525_);
v___x_1556_ = v___x_1553_;
goto v_reusejp_1555_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v___y_1525_);
lean_ctor_set(v_reuseFailAlloc_1606_, 1, v___y_1525_);
v___x_1556_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1555_;
}
v_reusejp_1555_:
{
lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v_lo_1560_; lean_object* v_hi_1561_; lean_object* v___x_1563_; uint8_t v_isShared_1564_; uint8_t v_isSharedCheck_1605_; 
v___x_1557_ = lean_int_sub(v___y_1525_, v___y_1529_);
lean_dec(v___y_1529_);
lean_dec(v___y_1525_);
lean_inc(v___x_1557_);
v___x_1558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1558_, 0, v___x_1557_);
lean_ctor_set(v___x_1558_, 1, v___x_1557_);
lean_inc_ref(v___x_1558_);
v___x_1559_ = l_G2Num_PilotS3c_SI_div(v___y_1532_, v___x_1558_);
v_lo_1560_ = lean_ctor_get(v___x_1559_, 0);
v_hi_1561_ = lean_ctor_get(v___x_1559_, 1);
v_isSharedCheck_1605_ = !lean_is_exclusive(v___x_1559_);
if (v_isSharedCheck_1605_ == 0)
{
v___x_1563_ = v___x_1559_;
v_isShared_1564_ = v_isSharedCheck_1605_;
goto v_resetjp_1562_;
}
else
{
lean_inc(v_hi_1561_);
lean_inc(v_lo_1560_);
lean_dec(v___x_1559_);
v___x_1563_ = lean_box(0);
v_isShared_1564_ = v_isSharedCheck_1605_;
goto v_resetjp_1562_;
}
v_resetjp_1562_:
{
lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1568_; 
v___x_1565_ = lean_int_add(v___y_1533_, v_lo_1560_);
lean_dec(v_lo_1560_);
v___x_1566_ = lean_int_add(v___y_1533_, v_hi_1561_);
lean_dec(v_hi_1561_);
lean_dec(v___y_1533_);
if (v_isShared_1564_ == 0)
{
lean_ctor_set(v___x_1563_, 1, v___x_1566_);
lean_ctor_set(v___x_1563_, 0, v___x_1565_);
v___x_1568_ = v___x_1563_;
goto v_reusejp_1567_;
}
else
{
lean_object* v_reuseFailAlloc_1604_; 
v_reuseFailAlloc_1604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1604_, 0, v___x_1565_);
lean_ctor_set(v_reuseFailAlloc_1604_, 1, v___x_1566_);
v___x_1568_ = v_reuseFailAlloc_1604_;
goto v_reusejp_1567_;
}
v_reusejp_1567_:
{
lean_object* v___x_1569_; lean_object* v_hi_1570_; lean_object* v___x_1572_; uint8_t v_isShared_1573_; uint8_t v_isSharedCheck_1602_; 
v___x_1569_ = l_G2Num_PilotS3c_SI_div(v___x_1568_, v___x_1549_);
v_hi_1570_ = lean_ctor_get(v___x_1569_, 1);
v_isSharedCheck_1602_ = !lean_is_exclusive(v___x_1569_);
if (v_isSharedCheck_1602_ == 0)
{
lean_object* v_unused_1603_; 
v_unused_1603_ = lean_ctor_get(v___x_1569_, 0);
lean_dec(v_unused_1603_);
v___x_1572_ = v___x_1569_;
v_isShared_1573_ = v_isSharedCheck_1602_;
goto v_resetjp_1571_;
}
else
{
lean_inc(v_hi_1570_);
lean_dec(v___x_1569_);
v___x_1572_ = lean_box(0);
v_isShared_1573_ = v_isSharedCheck_1602_;
goto v_resetjp_1571_;
}
v_resetjp_1571_:
{
lean_object* v___x_1575_; 
lean_inc(v___y_1527_);
if (v_isShared_1573_ == 0)
{
lean_ctor_set(v___x_1572_, 1, v___y_1527_);
lean_ctor_set(v___x_1572_, 0, v___y_1527_);
v___x_1575_ = v___x_1572_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1601_; 
v_reuseFailAlloc_1601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1601_, 0, v___y_1527_);
lean_ctor_set(v_reuseFailAlloc_1601_, 1, v___y_1527_);
v___x_1575_ = v_reuseFailAlloc_1601_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
lean_object* v___x_1576_; lean_object* v_hi_1577_; lean_object* v___x_1579_; uint8_t v_isShared_1580_; uint8_t v_isSharedCheck_1599_; 
v___x_1576_ = l_G2Num_PilotS3c_SI_div(v___x_1575_, v___x_1558_);
v_hi_1577_ = lean_ctor_get(v___x_1576_, 1);
v_isSharedCheck_1599_ = !lean_is_exclusive(v___x_1576_);
if (v_isSharedCheck_1599_ == 0)
{
lean_object* v_unused_1600_; 
v_unused_1600_ = lean_ctor_get(v___x_1576_, 0);
lean_dec(v_unused_1600_);
v___x_1579_ = v___x_1576_;
v_isShared_1580_ = v_isSharedCheck_1599_;
goto v_resetjp_1578_;
}
else
{
lean_inc(v_hi_1577_);
lean_dec(v___x_1576_);
v___x_1579_ = lean_box(0);
v_isShared_1580_ = v_isSharedCheck_1599_;
goto v_resetjp_1578_;
}
v_resetjp_1578_:
{
lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1584_; 
v___x_1581_ = lean_int_add(v_lo_1537_, v_hi_1453_);
v___x_1582_ = lean_int_add(v_hi_1538_, v_hi_1453_);
if (v_isShared_1580_ == 0)
{
lean_ctor_set(v___x_1579_, 1, v___x_1582_);
lean_ctor_set(v___x_1579_, 0, v___x_1581_);
v___x_1584_ = v___x_1579_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v___x_1581_);
lean_ctor_set(v_reuseFailAlloc_1598_, 1, v___x_1582_);
v___x_1584_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v_hi_1587_; lean_object* v_thBtr_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; uint8_t v___x_1592_; 
v___x_1585_ = l_G2Num_PilotS3c_SI_mul(v___x_1536_, v___x_1584_);
lean_dec_ref_known(v___x_1536_, 2);
v___x_1586_ = l_G2Num_PilotS3c_SI_div(v___x_1585_, v___x_1545_);
v_hi_1587_ = lean_ctor_get(v___x_1586_, 1);
lean_inc(v_hi_1587_);
lean_dec_ref(v___x_1586_);
v_thBtr_1588_ = lean_int_add(v_hi_1577_, v_hi_1570_);
lean_dec(v_hi_1570_);
lean_dec(v_hi_1577_);
v___x_1589_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_anglesS_spec__5(v_nrm2_1445_, v_r_1437_, v_c_1441_, v_sz_1460_, v___x_1444_, v___x_1459_);
lean_dec_ref(v_r_1437_);
v___x_1590_ = lean_int_add(v_hi_1551_, v_thBtr_1588_);
lean_dec(v_thBtr_1588_);
lean_dec(v_hi_1551_);
v___x_1591_ = lean_array_get_size(v_theta_1464_);
v___x_1592_ = lean_nat_dec_lt(v___x_1446_, v___x_1591_);
if (v___x_1592_ == 0)
{
v___y_1466_ = v___x_1589_;
v___y_1467_ = v___x_1539_;
v___y_1468_ = v_s1ef_1546_;
v___y_1469_ = v_hi_1587_;
v___y_1470_ = v_deltaB_1542_;
v___y_1471_ = v___y_1526_;
v___y_1472_ = v___y_1528_;
v___y_1473_ = v___x_1590_;
v___y_1474_ = v___y_1531_;
v___y_1475_ = v___x_1556_;
v___y_1476_ = v___x_1447_;
goto v___jp_1465_;
}
else
{
uint8_t v___x_1593_; 
v___x_1593_ = lean_nat_dec_le(v___x_1591_, v___x_1591_);
if (v___x_1593_ == 0)
{
if (v___x_1592_ == 0)
{
v___y_1466_ = v___x_1589_;
v___y_1467_ = v___x_1539_;
v___y_1468_ = v_s1ef_1546_;
v___y_1469_ = v_hi_1587_;
v___y_1470_ = v_deltaB_1542_;
v___y_1471_ = v___y_1526_;
v___y_1472_ = v___y_1528_;
v___y_1473_ = v___x_1590_;
v___y_1474_ = v___y_1531_;
v___y_1475_ = v___x_1556_;
v___y_1476_ = v___x_1447_;
goto v___jp_1465_;
}
else
{
size_t v___x_1594_; lean_object* v___x_1595_; 
v___x_1594_ = lean_usize_of_nat(v___x_1591_);
v___x_1595_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_PilotS3c_pointMinMax_spec__28(v_theta_1464_, v___x_1444_, v___x_1594_, v___x_1447_);
v___y_1466_ = v___x_1589_;
v___y_1467_ = v___x_1539_;
v___y_1468_ = v_s1ef_1546_;
v___y_1469_ = v_hi_1587_;
v___y_1470_ = v_deltaB_1542_;
v___y_1471_ = v___y_1526_;
v___y_1472_ = v___y_1528_;
v___y_1473_ = v___x_1590_;
v___y_1474_ = v___y_1531_;
v___y_1475_ = v___x_1556_;
v___y_1476_ = v___x_1595_;
goto v___jp_1465_;
}
}
else
{
size_t v___x_1596_; lean_object* v___x_1597_; 
v___x_1596_ = lean_usize_of_nat(v___x_1591_);
v___x_1597_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_PilotS3c_pointMinMax_spec__28(v_theta_1464_, v___x_1444_, v___x_1596_, v___x_1447_);
v___y_1466_ = v___x_1589_;
v___y_1467_ = v___x_1539_;
v___y_1468_ = v_s1ef_1546_;
v___y_1469_ = v_hi_1587_;
v___y_1470_ = v_deltaB_1542_;
v___y_1471_ = v___y_1526_;
v___y_1472_ = v___y_1528_;
v___y_1473_ = v___x_1590_;
v___y_1474_ = v___y_1531_;
v___y_1475_ = v___x_1556_;
v___y_1476_ = v___x_1597_;
goto v___jp_1465_;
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
v___jp_1610_:
{
lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v_hi_1614_; lean_object* v_taus_1615_; lean_object* v_epsVs_1616_; lean_object* v_cQs_1617_; lean_object* v_cQ2_1618_; lean_object* v_lamT_1619_; lean_object* v_lam5full_1620_; lean_object* v_llo_1621_; lean_object* v_lhi_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; uint8_t v___x_1629_; 
lean_inc(v___y_1611_);
v___x_1612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1612_, 0, v___y_1611_);
lean_ctor_set(v___x_1612_, 1, v___y_1611_);
v___x_1613_ = l_G2Num_PilotS3c_SI_sqrt(v___x_1612_);
lean_dec_ref_known(v___x_1612_, 2);
v_hi_1614_ = lean_ctor_get(v___x_1613_, 1);
lean_inc(v_hi_1614_);
lean_dec_ref(v___x_1613_);
v_taus_1615_ = lean_ctor_get(v_s_1440_, 1);
lean_inc(v_taus_1615_);
v_epsVs_1616_ = lean_ctor_get(v_s_1440_, 2);
lean_inc(v_epsVs_1616_);
v_cQs_1617_ = lean_ctor_get(v_s_1440_, 6);
lean_inc(v_cQs_1617_);
v_cQ2_1618_ = lean_ctor_get(v_s_1440_, 7);
lean_inc_ref(v_cQ2_1618_);
v_lamT_1619_ = lean_ctor_get(v_s_1440_, 8);
lean_inc_ref(v_lamT_1619_);
v_lam5full_1620_ = lean_ctor_get(v_s_1440_, 9);
lean_inc(v_lam5full_1620_);
v_llo_1621_ = lean_ctor_get(v_s_1440_, 11);
lean_inc_ref(v_llo_1621_);
v_lhi_1622_ = lean_ctor_get(v_s_1440_, 12);
lean_inc_ref(v_lhi_1622_);
lean_dec_ref(v_s_1440_);
v___x_1623_ = lean_array_get(v___x_1457_, v_lamT_1619_, v___x_1446_);
v___x_1624_ = lean_array_get(v___x_1457_, v_lamT_1619_, v___x_1448_);
lean_dec_ref(v_lamT_1619_);
v___x_1625_ = l_G2Num_PilotS3c_TM_sub(v___x_1623_, v___x_1624_);
v___x_1626_ = l_G2Num_PilotS3c_TM_lower(v_c_1441_, v___x_1625_);
v___x_1627_ = lean_array_get(v___x_1458_, v_llo_1621_, v___x_1609_);
v___x_1628_ = lean_int_sub(v___x_1627_, v_lam5full_1620_);
v___x_1629_ = lean_int_dec_le(v___x_1626_, v___x_1628_);
if (v___x_1629_ == 0)
{
lean_dec(v___x_1626_);
v___y_1525_ = v___x_1627_;
v___y_1526_ = v_llo_1621_;
v___y_1527_ = v_cQs_1617_;
v___y_1528_ = v_lhi_1622_;
v___y_1529_ = v_taus_1615_;
v___y_1530_ = v_hi_1614_;
v___y_1531_ = v_lam5full_1620_;
v___y_1532_ = v_cQ2_1618_;
v___y_1533_ = v_epsVs_1616_;
v___y_1534_ = v___x_1628_;
goto v___jp_1524_;
}
else
{
lean_dec(v___x_1628_);
v___y_1525_ = v___x_1627_;
v___y_1526_ = v_llo_1621_;
v___y_1527_ = v_cQs_1617_;
v___y_1528_ = v_lhi_1622_;
v___y_1529_ = v_taus_1615_;
v___y_1530_ = v_hi_1614_;
v___y_1531_ = v_lam5full_1620_;
v___y_1532_ = v_cQ2_1618_;
v___y_1533_ = v_epsVs_1616_;
v___y_1534_ = v___x_1626_;
goto v___jp_1524_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_anglesS___boxed(lean_object* v_r_1639_, lean_object* v_f_1640_, lean_object* v_g_1641_, lean_object* v_s_1642_){
_start:
{
lean_object* v_res_1643_; 
v_res_1643_ = l_G2Num_CertSJ3Y_anglesS(v_r_1639_, v_f_1640_, v_g_1641_, v_s_1642_);
lean_dec_ref(v_g_1641_);
return v_res_1643_;
}
}
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_angleOkR(lean_object* v_a_1644_){
_start:
{
lean_object* v_ef_1645_; lean_object* v_deltaB_1646_; lean_object* v___x_1647_; uint8_t v___x_1648_; 
v_ef_1645_ = lean_ctor_get(v_a_1644_, 1);
v_deltaB_1646_ = lean_ctor_get(v_a_1644_, 5);
v___x_1647_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_1648_ = lean_int_dec_lt(v___x_1647_, v_deltaB_1646_);
if (v___x_1648_ == 0)
{
return v___x_1648_;
}
else
{
lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; uint8_t v___x_1652_; 
v___x_1649_ = lean_obj_once(&l_G2Num_CertSJ3Y_schurS___closed__0, &l_G2Num_CertSJ3Y_schurS___closed__0_once, _init_l_G2Num_CertSJ3Y_schurS___closed__0);
v___x_1650_ = lean_int_mul(v___x_1649_, v_ef_1645_);
v___x_1651_ = l_G2Num_PilotS3c_SQ;
v___x_1652_ = lean_int_dec_lt(v___x_1650_, v___x_1651_);
lean_dec(v___x_1650_);
return v___x_1652_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_angleOkR___boxed(lean_object* v_a_1653_){
_start:
{
uint8_t v_res_1654_; lean_object* v_r_1655_; 
v_res_1654_ = l_G2Num_CertSJ3Y_angleOkR(v_a_1653_);
lean_dec_ref(v_a_1653_);
v_r_1655_ = lean_box(v_res_1654_);
return v_r_1655_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__0(lean_object* v_B0_1656_, size_t v_sz_1657_, size_t v_i_1658_, lean_object* v_bs_1659_){
_start:
{
uint8_t v___x_1660_; 
v___x_1660_ = lean_usize_dec_lt(v_i_1658_, v_sz_1657_);
if (v___x_1660_ == 0)
{
return v_bs_1659_;
}
else
{
lean_object* v_r_1661_; lean_object* v_v_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v_bs_x27_1665_; lean_object* v___x_1666_; size_t v___x_1667_; size_t v___x_1668_; lean_object* v___x_1669_; 
v_r_1661_ = lean_ctor_get(v_B0_1656_, 2);
v_v_1662_ = lean_array_uget(v_bs_1659_, v_i_1658_);
v___x_1663_ = l_G2Num_PilotS3c_instInhabitedSI_default;
v___x_1664_ = lean_unsigned_to_nat(0u);
v_bs_x27_1665_ = lean_array_uset(v_bs_1659_, v_i_1658_, v___x_1664_);
v___x_1666_ = lean_array_get_borrowed(v___x_1663_, v_r_1661_, v_v_1662_);
lean_dec(v_v_1662_);
v___x_1667_ = ((size_t)1ULL);
v___x_1668_ = lean_usize_add(v_i_1658_, v___x_1667_);
lean_inc(v___x_1666_);
v___x_1669_ = lean_array_uset(v_bs_x27_1665_, v_i_1658_, v___x_1666_);
v_i_1658_ = v___x_1668_;
v_bs_1659_ = v___x_1669_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__0___boxed(lean_object* v_B0_1671_, lean_object* v_sz_1672_, lean_object* v_i_1673_, lean_object* v_bs_1674_){
_start:
{
size_t v_sz_boxed_1675_; size_t v_i_boxed_1676_; lean_object* v_res_1677_; 
v_sz_boxed_1675_ = lean_unbox_usize(v_sz_1672_);
lean_dec(v_sz_1672_);
v_i_boxed_1676_ = lean_unbox_usize(v_i_1673_);
lean_dec(v_i_1673_);
v_res_1677_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__0(v_B0_1671_, v_sz_boxed_1675_, v_i_boxed_1676_, v_bs_1674_);
lean_dec_ref(v_B0_1671_);
return v_res_1677_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__1(lean_object* v_B0_1678_, size_t v_sz_1679_, size_t v_i_1680_, lean_object* v_bs_1681_){
_start:
{
uint8_t v___x_1682_; 
v___x_1682_ = lean_usize_dec_lt(v_i_1680_, v_sz_1679_);
if (v___x_1682_ == 0)
{
return v_bs_1681_;
}
else
{
lean_object* v_r1_1683_; lean_object* v_v_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v_bs_x27_1687_; lean_object* v___x_1688_; size_t v___x_1689_; size_t v___x_1690_; lean_object* v___x_1691_; 
v_r1_1683_ = lean_ctor_get(v_B0_1678_, 3);
v_v_1684_ = lean_array_uget(v_bs_1681_, v_i_1680_);
v___x_1685_ = l_G2Num_PilotS3c_instInhabitedSI_default;
v___x_1686_ = lean_unsigned_to_nat(0u);
v_bs_x27_1687_ = lean_array_uset(v_bs_1681_, v_i_1680_, v___x_1686_);
v___x_1688_ = lean_array_get_borrowed(v___x_1685_, v_r1_1683_, v_v_1684_);
lean_dec(v_v_1684_);
v___x_1689_ = ((size_t)1ULL);
v___x_1690_ = lean_usize_add(v_i_1680_, v___x_1689_);
lean_inc(v___x_1688_);
v___x_1691_ = lean_array_uset(v_bs_x27_1687_, v_i_1680_, v___x_1688_);
v_i_1680_ = v___x_1690_;
v_bs_1681_ = v___x_1691_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__1___boxed(lean_object* v_B0_1693_, lean_object* v_sz_1694_, lean_object* v_i_1695_, lean_object* v_bs_1696_){
_start:
{
size_t v_sz_boxed_1697_; size_t v_i_boxed_1698_; lean_object* v_res_1699_; 
v_sz_boxed_1697_ = lean_unbox_usize(v_sz_1694_);
lean_dec(v_sz_1694_);
v_i_boxed_1698_ = lean_unbox_usize(v_i_1695_);
lean_dec(v_i_1695_);
v_res_1699_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__1(v_B0_1693_, v_sz_boxed_1697_, v_i_boxed_1698_, v_bs_1696_);
lean_dec_ref(v_B0_1693_);
return v_res_1699_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__2(lean_object* v_B0_1700_, size_t v_sz_1701_, size_t v_i_1702_, lean_object* v_bs_1703_){
_start:
{
uint8_t v___x_1704_; 
v___x_1704_ = lean_usize_dec_lt(v_i_1702_, v_sz_1701_);
if (v___x_1704_ == 0)
{
return v_bs_1703_;
}
else
{
lean_object* v_r2_1705_; lean_object* v_v_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v_bs_x27_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; size_t v___x_1713_; size_t v___x_1714_; lean_object* v___x_1715_; 
v_r2_1705_ = lean_ctor_get(v_B0_1700_, 4);
v_v_1706_ = lean_array_uget(v_bs_1703_, v_i_1702_);
v___x_1707_ = l_G2Num_PilotS3c_instInhabitedSI_default;
v___x_1708_ = lean_unsigned_to_nat(0u);
v_bs_x27_1709_ = lean_array_uset(v_bs_1703_, v_i_1702_, v___x_1708_);
v___x_1710_ = lean_array_get_borrowed(v___x_1707_, v_r2_1705_, v_v_1706_);
lean_dec(v_v_1706_);
v___x_1711_ = lean_obj_once(&l_G2Num_CertSJ3Y_schurS___closed__0, &l_G2Num_CertSJ3Y_schurS___closed__0_once, _init_l_G2Num_CertSJ3Y_schurS___closed__0);
lean_inc(v___x_1710_);
v___x_1712_ = l_G2Num_PilotS3c_SI_divN(v___x_1710_, v___x_1711_);
v___x_1713_ = ((size_t)1ULL);
v___x_1714_ = lean_usize_add(v_i_1702_, v___x_1713_);
v___x_1715_ = lean_array_uset(v_bs_x27_1709_, v_i_1702_, v___x_1712_);
v_i_1702_ = v___x_1714_;
v_bs_1703_ = v___x_1715_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__2___boxed(lean_object* v_B0_1717_, lean_object* v_sz_1718_, lean_object* v_i_1719_, lean_object* v_bs_1720_){
_start:
{
size_t v_sz_boxed_1721_; size_t v_i_boxed_1722_; lean_object* v_res_1723_; 
v_sz_boxed_1721_ = lean_unbox_usize(v_sz_1718_);
lean_dec(v_sz_1718_);
v_i_boxed_1722_ = lean_unbox_usize(v_i_1719_);
lean_dec(v_i_1719_);
v_res_1723_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__2(v_B0_1717_, v_sz_boxed_1721_, v_i_boxed_1722_, v_bs_1720_);
lean_dec_ref(v_B0_1717_);
return v_res_1723_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_boundS___lam__0(lean_object* v_B0_1724_, lean_object* v_BI_1725_, lean_object* v_hq_1726_, lean_object* v_c_1727_, lean_object* v_lab_1728_){
_start:
{
size_t v_sz_1729_; size_t v___x_1730_; lean_object* v___x_1731_; lean_object* v_d0_1732_; lean_object* v_lo_1733_; lean_object* v_hi_1734_; lean_object* v___x_1735_; lean_object* v_d1_1736_; lean_object* v___x_1737_; lean_object* v_m_1738_; lean_object* v_out_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v_d2_1744_; lean_object* v___x_1745_; lean_object* v_d3_1746_; lean_object* v___x_1747_; lean_object* v_rad_1748_; lean_object* v_m_1749_; lean_object* v_out_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v_m_1753_; lean_object* v_out_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; 
v_sz_1729_ = lean_array_size(v_lab_1728_);
v___x_1730_ = ((size_t)0ULL);
lean_inc_ref_n(v_lab_1728_, 3);
v___x_1731_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__0(v_B0_1724_, v_sz_1729_, v___x_1730_, v_lab_1728_);
v_d0_1732_ = l_G2Num_PilotS3c_ivecOfSI(v___x_1731_);
v_lo_1733_ = lean_ctor_get(v_d0_1732_, 0);
lean_inc_ref(v_lo_1733_);
v_hi_1734_ = lean_ctor_get(v_d0_1732_, 1);
lean_inc_ref(v_hi_1734_);
v___x_1735_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__1(v_B0_1724_, v_sz_1729_, v___x_1730_, v_lab_1728_);
v_d1_1736_ = l_G2Num_PilotS3c_ivecOfSI(v___x_1735_);
v___x_1737_ = l_G2Num_PilotS3c_IVec_absMax(v_d1_1736_);
v_m_1738_ = lean_array_get_size(v___x_1737_);
v_out_1739_ = lean_mk_empty_array_with_capacity(v_m_1738_);
v___x_1740_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__2(v_B0_1724_, v_sz_1729_, v___x_1730_, v_lab_1728_);
v___x_1741_ = lean_unsigned_to_nat(0u);
v___x_1742_ = lean_unsigned_to_nat(1u);
v___x_1743_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1743_, 0, v___x_1741_);
lean_ctor_set(v___x_1743_, 1, v_m_1738_);
lean_ctor_set(v___x_1743_, 2, v___x_1742_);
v_d2_1744_ = l_G2Num_PilotS3c_ivecOfSI(v___x_1740_);
v___x_1745_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__17(v_BI_1725_, v_sz_1729_, v___x_1730_, v_lab_1728_);
v_d3_1746_ = l_G2Num_PilotS3c_ivecOfSI(v___x_1745_);
v___x_1747_ = l_G2Num_PilotS3c_IVec_absMax(v_d2_1744_);
v_rad_1748_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_PilotS3c_checkInterval_spec__18___redArg(v___x_1737_, v___x_1747_, v_hq_1726_, v_c_1727_, v___x_1743_, v_out_1739_, v___x_1741_);
lean_dec_ref_known(v___x_1743_, 3);
lean_dec_ref(v___x_1747_);
lean_dec_ref(v___x_1737_);
v_m_1749_ = lean_array_get_size(v_lo_1733_);
v_out_1750_ = lean_mk_empty_array_with_capacity(v_m_1749_);
v___x_1751_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1751_, 0, v___x_1741_);
lean_ctor_set(v___x_1751_, 1, v_m_1749_);
lean_ctor_set(v___x_1751_, 2, v___x_1742_);
v___x_1752_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_PilotS3c_IVec_sub_spec__0___redArg(v_lo_1733_, v_rad_1748_, v___x_1751_, v_out_1750_, v___x_1741_);
lean_dec_ref_known(v___x_1751_, 3);
lean_dec_ref(v_lo_1733_);
v_m_1753_ = lean_array_get_size(v_hi_1734_);
v_out_1754_ = lean_mk_empty_array_with_capacity(v_m_1753_);
v___x_1755_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1755_, 0, v___x_1741_);
lean_ctor_set(v___x_1755_, 1, v_m_1753_);
lean_ctor_set(v___x_1755_, 2, v___x_1742_);
v___x_1756_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00G2Num_PilotS3c_IVec_add_spec__0___redArg(v_hi_1734_, v_rad_1748_, v___x_1755_, v_out_1754_, v___x_1741_);
lean_dec_ref_known(v___x_1755_, 3);
lean_dec_ref(v_rad_1748_);
lean_dec_ref(v_hi_1734_);
v___x_1757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1757_, 0, v___x_1752_);
lean_ctor_set(v___x_1757_, 1, v___x_1756_);
v___x_1758_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1758_, 0, v_d0_1732_);
lean_ctor_set(v___x_1758_, 1, v_d1_1736_);
lean_ctor_set(v___x_1758_, 2, v_d2_1744_);
lean_ctor_set(v___x_1758_, 3, v_d3_1746_);
lean_ctor_set(v___x_1758_, 4, v___x_1757_);
return v___x_1758_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_boundS___lam__0___boxed(lean_object* v_B0_1759_, lean_object* v_BI_1760_, lean_object* v_hq_1761_, lean_object* v_c_1762_, lean_object* v_lab_1763_){
_start:
{
lean_object* v_res_1764_; 
v_res_1764_ = l_G2Num_CertSJ3Y_boundS___lam__0(v_B0_1759_, v_BI_1760_, v_hq_1761_, v_c_1762_, v_lab_1763_);
lean_dec_ref(v_c_1762_);
lean_dec(v_hq_1761_);
lean_dec_ref(v_BI_1760_);
lean_dec_ref(v_B0_1759_);
return v_res_1764_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___lam__0(lean_object* v___x_1765_, lean_object* v___x_1766_, lean_object* v_t_1767_, lean_object* v___x_1768_, lean_object* v_h_1769_, lean_object* v_b_1770_, lean_object* v___x_1771_, lean_object* v_x_1772_, lean_object* v_s_1773_){
_start:
{
lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v_lo_1778_; lean_object* v_hi_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v_lo_1782_; lean_object* v_hi_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v_lo_1787_; lean_object* v_hi_1788_; lean_object* v___x_1790_; uint8_t v_isShared_1791_; uint8_t v_isSharedCheck_1801_; 
v___x_1774_ = lean_nat_to_int(v___x_1765_);
v___x_1775_ = lean_array_get_borrowed(v___x_1766_, v_t_1767_, v_s_1773_);
v___x_1776_ = lean_array_get_borrowed(v___x_1768_, v_x_1772_, v___x_1775_);
lean_inc(v___x_1776_);
v___x_1777_ = l_G2Num_PilotS3c_SI_smulN(v___x_1774_, v___x_1776_);
v_lo_1778_ = lean_ctor_get(v___x_1777_, 0);
lean_inc(v_lo_1778_);
v_hi_1779_ = lean_ctor_get(v___x_1777_, 1);
lean_inc(v_hi_1779_);
lean_dec_ref(v___x_1777_);
v___x_1780_ = lean_array_get_borrowed(v___x_1766_, v_h_1769_, v_s_1773_);
v___x_1781_ = lean_array_get_borrowed(v___x_1768_, v_x_1772_, v___x_1780_);
v_lo_1782_ = lean_ctor_get(v___x_1781_, 0);
v_hi_1783_ = lean_ctor_get(v___x_1781_, 1);
v___x_1784_ = lean_array_get_borrowed(v___x_1766_, v_b_1770_, v_s_1773_);
v___x_1785_ = lean_array_get_borrowed(v___x_1768_, v_x_1772_, v___x_1784_);
lean_inc(v___x_1785_);
v___x_1786_ = l_G2Num_PilotS3c_SI_smulN(v___x_1774_, v___x_1785_);
lean_dec(v___x_1774_);
v_lo_1787_ = lean_ctor_get(v___x_1786_, 0);
v_hi_1788_ = lean_ctor_get(v___x_1786_, 1);
v_isSharedCheck_1801_ = !lean_is_exclusive(v___x_1786_);
if (v_isSharedCheck_1801_ == 0)
{
v___x_1790_ = v___x_1786_;
v_isShared_1791_ = v_isSharedCheck_1801_;
goto v_resetjp_1789_;
}
else
{
lean_inc(v_hi_1788_);
lean_inc(v_lo_1787_);
lean_dec(v___x_1786_);
v___x_1790_ = lean_box(0);
v_isShared_1791_ = v_isSharedCheck_1801_;
goto v_resetjp_1789_;
}
v_resetjp_1789_:
{
lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1797_; 
v___x_1792_ = lean_int_add(v_lo_1778_, v_lo_1782_);
lean_dec(v_lo_1778_);
v___x_1793_ = lean_int_add(v_hi_1779_, v_hi_1783_);
lean_dec(v_hi_1779_);
v___x_1794_ = lean_int_add(v___x_1792_, v_lo_1787_);
lean_dec(v_lo_1787_);
lean_dec(v___x_1792_);
v___x_1795_ = lean_int_add(v___x_1793_, v_hi_1788_);
lean_dec(v_hi_1788_);
lean_dec(v___x_1793_);
if (v_isShared_1791_ == 0)
{
lean_ctor_set(v___x_1790_, 1, v___x_1795_);
lean_ctor_set(v___x_1790_, 0, v___x_1794_);
v___x_1797_ = v___x_1790_;
goto v_reusejp_1796_;
}
else
{
lean_object* v_reuseFailAlloc_1800_; 
v_reuseFailAlloc_1800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1800_, 0, v___x_1794_);
lean_ctor_set(v_reuseFailAlloc_1800_, 1, v___x_1795_);
v___x_1797_ = v_reuseFailAlloc_1800_;
goto v_reusejp_1796_;
}
v_reusejp_1796_:
{
lean_object* v___x_1798_; lean_object* v___x_1799_; 
v___x_1798_ = lean_nat_to_int(v___x_1771_);
v___x_1799_ = l_G2Num_PilotS3c_SI_divN(v___x_1797_, v___x_1798_);
lean_dec(v___x_1798_);
return v___x_1799_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___lam__0___boxed(lean_object* v___x_1802_, lean_object* v___x_1803_, lean_object* v_t_1804_, lean_object* v___x_1805_, lean_object* v_h_1806_, lean_object* v_b_1807_, lean_object* v___x_1808_, lean_object* v_x_1809_, lean_object* v_s_1810_){
_start:
{
lean_object* v_res_1811_; 
v_res_1811_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___lam__0(v___x_1802_, v___x_1803_, v_t_1804_, v___x_1805_, v_h_1806_, v_b_1807_, v___x_1808_, v_x_1809_, v_s_1810_);
lean_dec(v_s_1810_);
lean_dec_ref(v_x_1809_);
lean_dec_ref(v_b_1807_);
lean_dec_ref(v_h_1806_);
lean_dec_ref(v___x_1805_);
lean_dec_ref(v_t_1804_);
lean_dec(v___x_1803_);
return v_res_1811_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___closed__0(void){
_start:
{
lean_object* v___x_1812_; lean_object* v___x_1813_; 
v___x_1812_ = lean_unsigned_to_nat(3u);
v___x_1813_ = lean_nat_to_int(v___x_1812_);
return v___x_1813_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___closed__1(void){
_start:
{
lean_object* v___x_1814_; lean_object* v___x_1815_; 
v___x_1814_ = lean_unsigned_to_nat(6u);
v___x_1815_ = lean_nat_to_int(v___x_1814_);
return v___x_1815_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4(lean_object* v_st_1816_, lean_object* v_swl_1817_, lean_object* v_B0_1818_, lean_object* v_kb_1819_, lean_object* v_BI_1820_, lean_object* v_hq_1821_, lean_object* v_r_1822_, lean_object* v_Fg3_1823_, size_t v_sz_1824_, size_t v_i_1825_, lean_object* v_bs_1826_){
_start:
{
uint8_t v___x_1827_; 
v___x_1827_ = lean_usize_dec_lt(v_i_1825_, v_sz_1824_);
if (v___x_1827_ == 0)
{
return v_bs_1826_;
}
else
{
lean_object* v_t_1828_; lean_object* v_h_1829_; lean_object* v_b_1830_; lean_object* v_k_1831_; lean_object* v_r_1832_; lean_object* v_r1_1833_; lean_object* v_model_1834_; lean_object* v_v_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v_bs_x27_1840_; lean_object* v_t_1841_; lean_object* v_b_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___y_1854_; uint8_t v___x_1960_; 
v_t_1828_ = lean_ctor_get(v_st_1816_, 0);
v_h_1829_ = lean_ctor_get(v_st_1816_, 1);
v_b_1830_ = lean_ctor_get(v_st_1816_, 2);
v_k_1831_ = lean_ctor_get(v_B0_1818_, 0);
v_r_1832_ = lean_ctor_get(v_B0_1818_, 2);
v_r1_1833_ = lean_ctor_get(v_B0_1818_, 3);
v_model_1834_ = lean_ctor_get(v_r_1822_, 25);
v_v_1835_ = lean_array_uget(v_bs_1826_, v_i_1825_);
v___x_1836_ = lean_unsigned_to_nat(0u);
v___x_1837_ = l_G2Num_PilotS3c_instInhabitedSI_default;
v___x_1838_ = lean_unsigned_to_nat(3u);
v___x_1839_ = lean_unsigned_to_nat(2u);
v_bs_x27_1840_ = lean_array_uset(v_bs_1826_, v_i_1825_, v___x_1836_);
v_t_1841_ = lean_array_get_borrowed(v___x_1836_, v_t_1828_, v_v_1835_);
v_b_1842_ = lean_array_get_borrowed(v___x_1836_, v_b_1830_, v_v_1835_);
v___x_1843_ = lean_array_get_borrowed(v___x_1837_, v_swl_1817_, v_t_1841_);
v___x_1844_ = lean_array_get_borrowed(v___x_1836_, v_h_1829_, v_v_1835_);
v___x_1845_ = lean_array_get_borrowed(v___x_1837_, v_swl_1817_, v___x_1844_);
lean_inc(v___x_1845_);
v___x_1846_ = l_G2Num_PilotS3c_SI_mul(v___x_1843_, v___x_1845_);
v___x_1847_ = lean_array_get_borrowed(v___x_1837_, v_swl_1817_, v_b_1842_);
lean_inc(v___x_1847_);
v___x_1848_ = l_G2Num_PilotS3c_SI_mul(v___x_1846_, v___x_1847_);
lean_dec_ref(v___x_1846_);
v___x_1849_ = lean_array_get_borrowed(v___x_1837_, v_k_1831_, v_t_1841_);
lean_inc(v___x_1849_);
v___x_1850_ = l_G2Num_PilotS3c_SI_mul(v___x_1848_, v___x_1849_);
lean_dec_ref(v___x_1848_);
v___x_1851_ = lean_array_get_borrowed(v___x_1837_, v_k_1831_, v_b_1842_);
lean_inc(v___x_1851_);
v___x_1852_ = l_G2Num_PilotS3c_SI_mul(v___x_1850_, v___x_1851_);
lean_dec_ref(v___x_1850_);
v___x_1960_ = lean_nat_dec_eq(v_model_1834_, v___x_1838_);
if (v___x_1960_ == 0)
{
lean_object* v___x_1961_; 
v___x_1961_ = l_G2Num_PilotS3c_SI_one;
v___y_1854_ = v___x_1961_;
goto v___jp_1853_;
}
else
{
lean_object* v___x_1962_; lean_object* v_g_1963_; lean_object* v_fst_1964_; lean_object* v_snd_1965_; lean_object* v___x_1967_; uint8_t v_isShared_1968_; uint8_t v_isSharedCheck_1972_; 
v___x_1962_ = lean_unsigned_to_nat(512u);
v_g_1963_ = l_G2Num_SixJ_gFacP(v_Fg3_1823_, v___x_1962_, v_t_1841_, v___x_1844_, v_b_1842_);
v_fst_1964_ = lean_ctor_get(v_g_1963_, 0);
v_snd_1965_ = lean_ctor_get(v_g_1963_, 1);
v_isSharedCheck_1972_ = !lean_is_exclusive(v_g_1963_);
if (v_isSharedCheck_1972_ == 0)
{
v___x_1967_ = v_g_1963_;
v_isShared_1968_ = v_isSharedCheck_1972_;
goto v_resetjp_1966_;
}
else
{
lean_inc(v_snd_1965_);
lean_inc(v_fst_1964_);
lean_dec(v_g_1963_);
v___x_1967_ = lean_box(0);
v_isShared_1968_ = v_isSharedCheck_1972_;
goto v_resetjp_1966_;
}
v_resetjp_1966_:
{
lean_object* v___x_1970_; 
if (v_isShared_1968_ == 0)
{
v___x_1970_ = v___x_1967_;
goto v_reusejp_1969_;
}
else
{
lean_object* v_reuseFailAlloc_1971_; 
v_reuseFailAlloc_1971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1971_, 0, v_fst_1964_);
lean_ctor_set(v_reuseFailAlloc_1971_, 1, v_snd_1965_);
v___x_1970_ = v_reuseFailAlloc_1971_;
goto v_reusejp_1969_;
}
v_reusejp_1969_:
{
v___y_1854_ = v___x_1970_;
goto v___jp_1853_;
}
}
}
v___jp_1853_:
{
lean_object* v___x_1855_; lean_object* v_lo_1856_; lean_object* v_hi_1857_; lean_object* v_lo_1858_; lean_object* v_hi_1859_; lean_object* v_r_1860_; lean_object* v_r1_1861_; lean_object* v_r2_1862_; lean_object* v_rb1_1863_; lean_object* v___x_1864_; lean_object* v_lo_1865_; lean_object* v_hi_1866_; lean_object* v___x_1868_; uint8_t v_isShared_1869_; uint8_t v_isSharedCheck_1959_; 
v___x_1855_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___lam__0(v___x_1838_, v___x_1836_, v_t_1828_, v___x_1837_, v_h_1829_, v_b_1830_, v___x_1839_, v_r_1832_, v_v_1835_);
v_lo_1856_ = lean_ctor_get(v___x_1855_, 0);
lean_inc(v_lo_1856_);
v_hi_1857_ = lean_ctor_get(v___x_1855_, 1);
lean_inc(v_hi_1857_);
lean_dec_ref(v___x_1855_);
v_lo_1858_ = lean_ctor_get(v_kb_1819_, 0);
v_hi_1859_ = lean_ctor_get(v_kb_1819_, 1);
v_r_1860_ = lean_ctor_get(v_BI_1820_, 2);
v_r1_1861_ = lean_ctor_get(v_BI_1820_, 3);
v_r2_1862_ = lean_ctor_get(v_BI_1820_, 4);
v_rb1_1863_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___lam__0(v___x_1838_, v___x_1836_, v_t_1828_, v___x_1837_, v_h_1829_, v_b_1830_, v___x_1839_, v_r1_1833_, v_v_1835_);
v___x_1864_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___lam__0(v___x_1838_, v___x_1836_, v_t_1828_, v___x_1837_, v_h_1829_, v_b_1830_, v___x_1839_, v_r_1860_, v_v_1835_);
v_lo_1865_ = lean_ctor_get(v___x_1864_, 0);
v_hi_1866_ = lean_ctor_get(v___x_1864_, 1);
v_isSharedCheck_1959_ = !lean_is_exclusive(v___x_1864_);
if (v_isSharedCheck_1959_ == 0)
{
v___x_1868_ = v___x_1864_;
v_isShared_1869_ = v_isSharedCheck_1959_;
goto v_resetjp_1867_;
}
else
{
lean_inc(v_hi_1866_);
lean_inc(v_lo_1865_);
lean_dec(v___x_1864_);
v___x_1868_ = lean_box(0);
v_isShared_1869_ = v_isSharedCheck_1959_;
goto v_resetjp_1867_;
}
v_resetjp_1867_:
{
lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v_rrI_1873_; 
v___x_1870_ = lean_int_sub(v_lo_1865_, v_hi_1859_);
lean_dec(v_lo_1865_);
v___x_1871_ = lean_int_sub(v_hi_1866_, v_lo_1858_);
lean_dec(v_hi_1866_);
if (v_isShared_1869_ == 0)
{
lean_ctor_set(v___x_1868_, 1, v___x_1871_);
lean_ctor_set(v___x_1868_, 0, v___x_1870_);
v_rrI_1873_ = v___x_1868_;
goto v_reusejp_1872_;
}
else
{
lean_object* v_reuseFailAlloc_1958_; 
v_reuseFailAlloc_1958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1958_, 0, v___x_1870_);
lean_ctor_set(v_reuseFailAlloc_1958_, 1, v___x_1871_);
v_rrI_1873_ = v_reuseFailAlloc_1958_;
goto v_reusejp_1872_;
}
v_reusejp_1872_:
{
lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v_eh_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v_lo_1882_; lean_object* v___x_1883_; lean_object* v_hi_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v_lo_1887_; lean_object* v_hi_1888_; lean_object* v_rb1I_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v_lo_1893_; lean_object* v_hi_1894_; lean_object* v___x_1896_; uint8_t v_isShared_1897_; uint8_t v_isSharedCheck_1957_; 
v___x_1874_ = l_G2Num_PilotS3c_SI_mag(v_rrI_1873_);
v___x_1875_ = lean_int_mul(v_hq_1821_, v___x_1874_);
lean_dec(v___x_1874_);
v___x_1876_ = lean_int_neg(v___x_1875_);
lean_dec(v___x_1875_);
v___x_1877_ = l_G2Num_PilotS3c_SQ;
v___x_1878_ = lean_int_ediv(v___x_1876_, v___x_1877_);
lean_dec(v___x_1876_);
v_eh_1879_ = lean_int_neg(v___x_1878_);
lean_dec(v___x_1878_);
v___x_1880_ = lean_int_neg(v_eh_1879_);
v___x_1881_ = l_G2Num_PilotS3c_expPt(v___x_1880_);
lean_dec(v___x_1880_);
v_lo_1882_ = lean_ctor_get(v___x_1881_, 0);
lean_inc(v_lo_1882_);
lean_dec_ref(v___x_1881_);
v___x_1883_ = l_G2Num_PilotS3c_expPt(v_eh_1879_);
lean_dec(v_eh_1879_);
v_hi_1884_ = lean_ctor_get(v___x_1883_, 1);
lean_inc(v_hi_1884_);
lean_dec_ref(v___x_1883_);
lean_inc_ref_n(v_rrI_1873_, 2);
v___x_1885_ = l_G2Num_PilotS3c_SI_mul(v_rrI_1873_, v_rrI_1873_);
v___x_1886_ = l_G2Num_PilotS3c_SI_mul(v___x_1885_, v_rrI_1873_);
lean_dec_ref(v___x_1885_);
v_lo_1887_ = lean_ctor_get(v___x_1886_, 0);
lean_inc(v_lo_1887_);
v_hi_1888_ = lean_ctor_get(v___x_1886_, 1);
lean_inc(v_hi_1888_);
lean_dec_ref(v___x_1886_);
v_rb1I_1889_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___lam__0(v___x_1838_, v___x_1836_, v_t_1828_, v___x_1837_, v_h_1829_, v_b_1830_, v___x_1839_, v_r1_1861_, v_v_1835_);
v___x_1890_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___closed__0);
v___x_1891_ = l_G2Num_PilotS3c_SI_mul(v_rrI_1873_, v_rb1I_1889_);
lean_dec_ref(v_rrI_1873_);
v___x_1892_ = l_G2Num_PilotS3c_SI_smulN(v___x_1890_, v___x_1891_);
v_lo_1893_ = lean_ctor_get(v___x_1892_, 0);
v_hi_1894_ = lean_ctor_get(v___x_1892_, 1);
v_isSharedCheck_1957_ = !lean_is_exclusive(v___x_1892_);
if (v_isSharedCheck_1957_ == 0)
{
v___x_1896_ = v___x_1892_;
v_isShared_1897_ = v_isSharedCheck_1957_;
goto v_resetjp_1895_;
}
else
{
lean_inc(v_hi_1894_);
lean_inc(v_lo_1893_);
lean_dec(v___x_1892_);
v___x_1896_ = lean_box(0);
v_isShared_1897_ = v_isSharedCheck_1957_;
goto v_resetjp_1895_;
}
v_resetjp_1895_:
{
lean_object* v_rb2I_1898_; lean_object* v_lo_1899_; lean_object* v_hi_1900_; lean_object* v___x_1902_; uint8_t v_isShared_1903_; uint8_t v_isSharedCheck_1956_; 
v_rb2I_1898_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___lam__0(v___x_1838_, v___x_1836_, v_t_1828_, v___x_1837_, v_h_1829_, v_b_1830_, v___x_1839_, v_r2_1862_, v_v_1835_);
lean_dec(v_v_1835_);
v_lo_1899_ = lean_ctor_get(v_rb2I_1898_, 0);
v_hi_1900_ = lean_ctor_get(v_rb2I_1898_, 1);
v_isSharedCheck_1956_ = !lean_is_exclusive(v_rb2I_1898_);
if (v_isSharedCheck_1956_ == 0)
{
v___x_1902_ = v_rb2I_1898_;
v_isShared_1903_ = v_isSharedCheck_1956_;
goto v_resetjp_1901_;
}
else
{
lean_inc(v_hi_1900_);
lean_inc(v_lo_1899_);
lean_dec(v_rb2I_1898_);
v___x_1902_ = lean_box(0);
v_isShared_1903_ = v_isSharedCheck_1956_;
goto v_resetjp_1901_;
}
v_resetjp_1901_:
{
lean_object* v_b0_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v_rr0_1908_; 
v_b0_1904_ = l_G2Num_PilotS3c_SI_mul(v___x_1852_, v___y_1854_);
lean_dec_ref(v___x_1852_);
v___x_1905_ = lean_int_sub(v_lo_1856_, v_hi_1859_);
lean_dec(v_lo_1856_);
v___x_1906_ = lean_int_sub(v_hi_1857_, v_lo_1858_);
lean_dec(v_hi_1857_);
if (v_isShared_1903_ == 0)
{
lean_ctor_set(v___x_1902_, 1, v___x_1906_);
lean_ctor_set(v___x_1902_, 0, v___x_1905_);
v_rr0_1908_ = v___x_1902_;
goto v_reusejp_1907_;
}
else
{
lean_object* v_reuseFailAlloc_1955_; 
v_reuseFailAlloc_1955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1955_, 0, v___x_1905_);
lean_ctor_set(v_reuseFailAlloc_1955_, 1, v___x_1906_);
v_rr0_1908_ = v_reuseFailAlloc_1955_;
goto v_reusejp_1907_;
}
v_reusejp_1907_:
{
lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v_lo_1911_; lean_object* v_hi_1912_; lean_object* v___x_1914_; uint8_t v_isShared_1915_; uint8_t v_isSharedCheck_1954_; 
lean_inc_ref_n(v_rr0_1908_, 2);
v___x_1909_ = l_G2Num_PilotS3c_SI_mul(v_b0_1904_, v_rr0_1908_);
v___x_1910_ = l_G2Num_PilotS3c_SI_mul(v_rr0_1908_, v_rr0_1908_);
lean_dec_ref(v_rr0_1908_);
v_lo_1911_ = lean_ctor_get(v___x_1910_, 0);
v_hi_1912_ = lean_ctor_get(v___x_1910_, 1);
v_isSharedCheck_1954_ = !lean_is_exclusive(v___x_1910_);
if (v_isSharedCheck_1954_ == 0)
{
v___x_1914_ = v___x_1910_;
v_isShared_1915_ = v_isSharedCheck_1954_;
goto v_resetjp_1913_;
}
else
{
lean_inc(v_hi_1912_);
lean_inc(v_lo_1911_);
lean_dec(v___x_1910_);
v___x_1914_ = lean_box(0);
v_isShared_1915_ = v_isSharedCheck_1954_;
goto v_resetjp_1913_;
}
v_resetjp_1913_:
{
lean_object* v_lo_1916_; lean_object* v_hi_1917_; lean_object* v___x_1919_; uint8_t v_isShared_1920_; uint8_t v_isSharedCheck_1953_; 
v_lo_1916_ = lean_ctor_get(v_rb1_1863_, 0);
v_hi_1917_ = lean_ctor_get(v_rb1_1863_, 1);
v_isSharedCheck_1953_ = !lean_is_exclusive(v_rb1_1863_);
if (v_isSharedCheck_1953_ == 0)
{
v___x_1919_ = v_rb1_1863_;
v_isShared_1920_ = v_isSharedCheck_1953_;
goto v_resetjp_1918_;
}
else
{
lean_inc(v_hi_1917_);
lean_inc(v_lo_1916_);
lean_dec(v_rb1_1863_);
v___x_1919_ = lean_box(0);
v_isShared_1920_ = v_isSharedCheck_1953_;
goto v_resetjp_1918_;
}
v_resetjp_1918_:
{
lean_object* v___x_1922_; 
if (v_isShared_1920_ == 0)
{
lean_ctor_set(v___x_1919_, 1, v_hi_1884_);
lean_ctor_set(v___x_1919_, 0, v_lo_1882_);
v___x_1922_ = v___x_1919_;
goto v_reusejp_1921_;
}
else
{
lean_object* v_reuseFailAlloc_1952_; 
v_reuseFailAlloc_1952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1952_, 0, v_lo_1882_);
lean_ctor_set(v_reuseFailAlloc_1952_, 1, v_hi_1884_);
v___x_1922_ = v_reuseFailAlloc_1952_;
goto v_reusejp_1921_;
}
v_reusejp_1921_:
{
lean_object* v_bIt_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1929_; 
v_bIt_1923_ = l_G2Num_PilotS3c_SI_mul(v_b0_1904_, v___x_1922_);
v___x_1924_ = lean_int_add(v_lo_1887_, v_lo_1893_);
lean_dec(v_lo_1893_);
lean_dec(v_lo_1887_);
v___x_1925_ = lean_int_add(v_hi_1888_, v_hi_1894_);
lean_dec(v_hi_1894_);
lean_dec(v_hi_1888_);
v___x_1926_ = lean_int_add(v___x_1924_, v_lo_1899_);
lean_dec(v_lo_1899_);
lean_dec(v___x_1924_);
v___x_1927_ = lean_int_add(v___x_1925_, v_hi_1900_);
lean_dec(v_hi_1900_);
lean_dec(v___x_1925_);
if (v_isShared_1915_ == 0)
{
lean_ctor_set(v___x_1914_, 1, v___x_1927_);
lean_ctor_set(v___x_1914_, 0, v___x_1926_);
v___x_1929_ = v___x_1914_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1951_; 
v_reuseFailAlloc_1951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1951_, 0, v___x_1926_);
lean_ctor_set(v_reuseFailAlloc_1951_, 1, v___x_1927_);
v___x_1929_ = v_reuseFailAlloc_1951_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
lean_object* v_b3_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1934_; 
v_b3_1930_ = l_G2Num_PilotS3c_SI_mul(v_bIt_1923_, v___x_1929_);
lean_dec_ref(v_bIt_1923_);
v___x_1931_ = lean_int_add(v_lo_1911_, v_lo_1916_);
lean_dec(v_lo_1916_);
lean_dec(v_lo_1911_);
v___x_1932_ = lean_int_add(v_hi_1912_, v_hi_1917_);
lean_dec(v_hi_1917_);
lean_dec(v_hi_1912_);
if (v_isShared_1897_ == 0)
{
lean_ctor_set(v___x_1896_, 1, v___x_1932_);
lean_ctor_set(v___x_1896_, 0, v___x_1931_);
v___x_1934_ = v___x_1896_;
goto v_reusejp_1933_;
}
else
{
lean_object* v_reuseFailAlloc_1950_; 
v_reuseFailAlloc_1950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1950_, 0, v___x_1931_);
lean_ctor_set(v_reuseFailAlloc_1950_, 1, v___x_1932_);
v___x_1934_ = v_reuseFailAlloc_1950_;
goto v_reusejp_1933_;
}
v_reusejp_1933_:
{
lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; size_t v___x_1946_; size_t v___x_1947_; lean_object* v___x_1948_; 
v___x_1935_ = l_G2Num_PilotS3c_SI_mul(v_b0_1904_, v___x_1934_);
v___x_1936_ = lean_obj_once(&l_G2Num_CertSJ3Y_schurS___closed__0, &l_G2Num_CertSJ3Y_schurS___closed__0_once, _init_l_G2Num_CertSJ3Y_schurS___closed__0);
v___x_1937_ = l_G2Num_PilotS3c_SI_divN(v___x_1935_, v___x_1936_);
v___x_1938_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___closed__1);
v___x_1939_ = l_G2Num_PilotS3c_SI_divN(v_b3_1930_, v___x_1938_);
v___x_1940_ = lean_unsigned_to_nat(4u);
v___x_1941_ = lean_mk_empty_array_with_capacity(v___x_1940_);
v___x_1942_ = lean_array_push(v___x_1941_, v_b0_1904_);
v___x_1943_ = lean_array_push(v___x_1942_, v___x_1909_);
v___x_1944_ = lean_array_push(v___x_1943_, v___x_1937_);
v___x_1945_ = lean_array_push(v___x_1944_, v___x_1939_);
v___x_1946_ = ((size_t)1ULL);
v___x_1947_ = lean_usize_add(v_i_1825_, v___x_1946_);
v___x_1948_ = lean_array_uset(v_bs_x27_1840_, v_i_1825_, v___x_1945_);
v_i_1825_ = v___x_1947_;
v_bs_1826_ = v___x_1948_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4___boxed(lean_object* v_st_1973_, lean_object* v_swl_1974_, lean_object* v_B0_1975_, lean_object* v_kb_1976_, lean_object* v_BI_1977_, lean_object* v_hq_1978_, lean_object* v_r_1979_, lean_object* v_Fg3_1980_, lean_object* v_sz_1981_, lean_object* v_i_1982_, lean_object* v_bs_1983_){
_start:
{
size_t v_sz_boxed_1984_; size_t v_i_boxed_1985_; lean_object* v_res_1986_; 
v_sz_boxed_1984_ = lean_unbox_usize(v_sz_1981_);
lean_dec(v_sz_1981_);
v_i_boxed_1985_ = lean_unbox_usize(v_i_1982_);
lean_dec(v_i_1982_);
v_res_1986_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4(v_st_1973_, v_swl_1974_, v_B0_1975_, v_kb_1976_, v_BI_1977_, v_hq_1978_, v_r_1979_, v_Fg3_1980_, v_sz_boxed_1984_, v_i_boxed_1985_, v_bs_1983_);
lean_dec_ref(v_Fg3_1980_);
lean_dec_ref(v_r_1979_);
lean_dec(v_hq_1978_);
lean_dec_ref(v_BI_1977_);
lean_dec_ref(v_kb_1976_);
lean_dec_ref(v_B0_1975_);
lean_dec_ref(v_swl_1974_);
lean_dec_ref(v_st_1973_);
return v_res_1986_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_boundS_spec__5(lean_object* v_B0_1987_, lean_object* v_BI_1988_, lean_object* v_H_1989_, lean_object* v_as_1990_, size_t v_i_1991_, size_t v_stop_1992_, lean_object* v_b_1993_){
_start:
{
lean_object* v___y_1995_; uint8_t v___x_1999_; 
v___x_1999_ = lean_usize_dec_eq(v_i_1991_, v_stop_1992_);
if (v___x_1999_ == 0)
{
lean_object* v_r_2000_; lean_object* v_r1_2001_; lean_object* v_r2_2002_; lean_object* v_r3_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v_lo_2008_; lean_object* v_hi_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v_lo_2013_; lean_object* v_hi_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v_lo_2017_; lean_object* v_hi_2018_; lean_object* v___x_2020_; uint8_t v_isShared_2021_; uint8_t v_isSharedCheck_2047_; 
v_r_2000_ = lean_ctor_get(v_B0_1987_, 2);
v_r1_2001_ = lean_ctor_get(v_B0_1987_, 3);
v_r2_2002_ = lean_ctor_get(v_B0_1987_, 4);
v_r3_2003_ = lean_ctor_get(v_BI_1988_, 5);
v___x_2004_ = l_G2Num_PilotS3c_instInhabitedSI_default;
v___x_2005_ = lean_array_uget_borrowed(v_as_1990_, v_i_1991_);
v___x_2006_ = lean_array_get_borrowed(v___x_2004_, v_r2_2002_, v___x_2005_);
v___x_2007_ = l_G2Num_PilotS3c_SI_magI(v___x_2006_);
v_lo_2008_ = lean_ctor_get(v___x_2007_, 0);
lean_inc(v_lo_2008_);
v_hi_2009_ = lean_ctor_get(v___x_2007_, 1);
lean_inc(v_hi_2009_);
lean_dec_ref(v___x_2007_);
v___x_2010_ = lean_array_get_borrowed(v___x_2004_, v_r3_2003_, v___x_2005_);
v___x_2011_ = l_G2Num_PilotS3c_SI_magI(v___x_2010_);
v___x_2012_ = l_G2Num_PilotS3c_SI_mul(v_H_1989_, v___x_2011_);
v_lo_2013_ = lean_ctor_get(v___x_2012_, 0);
lean_inc(v_lo_2013_);
v_hi_2014_ = lean_ctor_get(v___x_2012_, 1);
lean_inc(v_hi_2014_);
lean_dec_ref(v___x_2012_);
v___x_2015_ = lean_array_get_borrowed(v___x_2004_, v_r1_2001_, v___x_2005_);
v___x_2016_ = l_G2Num_PilotS3c_SI_magI(v___x_2015_);
v_lo_2017_ = lean_ctor_get(v___x_2016_, 0);
v_hi_2018_ = lean_ctor_get(v___x_2016_, 1);
v_isSharedCheck_2047_ = !lean_is_exclusive(v___x_2016_);
if (v_isSharedCheck_2047_ == 0)
{
v___x_2020_ = v___x_2016_;
v_isShared_2021_ = v_isSharedCheck_2047_;
goto v_resetjp_2019_;
}
else
{
lean_inc(v_hi_2018_);
lean_inc(v_lo_2017_);
lean_dec(v___x_2016_);
v___x_2020_ = lean_box(0);
v_isShared_2021_ = v_isSharedCheck_2047_;
goto v_resetjp_2019_;
}
v_resetjp_2019_:
{
lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2025_; 
v___x_2022_ = lean_int_add(v_lo_2008_, v_lo_2013_);
lean_dec(v_lo_2013_);
lean_dec(v_lo_2008_);
v___x_2023_ = lean_int_add(v_hi_2009_, v_hi_2014_);
lean_dec(v_hi_2014_);
lean_dec(v_hi_2009_);
if (v_isShared_2021_ == 0)
{
lean_ctor_set(v___x_2020_, 1, v___x_2023_);
lean_ctor_set(v___x_2020_, 0, v___x_2022_);
v___x_2025_ = v___x_2020_;
goto v_reusejp_2024_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v___x_2022_);
lean_ctor_set(v_reuseFailAlloc_2046_, 1, v___x_2023_);
v___x_2025_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2024_;
}
v_reusejp_2024_:
{
lean_object* v___x_2026_; lean_object* v_lo_2027_; lean_object* v_hi_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v_hi_2031_; lean_object* v___x_2033_; uint8_t v_isShared_2034_; uint8_t v_isSharedCheck_2044_; 
v___x_2026_ = l_G2Num_PilotS3c_SI_mul(v_H_1989_, v___x_2025_);
v_lo_2027_ = lean_ctor_get(v___x_2026_, 0);
lean_inc(v_lo_2027_);
v_hi_2028_ = lean_ctor_get(v___x_2026_, 1);
lean_inc(v_hi_2028_);
lean_dec_ref(v___x_2026_);
v___x_2029_ = lean_array_get_borrowed(v___x_2004_, v_r_2000_, v___x_2005_);
v___x_2030_ = l_G2Num_PilotS3c_SI_magI(v___x_2029_);
v_hi_2031_ = lean_ctor_get(v___x_2030_, 1);
v_isSharedCheck_2044_ = !lean_is_exclusive(v___x_2030_);
if (v_isSharedCheck_2044_ == 0)
{
lean_object* v_unused_2045_; 
v_unused_2045_ = lean_ctor_get(v___x_2030_, 0);
lean_dec(v_unused_2045_);
v___x_2033_ = v___x_2030_;
v_isShared_2034_ = v_isSharedCheck_2044_;
goto v_resetjp_2032_;
}
else
{
lean_inc(v_hi_2031_);
lean_dec(v___x_2030_);
v___x_2033_ = lean_box(0);
v_isShared_2034_ = v_isSharedCheck_2044_;
goto v_resetjp_2032_;
}
v_resetjp_2032_:
{
lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2038_; 
v___x_2035_ = lean_int_add(v_lo_2017_, v_lo_2027_);
lean_dec(v_lo_2027_);
lean_dec(v_lo_2017_);
v___x_2036_ = lean_int_add(v_hi_2018_, v_hi_2028_);
lean_dec(v_hi_2028_);
lean_dec(v_hi_2018_);
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 1, v___x_2036_);
lean_ctor_set(v___x_2033_, 0, v___x_2035_);
v___x_2038_ = v___x_2033_;
goto v_reusejp_2037_;
}
else
{
lean_object* v_reuseFailAlloc_2043_; 
v_reuseFailAlloc_2043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2043_, 0, v___x_2035_);
lean_ctor_set(v_reuseFailAlloc_2043_, 1, v___x_2036_);
v___x_2038_ = v_reuseFailAlloc_2043_;
goto v_reusejp_2037_;
}
v_reusejp_2037_:
{
lean_object* v___x_2039_; lean_object* v_hi_2040_; lean_object* v___x_2041_; uint8_t v___x_2042_; 
v___x_2039_ = l_G2Num_PilotS3c_SI_mul(v_H_1989_, v___x_2038_);
v_hi_2040_ = lean_ctor_get(v___x_2039_, 1);
lean_inc(v_hi_2040_);
lean_dec_ref(v___x_2039_);
v___x_2041_ = lean_int_add(v_hi_2031_, v_hi_2040_);
lean_dec(v_hi_2040_);
lean_dec(v_hi_2031_);
v___x_2042_ = lean_int_dec_le(v_b_1993_, v___x_2041_);
if (v___x_2042_ == 0)
{
lean_dec(v___x_2041_);
v___y_1995_ = v_b_1993_;
goto v___jp_1994_;
}
else
{
lean_dec(v_b_1993_);
v___y_1995_ = v___x_2041_;
goto v___jp_1994_;
}
}
}
}
}
}
else
{
return v_b_1993_;
}
v___jp_1994_:
{
size_t v___x_1996_; size_t v___x_1997_; 
v___x_1996_ = ((size_t)1ULL);
v___x_1997_ = lean_usize_add(v_i_1991_, v___x_1996_);
v_i_1991_ = v___x_1997_;
v_b_1993_ = v___y_1995_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_boundS_spec__5___boxed(lean_object* v_B0_2048_, lean_object* v_BI_2049_, lean_object* v_H_2050_, lean_object* v_as_2051_, lean_object* v_i_2052_, lean_object* v_stop_2053_, lean_object* v_b_2054_){
_start:
{
size_t v_i_boxed_2055_; size_t v_stop_boxed_2056_; lean_object* v_res_2057_; 
v_i_boxed_2055_ = lean_unbox_usize(v_i_2052_);
lean_dec(v_i_2052_);
v_stop_boxed_2056_ = lean_unbox_usize(v_stop_2053_);
lean_dec(v_stop_2053_);
v_res_2057_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_boundS_spec__5(v_B0_2048_, v_BI_2049_, v_H_2050_, v_as_2051_, v_i_boxed_2055_, v_stop_boxed_2056_, v_b_2054_);
lean_dec_ref(v_as_2051_);
lean_dec_ref(v_H_2050_);
lean_dec_ref(v_BI_2049_);
lean_dec_ref(v_B0_2048_);
return v_res_2057_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__3(lean_object* v_B0_2058_, size_t v_sz_2059_, size_t v_i_2060_, lean_object* v_bs_2061_){
_start:
{
uint8_t v___x_2062_; 
v___x_2062_ = lean_usize_dec_lt(v_i_2060_, v_sz_2059_);
if (v___x_2062_ == 0)
{
return v_bs_2061_;
}
else
{
lean_object* v_W_2063_; lean_object* v_v_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v_bs_x27_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; size_t v___x_2070_; size_t v___x_2071_; lean_object* v___x_2072_; 
v_W_2063_ = lean_ctor_get(v_B0_2058_, 1);
v_v_2064_ = lean_array_uget(v_bs_2061_, v_i_2060_);
v___x_2065_ = l_G2Num_PilotS3c_instInhabitedSI_default;
v___x_2066_ = lean_unsigned_to_nat(0u);
v_bs_x27_2067_ = lean_array_uset(v_bs_2061_, v_i_2060_, v___x_2066_);
v___x_2068_ = lean_array_get_borrowed(v___x_2065_, v_W_2063_, v_v_2064_);
lean_dec(v_v_2064_);
v___x_2069_ = l_G2Num_PilotS3c_SI_sqrt(v___x_2068_);
v___x_2070_ = ((size_t)1ULL);
v___x_2071_ = lean_usize_add(v_i_2060_, v___x_2070_);
v___x_2072_ = lean_array_uset(v_bs_x27_2067_, v_i_2060_, v___x_2069_);
v_i_2060_ = v___x_2071_;
v_bs_2061_ = v___x_2072_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__3___boxed(lean_object* v_B0_2074_, lean_object* v_sz_2075_, lean_object* v_i_2076_, lean_object* v_bs_2077_){
_start:
{
size_t v_sz_boxed_2078_; size_t v_i_boxed_2079_; lean_object* v_res_2080_; 
v_sz_boxed_2078_ = lean_unbox_usize(v_sz_2075_);
lean_dec(v_sz_2075_);
v_i_boxed_2079_ = lean_unbox_usize(v_i_2076_);
lean_dec(v_i_2076_);
v_res_2080_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__3(v_B0_2074_, v_sz_boxed_2078_, v_i_boxed_2079_, v_bs_2077_);
lean_dec_ref(v_B0_2074_);
return v_res_2080_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_boundS(lean_object* v_r_2081_){
_start:
{
lean_object* v_cf_2082_; lean_object* v_st_2083_; lean_object* v_c_2084_; lean_object* v_hq_2085_; lean_object* v_kb_2086_; lean_object* v_B0_2087_; lean_object* v_BI_2088_; lean_object* v_H_2089_; lean_object* v_L_2090_; lean_object* v_nS_2091_; lean_object* v___x_2093_; uint8_t v_isShared_2094_; uint8_t v_isSharedCheck_2153_; 
v_cf_2082_ = lean_ctor_get(v_r_2081_, 1);
lean_inc_ref(v_cf_2082_);
v_st_2083_ = lean_ctor_get(v_r_2081_, 2);
lean_inc_ref(v_st_2083_);
v_c_2084_ = lean_ctor_get(v_r_2081_, 4);
lean_inc_ref(v_c_2084_);
v_hq_2085_ = lean_ctor_get(v_r_2081_, 6);
lean_inc_n(v_hq_2085_, 3);
v_kb_2086_ = lean_ctor_get(v_r_2081_, 9);
lean_inc_ref(v_kb_2086_);
v_B0_2087_ = lean_ctor_get(v_r_2081_, 13);
lean_inc_ref(v_B0_2087_);
v_BI_2088_ = lean_ctor_get(v_r_2081_, 14);
lean_inc_ref(v_BI_2088_);
v_H_2089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_H_2089_, 0, v_hq_2085_);
lean_ctor_set(v_H_2089_, 1, v_hq_2085_);
v_L_2090_ = lean_ctor_get(v_cf_2082_, 0);
v_nS_2091_ = lean_ctor_get(v_cf_2082_, 1);
v_isSharedCheck_2153_ = !lean_is_exclusive(v_cf_2082_);
if (v_isSharedCheck_2153_ == 0)
{
lean_object* v_unused_2154_; 
v_unused_2154_ = lean_ctor_get(v_cf_2082_, 2);
lean_dec(v_unused_2154_);
v___x_2093_ = v_cf_2082_;
v_isShared_2094_ = v_isSharedCheck_2153_;
goto v_resetjp_2092_;
}
else
{
lean_inc(v_nS_2091_);
lean_inc(v_L_2090_);
lean_dec(v_cf_2082_);
v___x_2093_ = lean_box(0);
v_isShared_2094_ = v_isSharedCheck_2153_;
goto v_resetjp_2092_;
}
v_resetjp_2092_:
{
lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; size_t v_sz_2098_; lean_object* v_t_2099_; lean_object* v_h_2100_; lean_object* v_b_2101_; size_t v___x_2102_; lean_object* v_swl_2103_; lean_object* v___x_2104_; size_t v_sz_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v_Fg3_2110_; lean_object* v_bvals_2111_; lean_object* v___x_2113_; uint8_t v_isShared_2114_; uint8_t v_isSharedCheck_2148_; 
v___x_2095_ = lean_unsigned_to_nat(1u);
v___x_2096_ = lean_nat_add(v_L_2090_, v___x_2095_);
v___x_2097_ = l_Array_range(v___x_2096_);
v_sz_2098_ = lean_array_size(v___x_2097_);
v_t_2099_ = lean_ctor_get(v_st_2083_, 0);
lean_inc_ref(v_t_2099_);
v_h_2100_ = lean_ctor_get(v_st_2083_, 1);
lean_inc_ref(v_h_2100_);
v_b_2101_ = lean_ctor_get(v_st_2083_, 2);
lean_inc_ref(v_b_2101_);
v___x_2102_ = ((size_t)0ULL);
lean_inc_ref(v___x_2097_);
v_swl_2103_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__3(v_B0_2087_, v_sz_2098_, v___x_2102_, v___x_2097_);
v___x_2104_ = l_Array_range(v_nS_2091_);
v_sz_2105_ = lean_array_size(v___x_2104_);
v___x_2106_ = lean_unsigned_to_nat(3u);
v___x_2107_ = lean_nat_mul(v___x_2106_, v_L_2090_);
lean_dec(v_L_2090_);
v___x_2108_ = lean_unsigned_to_nat(2u);
v___x_2109_ = lean_nat_add(v___x_2107_, v___x_2108_);
lean_dec(v___x_2107_);
v_Fg3_2110_ = l_G2Num_SixJ_factTable(v___x_2109_);
lean_dec(v___x_2109_);
v_bvals_2111_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_boundS_spec__4(v_st_2083_, v_swl_2103_, v_B0_2087_, v_kb_2086_, v_BI_2088_, v_hq_2085_, v_r_2081_, v_Fg3_2110_, v_sz_2105_, v___x_2102_, v___x_2104_);
lean_dec_ref(v_Fg3_2110_);
lean_dec_ref(v_r_2081_);
lean_dec_ref(v_kb_2086_);
lean_dec_ref(v_swl_2103_);
v_isSharedCheck_2148_ = !lean_is_exclusive(v_st_2083_);
if (v_isSharedCheck_2148_ == 0)
{
lean_object* v_unused_2149_; lean_object* v_unused_2150_; lean_object* v_unused_2151_; lean_object* v_unused_2152_; 
v_unused_2149_ = lean_ctor_get(v_st_2083_, 3);
lean_dec(v_unused_2149_);
v_unused_2150_ = lean_ctor_get(v_st_2083_, 2);
lean_dec(v_unused_2150_);
v_unused_2151_ = lean_ctor_get(v_st_2083_, 1);
lean_dec(v_unused_2151_);
v_unused_2152_ = lean_ctor_get(v_st_2083_, 0);
lean_dec(v_unused_2152_);
v___x_2113_ = v_st_2083_;
v_isShared_2114_ = v_isSharedCheck_2148_;
goto v_resetjp_2112_;
}
else
{
lean_dec(v_st_2083_);
v___x_2113_ = lean_box(0);
v_isShared_2114_ = v_isSharedCheck_2148_;
goto v_resetjp_2112_;
}
v_resetjp_2112_:
{
lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___y_2123_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; uint8_t v___x_2142_; 
v___x_2115_ = l_G2Num_CertSJ3Y_boundS___lam__0(v_B0_2087_, v_BI_2088_, v_hq_2085_, v_c_2084_, v_t_2099_);
v___x_2116_ = l_G2Num_CertSJ3Y_boundS___lam__0(v_B0_2087_, v_BI_2088_, v_hq_2085_, v_c_2084_, v_h_2100_);
v___x_2117_ = l_G2Num_CertSJ3Y_boundS___lam__0(v_B0_2087_, v_BI_2088_, v_hq_2085_, v_c_2084_, v_b_2101_);
lean_dec_ref(v_c_2084_);
lean_dec(v_hq_2085_);
v___x_2118_ = lean_mk_empty_array_with_capacity(v___x_2106_);
v___x_2119_ = lean_array_push(v___x_2118_, v___x_2115_);
v___x_2120_ = lean_array_push(v___x_2119_, v___x_2116_);
v___x_2121_ = lean_array_push(v___x_2120_, v___x_2117_);
v___x_2139_ = lean_unsigned_to_nat(0u);
v___x_2140_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_2141_ = lean_array_get_size(v___x_2097_);
v___x_2142_ = lean_nat_dec_lt(v___x_2139_, v___x_2141_);
if (v___x_2142_ == 0)
{
lean_dec_ref(v___x_2097_);
lean_dec_ref_known(v_H_2089_, 2);
lean_dec_ref(v_BI_2088_);
lean_dec_ref(v_B0_2087_);
v___y_2123_ = v___x_2140_;
goto v___jp_2122_;
}
else
{
uint8_t v___x_2143_; 
v___x_2143_ = lean_nat_dec_le(v___x_2141_, v___x_2141_);
if (v___x_2143_ == 0)
{
if (v___x_2142_ == 0)
{
lean_dec_ref(v___x_2097_);
lean_dec_ref_known(v_H_2089_, 2);
lean_dec_ref(v_BI_2088_);
lean_dec_ref(v_B0_2087_);
v___y_2123_ = v___x_2140_;
goto v___jp_2122_;
}
else
{
size_t v___x_2144_; lean_object* v___x_2145_; 
v___x_2144_ = lean_usize_of_nat(v___x_2141_);
v___x_2145_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_boundS_spec__5(v_B0_2087_, v_BI_2088_, v_H_2089_, v___x_2097_, v___x_2102_, v___x_2144_, v___x_2140_);
lean_dec_ref(v___x_2097_);
lean_dec_ref_known(v_H_2089_, 2);
lean_dec_ref(v_BI_2088_);
lean_dec_ref(v_B0_2087_);
v___y_2123_ = v___x_2145_;
goto v___jp_2122_;
}
}
else
{
size_t v___x_2146_; lean_object* v___x_2147_; 
v___x_2146_ = lean_usize_of_nat(v___x_2141_);
v___x_2147_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_boundS_spec__5(v_B0_2087_, v_BI_2088_, v_H_2089_, v___x_2097_, v___x_2102_, v___x_2146_, v___x_2140_);
lean_dec_ref(v___x_2097_);
lean_dec_ref_known(v_H_2089_, 2);
lean_dec_ref(v_BI_2088_);
lean_dec_ref(v_B0_2087_);
v___y_2123_ = v___x_2147_;
goto v___jp_2122_;
}
}
v___jp_2122_:
{
size_t v_sz_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2134_; 
v_sz_2124_ = lean_array_size(v_bvals_2111_);
lean_inc_ref_n(v_bvals_2111_, 3);
v___x_2125_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__31(v_sz_2124_, v___x_2102_, v_bvals_2111_);
v___x_2126_ = l_G2Num_PilotS3c_ivecOfSI(v___x_2125_);
v___x_2127_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__32(v_sz_2124_, v___x_2102_, v_bvals_2111_);
v___x_2128_ = l_G2Num_PilotS3c_ivecOfSI(v___x_2127_);
v___x_2129_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__33(v_sz_2124_, v___x_2102_, v_bvals_2111_);
v___x_2130_ = l_G2Num_PilotS3c_ivecOfSI(v___x_2129_);
v___x_2131_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__34(v_sz_2124_, v___x_2102_, v_bvals_2111_);
v___x_2132_ = l_G2Num_PilotS3c_ivecOfSI(v___x_2131_);
if (v_isShared_2114_ == 0)
{
lean_ctor_set(v___x_2113_, 3, v___x_2132_);
lean_ctor_set(v___x_2113_, 2, v___x_2130_);
lean_ctor_set(v___x_2113_, 1, v___x_2128_);
lean_ctor_set(v___x_2113_, 0, v___x_2126_);
v___x_2134_ = v___x_2113_;
goto v_reusejp_2133_;
}
else
{
lean_object* v_reuseFailAlloc_2138_; 
v_reuseFailAlloc_2138_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2138_, 0, v___x_2126_);
lean_ctor_set(v_reuseFailAlloc_2138_, 1, v___x_2128_);
lean_ctor_set(v_reuseFailAlloc_2138_, 2, v___x_2130_);
lean_ctor_set(v_reuseFailAlloc_2138_, 3, v___x_2132_);
v___x_2134_ = v_reuseFailAlloc_2138_;
goto v_reusejp_2133_;
}
v_reusejp_2133_:
{
lean_object* v___x_2136_; 
if (v_isShared_2094_ == 0)
{
lean_ctor_set(v___x_2093_, 2, v___x_2134_);
lean_ctor_set(v___x_2093_, 1, v___y_2123_);
lean_ctor_set(v___x_2093_, 0, v___x_2121_);
v___x_2136_ = v___x_2093_;
goto v_reusejp_2135_;
}
else
{
lean_object* v_reuseFailAlloc_2137_; 
v_reuseFailAlloc_2137_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2137_, 0, v___x_2121_);
lean_ctor_set(v_reuseFailAlloc_2137_, 1, v___y_2123_);
lean_ctor_set(v_reuseFailAlloc_2137_, 2, v___x_2134_);
v___x_2136_ = v_reuseFailAlloc_2137_;
goto v_reusejp_2135_;
}
v_reusejp_2135_:
{
return v___x_2136_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_qpolyC(lean_object* v_c_2155_, lean_object* v_nn_2156_){
_start:
{
uint8_t v___x_2157_; 
lean_inc_ref(v_c_2155_);
v___x_2157_ = l_G2Num_PilotS3c_TM_rangeNZ(v_c_2155_, v_nn_2156_);
if (v___x_2157_ == 0)
{
lean_object* v___x_2158_; 
lean_dec_ref(v_nn_2156_);
lean_dec_ref(v_c_2155_);
v___x_2158_ = lean_box(0);
return v___x_2158_;
}
else
{
lean_object* v_iv_x27_2159_; lean_object* v_a0_2160_; lean_object* v_a1_2161_; lean_object* v_a2_2162_; lean_object* v___x_2164_; uint8_t v_isShared_2165_; uint8_t v_isSharedCheck_2181_; 
lean_inc_ref(v_c_2155_);
v_iv_x27_2159_ = l_G2Num_PilotS3c_TM_inv(v_c_2155_, v_nn_2156_);
v_a0_2160_ = lean_ctor_get(v_iv_x27_2159_, 0);
v_a1_2161_ = lean_ctor_get(v_iv_x27_2159_, 1);
v_a2_2162_ = lean_ctor_get(v_iv_x27_2159_, 2);
v_isSharedCheck_2181_ = !lean_is_exclusive(v_iv_x27_2159_);
if (v_isSharedCheck_2181_ == 0)
{
lean_object* v_unused_2182_; 
v_unused_2182_ = lean_ctor_get(v_iv_x27_2159_, 3);
lean_dec(v_unused_2182_);
v___x_2164_ = v_iv_x27_2159_;
v_isShared_2165_ = v_isSharedCheck_2181_;
goto v_resetjp_2163_;
}
else
{
lean_inc(v_a2_2162_);
lean_inc(v_a1_2161_);
lean_inc(v_a0_2160_);
lean_dec(v_iv_x27_2159_);
v___x_2164_ = lean_box(0);
v_isShared_2165_ = v_isSharedCheck_2181_;
goto v_resetjp_2163_;
}
v_resetjp_2163_:
{
lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v_q_2174_; 
v___x_2166_ = l_G2Num_PilotS3c_TM_mid(v_a0_2160_);
lean_dec_ref(v_a0_2160_);
lean_inc(v___x_2166_);
v___x_2167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2167_, 0, v___x_2166_);
lean_ctor_set(v___x_2167_, 1, v___x_2166_);
v___x_2168_ = l_G2Num_PilotS3c_TM_mid(v_a1_2161_);
lean_dec_ref(v_a1_2161_);
lean_inc(v___x_2168_);
v___x_2169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2169_, 0, v___x_2168_);
lean_ctor_set(v___x_2169_, 1, v___x_2168_);
v___x_2170_ = l_G2Num_PilotS3c_TM_mid(v_a2_2162_);
lean_dec_ref(v_a2_2162_);
lean_inc(v___x_2170_);
v___x_2171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2171_, 0, v___x_2170_);
lean_ctor_set(v___x_2171_, 1, v___x_2170_);
v___x_2172_ = l_G2Num_PilotS3c_SI_zero;
if (v_isShared_2165_ == 0)
{
lean_ctor_set(v___x_2164_, 3, v___x_2172_);
lean_ctor_set(v___x_2164_, 2, v___x_2171_);
lean_ctor_set(v___x_2164_, 1, v___x_2169_);
lean_ctor_set(v___x_2164_, 0, v___x_2167_);
v_q_2174_ = v___x_2164_;
goto v_reusejp_2173_;
}
else
{
lean_object* v_reuseFailAlloc_2180_; 
v_reuseFailAlloc_2180_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2180_, 0, v___x_2167_);
lean_ctor_set(v_reuseFailAlloc_2180_, 1, v___x_2169_);
lean_ctor_set(v_reuseFailAlloc_2180_, 2, v___x_2171_);
lean_ctor_set(v_reuseFailAlloc_2180_, 3, v___x_2172_);
v_q_2174_ = v_reuseFailAlloc_2180_;
goto v_reusejp_2173_;
}
v_reusejp_2173_:
{
lean_object* v___x_2175_; lean_object* v___x_2176_; uint8_t v___x_2177_; 
v___x_2175_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
lean_inc_ref(v_q_2174_);
v___x_2176_ = l_G2Num_PilotS3c_TM_lower(v_c_2155_, v_q_2174_);
lean_dec_ref(v_c_2155_);
v___x_2177_ = lean_int_dec_lt(v___x_2175_, v___x_2176_);
lean_dec(v___x_2176_);
if (v___x_2177_ == 0)
{
lean_object* v___x_2178_; 
lean_dec_ref(v_q_2174_);
v___x_2178_ = lean_box(0);
return v___x_2178_;
}
else
{
lean_object* v___x_2179_; 
v___x_2179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2179_, 0, v_q_2174_);
return v___x_2179_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_phi0S(lean_object* v_r_2198_, lean_object* v_a_2199_){
_start:
{
lean_object* v_c_2200_; lean_object* v_VF_2201_; lean_object* v_nrm2_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; 
v_c_2200_ = lean_ctor_get(v_r_2198_, 4);
lean_inc_ref(v_c_2200_);
v_VF_2201_ = lean_ctor_get(v_r_2198_, 21);
lean_inc_ref(v_VF_2201_);
lean_dec_ref(v_r_2198_);
v_nrm2_2202_ = lean_ctor_get(v_a_2199_, 0);
v___x_2203_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_2204_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_2205_ = lean_unsigned_to_nat(0u);
v___x_2206_ = lean_array_get_borrowed(v___x_2203_, v_nrm2_2202_, v___x_2205_);
v___x_2207_ = lean_array_get(v___x_2204_, v_VF_2201_, v___x_2205_);
lean_dec_ref(v_VF_2201_);
lean_inc(v___x_2206_);
v___x_2208_ = l_G2Num_PilotS3c_vsmul(v_c_2200_, v___x_2206_, v___x_2207_);
return v___x_2208_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_phi0S___boxed(lean_object* v_r_2209_, lean_object* v_a_2210_){
_start:
{
lean_object* v_res_2211_; 
v_res_2211_ = l_G2Num_CertSJ3Y_phi0S(v_r_2209_, v_a_2210_);
lean_dec_ref(v_a_2210_);
return v_res_2211_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_iterStep(lean_object* v_r_2212_, lean_object* v_phi0_2213_, lean_object* v_s_2214_, lean_object* v_i_2215_){
_start:
{
lean_object* v_c_2216_; lean_object* v_PT_2217_; lean_object* v_BL_2218_; lean_object* v_fst_2219_; lean_object* v_snd_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v_fst_2225_; lean_object* v___x_2227_; uint8_t v_isShared_2228_; uint8_t v_isSharedCheck_2273_; 
v_c_2216_ = lean_ctor_get(v_r_2212_, 4);
lean_inc_ref(v_c_2216_);
v_PT_2217_ = lean_ctor_get(v_r_2212_, 18);
lean_inc_ref(v_PT_2217_);
v_BL_2218_ = lean_ctor_get(v_r_2212_, 19);
lean_inc_ref(v_BL_2218_);
lean_dec_ref(v_r_2212_);
v_fst_2219_ = lean_ctor_get(v_s_2214_, 0);
lean_inc(v_fst_2219_);
v_snd_2220_ = lean_ctor_get(v_s_2214_, 1);
lean_inc(v_snd_2220_);
lean_dec_ref(v_s_2214_);
v___x_2221_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_2222_ = ((lean_object*)(l_G2Num_CertSJ3Y_kinds4));
v___x_2223_ = lean_array_get_borrowed(v___x_2221_, v_fst_2219_, v_i_2215_);
lean_inc(v___x_2223_);
v___x_2224_ = l_G2Num_PilotS3c_vtmv(v_c_2216_, v_PT_2217_, v_BL_2218_, v___x_2222_, v___x_2223_);
lean_dec_ref(v_BL_2218_);
lean_dec_ref(v_PT_2217_);
v_fst_2225_ = lean_ctor_get(v___x_2224_, 0);
v_isSharedCheck_2273_ = !lean_is_exclusive(v___x_2224_);
if (v_isSharedCheck_2273_ == 0)
{
lean_object* v_unused_2274_; 
v_unused_2274_ = lean_ctor_get(v___x_2224_, 1);
lean_dec(v_unused_2274_);
v___x_2227_ = v___x_2224_;
v_isShared_2228_ = v_isSharedCheck_2273_;
goto v_resetjp_2226_;
}
else
{
lean_inc(v_fst_2225_);
lean_dec(v___x_2224_);
v___x_2227_ = lean_box(0);
v_isShared_2228_ = v_isSharedCheck_2273_;
goto v_resetjp_2226_;
}
v_resetjp_2226_:
{
lean_object* v___x_2229_; lean_object* v_y_2230_; lean_object* v_pd_2231_; lean_object* v___x_2232_; 
v___x_2229_ = lean_unsigned_to_nat(0u);
v_y_2230_ = lean_array_get_borrowed(v___x_2221_, v_fst_2225_, v___x_2229_);
lean_inc(v_y_2230_);
lean_inc_ref(v_phi0_2213_);
v_pd_2231_ = l_G2Num_PilotS3c_vdot(v_c_2216_, v_phi0_2213_, v_y_2230_);
lean_inc_ref(v_pd_2231_);
lean_inc_ref(v_c_2216_);
v___x_2232_ = l_G2Num_CertSJ3Y_qpolyC(v_c_2216_, v_pd_2231_);
if (lean_obj_tag(v___x_2232_) == 0)
{
lean_object* v___x_2233_; 
lean_dec_ref(v_pd_2231_);
lean_del_object(v___x_2227_);
lean_dec(v_fst_2225_);
lean_dec(v_snd_2220_);
lean_dec(v_fst_2219_);
lean_dec_ref(v_c_2216_);
lean_dec_ref(v_phi0_2213_);
v___x_2233_ = lean_box(0);
return v___x_2233_;
}
else
{
lean_object* v_val_2234_; lean_object* v___x_2236_; uint8_t v_isShared_2237_; uint8_t v_isSharedCheck_2272_; 
v_val_2234_ = lean_ctor_get(v___x_2232_, 0);
v_isSharedCheck_2272_ = !lean_is_exclusive(v___x_2232_);
if (v_isSharedCheck_2272_ == 0)
{
v___x_2236_ = v___x_2232_;
v_isShared_2237_ = v_isSharedCheck_2272_;
goto v_resetjp_2235_;
}
else
{
lean_inc(v_val_2234_);
lean_dec(v___x_2232_);
v___x_2236_ = lean_box(0);
v_isShared_2237_ = v_isSharedCheck_2272_;
goto v_resetjp_2235_;
}
v_resetjp_2235_:
{
lean_object* v___x_2238_; uint8_t v___x_2239_; 
lean_inc(v___x_2223_);
v___x_2238_ = l_G2Num_PilotS3c_vdot(v_c_2216_, v_phi0_2213_, v___x_2223_);
lean_inc_ref(v_c_2216_);
v___x_2239_ = l_G2Num_PilotS3c_TM_rangeNZ(v_c_2216_, v___x_2238_);
if (v___x_2239_ == 0)
{
lean_object* v___x_2240_; 
lean_dec_ref(v___x_2238_);
lean_del_object(v___x_2236_);
lean_dec(v_val_2234_);
lean_dec_ref(v_pd_2231_);
lean_del_object(v___x_2227_);
lean_dec(v_fst_2225_);
lean_dec(v_snd_2220_);
lean_dec(v_fst_2219_);
lean_dec_ref(v_c_2216_);
v___x_2240_ = lean_box(0);
return v___x_2240_;
}
else
{
lean_object* v_snd_2241_; lean_object* v_fst_2242_; lean_object* v___x_2244_; uint8_t v_isShared_2245_; uint8_t v_isSharedCheck_2271_; 
v_snd_2241_ = lean_ctor_get(v_snd_2220_, 1);
v_fst_2242_ = lean_ctor_get(v_snd_2220_, 0);
v_isSharedCheck_2271_ = !lean_is_exclusive(v_snd_2220_);
if (v_isSharedCheck_2271_ == 0)
{
v___x_2244_ = v_snd_2220_;
v_isShared_2245_ = v_isSharedCheck_2271_;
goto v_resetjp_2243_;
}
else
{
lean_inc(v_snd_2241_);
lean_inc(v_fst_2242_);
lean_dec(v_snd_2220_);
v___x_2244_ = lean_box(0);
v_isShared_2245_ = v_isSharedCheck_2271_;
goto v_resetjp_2243_;
}
v_resetjp_2243_:
{
lean_object* v_fst_2246_; lean_object* v_snd_2247_; lean_object* v___x_2249_; uint8_t v_isShared_2250_; uint8_t v_isSharedCheck_2270_; 
v_fst_2246_ = lean_ctor_get(v_snd_2241_, 0);
v_snd_2247_ = lean_ctor_get(v_snd_2241_, 1);
v_isSharedCheck_2270_ = !lean_is_exclusive(v_snd_2241_);
if (v_isSharedCheck_2270_ == 0)
{
v___x_2249_ = v_snd_2241_;
v_isShared_2250_ = v_isSharedCheck_2270_;
goto v_resetjp_2248_;
}
else
{
lean_inc(v_snd_2247_);
lean_inc(v_fst_2246_);
lean_dec(v_snd_2241_);
v___x_2249_ = lean_box(0);
v_isShared_2250_ = v_isSharedCheck_2270_;
goto v_resetjp_2248_;
}
v_resetjp_2248_:
{
lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2259_; 
lean_inc(v_y_2230_);
lean_inc(v_val_2234_);
lean_inc_ref_n(v_c_2216_, 2);
v___x_2251_ = l_G2Num_PilotS3c_vsmul(v_c_2216_, v_val_2234_, v_y_2230_);
v___x_2252_ = lean_array_push(v_fst_2219_, v___x_2251_);
v___x_2253_ = lean_array_push(v_fst_2242_, v_val_2234_);
v___x_2254_ = l_G2Num_PilotS3c_TM_inv(v_c_2216_, v___x_2238_);
v___x_2255_ = l_G2Num_PilotS3c_TM_mul(v_c_2216_, v_pd_2231_, v___x_2254_);
v___x_2256_ = lean_array_push(v_fst_2246_, v___x_2255_);
v___x_2257_ = lean_array_push(v_snd_2247_, v_fst_2225_);
if (v_isShared_2250_ == 0)
{
lean_ctor_set(v___x_2249_, 1, v___x_2257_);
lean_ctor_set(v___x_2249_, 0, v___x_2256_);
v___x_2259_ = v___x_2249_;
goto v_reusejp_2258_;
}
else
{
lean_object* v_reuseFailAlloc_2269_; 
v_reuseFailAlloc_2269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2269_, 0, v___x_2256_);
lean_ctor_set(v_reuseFailAlloc_2269_, 1, v___x_2257_);
v___x_2259_ = v_reuseFailAlloc_2269_;
goto v_reusejp_2258_;
}
v_reusejp_2258_:
{
lean_object* v___x_2261_; 
if (v_isShared_2245_ == 0)
{
lean_ctor_set(v___x_2244_, 1, v___x_2259_);
lean_ctor_set(v___x_2244_, 0, v___x_2253_);
v___x_2261_ = v___x_2244_;
goto v_reusejp_2260_;
}
else
{
lean_object* v_reuseFailAlloc_2268_; 
v_reuseFailAlloc_2268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2268_, 0, v___x_2253_);
lean_ctor_set(v_reuseFailAlloc_2268_, 1, v___x_2259_);
v___x_2261_ = v_reuseFailAlloc_2268_;
goto v_reusejp_2260_;
}
v_reusejp_2260_:
{
lean_object* v___x_2263_; 
if (v_isShared_2228_ == 0)
{
lean_ctor_set(v___x_2227_, 1, v___x_2261_);
lean_ctor_set(v___x_2227_, 0, v___x_2252_);
v___x_2263_ = v___x_2227_;
goto v_reusejp_2262_;
}
else
{
lean_object* v_reuseFailAlloc_2267_; 
v_reuseFailAlloc_2267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2267_, 0, v___x_2252_);
lean_ctor_set(v_reuseFailAlloc_2267_, 1, v___x_2261_);
v___x_2263_ = v_reuseFailAlloc_2267_;
goto v_reusejp_2262_;
}
v_reusejp_2262_:
{
lean_object* v___x_2265_; 
if (v_isShared_2237_ == 0)
{
lean_ctor_set(v___x_2236_, 0, v___x_2263_);
v___x_2265_ = v___x_2236_;
goto v_reusejp_2264_;
}
else
{
lean_object* v_reuseFailAlloc_2266_; 
v_reuseFailAlloc_2266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2266_, 0, v___x_2263_);
v___x_2265_ = v_reuseFailAlloc_2266_;
goto v_reusejp_2264_;
}
v_reusejp_2264_:
{
return v___x_2265_;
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
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_iterStep___boxed(lean_object* v_r_2275_, lean_object* v_phi0_2276_, lean_object* v_s_2277_, lean_object* v_i_2278_){
_start:
{
lean_object* v_res_2279_; 
v_res_2279_ = l_G2Num_CertSJ3Y_iterStep(v_r_2275_, v_phi0_2276_, v_s_2277_, v_i_2278_);
lean_dec(v_i_2278_);
return v_res_2279_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_CertSJ3Y_iterS_spec__0(lean_object* v_r_2280_, lean_object* v___x_2281_, lean_object* v_x_2282_, lean_object* v_x_2283_){
_start:
{
if (lean_obj_tag(v_x_2283_) == 0)
{
lean_object* v___x_2284_; 
lean_dec_ref(v___x_2281_);
lean_dec_ref(v_r_2280_);
v___x_2284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2284_, 0, v_x_2282_);
return v___x_2284_;
}
else
{
lean_object* v_head_2285_; lean_object* v_tail_2286_; lean_object* v___x_2287_; 
v_head_2285_ = lean_ctor_get(v_x_2283_, 0);
v_tail_2286_ = lean_ctor_get(v_x_2283_, 1);
lean_inc_ref(v___x_2281_);
lean_inc_ref(v_r_2280_);
v___x_2287_ = l_G2Num_CertSJ3Y_iterStep(v_r_2280_, v___x_2281_, v_x_2282_, v_head_2285_);
if (lean_obj_tag(v___x_2287_) == 0)
{
lean_dec_ref(v___x_2281_);
lean_dec_ref(v_r_2280_);
return v___x_2287_;
}
else
{
lean_object* v_val_2288_; 
v_val_2288_ = lean_ctor_get(v___x_2287_, 0);
lean_inc(v_val_2288_);
lean_dec_ref_known(v___x_2287_, 1);
v_x_2282_ = v_val_2288_;
v_x_2283_ = v_tail_2286_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_CertSJ3Y_iterS_spec__0___boxed(lean_object* v_r_2290_, lean_object* v___x_2291_, lean_object* v_x_2292_, lean_object* v_x_2293_){
_start:
{
lean_object* v_res_2294_; 
v_res_2294_ = l_List_foldlM___at___00G2Num_CertSJ3Y_iterS_spec__0(v_r_2290_, v___x_2291_, v_x_2292_, v_x_2293_);
lean_dec(v_x_2293_);
return v_res_2294_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_iterS___closed__0(void){
_start:
{
lean_object* v___x_2295_; lean_object* v___x_2296_; 
v___x_2295_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_2296_ = l_G2Num_PilotS3c_SI_ofInt(v___x_2295_);
return v___x_2296_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_iterS___closed__1(void){
_start:
{
lean_object* v___x_2297_; lean_object* v___x_2298_; 
v___x_2297_ = lean_obj_once(&l_G2Num_CertSJ3Y_iterS___closed__0, &l_G2Num_CertSJ3Y_iterS___closed__0_once, _init_l_G2Num_CertSJ3Y_iterS___closed__0);
v___x_2298_ = l_G2Num_PilotS3c_TM_ofSI(v___x_2297_);
return v___x_2298_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_iterS___closed__2(void){
_start:
{
lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; 
v___x_2299_ = lean_obj_once(&l_G2Num_CertSJ3Y_iterS___closed__1, &l_G2Num_CertSJ3Y_iterS___closed__1_once, _init_l_G2Num_CertSJ3Y_iterS___closed__1);
v___x_2300_ = lean_unsigned_to_nat(1u);
v___x_2301_ = lean_mk_empty_array_with_capacity(v___x_2300_);
v___x_2302_ = lean_array_push(v___x_2301_, v___x_2299_);
return v___x_2302_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_iterS___closed__4(void){
_start:
{
lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; 
v___x_2305_ = ((lean_object*)(l_G2Num_CertSJ3Y_iterS___closed__3));
v___x_2306_ = lean_obj_once(&l_G2Num_CertSJ3Y_iterS___closed__2, &l_G2Num_CertSJ3Y_iterS___closed__2_once, _init_l_G2Num_CertSJ3Y_iterS___closed__2);
v___x_2307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2307_, 0, v___x_2306_);
lean_ctor_set(v___x_2307_, 1, v___x_2305_);
return v___x_2307_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_iterS___closed__5(void){
_start:
{
lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; 
v___x_2308_ = lean_obj_once(&l_G2Num_CertSJ3Y_iterS___closed__4, &l_G2Num_CertSJ3Y_iterS___closed__4_once, _init_l_G2Num_CertSJ3Y_iterS___closed__4);
v___x_2309_ = lean_obj_once(&l_G2Num_CertSJ3Y_iterS___closed__2, &l_G2Num_CertSJ3Y_iterS___closed__2_once, _init_l_G2Num_CertSJ3Y_iterS___closed__2);
v___x_2310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2310_, 0, v___x_2309_);
lean_ctor_set(v___x_2310_, 1, v___x_2308_);
return v___x_2310_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_iterS(lean_object* v_r_2311_, lean_object* v_a_2312_, lean_object* v_b_2313_){
_start:
{
lean_object* v_c_2314_; lean_object* v_PT_2315_; lean_object* v_BL_2316_; lean_object* v_II_2317_; lean_object* v_bvt_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; 
v_c_2314_ = lean_ctor_get(v_r_2311_, 4);
lean_inc_ref_n(v_c_2314_, 2);
v_PT_2315_ = lean_ctor_get(v_r_2311_, 18);
lean_inc_ref(v_PT_2315_);
v_BL_2316_ = lean_ctor_get(v_r_2311_, 19);
lean_inc_ref(v_BL_2316_);
v_II_2317_ = lean_ctor_get(v_r_2311_, 24);
v_bvt_2318_ = lean_ctor_get(v_b_2313_, 2);
lean_inc_ref_n(v_bvt_2318_, 2);
lean_dec_ref(v_b_2313_);
lean_inc_ref(v_r_2311_);
v___x_2319_ = l_G2Num_CertSJ3Y_phi0S(v_r_2311_, v_a_2312_);
lean_inc_ref(v___x_2319_);
v___x_2320_ = l_G2Num_PilotS3c_vdot(v_c_2314_, v___x_2319_, v_bvt_2318_);
v___x_2321_ = l_G2Num_CertSJ3Y_qpolyC(v_c_2314_, v___x_2320_);
if (lean_obj_tag(v___x_2321_) == 0)
{
lean_object* v___x_2322_; 
lean_dec_ref(v___x_2319_);
lean_dec_ref(v_bvt_2318_);
lean_dec_ref(v_BL_2316_);
lean_dec_ref(v_PT_2315_);
lean_dec_ref(v_c_2314_);
lean_dec_ref(v_r_2311_);
v___x_2322_ = lean_box(0);
return v___x_2322_;
}
else
{
lean_object* v_val_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; 
v_val_2323_ = lean_ctor_get(v___x_2321_, 0);
lean_inc(v_val_2323_);
lean_dec_ref_known(v___x_2321_, 1);
lean_inc_ref(v_c_2314_);
v___x_2324_ = l_G2Num_PilotS3c_vsmul(v_c_2314_, v_val_2323_, v_bvt_2318_);
v___x_2325_ = lean_unsigned_to_nat(1u);
v___x_2326_ = lean_mk_empty_array_with_capacity(v___x_2325_);
v___x_2327_ = lean_array_push(v___x_2326_, v___x_2324_);
v___x_2328_ = lean_obj_once(&l_G2Num_CertSJ3Y_iterS___closed__5, &l_G2Num_CertSJ3Y_iterS___closed__5_once, _init_l_G2Num_CertSJ3Y_iterS___closed__5);
v___x_2329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2329_, 0, v___x_2327_);
lean_ctor_set(v___x_2329_, 1, v___x_2328_);
v___x_2330_ = lean_nat_add(v_II_2317_, v___x_2325_);
v___x_2331_ = lean_box(0);
lean_inc_n(v___x_2330_, 2);
v___x_2332_ = l_List_range_x27TR_go(v___x_2325_, v___x_2330_, v___x_2330_, v___x_2331_);
v___x_2333_ = l_List_foldlM___at___00G2Num_CertSJ3Y_iterS_spec__0(v_r_2311_, v___x_2319_, v___x_2329_, v___x_2332_);
lean_dec(v___x_2332_);
if (lean_obj_tag(v___x_2333_) == 0)
{
lean_dec(v___x_2330_);
lean_dec_ref(v_BL_2316_);
lean_dec_ref(v_PT_2315_);
lean_dec_ref(v_c_2314_);
return v___x_2333_;
}
else
{
lean_object* v_val_2334_; lean_object* v___x_2336_; uint8_t v_isShared_2337_; uint8_t v_isSharedCheck_2376_; 
v_val_2334_ = lean_ctor_get(v___x_2333_, 0);
v_isSharedCheck_2376_ = !lean_is_exclusive(v___x_2333_);
if (v_isSharedCheck_2376_ == 0)
{
v___x_2336_ = v___x_2333_;
v_isShared_2337_ = v_isSharedCheck_2376_;
goto v_resetjp_2335_;
}
else
{
lean_inc(v_val_2334_);
lean_dec(v___x_2333_);
v___x_2336_ = lean_box(0);
v_isShared_2337_ = v_isSharedCheck_2376_;
goto v_resetjp_2335_;
}
v_resetjp_2335_:
{
lean_object* v_snd_2338_; lean_object* v_snd_2339_; lean_object* v_fst_2340_; lean_object* v_fst_2341_; lean_object* v___x_2343_; uint8_t v_isShared_2344_; uint8_t v_isSharedCheck_2374_; 
v_snd_2338_ = lean_ctor_get(v_val_2334_, 1);
lean_inc(v_snd_2338_);
v_snd_2339_ = lean_ctor_get(v_snd_2338_, 1);
lean_inc(v_snd_2339_);
v_fst_2340_ = lean_ctor_get(v_val_2334_, 0);
lean_inc(v_fst_2340_);
lean_dec(v_val_2334_);
v_fst_2341_ = lean_ctor_get(v_snd_2338_, 0);
v_isSharedCheck_2374_ = !lean_is_exclusive(v_snd_2338_);
if (v_isSharedCheck_2374_ == 0)
{
lean_object* v_unused_2375_; 
v_unused_2375_ = lean_ctor_get(v_snd_2338_, 1);
lean_dec(v_unused_2375_);
v___x_2343_ = v_snd_2338_;
v_isShared_2344_ = v_isSharedCheck_2374_;
goto v_resetjp_2342_;
}
else
{
lean_inc(v_fst_2341_);
lean_dec(v_snd_2338_);
v___x_2343_ = lean_box(0);
v_isShared_2344_ = v_isSharedCheck_2374_;
goto v_resetjp_2342_;
}
v_resetjp_2342_:
{
lean_object* v_fst_2345_; lean_object* v_snd_2346_; lean_object* v___x_2348_; uint8_t v_isShared_2349_; uint8_t v_isSharedCheck_2373_; 
v_fst_2345_ = lean_ctor_get(v_snd_2339_, 0);
v_snd_2346_ = lean_ctor_get(v_snd_2339_, 1);
v_isSharedCheck_2373_ = !lean_is_exclusive(v_snd_2339_);
if (v_isSharedCheck_2373_ == 0)
{
v___x_2348_ = v_snd_2339_;
v_isShared_2349_ = v_isSharedCheck_2373_;
goto v_resetjp_2347_;
}
else
{
lean_inc(v_snd_2346_);
lean_inc(v_fst_2345_);
lean_dec(v_snd_2339_);
v___x_2348_ = lean_box(0);
v_isShared_2349_ = v_isSharedCheck_2373_;
goto v_resetjp_2347_;
}
v_resetjp_2347_:
{
lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v_fst_2354_; lean_object* v___x_2356_; uint8_t v_isShared_2357_; uint8_t v_isSharedCheck_2371_; 
v___x_2350_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_2351_ = ((lean_object*)(l_G2Num_CertSJ3Y_kinds4));
v___x_2352_ = lean_array_get_borrowed(v___x_2350_, v_fst_2340_, v___x_2330_);
lean_dec(v___x_2330_);
lean_inc(v___x_2352_);
v___x_2353_ = l_G2Num_PilotS3c_vtmv(v_c_2314_, v_PT_2315_, v_BL_2316_, v___x_2351_, v___x_2352_);
lean_dec_ref(v_BL_2316_);
lean_dec_ref(v_PT_2315_);
lean_dec_ref(v_c_2314_);
v_fst_2354_ = lean_ctor_get(v___x_2353_, 0);
v_isSharedCheck_2371_ = !lean_is_exclusive(v___x_2353_);
if (v_isSharedCheck_2371_ == 0)
{
lean_object* v_unused_2372_; 
v_unused_2372_ = lean_ctor_get(v___x_2353_, 1);
lean_dec(v_unused_2372_);
v___x_2356_ = v___x_2353_;
v_isShared_2357_ = v_isSharedCheck_2371_;
goto v_resetjp_2355_;
}
else
{
lean_inc(v_fst_2354_);
lean_dec(v___x_2353_);
v___x_2356_ = lean_box(0);
v_isShared_2357_ = v_isSharedCheck_2371_;
goto v_resetjp_2355_;
}
v_resetjp_2355_:
{
lean_object* v___x_2358_; lean_object* v___x_2360_; 
v___x_2358_ = lean_array_push(v_snd_2346_, v_fst_2354_);
if (v_isShared_2357_ == 0)
{
lean_ctor_set(v___x_2356_, 1, v___x_2358_);
lean_ctor_set(v___x_2356_, 0, v_fst_2345_);
v___x_2360_ = v___x_2356_;
goto v_reusejp_2359_;
}
else
{
lean_object* v_reuseFailAlloc_2370_; 
v_reuseFailAlloc_2370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2370_, 0, v_fst_2345_);
lean_ctor_set(v_reuseFailAlloc_2370_, 1, v___x_2358_);
v___x_2360_ = v_reuseFailAlloc_2370_;
goto v_reusejp_2359_;
}
v_reusejp_2359_:
{
lean_object* v___x_2362_; 
if (v_isShared_2349_ == 0)
{
lean_ctor_set(v___x_2348_, 1, v___x_2360_);
lean_ctor_set(v___x_2348_, 0, v_fst_2341_);
v___x_2362_ = v___x_2348_;
goto v_reusejp_2361_;
}
else
{
lean_object* v_reuseFailAlloc_2369_; 
v_reuseFailAlloc_2369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2369_, 0, v_fst_2341_);
lean_ctor_set(v_reuseFailAlloc_2369_, 1, v___x_2360_);
v___x_2362_ = v_reuseFailAlloc_2369_;
goto v_reusejp_2361_;
}
v_reusejp_2361_:
{
lean_object* v___x_2364_; 
if (v_isShared_2344_ == 0)
{
lean_ctor_set(v___x_2343_, 1, v___x_2362_);
lean_ctor_set(v___x_2343_, 0, v_fst_2340_);
v___x_2364_ = v___x_2343_;
goto v_reusejp_2363_;
}
else
{
lean_object* v_reuseFailAlloc_2368_; 
v_reuseFailAlloc_2368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2368_, 0, v_fst_2340_);
lean_ctor_set(v_reuseFailAlloc_2368_, 1, v___x_2362_);
v___x_2364_ = v_reuseFailAlloc_2368_;
goto v_reusejp_2363_;
}
v_reusejp_2363_:
{
lean_object* v___x_2366_; 
if (v_isShared_2337_ == 0)
{
lean_ctor_set(v___x_2336_, 0, v___x_2364_);
v___x_2366_ = v___x_2336_;
goto v_reusejp_2365_;
}
else
{
lean_object* v_reuseFailAlloc_2367_; 
v_reuseFailAlloc_2367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2367_, 0, v___x_2364_);
v___x_2366_ = v_reuseFailAlloc_2367_;
goto v_reusejp_2365_;
}
v_reusejp_2365_:
{
return v___x_2366_;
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
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_iterS___boxed(lean_object* v_r_2377_, lean_object* v_a_2378_, lean_object* v_b_2379_){
_start:
{
lean_object* v_res_2380_; 
v_res_2380_ = l_G2Num_CertSJ3Y_iterS(v_r_2377_, v_a_2378_, v_b_2379_);
lean_dec_ref(v_a_2378_);
return v_res_2380_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00G2Num_CertSJ3Y_clsS_spec__1(lean_object* v_vk_2381_, lean_object* v_s_2382_, lean_object* v_r_2383_, lean_object* v_a_2384_, lean_object* v_a_2385_){
_start:
{
if (lean_obj_tag(v_a_2384_) == 0)
{
lean_object* v___x_2386_; 
lean_dec_ref(v_r_2383_);
lean_dec_ref(v_s_2382_);
v___x_2386_ = l_List_reverse___redArg(v_a_2385_);
return v___x_2386_;
}
else
{
lean_object* v_snd_2387_; lean_object* v_snd_2388_; lean_object* v_head_2389_; lean_object* v_tail_2390_; lean_object* v___x_2392_; uint8_t v_isShared_2393_; uint8_t v_isSharedCheck_2431_; 
v_snd_2387_ = lean_ctor_get(v_s_2382_, 1);
lean_inc(v_snd_2387_);
v_snd_2388_ = lean_ctor_get(v_snd_2387_, 1);
lean_inc(v_snd_2388_);
v_head_2389_ = lean_ctor_get(v_a_2384_, 0);
v_tail_2390_ = lean_ctor_get(v_a_2384_, 1);
v_isSharedCheck_2431_ = !lean_is_exclusive(v_a_2384_);
if (v_isSharedCheck_2431_ == 0)
{
v___x_2392_ = v_a_2384_;
v_isShared_2393_ = v_isSharedCheck_2431_;
goto v_resetjp_2391_;
}
else
{
lean_inc(v_tail_2390_);
lean_inc(v_head_2389_);
lean_dec(v_a_2384_);
v___x_2392_ = lean_box(0);
v_isShared_2393_ = v_isSharedCheck_2431_;
goto v_resetjp_2391_;
}
v_resetjp_2391_:
{
lean_object* v_fst_2394_; lean_object* v_snd_2395_; lean_object* v_fst_2396_; lean_object* v_c_2397_; lean_object* v_fst_2398_; lean_object* v___x_2400_; uint8_t v_isShared_2401_; uint8_t v_isSharedCheck_2429_; 
v_fst_2394_ = lean_ctor_get(v_vk_2381_, 0);
v_snd_2395_ = lean_ctor_get(v_vk_2381_, 1);
v_fst_2396_ = lean_ctor_get(v_s_2382_, 0);
v_c_2397_ = lean_ctor_get(v_r_2383_, 4);
v_fst_2398_ = lean_ctor_get(v_snd_2387_, 0);
v_isSharedCheck_2429_ = !lean_is_exclusive(v_snd_2387_);
if (v_isSharedCheck_2429_ == 0)
{
lean_object* v_unused_2430_; 
v_unused_2430_ = lean_ctor_get(v_snd_2387_, 1);
lean_dec(v_unused_2430_);
v___x_2400_ = v_snd_2387_;
v_isShared_2401_ = v_isSharedCheck_2429_;
goto v_resetjp_2399_;
}
else
{
lean_inc(v_fst_2398_);
lean_dec(v_snd_2387_);
v___x_2400_ = lean_box(0);
v_isShared_2401_ = v_isSharedCheck_2429_;
goto v_resetjp_2399_;
}
v_resetjp_2399_:
{
lean_object* v_snd_2402_; lean_object* v___x_2404_; uint8_t v_isShared_2405_; uint8_t v_isSharedCheck_2427_; 
v_snd_2402_ = lean_ctor_get(v_snd_2388_, 1);
v_isSharedCheck_2427_ = !lean_is_exclusive(v_snd_2388_);
if (v_isSharedCheck_2427_ == 0)
{
lean_object* v_unused_2428_; 
v_unused_2428_ = lean_ctor_get(v_snd_2388_, 0);
lean_dec(v_unused_2428_);
v___x_2404_ = v_snd_2388_;
v_isShared_2405_ = v_isSharedCheck_2427_;
goto v_resetjp_2403_;
}
else
{
lean_inc(v_snd_2402_);
lean_dec(v_snd_2388_);
v___x_2404_ = lean_box(0);
v_isShared_2405_ = v_isSharedCheck_2427_;
goto v_resetjp_2403_;
}
v_resetjp_2403_:
{
lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2417_; 
v___x_2406_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_2407_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_2408_ = lean_unsigned_to_nat(1u);
v___x_2409_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0___closed__0);
v___x_2410_ = lean_array_get_borrowed(v___x_2406_, v_fst_2396_, v_head_2389_);
v___x_2411_ = lean_array_get(v___x_2407_, v_fst_2398_, v_head_2389_);
lean_dec(v_fst_2398_);
v___x_2412_ = lean_nat_sub(v_head_2389_, v___x_2408_);
v___x_2413_ = lean_array_get(v___x_2409_, v_snd_2402_, v___x_2412_);
lean_dec(v___x_2412_);
lean_dec(v_snd_2402_);
v___x_2414_ = lean_array_get(v___x_2406_, v___x_2413_, v_snd_2395_);
lean_dec(v___x_2413_);
lean_inc_ref(v_c_2397_);
v___x_2415_ = l_G2Num_PilotS3c_vsmul(v_c_2397_, v___x_2411_, v___x_2414_);
lean_inc(v___x_2410_);
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 1, v___x_2415_);
lean_ctor_set(v___x_2404_, 0, v___x_2410_);
v___x_2417_ = v___x_2404_;
goto v_reusejp_2416_;
}
else
{
lean_object* v_reuseFailAlloc_2426_; 
v_reuseFailAlloc_2426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2426_, 0, v___x_2410_);
lean_ctor_set(v_reuseFailAlloc_2426_, 1, v___x_2415_);
v___x_2417_ = v_reuseFailAlloc_2426_;
goto v_reusejp_2416_;
}
v_reusejp_2416_:
{
lean_object* v___x_2419_; 
if (v_isShared_2401_ == 0)
{
lean_ctor_set(v___x_2400_, 1, v___x_2417_);
lean_ctor_set(v___x_2400_, 0, v_head_2389_);
v___x_2419_ = v___x_2400_;
goto v_reusejp_2418_;
}
else
{
lean_object* v_reuseFailAlloc_2425_; 
v_reuseFailAlloc_2425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2425_, 0, v_head_2389_);
lean_ctor_set(v_reuseFailAlloc_2425_, 1, v___x_2417_);
v___x_2419_ = v_reuseFailAlloc_2425_;
goto v_reusejp_2418_;
}
v_reusejp_2418_:
{
lean_object* v___x_2420_; lean_object* v___x_2422_; 
lean_inc(v_fst_2394_);
v___x_2420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2420_, 0, v_fst_2394_);
lean_ctor_set(v___x_2420_, 1, v___x_2419_);
if (v_isShared_2393_ == 0)
{
lean_ctor_set(v___x_2392_, 1, v_a_2385_);
lean_ctor_set(v___x_2392_, 0, v___x_2420_);
v___x_2422_ = v___x_2392_;
goto v_reusejp_2421_;
}
else
{
lean_object* v_reuseFailAlloc_2424_; 
v_reuseFailAlloc_2424_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2424_, 0, v___x_2420_);
lean_ctor_set(v_reuseFailAlloc_2424_, 1, v_a_2385_);
v___x_2422_ = v_reuseFailAlloc_2424_;
goto v_reusejp_2421_;
}
v_reusejp_2421_:
{
v_a_2384_ = v_tail_2390_;
v_a_2385_ = v___x_2422_;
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
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00G2Num_CertSJ3Y_clsS_spec__1___boxed(lean_object* v_vk_2432_, lean_object* v_s_2433_, lean_object* v_r_2434_, lean_object* v_a_2435_, lean_object* v_a_2436_){
_start:
{
lean_object* v_res_2437_; 
v_res_2437_ = l_List_mapTR_loop___at___00G2Num_CertSJ3Y_clsS_spec__1(v_vk_2432_, v_s_2433_, v_r_2434_, v_a_2435_, v_a_2436_);
lean_dec_ref(v_vk_2432_);
return v_res_2437_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__3_spec__4(lean_object* v_r_2438_, lean_object* v_s_2439_, lean_object* v_a_2440_, lean_object* v_a_2441_){
_start:
{
if (lean_obj_tag(v_a_2440_) == 0)
{
lean_object* v___x_2442_; 
lean_dec_ref(v_s_2439_);
lean_dec_ref(v_r_2438_);
v___x_2442_ = lean_array_to_list(v_a_2441_);
return v___x_2442_;
}
else
{
lean_object* v_head_2443_; lean_object* v_tail_2444_; lean_object* v_II_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; 
v_head_2443_ = lean_ctor_get(v_a_2440_, 0);
v_tail_2444_ = lean_ctor_get(v_a_2440_, 1);
v_II_2445_ = lean_ctor_get(v_r_2438_, 24);
v___x_2446_ = lean_unsigned_to_nat(1u);
v___x_2447_ = lean_nat_add(v_II_2445_, v___x_2446_);
v___x_2448_ = lean_nat_add(v___x_2446_, v___x_2447_);
v___x_2449_ = lean_box(0);
v___x_2450_ = l_List_range_x27TR_go(v___x_2446_, v___x_2447_, v___x_2448_, v___x_2449_);
lean_inc_ref(v_r_2438_);
lean_inc_ref(v_s_2439_);
v___x_2451_ = l_List_mapTR_loop___at___00G2Num_CertSJ3Y_clsS_spec__1(v_head_2443_, v_s_2439_, v_r_2438_, v___x_2450_, v___x_2449_);
v___x_2452_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_2441_, v___x_2451_);
v_a_2440_ = v_tail_2444_;
v_a_2441_ = v___x_2452_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__3_spec__4___boxed(lean_object* v_r_2454_, lean_object* v_s_2455_, lean_object* v_a_2456_, lean_object* v_a_2457_){
_start:
{
lean_object* v_res_2458_; 
v_res_2458_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__3_spec__4(v_r_2454_, v_s_2455_, v_a_2456_, v_a_2457_);
lean_dec(v_a_2456_);
return v_res_2458_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__3(lean_object* v_s_2459_, lean_object* v_r_2460_, lean_object* v_a_2461_, lean_object* v_a_2462_){
_start:
{
if (lean_obj_tag(v_a_2461_) == 0)
{
lean_object* v___x_2463_; 
lean_dec_ref(v_r_2460_);
lean_dec_ref(v_s_2459_);
v___x_2463_ = lean_array_to_list(v_a_2462_);
return v___x_2463_;
}
else
{
lean_object* v_head_2464_; lean_object* v_tail_2465_; lean_object* v_II_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; 
v_head_2464_ = lean_ctor_get(v_a_2461_, 0);
v_tail_2465_ = lean_ctor_get(v_a_2461_, 1);
v_II_2466_ = lean_ctor_get(v_r_2460_, 24);
v___x_2467_ = lean_unsigned_to_nat(1u);
v___x_2468_ = lean_nat_add(v_II_2466_, v___x_2467_);
v___x_2469_ = lean_nat_add(v___x_2467_, v___x_2468_);
v___x_2470_ = lean_box(0);
v___x_2471_ = l_List_range_x27TR_go(v___x_2467_, v___x_2468_, v___x_2469_, v___x_2470_);
lean_inc_ref(v_r_2460_);
lean_inc_ref(v_s_2459_);
v___x_2472_ = l_List_mapTR_loop___at___00G2Num_CertSJ3Y_clsS_spec__1(v_head_2464_, v_s_2459_, v_r_2460_, v___x_2471_, v___x_2470_);
v___x_2473_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_2462_, v___x_2472_);
v___x_2474_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__3_spec__4(v_r_2460_, v_s_2459_, v_tail_2465_, v___x_2473_);
return v___x_2474_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__3___boxed(lean_object* v_s_2475_, lean_object* v_r_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_){
_start:
{
lean_object* v_res_2479_; 
v_res_2479_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__3(v_s_2475_, v_r_2476_, v_a_2477_, v_a_2478_);
lean_dec(v_a_2477_);
return v_res_2479_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00G2Num_CertSJ3Y_clsS_spec__0(lean_object* v_s_2480_, lean_object* v_r_2481_, lean_object* v_b_2482_, lean_object* v_tau_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_){
_start:
{
if (lean_obj_tag(v_a_2484_) == 0)
{
lean_object* v___x_2486_; 
lean_dec(v_tau_2483_);
v___x_2486_ = l_List_reverse___redArg(v_a_2485_);
return v___x_2486_;
}
else
{
lean_object* v_head_2487_; lean_object* v_tail_2488_; lean_object* v___x_2490_; uint8_t v_isShared_2491_; uint8_t v_isSharedCheck_2507_; 
v_head_2487_ = lean_ctor_get(v_a_2484_, 0);
v_tail_2488_ = lean_ctor_get(v_a_2484_, 1);
v_isSharedCheck_2507_ = !lean_is_exclusive(v_a_2484_);
if (v_isSharedCheck_2507_ == 0)
{
v___x_2490_ = v_a_2484_;
v_isShared_2491_ = v_isSharedCheck_2507_;
goto v_resetjp_2489_;
}
else
{
lean_inc(v_tail_2488_);
lean_inc(v_head_2487_);
lean_dec(v_a_2484_);
v___x_2490_ = lean_box(0);
v_isShared_2491_ = v_isSharedCheck_2507_;
goto v_resetjp_2489_;
}
v_resetjp_2489_:
{
lean_object* v_fst_2492_; lean_object* v_c_2493_; lean_object* v_rt_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2504_; 
v_fst_2492_ = lean_ctor_get(v_s_2480_, 0);
v_c_2493_ = lean_ctor_get(v_r_2481_, 4);
v_rt_2494_ = lean_ctor_get(v_b_2482_, 0);
v___x_2495_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_2496_ = l_G2Num_PilotS3c_instInhabitedDTM_default;
v___x_2497_ = lean_array_get_borrowed(v___x_2495_, v_fst_2492_, v_head_2487_);
v___x_2498_ = lean_array_get_borrowed(v___x_2496_, v_rt_2494_, v_tau_2483_);
lean_inc_n(v___x_2497_, 2);
v___x_2499_ = l_G2Num_PilotS3c_vdm(v_c_2493_, v___x_2498_, v___x_2497_);
v___x_2500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2500_, 0, v___x_2497_);
lean_ctor_set(v___x_2500_, 1, v___x_2499_);
v___x_2501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2501_, 0, v_head_2487_);
lean_ctor_set(v___x_2501_, 1, v___x_2500_);
lean_inc(v_tau_2483_);
v___x_2502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2502_, 0, v_tau_2483_);
lean_ctor_set(v___x_2502_, 1, v___x_2501_);
if (v_isShared_2491_ == 0)
{
lean_ctor_set(v___x_2490_, 1, v_a_2485_);
lean_ctor_set(v___x_2490_, 0, v___x_2502_);
v___x_2504_ = v___x_2490_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2506_; 
v_reuseFailAlloc_2506_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2506_, 0, v___x_2502_);
lean_ctor_set(v_reuseFailAlloc_2506_, 1, v_a_2485_);
v___x_2504_ = v_reuseFailAlloc_2506_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
v_a_2484_ = v_tail_2488_;
v_a_2485_ = v___x_2504_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00G2Num_CertSJ3Y_clsS_spec__0___boxed(lean_object* v_s_2508_, lean_object* v_r_2509_, lean_object* v_b_2510_, lean_object* v_tau_2511_, lean_object* v_a_2512_, lean_object* v_a_2513_){
_start:
{
lean_object* v_res_2514_; 
v_res_2514_ = l_List_mapTR_loop___at___00G2Num_CertSJ3Y_clsS_spec__0(v_s_2508_, v_r_2509_, v_b_2510_, v_tau_2511_, v_a_2512_, v_a_2513_);
lean_dec_ref(v_b_2510_);
lean_dec_ref(v_r_2509_);
lean_dec_ref(v_s_2508_);
return v_res_2514_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__2_spec__2(lean_object* v_r_2515_, lean_object* v_s_2516_, lean_object* v_b_2517_, lean_object* v_a_2518_, lean_object* v_a_2519_){
_start:
{
if (lean_obj_tag(v_a_2518_) == 0)
{
lean_object* v___x_2520_; 
v___x_2520_ = lean_array_to_list(v_a_2519_);
return v___x_2520_;
}
else
{
lean_object* v_head_2521_; lean_object* v_tail_2522_; lean_object* v_II_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; 
v_head_2521_ = lean_ctor_get(v_a_2518_, 0);
lean_inc(v_head_2521_);
v_tail_2522_ = lean_ctor_get(v_a_2518_, 1);
lean_inc(v_tail_2522_);
lean_dec_ref_known(v_a_2518_, 2);
v_II_2523_ = lean_ctor_get(v_r_2515_, 24);
v___x_2524_ = lean_unsigned_to_nat(2u);
v___x_2525_ = lean_nat_add(v_II_2523_, v___x_2524_);
v___x_2526_ = lean_unsigned_to_nat(1u);
v___x_2527_ = lean_box(0);
lean_inc(v___x_2525_);
v___x_2528_ = l_List_range_x27TR_go(v___x_2526_, v___x_2525_, v___x_2525_, v___x_2527_);
v___x_2529_ = l_List_mapTR_loop___at___00G2Num_CertSJ3Y_clsS_spec__0(v_s_2516_, v_r_2515_, v_b_2517_, v_head_2521_, v___x_2528_, v___x_2527_);
v___x_2530_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_2519_, v___x_2529_);
v_a_2518_ = v_tail_2522_;
v_a_2519_ = v___x_2530_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__2_spec__2___boxed(lean_object* v_r_2532_, lean_object* v_s_2533_, lean_object* v_b_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_){
_start:
{
lean_object* v_res_2537_; 
v_res_2537_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__2_spec__2(v_r_2532_, v_s_2533_, v_b_2534_, v_a_2535_, v_a_2536_);
lean_dec_ref(v_b_2534_);
lean_dec_ref(v_s_2533_);
lean_dec_ref(v_r_2532_);
return v_res_2537_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__2(lean_object* v_s_2538_, lean_object* v_r_2539_, lean_object* v_b_2540_, lean_object* v_a_2541_, lean_object* v_a_2542_){
_start:
{
if (lean_obj_tag(v_a_2541_) == 0)
{
lean_object* v___x_2543_; 
v___x_2543_ = lean_array_to_list(v_a_2542_);
return v___x_2543_;
}
else
{
lean_object* v_head_2544_; lean_object* v_tail_2545_; lean_object* v_II_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; 
v_head_2544_ = lean_ctor_get(v_a_2541_, 0);
lean_inc(v_head_2544_);
v_tail_2545_ = lean_ctor_get(v_a_2541_, 1);
lean_inc(v_tail_2545_);
lean_dec_ref_known(v_a_2541_, 2);
v_II_2546_ = lean_ctor_get(v_r_2539_, 24);
v___x_2547_ = lean_unsigned_to_nat(2u);
v___x_2548_ = lean_nat_add(v_II_2546_, v___x_2547_);
v___x_2549_ = lean_unsigned_to_nat(1u);
v___x_2550_ = lean_box(0);
lean_inc(v___x_2548_);
v___x_2551_ = l_List_range_x27TR_go(v___x_2549_, v___x_2548_, v___x_2548_, v___x_2550_);
v___x_2552_ = l_List_mapTR_loop___at___00G2Num_CertSJ3Y_clsS_spec__0(v_s_2538_, v_r_2539_, v_b_2540_, v_head_2544_, v___x_2551_, v___x_2550_);
v___x_2553_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_2542_, v___x_2552_);
v___x_2554_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__2_spec__2(v_r_2539_, v_s_2538_, v_b_2540_, v_tail_2545_, v___x_2553_);
return v___x_2554_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__2___boxed(lean_object* v_s_2555_, lean_object* v_r_2556_, lean_object* v_b_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_){
_start:
{
lean_object* v_res_2560_; 
v_res_2560_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__2(v_s_2555_, v_r_2556_, v_b_2557_, v_a_2558_, v_a_2559_);
lean_dec_ref(v_b_2557_);
lean_dec_ref(v_r_2556_);
lean_dec_ref(v_s_2555_);
return v_res_2560_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_clsS___closed__0(void){
_start:
{
lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; 
v___x_2561_ = lean_box(0);
v___x_2562_ = lean_unsigned_to_nat(3u);
v___x_2563_ = lean_unsigned_to_nat(1u);
v___x_2564_ = l_List_range_x27TR_go(v___x_2563_, v___x_2562_, v___x_2562_, v___x_2561_);
return v___x_2564_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_clsS(lean_object* v_r_2579_, lean_object* v_b_2580_, lean_object* v_s_2581_){
_start:
{
lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; 
v___x_2582_ = lean_obj_once(&l_G2Num_CertSJ3Y_clsS___closed__0, &l_G2Num_CertSJ3Y_clsS___closed__0_once, _init_l_G2Num_CertSJ3Y_clsS___closed__0);
v___x_2583_ = ((lean_object*)(l_G2Num_CertSJ3Y_clsS___closed__1));
v___x_2584_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__2(v_s_2581_, v_r_2579_, v_b_2580_, v___x_2582_, v___x_2583_);
v___x_2585_ = ((lean_object*)(l_G2Num_CertSJ3Y_clsS___closed__5));
v___x_2586_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00G2Num_CertSJ3Y_clsS_spec__3(v_s_2581_, v_r_2579_, v___x_2585_, v___x_2583_);
v___x_2587_ = l_List_appendTR___redArg(v___x_2584_, v___x_2586_);
v___x_2588_ = lean_array_mk(v___x_2587_);
return v___x_2588_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_clsS___boxed(lean_object* v_r_2589_, lean_object* v_b_2590_, lean_object* v_s_2591_){
_start:
{
lean_object* v_res_2592_; 
v_res_2592_ = l_G2Num_CertSJ3Y_clsS(v_r_2589_, v_b_2590_, v_s_2591_);
lean_dec_ref(v_b_2590_);
return v_res_2592_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_sq2C___closed__0(void){
_start:
{
lean_object* v___x_2593_; lean_object* v___x_2594_; 
v___x_2593_ = lean_obj_once(&l_G2Num_CertSJ3Y_schurS___closed__0, &l_G2Num_CertSJ3Y_schurS___closed__0_once, _init_l_G2Num_CertSJ3Y_schurS___closed__0);
v___x_2594_ = l_G2Num_PilotS3c_SI_ofInt(v___x_2593_);
return v___x_2594_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_sq2C___closed__1(void){
_start:
{
lean_object* v___x_2595_; lean_object* v___x_2596_; 
v___x_2595_ = lean_obj_once(&l_G2Num_CertSJ3Y_sq2C___closed__0, &l_G2Num_CertSJ3Y_sq2C___closed__0_once, _init_l_G2Num_CertSJ3Y_sq2C___closed__0);
v___x_2596_ = l_G2Num_PilotS3c_SI_sqrt(v___x_2595_);
return v___x_2596_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_sq2C(void){
_start:
{
lean_object* v___x_2597_; lean_object* v_hi_2598_; 
v___x_2597_ = lean_obj_once(&l_G2Num_CertSJ3Y_sq2C___closed__1, &l_G2Num_CertSJ3Y_sq2C___closed__1_once, _init_l_G2Num_CertSJ3Y_sq2C___closed__1);
v_hi_2598_ = lean_ctor_get(v___x_2597_, 1);
lean_inc(v_hi_2598_);
return v_hi_2598_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_classDataS_spec__0(lean_object* v_VF_2599_, lean_object* v_c_2600_, lean_object* v_ut_2601_, lean_object* v_a_2602_, size_t v_sz_2603_, size_t v_i_2604_, lean_object* v_bs_2605_){
_start:
{
uint8_t v___x_2606_; 
v___x_2606_ = lean_usize_dec_lt(v_i_2604_, v_sz_2603_);
if (v___x_2606_ == 0)
{
lean_dec_ref(v_ut_2601_);
lean_dec_ref(v_c_2600_);
return v_bs_2605_;
}
else
{
lean_object* v_nrm2_2607_; lean_object* v_v_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v_bs_x27_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; size_t v___x_2617_; size_t v___x_2618_; lean_object* v___x_2619_; 
v_nrm2_2607_ = lean_ctor_get(v_a_2602_, 0);
v_v_2608_ = lean_array_uget(v_bs_2605_, v_i_2604_);
v___x_2609_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_2610_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_2611_ = lean_unsigned_to_nat(0u);
v_bs_x27_2612_ = lean_array_uset(v_bs_2605_, v_i_2604_, v___x_2611_);
v___x_2613_ = lean_array_get_borrowed(v___x_2609_, v_VF_2599_, v_v_2608_);
lean_inc_ref(v_ut_2601_);
lean_inc(v___x_2613_);
v___x_2614_ = l_G2Num_PilotS3c_vdot(v_c_2600_, v___x_2613_, v_ut_2601_);
v___x_2615_ = lean_array_get_borrowed(v___x_2610_, v_nrm2_2607_, v_v_2608_);
lean_dec(v_v_2608_);
lean_inc(v___x_2615_);
lean_inc_ref(v_c_2600_);
v___x_2616_ = l_G2Num_PilotS3c_TM_mul(v_c_2600_, v___x_2614_, v___x_2615_);
v___x_2617_ = ((size_t)1ULL);
v___x_2618_ = lean_usize_add(v_i_2604_, v___x_2617_);
v___x_2619_ = lean_array_uset(v_bs_x27_2612_, v_i_2604_, v___x_2616_);
v_i_2604_ = v___x_2618_;
v_bs_2605_ = v___x_2619_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_classDataS_spec__0___boxed(lean_object* v_VF_2621_, lean_object* v_c_2622_, lean_object* v_ut_2623_, lean_object* v_a_2624_, lean_object* v_sz_2625_, lean_object* v_i_2626_, lean_object* v_bs_2627_){
_start:
{
size_t v_sz_boxed_2628_; size_t v_i_boxed_2629_; lean_object* v_res_2630_; 
v_sz_boxed_2628_ = lean_unbox_usize(v_sz_2625_);
lean_dec(v_sz_2625_);
v_i_boxed_2629_ = lean_unbox_usize(v_i_2626_);
lean_dec(v_i_2626_);
v_res_2630_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_classDataS_spec__0(v_VF_2621_, v_c_2622_, v_ut_2623_, v_a_2624_, v_sz_boxed_2628_, v_i_boxed_2629_, v_bs_2627_);
lean_dec_ref(v_a_2624_);
lean_dec_ref(v_VF_2621_);
return v_res_2630_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_classDataS_spec__2(lean_object* v_cl_2631_, lean_object* v___x_2632_, lean_object* v_c_2633_, lean_object* v_VF_2634_, lean_object* v_as_2635_, size_t v_i_2636_, size_t v_stop_2637_, lean_object* v_b_2638_){
_start:
{
uint8_t v___x_2639_; 
v___x_2639_ = lean_usize_dec_eq(v_i_2636_, v_stop_2637_);
if (v___x_2639_ == 0)
{
lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; size_t v___x_2649_; size_t v___x_2650_; 
v___x_2640_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_2641_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_2642_ = lean_array_uget_borrowed(v_as_2635_, v_i_2636_);
v___x_2643_ = lean_array_get_borrowed(v___x_2640_, v_cl_2631_, v___x_2642_);
v___x_2644_ = lean_array_get_borrowed(v___x_2640_, v___x_2632_, v___x_2642_);
lean_inc(v___x_2644_);
lean_inc(v___x_2643_);
lean_inc_ref_n(v_c_2633_, 2);
v___x_2645_ = l_G2Num_PilotS3c_TM_mul(v_c_2633_, v___x_2643_, v___x_2644_);
v___x_2646_ = lean_array_get_borrowed(v___x_2641_, v_VF_2634_, v___x_2642_);
lean_inc(v___x_2646_);
v___x_2647_ = l_G2Num_PilotS3c_vsmul(v_c_2633_, v___x_2645_, v___x_2646_);
v___x_2648_ = l_G2Num_PilotS3c_VT_sub(v_b_2638_, v___x_2647_);
lean_dec_ref(v_b_2638_);
v___x_2649_ = ((size_t)1ULL);
v___x_2650_ = lean_usize_add(v_i_2636_, v___x_2649_);
v_i_2636_ = v___x_2650_;
v_b_2638_ = v___x_2648_;
goto _start;
}
else
{
lean_dec_ref(v_c_2633_);
return v_b_2638_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_classDataS_spec__2___boxed(lean_object* v_cl_2652_, lean_object* v___x_2653_, lean_object* v_c_2654_, lean_object* v_VF_2655_, lean_object* v_as_2656_, lean_object* v_i_2657_, lean_object* v_stop_2658_, lean_object* v_b_2659_){
_start:
{
size_t v_i_boxed_2660_; size_t v_stop_boxed_2661_; lean_object* v_res_2662_; 
v_i_boxed_2660_ = lean_unbox_usize(v_i_2657_);
lean_dec(v_i_2657_);
v_stop_boxed_2661_ = lean_unbox_usize(v_stop_2658_);
lean_dec(v_stop_2658_);
v_res_2662_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_classDataS_spec__2(v_cl_2652_, v___x_2653_, v_c_2654_, v_VF_2655_, v_as_2656_, v_i_boxed_2660_, v_stop_boxed_2661_, v_b_2659_);
lean_dec_ref(v_as_2656_);
lean_dec_ref(v_VF_2655_);
lean_dec_ref(v___x_2653_);
lean_dec_ref(v_cl_2652_);
return v_res_2662_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_classDataS_spec__1(lean_object* v___x_2663_, lean_object* v_nutf_2664_, lean_object* v_du_2665_, size_t v_sz_2666_, size_t v_i_2667_, lean_object* v_bs_2668_){
_start:
{
uint8_t v___x_2669_; 
v___x_2669_ = lean_usize_dec_lt(v_i_2667_, v_sz_2666_);
if (v___x_2669_ == 0)
{
return v_bs_2668_;
}
else
{
lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v_v_2673_; lean_object* v___x_2674_; lean_object* v_bs_x27_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; size_t v___x_2689_; size_t v___x_2690_; lean_object* v___x_2691_; 
v___x_2670_ = lean_unsigned_to_nat(1u);
v___x_2671_ = l_Int_instInhabited;
v___x_2672_ = l_G2Num_CertSJ3Y_sq2C;
v_v_2673_ = lean_array_uget(v_bs_2668_, v_i_2667_);
v___x_2674_ = lean_unsigned_to_nat(0u);
v_bs_x27_2675_ = lean_array_uset(v_bs_2668_, v_i_2667_, v___x_2674_);
v___x_2676_ = lean_nat_add(v_v_2673_, v___x_2670_);
lean_dec(v_v_2673_);
v___x_2677_ = lean_array_get_borrowed(v___x_2671_, v___x_2663_, v___x_2676_);
lean_dec(v___x_2676_);
v___x_2678_ = lean_int_mul(v___x_2672_, v___x_2677_);
v___x_2679_ = lean_int_neg(v___x_2678_);
lean_dec(v___x_2678_);
v___x_2680_ = l_G2Num_PilotS3c_SQ;
v___x_2681_ = lean_int_ediv(v___x_2679_, v___x_2680_);
lean_dec(v___x_2679_);
v___x_2682_ = lean_int_neg(v___x_2681_);
lean_dec(v___x_2681_);
v___x_2683_ = lean_int_add(v_nutf_2664_, v_du_2665_);
v___x_2684_ = lean_int_mul(v___x_2682_, v___x_2683_);
lean_dec(v___x_2683_);
lean_dec(v___x_2682_);
v___x_2685_ = lean_int_neg(v___x_2684_);
lean_dec(v___x_2684_);
v___x_2686_ = lean_int_ediv(v___x_2685_, v___x_2680_);
lean_dec(v___x_2685_);
v___x_2687_ = lean_int_neg(v___x_2686_);
lean_dec(v___x_2686_);
v___x_2688_ = lean_int_add(v___x_2687_, v_du_2665_);
lean_dec(v___x_2687_);
v___x_2689_ = ((size_t)1ULL);
v___x_2690_ = lean_usize_add(v_i_2667_, v___x_2689_);
v___x_2691_ = lean_array_uset(v_bs_x27_2675_, v_i_2667_, v___x_2688_);
v_i_2667_ = v___x_2690_;
v_bs_2668_ = v___x_2691_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_classDataS_spec__1___boxed(lean_object* v___x_2693_, lean_object* v_nutf_2694_, lean_object* v_du_2695_, lean_object* v_sz_2696_, lean_object* v_i_2697_, lean_object* v_bs_2698_){
_start:
{
size_t v_sz_boxed_2699_; size_t v_i_boxed_2700_; lean_object* v_res_2701_; 
v_sz_boxed_2699_ = lean_unbox_usize(v_sz_2696_);
lean_dec(v_sz_2696_);
v_i_boxed_2700_ = lean_unbox_usize(v_i_2697_);
lean_dec(v_i_2697_);
v_res_2701_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_classDataS_spec__1(v___x_2693_, v_nutf_2694_, v_du_2695_, v_sz_boxed_2699_, v_i_boxed_2700_, v_bs_2698_);
lean_dec(v_du_2695_);
lean_dec(v_nutf_2694_);
lean_dec_ref(v___x_2693_);
return v_res_2701_;
}
}
static size_t _init_l_G2Num_CertSJ3Y_classDataS___closed__0(void){
_start:
{
lean_object* v___x_2702_; size_t v_sz_2703_; 
v___x_2702_ = lean_obj_once(&l_G2Num_CertSJ3Y_anglesS___closed__0, &l_G2Num_CertSJ3Y_anglesS___closed__0_once, _init_l_G2Num_CertSJ3Y_anglesS___closed__0);
v_sz_2703_ = lean_array_size(v___x_2702_);
return v_sz_2703_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_classDataS___closed__1(void){
_start:
{
lean_object* v___x_2704_; lean_object* v___x_2705_; 
v___x_2704_ = lean_obj_once(&l_G2Num_CertSJ3Y_setupS___closed__0, &l_G2Num_CertSJ3Y_setupS___closed__0_once, _init_l_G2Num_CertSJ3Y_setupS___closed__0);
v___x_2705_ = lean_array_get_size(v___x_2704_);
return v___x_2705_;
}
}
static uint8_t _init_l_G2Num_CertSJ3Y_classDataS___closed__2(void){
_start:
{
lean_object* v___x_2706_; lean_object* v___x_2707_; uint8_t v___x_2708_; 
v___x_2706_ = lean_obj_once(&l_G2Num_CertSJ3Y_classDataS___closed__1, &l_G2Num_CertSJ3Y_classDataS___closed__1_once, _init_l_G2Num_CertSJ3Y_classDataS___closed__1);
v___x_2707_ = lean_unsigned_to_nat(0u);
v___x_2708_ = lean_nat_dec_lt(v___x_2707_, v___x_2706_);
return v___x_2708_;
}
}
static uint8_t _init_l_G2Num_CertSJ3Y_classDataS___closed__3(void){
_start:
{
lean_object* v___x_2709_; uint8_t v___x_2710_; 
v___x_2709_ = lean_obj_once(&l_G2Num_CertSJ3Y_classDataS___closed__1, &l_G2Num_CertSJ3Y_classDataS___closed__1_once, _init_l_G2Num_CertSJ3Y_classDataS___closed__1);
v___x_2710_ = lean_nat_dec_le(v___x_2709_, v___x_2709_);
return v___x_2710_;
}
}
static size_t _init_l_G2Num_CertSJ3Y_classDataS___closed__4(void){
_start:
{
lean_object* v___x_2711_; size_t v___x_2712_; 
v___x_2711_ = lean_obj_once(&l_G2Num_CertSJ3Y_classDataS___closed__1, &l_G2Num_CertSJ3Y_classDataS___closed__1_once, _init_l_G2Num_CertSJ3Y_classDataS___closed__1);
v___x_2712_ = lean_usize_of_nat(v___x_2711_);
return v___x_2712_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_classDataS(lean_object* v_r_2713_, lean_object* v_f_2714_, lean_object* v_a_2715_, lean_object* v_s_2716_, lean_object* v_cl_2717_){
_start:
{
lean_object* v_snd_2718_; lean_object* v_snd_2719_; lean_object* v_fst_2720_; lean_object* v___x_2722_; uint8_t v_isShared_2723_; uint8_t v_isSharedCheck_2929_; 
v_snd_2718_ = lean_ctor_get(v_cl_2717_, 1);
lean_inc(v_snd_2718_);
v_snd_2719_ = lean_ctor_get(v_snd_2718_, 1);
lean_inc(v_snd_2719_);
v_fst_2720_ = lean_ctor_get(v_cl_2717_, 0);
v_isSharedCheck_2929_ = !lean_is_exclusive(v_cl_2717_);
if (v_isSharedCheck_2929_ == 0)
{
lean_object* v_unused_2930_; 
v_unused_2930_ = lean_ctor_get(v_cl_2717_, 1);
lean_dec(v_unused_2930_);
v___x_2722_ = v_cl_2717_;
v_isShared_2723_ = v_isSharedCheck_2929_;
goto v_resetjp_2721_;
}
else
{
lean_inc(v_fst_2720_);
lean_dec(v_cl_2717_);
v___x_2722_ = lean_box(0);
v_isShared_2723_ = v_isSharedCheck_2929_;
goto v_resetjp_2721_;
}
v_resetjp_2721_:
{
lean_object* v_fst_2724_; lean_object* v___x_2726_; uint8_t v_isShared_2727_; uint8_t v_isSharedCheck_2927_; 
v_fst_2724_ = lean_ctor_get(v_snd_2718_, 0);
v_isSharedCheck_2927_ = !lean_is_exclusive(v_snd_2718_);
if (v_isSharedCheck_2927_ == 0)
{
lean_object* v_unused_2928_; 
v_unused_2928_ = lean_ctor_get(v_snd_2718_, 1);
lean_dec(v_unused_2928_);
v___x_2726_ = v_snd_2718_;
v_isShared_2727_ = v_isSharedCheck_2927_;
goto v_resetjp_2725_;
}
else
{
lean_inc(v_fst_2724_);
lean_dec(v_snd_2718_);
v___x_2726_ = lean_box(0);
v_isShared_2727_ = v_isSharedCheck_2927_;
goto v_resetjp_2725_;
}
v_resetjp_2725_:
{
lean_object* v_fst_2728_; lean_object* v_snd_2729_; lean_object* v___x_2731_; uint8_t v_isShared_2732_; uint8_t v_isSharedCheck_2926_; 
v_fst_2728_ = lean_ctor_get(v_snd_2719_, 0);
v_snd_2729_ = lean_ctor_get(v_snd_2719_, 1);
v_isSharedCheck_2926_ = !lean_is_exclusive(v_snd_2719_);
if (v_isSharedCheck_2926_ == 0)
{
v___x_2731_ = v_snd_2719_;
v_isShared_2732_ = v_isSharedCheck_2926_;
goto v_resetjp_2730_;
}
else
{
lean_inc(v_snd_2729_);
lean_inc(v_fst_2728_);
lean_dec(v_snd_2719_);
v___x_2731_ = lean_box(0);
v_isShared_2732_ = v_isSharedCheck_2926_;
goto v_resetjp_2730_;
}
v_resetjp_2730_:
{
lean_object* v_c_2733_; lean_object* v_VF_2734_; lean_object* v_II_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v_U_2739_; uint8_t v___x_2740_; 
v_c_2733_ = lean_ctor_get(v_r_2713_, 4);
lean_inc_ref_n(v_c_2733_, 2);
v_VF_2734_ = lean_ctor_get(v_r_2713_, 21);
lean_inc_ref(v_VF_2734_);
v_II_2735_ = lean_ctor_get(v_r_2713_, 24);
lean_inc(v_II_2735_);
lean_dec_ref(v_r_2713_);
v___x_2736_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_2737_ = lean_unsigned_to_nat(0u);
v___x_2738_ = lean_array_get_borrowed(v___x_2736_, v_VF_2734_, v___x_2737_);
lean_inc(v_fst_2728_);
lean_inc(v___x_2738_);
v_U_2739_ = l_G2Num_PilotS3c_vdot(v_c_2733_, v___x_2738_, v_fst_2728_);
v___x_2740_ = l_G2Num_PilotS3c_TM_rangeNZ(v_c_2733_, v_U_2739_);
if (v___x_2740_ == 0)
{
lean_object* v___x_2741_; 
lean_dec_ref(v_U_2739_);
lean_dec(v_II_2735_);
lean_dec_ref(v_VF_2734_);
lean_dec_ref(v_c_2733_);
lean_del_object(v___x_2731_);
lean_dec(v_snd_2729_);
lean_dec(v_fst_2728_);
lean_del_object(v___x_2726_);
lean_dec(v_fst_2724_);
lean_del_object(v___x_2722_);
lean_dec(v_fst_2720_);
v___x_2741_ = lean_box(0);
return v___x_2741_;
}
else
{
lean_object* v_dens_2742_; lean_object* v_Ui_2743_; lean_object* v_E1_2744_; lean_object* v___x_2745_; lean_object* v_ce_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v_iu0_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v_ut_2752_; lean_object* v___x_2753_; size_t v_sz_2754_; lean_object* v_nrm2_2755_; lean_object* v_theta_2756_; lean_object* v_thq_2757_; size_t v___x_2758_; lean_object* v_cl_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v_alf_2770_; lean_object* v___y_2772_; lean_object* v___y_2773_; lean_object* v___y_2774_; lean_object* v___y_2775_; lean_object* v___y_2776_; lean_object* v___y_2777_; lean_object* v___y_2778_; lean_object* v___y_2779_; lean_object* v___y_2790_; lean_object* v___y_2791_; lean_object* v___y_2792_; lean_object* v___y_2793_; lean_object* v___y_2794_; lean_object* v___y_2795_; lean_object* v___y_2796_; lean_object* v___y_2799_; lean_object* v___y_2800_; lean_object* v___y_2801_; lean_object* v___y_2802_; lean_object* v___y_2803_; lean_object* v___y_2804_; lean_object* v___y_2805_; lean_object* v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v_eps_2904_; lean_object* v___y_2906_; uint8_t v___x_2920_; 
v_dens_2742_ = lean_ctor_get(v_f_2714_, 1);
lean_inc_ref(v_U_2739_);
lean_inc_ref_n(v_c_2733_, 9);
v_Ui_2743_ = l_G2Num_PilotS3c_TM_inv(v_c_2733_, v_U_2739_);
lean_inc(v_snd_2729_);
lean_inc_n(v___x_2738_, 2);
v_E1_2744_ = l_G2Num_PilotS3c_vdot(v_c_2733_, v___x_2738_, v_snd_2729_);
v___x_2745_ = l_G2Num_PilotS3c_instInhabitedTM_default;
lean_inc_ref(v_Ui_2743_);
lean_inc_ref(v_E1_2744_);
v_ce_2746_ = l_G2Num_PilotS3c_TM_mul(v_c_2733_, v_E1_2744_, v_Ui_2743_);
v___x_2747_ = lean_array_get_borrowed(v___x_2745_, v_dens_2742_, v___x_2737_);
lean_inc(v___x_2747_);
v___x_2748_ = l_G2Num_PilotS3c_TM_sqrt(v_c_2733_, v___x_2747_);
v_iu0_2749_ = l_G2Num_PilotS3c_TM_mul(v_c_2733_, v___x_2748_, v_Ui_2743_);
lean_inc_n(v_fst_2728_, 2);
v___x_2750_ = l_G2Num_PilotS3c_vsmul(v_c_2733_, v_ce_2746_, v_fst_2728_);
v___x_2751_ = l_G2Num_PilotS3c_VT_sub(v_snd_2729_, v___x_2750_);
lean_inc_ref(v_iu0_2749_);
v_ut_2752_ = l_G2Num_PilotS3c_vsmul(v_c_2733_, v_iu0_2749_, v___x_2751_);
v___x_2753_ = lean_obj_once(&l_G2Num_CertSJ3Y_setupS___closed__0, &l_G2Num_CertSJ3Y_setupS___closed__0_once, _init_l_G2Num_CertSJ3Y_setupS___closed__0);
v_sz_2754_ = lean_usize_once(&l_G2Num_CertSJ3Y_setupS___closed__1, &l_G2Num_CertSJ3Y_setupS___closed__1_once, _init_l_G2Num_CertSJ3Y_setupS___closed__1);
v_nrm2_2755_ = lean_ctor_get(v_a_2715_, 0);
v_theta_2756_ = lean_ctor_get(v_a_2715_, 4);
v_thq_2757_ = lean_ctor_get(v_a_2715_, 9);
v___x_2758_ = ((size_t)0ULL);
lean_inc_ref(v_ut_2752_);
v_cl_2759_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_classDataS_spec__0(v_VF_2734_, v_c_2733_, v_ut_2752_, v_a_2715_, v_sz_2754_, v___x_2758_, v___x_2753_);
v___x_2760_ = l_Int_instInhabited;
v___x_2761_ = lean_unsigned_to_nat(1u);
v___x_2762_ = lean_array_get(v___x_2745_, v_cl_2759_, v___x_2761_);
v___x_2763_ = lean_unsigned_to_nat(2u);
v___x_2764_ = lean_array_get(v___x_2745_, v_cl_2759_, v___x_2763_);
v___x_2765_ = lean_unsigned_to_nat(3u);
v___x_2766_ = lean_array_get(v___x_2745_, v_cl_2759_, v___x_2765_);
v___x_2767_ = lean_mk_empty_array_with_capacity(v___x_2765_);
v___x_2768_ = lean_array_push(v___x_2767_, v___x_2762_);
v___x_2769_ = lean_array_push(v___x_2768_, v___x_2764_);
v_alf_2770_ = lean_array_push(v___x_2769_, v___x_2766_);
v___x_2901_ = l_G2Num_PilotS3c_vsmul(v_c_2733_, v_iu0_2749_, v_fst_2728_);
v___x_2902_ = lean_array_get_borrowed(v___x_2745_, v_nrm2_2755_, v___x_2737_);
lean_inc(v___x_2902_);
v___x_2903_ = l_G2Num_PilotS3c_vsmul(v_c_2733_, v___x_2902_, v___x_2738_);
v_eps_2904_ = l_G2Num_PilotS3c_VT_sub(v___x_2901_, v___x_2903_);
lean_dec_ref(v___x_2901_);
v___x_2920_ = lean_uint8_once(&l_G2Num_CertSJ3Y_classDataS___closed__2, &l_G2Num_CertSJ3Y_classDataS___closed__2_once, _init_l_G2Num_CertSJ3Y_classDataS___closed__2);
if (v___x_2920_ == 0)
{
lean_dec_ref(v_cl_2759_);
lean_dec_ref(v_VF_2734_);
lean_inc_ref(v_ut_2752_);
v___y_2906_ = v_ut_2752_;
goto v___jp_2905_;
}
else
{
uint8_t v___x_2921_; 
v___x_2921_ = lean_uint8_once(&l_G2Num_CertSJ3Y_classDataS___closed__3, &l_G2Num_CertSJ3Y_classDataS___closed__3_once, _init_l_G2Num_CertSJ3Y_classDataS___closed__3);
if (v___x_2921_ == 0)
{
if (v___x_2920_ == 0)
{
lean_dec_ref(v_cl_2759_);
lean_dec_ref(v_VF_2734_);
lean_inc_ref(v_ut_2752_);
v___y_2906_ = v_ut_2752_;
goto v___jp_2905_;
}
else
{
size_t v___x_2922_; lean_object* v___x_2923_; 
v___x_2922_ = lean_usize_once(&l_G2Num_CertSJ3Y_classDataS___closed__4, &l_G2Num_CertSJ3Y_classDataS___closed__4_once, _init_l_G2Num_CertSJ3Y_classDataS___closed__4);
lean_inc_ref(v_ut_2752_);
lean_inc_ref(v_c_2733_);
v___x_2923_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_classDataS_spec__2(v_cl_2759_, v_nrm2_2755_, v_c_2733_, v_VF_2734_, v___x_2753_, v___x_2758_, v___x_2922_, v_ut_2752_);
lean_dec_ref(v_VF_2734_);
lean_dec_ref(v_cl_2759_);
v___y_2906_ = v___x_2923_;
goto v___jp_2905_;
}
}
else
{
size_t v___x_2924_; lean_object* v___x_2925_; 
v___x_2924_ = lean_usize_once(&l_G2Num_CertSJ3Y_classDataS___closed__4, &l_G2Num_CertSJ3Y_classDataS___closed__4_once, _init_l_G2Num_CertSJ3Y_classDataS___closed__4);
lean_inc_ref(v_ut_2752_);
lean_inc_ref(v_c_2733_);
v___x_2925_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_classDataS_spec__2(v_cl_2759_, v_nrm2_2755_, v_c_2733_, v_VF_2734_, v___x_2753_, v___x_2758_, v___x_2924_, v_ut_2752_);
lean_dec_ref(v_VF_2734_);
lean_dec_ref(v_cl_2759_);
v___y_2906_ = v___x_2925_;
goto v___jp_2905_;
}
}
v___jp_2771_:
{
lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; 
v___x_2780_ = lean_int_add(v___y_2774_, v___y_2776_);
v___x_2781_ = lean_int_mul(v_thq_2757_, v___y_2774_);
v___x_2782_ = lean_int_neg(v___x_2781_);
lean_dec(v___x_2781_);
v___x_2783_ = lean_int_ediv(v___x_2782_, v___y_2773_);
lean_dec(v___x_2782_);
v___x_2784_ = lean_int_neg(v___x_2783_);
lean_dec(v___x_2783_);
v___x_2785_ = lean_int_add(v___y_2772_, v___x_2784_);
lean_dec(v___x_2784_);
lean_dec(v___y_2772_);
v___x_2786_ = lean_int_add(v___x_2785_, v___y_2776_);
lean_dec(v___x_2785_);
lean_inc(v___y_2775_);
v___x_2787_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v___x_2787_, 0, v_fst_2720_);
lean_ctor_set(v___x_2787_, 1, v_fst_2724_);
lean_ctor_set(v___x_2787_, 2, v___y_2778_);
lean_ctor_set(v___x_2787_, 3, v_alf_2770_);
lean_ctor_set(v___x_2787_, 4, v___x_2780_);
lean_ctor_set(v___x_2787_, 5, v___y_2777_);
lean_ctor_set(v___x_2787_, 6, v___x_2786_);
lean_ctor_set(v___x_2787_, 7, v___y_2774_);
lean_ctor_set(v___x_2787_, 8, v___y_2776_);
lean_ctor_set(v___x_2787_, 9, v___y_2775_);
lean_ctor_set(v___x_2787_, 10, v___y_2779_);
lean_ctor_set(v___x_2787_, 11, v_fst_2728_);
lean_ctor_set(v___x_2787_, 12, v_snd_2729_);
v___x_2788_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2788_, 0, v___x_2787_);
return v___x_2788_;
}
v___jp_2789_:
{
lean_object* v___x_2797_; 
v___x_2797_ = lean_box(0);
v___y_2772_ = v___y_2790_;
v___y_2773_ = v___y_2791_;
v___y_2774_ = v___y_2792_;
v___y_2775_ = v___y_2793_;
v___y_2776_ = v___y_2794_;
v___y_2777_ = v___y_2795_;
v___y_2778_ = v___y_2796_;
v___y_2779_ = v___x_2797_;
goto v___jp_2771_;
}
v___jp_2798_:
{
lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v_dU_2816_; uint8_t v___x_2817_; 
v___x_2806_ = l_G2Num_CertSJ3Y_sq2C;
v___x_2807_ = lean_array_get_borrowed(v___x_2760_, v_theta_2756_, v___x_2737_);
v___x_2808_ = lean_int_mul(v___x_2806_, v___x_2807_);
v___x_2809_ = lean_int_neg(v___x_2808_);
lean_dec(v___x_2808_);
v___x_2810_ = l_G2Num_PilotS3c_SQ;
v___x_2811_ = lean_int_ediv(v___x_2809_, v___x_2810_);
lean_dec(v___x_2809_);
v___x_2812_ = lean_int_neg(v___x_2811_);
lean_dec(v___x_2811_);
v___x_2813_ = lean_int_mul(v___x_2812_, v___y_2800_);
v___x_2814_ = lean_int_neg(v___x_2813_);
lean_dec(v___x_2813_);
v___x_2815_ = lean_int_ediv(v___x_2814_, v___x_2810_);
lean_dec(v___x_2814_);
v_dU_2816_ = lean_int_neg(v___x_2815_);
lean_dec(v___x_2815_);
v___x_2817_ = lean_int_dec_lt(v_dU_2816_, v___y_2802_);
if (v___x_2817_ == 0)
{
lean_object* v___x_2818_; 
lean_dec(v_dU_2816_);
lean_dec(v___x_2812_);
lean_dec(v___y_2805_);
lean_dec(v___y_2804_);
lean_dec(v___y_2803_);
lean_dec(v___y_2802_);
lean_dec(v___y_2801_);
lean_dec(v___y_2800_);
lean_dec(v___y_2799_);
lean_dec_ref(v_alf_2770_);
lean_dec(v_II_2735_);
lean_dec_ref(v_c_2733_);
lean_del_object(v___x_2731_);
lean_dec(v_snd_2729_);
lean_dec(v_fst_2728_);
lean_del_object(v___x_2726_);
lean_dec(v_fst_2724_);
lean_del_object(v___x_2722_);
lean_dec(v_fst_2720_);
v___x_2818_ = lean_box(0);
return v___x_2818_;
}
else
{
lean_object* v___x_2819_; uint8_t v___x_2820_; 
v___x_2819_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_2820_ = lean_int_dec_le(v___x_2819_, v_dU_2816_);
if (v___x_2820_ == 0)
{
lean_object* v___x_2821_; 
lean_dec(v_dU_2816_);
lean_dec(v___x_2812_);
lean_dec(v___y_2805_);
lean_dec(v___y_2804_);
lean_dec(v___y_2803_);
lean_dec(v___y_2802_);
lean_dec(v___y_2801_);
lean_dec(v___y_2800_);
lean_dec(v___y_2799_);
lean_dec_ref(v_alf_2770_);
lean_dec(v_II_2735_);
lean_dec_ref(v_c_2733_);
lean_del_object(v___x_2731_);
lean_dec(v_snd_2729_);
lean_dec(v_fst_2728_);
lean_del_object(v___x_2726_);
lean_dec(v_fst_2724_);
lean_del_object(v___x_2722_);
lean_dec(v_fst_2720_);
v___x_2821_ = lean_box(0);
return v___x_2821_;
}
else
{
lean_object* v_u_2823_; 
lean_inc_n(v___y_2802_, 2);
if (v_isShared_2732_ == 0)
{
lean_ctor_set(v___x_2731_, 1, v___y_2802_);
lean_ctor_set(v___x_2731_, 0, v___y_2802_);
v_u_2823_ = v___x_2731_;
goto v_reusejp_2822_;
}
else
{
lean_object* v_reuseFailAlloc_2900_; 
v_reuseFailAlloc_2900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2900_, 0, v___y_2802_);
lean_ctor_set(v_reuseFailAlloc_2900_, 1, v___y_2802_);
v_u_2823_ = v_reuseFailAlloc_2900_;
goto v_reusejp_2822_;
}
v_reusejp_2822_:
{
lean_object* v_dUi_2825_; 
lean_inc_n(v_dU_2816_, 2);
if (v_isShared_2727_ == 0)
{
lean_ctor_set(v___x_2726_, 1, v_dU_2816_);
lean_ctor_set(v___x_2726_, 0, v_dU_2816_);
v_dUi_2825_ = v___x_2726_;
goto v_reusejp_2824_;
}
else
{
lean_object* v_reuseFailAlloc_2899_; 
v_reuseFailAlloc_2899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2899_, 0, v_dU_2816_);
lean_ctor_set(v_reuseFailAlloc_2899_, 1, v_dU_2816_);
v_dUi_2825_ = v_reuseFailAlloc_2899_;
goto v_reusejp_2824_;
}
v_reusejp_2824_:
{
lean_object* v___x_2826_; lean_object* v_w_2828_; 
v___x_2826_ = lean_int_sub(v___y_2802_, v_dU_2816_);
lean_dec(v___y_2802_);
lean_inc(v___x_2826_);
if (v_isShared_2723_ == 0)
{
lean_ctor_set(v___x_2722_, 1, v___x_2826_);
lean_ctor_set(v___x_2722_, 0, v___x_2826_);
v_w_2828_ = v___x_2722_;
goto v_reusejp_2827_;
}
else
{
lean_object* v_reuseFailAlloc_2898_; 
v_reuseFailAlloc_2898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2898_, 0, v___x_2826_);
lean_ctor_set(v_reuseFailAlloc_2898_, 1, v___x_2826_);
v_w_2828_ = v_reuseFailAlloc_2898_;
goto v_reusejp_2827_;
}
v_reusejp_2827_:
{
lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v_hi_2831_; lean_object* v___x_2833_; uint8_t v_isShared_2834_; uint8_t v_isSharedCheck_2896_; 
lean_inc_ref(v_u_2823_);
lean_inc_ref(v_dUi_2825_);
v___x_2829_ = l_G2Num_PilotS3c_SI_div(v_dUi_2825_, v_u_2823_);
lean_inc_ref(v_w_2828_);
v___x_2830_ = l_G2Num_PilotS3c_SI_div(v___x_2829_, v_w_2828_);
v_hi_2831_ = lean_ctor_get(v___x_2830_, 1);
v_isSharedCheck_2896_ = !lean_is_exclusive(v___x_2830_);
if (v_isSharedCheck_2896_ == 0)
{
lean_object* v_unused_2897_; 
v_unused_2897_ = lean_ctor_get(v___x_2830_, 0);
lean_dec(v_unused_2897_);
v___x_2833_ = v___x_2830_;
v_isShared_2834_ = v_isSharedCheck_2896_;
goto v_resetjp_2832_;
}
else
{
lean_inc(v_hi_2831_);
lean_dec(v___x_2830_);
v___x_2833_ = lean_box(0);
v_isShared_2834_ = v_isSharedCheck_2896_;
goto v_resetjp_2832_;
}
v_resetjp_2832_:
{
lean_object* v_eU_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v_dE_2839_; lean_object* v___x_2841_; 
v_eU_2835_ = lean_nat_to_int(v___y_2805_);
v___x_2836_ = lean_int_mul(v___x_2812_, v___y_2804_);
v___x_2837_ = lean_int_neg(v___x_2836_);
lean_dec(v___x_2836_);
v___x_2838_ = lean_int_ediv(v___x_2837_, v___x_2810_);
lean_dec(v___x_2837_);
v_dE_2839_ = lean_int_neg(v___x_2838_);
lean_dec(v___x_2838_);
lean_inc(v_dE_2839_);
if (v_isShared_2834_ == 0)
{
lean_ctor_set(v___x_2833_, 1, v_dE_2839_);
lean_ctor_set(v___x_2833_, 0, v_dE_2839_);
v___x_2841_ = v___x_2833_;
goto v_reusejp_2840_;
}
else
{
lean_object* v_reuseFailAlloc_2895_; 
v_reuseFailAlloc_2895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2895_, 0, v_dE_2839_);
lean_ctor_set(v_reuseFailAlloc_2895_, 1, v_dE_2839_);
v___x_2841_ = v_reuseFailAlloc_2895_;
goto v_reusejp_2840_;
}
v_reusejp_2840_:
{
lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v_lo_2845_; lean_object* v_hi_2846_; lean_object* v___x_2848_; uint8_t v_isShared_2849_; uint8_t v_isSharedCheck_2894_; 
lean_inc(v_eU_2835_);
v___x_2842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2842_, 0, v_eU_2835_);
lean_ctor_set(v___x_2842_, 1, v_eU_2835_);
v___x_2843_ = lean_obj_once(&l_G2Num_CertSJ3Y_schurS___closed__0, &l_G2Num_CertSJ3Y_schurS___closed__0_once, _init_l_G2Num_CertSJ3Y_schurS___closed__0);
lean_inc_ref(v_u_2823_);
v___x_2844_ = l_G2Num_PilotS3c_SI_smulN(v___x_2843_, v_u_2823_);
v_lo_2845_ = lean_ctor_get(v___x_2844_, 0);
v_hi_2846_ = lean_ctor_get(v___x_2844_, 1);
v_isSharedCheck_2894_ = !lean_is_exclusive(v___x_2844_);
if (v_isSharedCheck_2894_ == 0)
{
v___x_2848_ = v___x_2844_;
v_isShared_2849_ = v_isSharedCheck_2894_;
goto v_resetjp_2847_;
}
else
{
lean_inc(v_hi_2846_);
lean_inc(v_lo_2845_);
lean_dec(v___x_2844_);
v___x_2848_ = lean_box(0);
v_isShared_2849_ = v_isSharedCheck_2894_;
goto v_resetjp_2847_;
}
v_resetjp_2847_:
{
lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2856_; 
lean_inc_ref_n(v_w_2828_, 2);
v___x_2850_ = l_G2Num_PilotS3c_SI_div(v___x_2841_, v_w_2828_);
v___x_2851_ = l_G2Num_PilotS3c_SI_div(v___x_2850_, v_w_2828_);
v___x_2852_ = l_G2Num_PilotS3c_SI_mul(v___x_2842_, v_dUi_2825_);
lean_dec_ref_known(v___x_2842_, 2);
v___x_2853_ = lean_int_add(v_lo_2845_, v_dU_2816_);
lean_dec(v_lo_2845_);
v___x_2854_ = lean_int_add(v_hi_2846_, v_dU_2816_);
lean_dec(v_dU_2816_);
lean_dec(v_hi_2846_);
if (v_isShared_2849_ == 0)
{
lean_ctor_set(v___x_2848_, 1, v___x_2854_);
lean_ctor_set(v___x_2848_, 0, v___x_2853_);
v___x_2856_ = v___x_2848_;
goto v_reusejp_2855_;
}
else
{
lean_object* v_reuseFailAlloc_2893_; 
v_reuseFailAlloc_2893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2893_, 0, v___x_2853_);
lean_ctor_set(v_reuseFailAlloc_2893_, 1, v___x_2854_);
v___x_2856_ = v_reuseFailAlloc_2893_;
goto v_reusejp_2855_;
}
v_reusejp_2855_:
{
lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v_hi_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v_hi_2863_; lean_object* v_dq_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; lean_object* v_du_2873_; lean_object* v___x_2874_; size_t v_sz_2875_; lean_object* v_rot_2876_; lean_object* v_al_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v_neps_2883_; uint8_t v___x_2884_; 
v___x_2857_ = l_G2Num_PilotS3c_SI_mul(v___x_2852_, v___x_2856_);
lean_dec_ref(v___x_2852_);
lean_inc_ref(v_u_2823_);
v___x_2858_ = l_G2Num_PilotS3c_SI_div(v___x_2857_, v_u_2823_);
v_hi_2859_ = lean_ctor_get(v___x_2851_, 1);
lean_inc(v_hi_2859_);
lean_dec_ref(v___x_2851_);
v___x_2860_ = l_G2Num_PilotS3c_SI_div(v___x_2858_, v_u_2823_);
lean_inc_ref(v_w_2828_);
v___x_2861_ = l_G2Num_PilotS3c_SI_div(v___x_2860_, v_w_2828_);
v___x_2862_ = l_G2Num_PilotS3c_SI_div(v___x_2861_, v_w_2828_);
v_hi_2863_ = lean_ctor_get(v___x_2862_, 1);
lean_inc(v_hi_2863_);
lean_dec_ref(v___x_2862_);
v_dq_2864_ = lean_int_add(v_hi_2859_, v_hi_2863_);
lean_dec(v_hi_2863_);
lean_dec(v_hi_2859_);
v___x_2865_ = lean_int_mul(v___y_2804_, v_hi_2831_);
lean_dec(v___y_2804_);
v___x_2866_ = lean_int_neg(v___x_2865_);
lean_dec(v___x_2865_);
v___x_2867_ = lean_int_ediv(v___x_2866_, v___x_2810_);
lean_dec(v___x_2866_);
v___x_2868_ = lean_int_neg(v___x_2867_);
lean_dec(v___x_2867_);
v___x_2869_ = lean_int_mul(v___y_2800_, v_dq_2864_);
lean_dec(v_dq_2864_);
v___x_2870_ = lean_int_neg(v___x_2869_);
lean_dec(v___x_2869_);
v___x_2871_ = lean_int_ediv(v___x_2870_, v___x_2810_);
lean_dec(v___x_2870_);
v___x_2872_ = lean_int_neg(v___x_2871_);
lean_dec(v___x_2871_);
v_du_2873_ = lean_int_add(v___x_2868_, v___x_2872_);
lean_dec(v___x_2872_);
lean_dec(v___x_2868_);
v___x_2874_ = lean_obj_once(&l_G2Num_CertSJ3Y_anglesS___closed__0, &l_G2Num_CertSJ3Y_anglesS___closed__0_once, _init_l_G2Num_CertSJ3Y_anglesS___closed__0);
v_sz_2875_ = lean_usize_once(&l_G2Num_CertSJ3Y_classDataS___closed__0, &l_G2Num_CertSJ3Y_classDataS___closed__0_once, _init_l_G2Num_CertSJ3Y_classDataS___closed__0);
v_rot_2876_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_classDataS_spec__1(v_theta_2756_, v___y_2801_, v_du_2873_, v_sz_2875_, v___x_2758_, v___x_2874_);
v_al_2877_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__42(v_alf_2770_, v_rot_2876_, v_sz_2875_, v___x_2758_, v___x_2874_);
lean_dec_ref(v_rot_2876_);
v___x_2878_ = lean_int_mul(v___y_2800_, v_hi_2831_);
lean_dec(v_hi_2831_);
lean_dec(v___y_2800_);
v___x_2879_ = lean_int_neg(v___x_2878_);
lean_dec(v___x_2878_);
v___x_2880_ = lean_int_ediv(v___x_2879_, v___x_2810_);
lean_dec(v___x_2879_);
v___x_2881_ = lean_int_neg(v___x_2880_);
lean_dec(v___x_2880_);
v___x_2882_ = lean_int_add(v___y_2803_, v___x_2881_);
lean_dec(v___x_2881_);
lean_dec(v___y_2803_);
v_neps_2883_ = lean_int_add(v___x_2882_, v___x_2812_);
lean_dec(v___x_2812_);
lean_dec(v___x_2882_);
v___x_2884_ = lean_nat_dec_le(v___x_2765_, v_fst_2720_);
if (v___x_2884_ == 0)
{
lean_dec(v_II_2735_);
lean_dec_ref(v_c_2733_);
v___y_2790_ = v___y_2799_;
v___y_2791_ = v___x_2810_;
v___y_2792_ = v___y_2801_;
v___y_2793_ = v___x_2819_;
v___y_2794_ = v_du_2873_;
v___y_2795_ = v_neps_2883_;
v___y_2796_ = v_al_2877_;
goto v___jp_2789_;
}
else
{
lean_object* v___x_2885_; uint8_t v___x_2886_; 
v___x_2885_ = lean_nat_add(v_II_2735_, v___x_2761_);
lean_dec(v_II_2735_);
v___x_2886_ = lean_nat_dec_eq(v_fst_2724_, v___x_2885_);
lean_dec(v___x_2885_);
if (v___x_2886_ == 0)
{
lean_dec_ref(v_c_2733_);
v___y_2790_ = v___y_2799_;
v___y_2791_ = v___x_2810_;
v___y_2792_ = v___y_2801_;
v___y_2793_ = v___x_2819_;
v___y_2794_ = v_du_2873_;
v___y_2795_ = v_neps_2883_;
v___y_2796_ = v_al_2877_;
goto v___jp_2789_;
}
else
{
lean_object* v_snd_2887_; lean_object* v_snd_2888_; lean_object* v_fst_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; 
v_snd_2887_ = lean_ctor_get(v_s_2716_, 1);
v_snd_2888_ = lean_ctor_get(v_snd_2887_, 1);
v_fst_2889_ = lean_ctor_get(v_snd_2888_, 0);
v___x_2890_ = lean_array_get_borrowed(v___x_2745_, v_fst_2889_, v_fst_2724_);
lean_inc(v___x_2890_);
v___x_2891_ = l_G2Num_PilotS3c_TM_lower(v_c_2733_, v___x_2890_);
lean_dec_ref(v_c_2733_);
v___x_2892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2892_, 0, v___x_2891_);
v___y_2772_ = v___y_2799_;
v___y_2773_ = v___x_2810_;
v___y_2774_ = v___y_2801_;
v___y_2775_ = v___x_2819_;
v___y_2776_ = v_du_2873_;
v___y_2777_ = v_neps_2883_;
v___y_2778_ = v_al_2877_;
v___y_2779_ = v___x_2892_;
goto v___jp_2771_;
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
v___jp_2905_:
{
lean_object* v_nutf_2907_; lean_object* v_nepsf_2908_; lean_object* v_q5f_2909_; lean_object* v_nL1_2910_; lean_object* v_nLE_2911_; lean_object* v___x_2912_; lean_object* v_uUn_2913_; lean_object* v_EN_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; uint8_t v___x_2919_; 
v_nutf_2907_ = l_G2Num_PilotS3c_vnorm(v_c_2733_, v_ut_2752_);
v_nepsf_2908_ = l_G2Num_PilotS3c_vnorm(v_c_2733_, v_eps_2904_);
v_q5f_2909_ = l_G2Num_PilotS3c_vnorm(v_c_2733_, v___y_2906_);
lean_inc(v_fst_2728_);
v_nL1_2910_ = l_G2Num_PilotS3c_vnorm(v_c_2733_, v_fst_2728_);
lean_inc(v_snd_2729_);
v_nLE_2911_ = l_G2Num_PilotS3c_vnorm(v_c_2733_, v_snd_2729_);
lean_inc_n(v___x_2902_, 2);
lean_inc_ref_n(v_c_2733_, 2);
v___x_2912_ = l_G2Num_PilotS3c_TM_mul(v_c_2733_, v_U_2739_, v___x_2902_);
v_uUn_2913_ = l_G2Num_PilotS3c_TM_lower(v_c_2733_, v___x_2912_);
v_EN_2914_ = l_G2Num_PilotS3c_TM_mul(v_c_2733_, v_E1_2744_, v___x_2902_);
lean_inc_ref(v_EN_2914_);
v___x_2915_ = l_G2Num_PilotS3c_TM_lower(v_c_2733_, v_EN_2914_);
v___x_2916_ = lean_nat_abs(v___x_2915_);
lean_dec(v___x_2915_);
v___x_2917_ = l_G2Num_PilotS3c_TM_upper(v_c_2733_, v_EN_2914_);
v___x_2918_ = lean_nat_abs(v___x_2917_);
lean_dec(v___x_2917_);
v___x_2919_ = lean_nat_dec_le(v___x_2916_, v___x_2918_);
if (v___x_2919_ == 0)
{
lean_dec(v___x_2918_);
v___y_2799_ = v_q5f_2909_;
v___y_2800_ = v_nL1_2910_;
v___y_2801_ = v_nutf_2907_;
v___y_2802_ = v_uUn_2913_;
v___y_2803_ = v_nepsf_2908_;
v___y_2804_ = v_nLE_2911_;
v___y_2805_ = v___x_2916_;
goto v___jp_2798_;
}
else
{
lean_dec(v___x_2916_);
v___y_2799_ = v_q5f_2909_;
v___y_2800_ = v_nL1_2910_;
v___y_2801_ = v_nutf_2907_;
v___y_2802_ = v_uUn_2913_;
v___y_2803_ = v_nepsf_2908_;
v___y_2804_ = v_nLE_2911_;
v___y_2805_ = v___x_2918_;
goto v___jp_2798_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_classDataS___boxed(lean_object* v_r_2931_, lean_object* v_f_2932_, lean_object* v_a_2933_, lean_object* v_s_2934_, lean_object* v_cl_2935_){
_start:
{
lean_object* v_res_2936_; 
v_res_2936_ = l_G2Num_CertSJ3Y_classDataS(v_r_2931_, v_f_2932_, v_a_2933_, v_s_2934_, v_cl_2935_);
lean_dec_ref(v_s_2934_);
lean_dec_ref(v_a_2933_);
lean_dec_ref(v_f_2932_);
return v_res_2936_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_data0S_spec__0(lean_object* v_r_2937_, lean_object* v_f_2938_, lean_object* v_a_2939_, lean_object* v_s_2940_, size_t v_sz_2941_, size_t v_i_2942_, lean_object* v_bs_2943_){
_start:
{
uint8_t v___x_2944_; 
v___x_2944_ = lean_usize_dec_lt(v_i_2942_, v_sz_2941_);
if (v___x_2944_ == 0)
{
lean_object* v___x_2945_; 
lean_dec_ref(v_r_2937_);
v___x_2945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2945_, 0, v_bs_2943_);
return v___x_2945_;
}
else
{
lean_object* v_v_2946_; lean_object* v___x_2947_; 
v_v_2946_ = lean_array_uget_borrowed(v_bs_2943_, v_i_2942_);
lean_inc(v_v_2946_);
lean_inc_ref(v_r_2937_);
v___x_2947_ = l_G2Num_CertSJ3Y_classDataS(v_r_2937_, v_f_2938_, v_a_2939_, v_s_2940_, v_v_2946_);
if (lean_obj_tag(v___x_2947_) == 0)
{
lean_object* v___x_2948_; 
lean_dec_ref(v_bs_2943_);
lean_dec_ref(v_r_2937_);
v___x_2948_ = lean_box(0);
return v___x_2948_;
}
else
{
lean_object* v_val_2949_; lean_object* v___x_2950_; lean_object* v_bs_x27_2951_; size_t v___x_2952_; size_t v___x_2953_; lean_object* v___x_2954_; 
v_val_2949_ = lean_ctor_get(v___x_2947_, 0);
lean_inc(v_val_2949_);
lean_dec_ref_known(v___x_2947_, 1);
v___x_2950_ = lean_unsigned_to_nat(0u);
v_bs_x27_2951_ = lean_array_uset(v_bs_2943_, v_i_2942_, v___x_2950_);
v___x_2952_ = ((size_t)1ULL);
v___x_2953_ = lean_usize_add(v_i_2942_, v___x_2952_);
v___x_2954_ = lean_array_uset(v_bs_x27_2951_, v_i_2942_, v_val_2949_);
v_i_2942_ = v___x_2953_;
v_bs_2943_ = v___x_2954_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_data0S_spec__0___boxed(lean_object* v_r_2956_, lean_object* v_f_2957_, lean_object* v_a_2958_, lean_object* v_s_2959_, lean_object* v_sz_2960_, lean_object* v_i_2961_, lean_object* v_bs_2962_){
_start:
{
size_t v_sz_boxed_2963_; size_t v_i_boxed_2964_; lean_object* v_res_2965_; 
v_sz_boxed_2963_ = lean_unbox_usize(v_sz_2960_);
lean_dec(v_sz_2960_);
v_i_boxed_2964_ = lean_unbox_usize(v_i_2961_);
lean_dec(v_i_2961_);
v_res_2965_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_data0S_spec__0(v_r_2956_, v_f_2957_, v_a_2958_, v_s_2959_, v_sz_boxed_2963_, v_i_boxed_2964_, v_bs_2962_);
lean_dec_ref(v_s_2959_);
lean_dec_ref(v_a_2958_);
lean_dec_ref(v_f_2957_);
return v_res_2965_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_data0S(lean_object* v_r_2966_, lean_object* v_f_2967_, lean_object* v_a_2968_, lean_object* v_b_2969_, lean_object* v_s_2970_){
_start:
{
lean_object* v___x_2971_; size_t v_sz_2972_; size_t v___x_2973_; lean_object* v___x_2974_; 
lean_inc_ref(v_s_2970_);
lean_inc_ref(v_r_2966_);
v___x_2971_ = l_G2Num_CertSJ3Y_clsS(v_r_2966_, v_b_2969_, v_s_2970_);
v_sz_2972_ = lean_array_size(v___x_2971_);
v___x_2973_ = ((size_t)0ULL);
v___x_2974_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_data0S_spec__0(v_r_2966_, v_f_2967_, v_a_2968_, v_s_2970_, v_sz_2972_, v___x_2973_, v___x_2971_);
lean_dec_ref(v_s_2970_);
return v___x_2974_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_data0S___boxed(lean_object* v_r_2975_, lean_object* v_f_2976_, lean_object* v_a_2977_, lean_object* v_b_2978_, lean_object* v_s_2979_){
_start:
{
lean_object* v_res_2980_; 
v_res_2980_ = l_G2Num_CertSJ3Y_data0S(v_r_2975_, v_f_2976_, v_a_2977_, v_b_2978_, v_s_2979_);
lean_dec_ref(v_b_2978_);
lean_dec_ref(v_a_2977_);
lean_dec_ref(v_f_2976_);
return v_res_2980_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_r21PS_spec__0___redArg(lean_object* v_a_2981_, size_t v_i_2982_, size_t v_stop_2983_, lean_object* v_b_2984_){
_start:
{
uint8_t v___x_2985_; 
v___x_2985_ = lean_usize_dec_eq(v_i_2982_, v_stop_2983_);
if (v___x_2985_ == 0)
{
lean_object* v_r21_2986_; lean_object* v___x_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; lean_object* v___x_2991_; size_t v___x_2992_; size_t v___x_2993_; 
v_r21_2986_ = lean_ctor_get(v_a_2981_, 10);
v___x_2987_ = lean_int_mul(v_b_2984_, v_r21_2986_);
lean_dec(v_b_2984_);
v___x_2988_ = lean_int_neg(v___x_2987_);
lean_dec(v___x_2987_);
v___x_2989_ = l_G2Num_PilotS3c_SQ;
v___x_2990_ = lean_int_ediv(v___x_2988_, v___x_2989_);
lean_dec(v___x_2988_);
v___x_2991_ = lean_int_neg(v___x_2990_);
lean_dec(v___x_2990_);
v___x_2992_ = ((size_t)1ULL);
v___x_2993_ = lean_usize_add(v_i_2982_, v___x_2992_);
v_i_2982_ = v___x_2993_;
v_b_2984_ = v___x_2991_;
goto _start;
}
else
{
return v_b_2984_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_r21PS_spec__0___redArg___boxed(lean_object* v_a_2995_, lean_object* v_i_2996_, lean_object* v_stop_2997_, lean_object* v_b_2998_){
_start:
{
size_t v_i_boxed_2999_; size_t v_stop_boxed_3000_; lean_object* v_res_3001_; 
v_i_boxed_2999_ = lean_unbox_usize(v_i_2996_);
lean_dec(v_i_2996_);
v_stop_boxed_3000_ = lean_unbox_usize(v_stop_2997_);
lean_dec(v_stop_2997_);
v_res_3001_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_r21PS_spec__0___redArg(v_a_2995_, v_i_boxed_2999_, v_stop_boxed_3000_, v_b_2998_);
lean_dec_ref(v_a_2995_);
return v_res_3001_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_r21PS(lean_object* v_a_3002_, lean_object* v_k_3003_){
_start:
{
lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; uint8_t v___x_3008_; 
v___x_3004_ = l_G2Num_PilotS3c_SQ;
v___x_3005_ = l_Array_range(v_k_3003_);
v___x_3006_ = lean_unsigned_to_nat(0u);
v___x_3007_ = lean_array_get_size(v___x_3005_);
lean_dec_ref(v___x_3005_);
v___x_3008_ = lean_nat_dec_lt(v___x_3006_, v___x_3007_);
if (v___x_3008_ == 0)
{
return v___x_3004_;
}
else
{
uint8_t v___x_3009_; 
v___x_3009_ = lean_nat_dec_le(v___x_3007_, v___x_3007_);
if (v___x_3009_ == 0)
{
if (v___x_3008_ == 0)
{
return v___x_3004_;
}
else
{
size_t v___x_3010_; size_t v___x_3011_; lean_object* v___x_3012_; 
v___x_3010_ = ((size_t)0ULL);
v___x_3011_ = lean_usize_of_nat(v___x_3007_);
v___x_3012_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_r21PS_spec__0___redArg(v_a_3002_, v___x_3010_, v___x_3011_, v___x_3004_);
return v___x_3012_;
}
}
else
{
size_t v___x_3013_; size_t v___x_3014_; lean_object* v___x_3015_; 
v___x_3013_ = ((size_t)0ULL);
v___x_3014_ = lean_usize_of_nat(v___x_3007_);
v___x_3015_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_r21PS_spec__0___redArg(v_a_3002_, v___x_3013_, v___x_3014_, v___x_3004_);
return v___x_3015_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_r21PS___boxed(lean_object* v_a_3016_, lean_object* v_k_3017_){
_start:
{
lean_object* v_res_3018_; 
v_res_3018_ = l_G2Num_CertSJ3Y_r21PS(v_a_3016_, v_k_3017_);
lean_dec_ref(v_a_3016_);
return v_res_3018_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_r21PS_spec__0(lean_object* v_a_3019_, lean_object* v_as_3020_, size_t v_i_3021_, size_t v_stop_3022_, lean_object* v_b_3023_){
_start:
{
lean_object* v___x_3024_; 
v___x_3024_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_r21PS_spec__0___redArg(v_a_3019_, v_i_3021_, v_stop_3022_, v_b_3023_);
return v___x_3024_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_r21PS_spec__0___boxed(lean_object* v_a_3025_, lean_object* v_as_3026_, lean_object* v_i_3027_, lean_object* v_stop_3028_, lean_object* v_b_3029_){
_start:
{
size_t v_i_boxed_3030_; size_t v_stop_boxed_3031_; lean_object* v_res_3032_; 
v_i_boxed_3030_ = lean_unbox_usize(v_i_3027_);
lean_dec(v_i_3027_);
v_stop_boxed_3031_ = lean_unbox_usize(v_stop_3028_);
lean_dec(v_stop_3028_);
v_res_3032_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_r21PS_spec__0(v_a_3025_, v_as_3026_, v_i_boxed_3030_, v_stop_boxed_3031_, v_b_3029_);
lean_dec_ref(v_as_3026_);
lean_dec_ref(v_a_3025_);
return v_res_3032_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_geoG(lean_object* v_a_3033_, lean_object* v_eps0f_3034_, lean_object* v_dene_3035_, lean_object* v_thtr0_3036_, lean_object* v_i_3037_){
_start:
{
lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v_lo_3040_; lean_object* v_hi_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v_hi_3053_; lean_object* v___x_3054_; 
v___x_3038_ = l_G2Num_PilotS3c_SI_one;
lean_inc_n(v_eps0f_3034_, 2);
v___x_3039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3039_, 0, v_eps0f_3034_);
lean_ctor_set(v___x_3039_, 1, v_eps0f_3034_);
v_lo_3040_ = lean_ctor_get(v___x_3038_, 0);
v_hi_3041_ = lean_ctor_get(v___x_3038_, 1);
v___x_3042_ = lean_obj_once(&l_G2Num_CertSJ3Y_schurS___closed__0, &l_G2Num_CertSJ3Y_schurS___closed__0_once, _init_l_G2Num_CertSJ3Y_schurS___closed__0);
v___x_3043_ = lean_int_add(v_lo_3040_, v_eps0f_3034_);
v___x_3044_ = lean_int_add(v_hi_3041_, v_eps0f_3034_);
lean_dec(v_eps0f_3034_);
v___x_3045_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3045_, 0, v___x_3043_);
lean_ctor_set(v___x_3045_, 1, v___x_3044_);
v___x_3046_ = l_G2Num_PilotS3c_SI_smulN(v___x_3042_, v___x_3045_);
v___x_3047_ = l_G2Num_CertSJ3Y_r21PS(v_a_3033_, v_i_3037_);
lean_inc(v___x_3047_);
v___x_3048_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3048_, 0, v___x_3047_);
lean_ctor_set(v___x_3048_, 1, v___x_3047_);
v___x_3049_ = l_G2Num_PilotS3c_SI_mul(v___x_3046_, v___x_3048_);
lean_dec_ref(v___x_3046_);
v___x_3050_ = l_G2Num_PilotS3c_SI_mul(v___x_3049_, v___x_3039_);
lean_dec_ref(v___x_3049_);
lean_inc(v_dene_3035_);
v___x_3051_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3051_, 0, v_dene_3035_);
lean_ctor_set(v___x_3051_, 1, v_dene_3035_);
v___x_3052_ = l_G2Num_PilotS3c_SI_div(v___x_3050_, v___x_3051_);
v_hi_3053_ = lean_ctor_get(v___x_3052_, 1);
lean_inc(v_hi_3053_);
lean_dec_ref(v___x_3052_);
v___x_3054_ = lean_int_add(v_hi_3053_, v_thtr0_3036_);
lean_dec(v_hi_3053_);
return v___x_3054_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_geoG___boxed(lean_object* v_a_3055_, lean_object* v_eps0f_3056_, lean_object* v_dene_3057_, lean_object* v_thtr0_3058_, lean_object* v_i_3059_){
_start:
{
lean_object* v_res_3060_; 
v_res_3060_ = l_G2Num_CertSJ3Y_geoG(v_a_3055_, v_eps0f_3056_, v_dene_3057_, v_thtr0_3058_, v_i_3059_);
lean_dec(v_thtr0_3058_);
lean_dec_ref(v_a_3055_);
return v_res_3060_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_classTruncS___lam__0(lean_object* v___x_3061_, lean_object* v___x_3062_, lean_object* v_rho_3063_, lean_object* v_k_3064_){
_start:
{
lean_object* v___x_3065_; lean_object* v___x_3066_; uint8_t v___x_3067_; 
v___x_3065_ = l_Array_range(v_k_3064_);
v___x_3066_ = lean_array_get_size(v___x_3065_);
lean_dec_ref(v___x_3065_);
v___x_3067_ = lean_nat_dec_lt(v___x_3061_, v___x_3066_);
if (v___x_3067_ == 0)
{
return v___x_3062_;
}
else
{
uint8_t v___x_3068_; 
v___x_3068_ = lean_nat_dec_le(v___x_3066_, v___x_3066_);
if (v___x_3068_ == 0)
{
if (v___x_3067_ == 0)
{
return v___x_3062_;
}
else
{
size_t v___x_3069_; size_t v___x_3070_; lean_object* v___x_3071_; 
v___x_3069_ = ((size_t)0ULL);
v___x_3070_ = lean_usize_of_nat(v___x_3066_);
v___x_3071_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_PilotS3c_checkInterval_spec__28___redArg(v_rho_3063_, v___x_3069_, v___x_3070_, v___x_3062_);
return v___x_3071_;
}
}
else
{
size_t v___x_3072_; size_t v___x_3073_; lean_object* v___x_3074_; 
v___x_3072_ = ((size_t)0ULL);
v___x_3073_ = lean_usize_of_nat(v___x_3066_);
v___x_3074_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_PilotS3c_checkInterval_spec__28___redArg(v_rho_3063_, v___x_3072_, v___x_3073_, v___x_3062_);
return v___x_3074_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_classTruncS___lam__0___boxed(lean_object* v___x_3075_, lean_object* v___x_3076_, lean_object* v_rho_3077_, lean_object* v_k_3078_){
_start:
{
lean_object* v_res_3079_; 
v_res_3079_ = l_G2Num_CertSJ3Y_classTruncS___lam__0(v___x_3075_, v___x_3076_, v_rho_3077_, v_k_3078_);
lean_dec(v_rho_3077_);
lean_dec(v___x_3075_);
return v_res_3079_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__1(lean_object* v_b_3080_, lean_object* v_a_3081_, lean_object* v_l_3082_, lean_object* v_c_3083_, lean_object* v_rmax_3084_, lean_object* v___x_3085_, lean_object* v___x_3086_, lean_object* v___x_3087_, lean_object* v___x_3088_, lean_object* v_x_3089_, lean_object* v_x_3090_){
_start:
{
if (lean_obj_tag(v_x_3090_) == 0)
{
lean_dec_ref(v___x_3087_);
return v_x_3089_;
}
else
{
lean_object* v_head_3091_; lean_object* v_tail_3092_; lean_object* v___x_3094_; uint8_t v_isShared_3095_; uint8_t v_isSharedCheck_3128_; 
v_head_3091_ = lean_ctor_get(v_x_3090_, 0);
v_tail_3092_ = lean_ctor_get(v_x_3090_, 1);
v_isSharedCheck_3128_ = !lean_is_exclusive(v_x_3090_);
if (v_isSharedCheck_3128_ == 0)
{
v___x_3094_ = v_x_3090_;
v_isShared_3095_ = v_isSharedCheck_3128_;
goto v_resetjp_3093_;
}
else
{
lean_inc(v_tail_3092_);
lean_inc(v_head_3091_);
lean_dec(v_x_3090_);
v___x_3094_ = lean_box(0);
v_isShared_3095_ = v_isSharedCheck_3128_;
goto v_resetjp_3093_;
}
v_resetjp_3093_:
{
lean_object* v_rt_3096_; lean_object* v_vln_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3102_; 
v_rt_3096_ = lean_ctor_get(v_b_3080_, 0);
v_vln_3097_ = lean_ctor_get(v_a_3081_, 2);
v___x_3098_ = l_Int_instInhabited;
lean_inc_ref(v___x_3087_);
v___x_3099_ = l_G2Num_PilotS3c_SI_mul(v___x_3086_, v___x_3087_);
v___x_3100_ = lean_array_get_borrowed(v___x_3098_, v___x_3088_, v_l_3082_);
lean_inc_n(v___x_3100_, 2);
if (v_isShared_3095_ == 0)
{
lean_ctor_set_tag(v___x_3094_, 0);
lean_ctor_set(v___x_3094_, 1, v___x_3100_);
lean_ctor_set(v___x_3094_, 0, v___x_3100_);
v___x_3102_ = v___x_3094_;
goto v_reusejp_3101_;
}
else
{
lean_object* v_reuseFailAlloc_3127_; 
v_reuseFailAlloc_3127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3127_, 0, v___x_3100_);
lean_ctor_set(v_reuseFailAlloc_3127_, 1, v___x_3100_);
v___x_3102_ = v_reuseFailAlloc_3127_;
goto v_reusejp_3101_;
}
v_reusejp_3101_:
{
lean_object* v___x_3103_; lean_object* v_hi_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; lean_object* v___x_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; uint8_t v___x_3124_; 
v___x_3103_ = l_G2Num_PilotS3c_SI_div(v___x_3099_, v___x_3102_);
v_hi_3104_ = lean_ctor_get(v___x_3103_, 1);
lean_inc(v_hi_3104_);
lean_dec_ref(v___x_3103_);
v___x_3105_ = l_G2Num_PilotS3c_instInhabitedDTM_default;
v___x_3106_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_3107_ = l_G2Num_CertSJ3Y_sq2C;
v___x_3108_ = lean_array_get_borrowed(v___x_3105_, v_rt_3096_, v_head_3091_);
lean_dec(v_head_3091_);
v___x_3109_ = lean_array_get_borrowed(v___x_3106_, v_vln_3097_, v_l_3082_);
lean_inc(v___x_3109_);
v___x_3110_ = l_G2Num_PilotS3c_vdm(v_c_3083_, v___x_3108_, v___x_3109_);
v___x_3111_ = l_G2Num_PilotS3c_vnorm(v_c_3083_, v___x_3110_);
v___x_3112_ = lean_int_mul(v_rmax_3084_, v___x_3107_);
v___x_3113_ = lean_int_neg(v___x_3112_);
lean_dec(v___x_3112_);
v___x_3114_ = l_G2Num_PilotS3c_SQ;
v___x_3115_ = lean_int_ediv(v___x_3113_, v___x_3114_);
lean_dec(v___x_3113_);
v___x_3116_ = lean_int_neg(v___x_3115_);
lean_dec(v___x_3115_);
v___x_3117_ = lean_array_get_borrowed(v___x_3098_, v___x_3085_, v_l_3082_);
v___x_3118_ = lean_int_mul(v___x_3116_, v___x_3117_);
lean_dec(v___x_3116_);
v___x_3119_ = lean_int_neg(v___x_3118_);
lean_dec(v___x_3118_);
v___x_3120_ = lean_int_ediv(v___x_3119_, v___x_3114_);
lean_dec(v___x_3119_);
v___x_3121_ = lean_int_neg(v___x_3120_);
lean_dec(v___x_3120_);
v___x_3122_ = lean_int_add(v___x_3111_, v___x_3121_);
lean_dec(v___x_3121_);
lean_dec(v___x_3111_);
v___x_3123_ = lean_int_add(v___x_3122_, v_hi_3104_);
lean_dec(v_hi_3104_);
lean_dec(v___x_3122_);
v___x_3124_ = lean_int_dec_le(v_x_3089_, v___x_3123_);
if (v___x_3124_ == 0)
{
lean_dec(v___x_3123_);
v_x_3090_ = v_tail_3092_;
goto _start;
}
else
{
lean_dec(v_x_3089_);
v_x_3089_ = v___x_3123_;
v_x_3090_ = v_tail_3092_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__1___boxed(lean_object* v_b_3129_, lean_object* v_a_3130_, lean_object* v_l_3131_, lean_object* v_c_3132_, lean_object* v_rmax_3133_, lean_object* v___x_3134_, lean_object* v___x_3135_, lean_object* v___x_3136_, lean_object* v___x_3137_, lean_object* v_x_3138_, lean_object* v_x_3139_){
_start:
{
lean_object* v_res_3140_; 
v_res_3140_ = l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__1(v_b_3129_, v_a_3130_, v_l_3131_, v_c_3132_, v_rmax_3133_, v___x_3134_, v___x_3135_, v___x_3136_, v___x_3137_, v_x_3138_, v_x_3139_);
lean_dec_ref(v___x_3137_);
lean_dec_ref(v___x_3135_);
lean_dec_ref(v___x_3134_);
lean_dec(v_rmax_3133_);
lean_dec_ref(v_c_3132_);
lean_dec(v_l_3131_);
lean_dec_ref(v_a_3130_);
lean_dec_ref(v_b_3129_);
return v_res_3140_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__2(lean_object* v_b_3141_, lean_object* v_a_3142_, lean_object* v_c_3143_, lean_object* v_rmax_3144_, lean_object* v___x_3145_, lean_object* v___x_3146_, lean_object* v___x_3147_, lean_object* v___x_3148_, lean_object* v_x_3149_, lean_object* v_x_3150_){
_start:
{
if (lean_obj_tag(v_x_3150_) == 0)
{
lean_dec_ref(v___x_3147_);
return v_x_3149_;
}
else
{
lean_object* v_head_3151_; lean_object* v_tail_3152_; lean_object* v___x_3153_; lean_object* v___x_3154_; 
v_head_3151_ = lean_ctor_get(v_x_3150_, 0);
v_tail_3152_ = lean_ctor_get(v_x_3150_, 1);
v___x_3153_ = lean_obj_once(&l_G2Num_CertSJ3Y_clsS___closed__0, &l_G2Num_CertSJ3Y_clsS___closed__0_once, _init_l_G2Num_CertSJ3Y_clsS___closed__0);
lean_inc_ref(v___x_3147_);
v___x_3154_ = l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__1(v_b_3141_, v_a_3142_, v_head_3151_, v_c_3143_, v_rmax_3144_, v___x_3145_, v___x_3146_, v___x_3147_, v___x_3148_, v_x_3149_, v___x_3153_);
v_x_3149_ = v___x_3154_;
v_x_3150_ = v_tail_3152_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__2___boxed(lean_object* v_b_3156_, lean_object* v_a_3157_, lean_object* v_c_3158_, lean_object* v_rmax_3159_, lean_object* v___x_3160_, lean_object* v___x_3161_, lean_object* v___x_3162_, lean_object* v___x_3163_, lean_object* v_x_3164_, lean_object* v_x_3165_){
_start:
{
lean_object* v_res_3166_; 
v_res_3166_ = l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__2(v_b_3156_, v_a_3157_, v_c_3158_, v_rmax_3159_, v___x_3160_, v___x_3161_, v___x_3162_, v___x_3163_, v_x_3164_, v_x_3165_);
lean_dec(v_x_3165_);
lean_dec_ref(v___x_3163_);
lean_dec_ref(v___x_3161_);
lean_dec_ref(v___x_3160_);
lean_dec(v_rmax_3159_);
lean_dec_ref(v_c_3158_);
lean_dec_ref(v_a_3157_);
lean_dec_ref(v_b_3156_);
return v_res_3166_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__0(lean_object* v_res_3167_, lean_object* v_c_3168_, lean_object* v_lhi0_3169_, lean_object* v___x_3170_, lean_object* v_l_3171_, lean_object* v___x_3172_, lean_object* v_s5_3173_, lean_object* v_x_3174_, lean_object* v_x_3175_){
_start:
{
if (lean_obj_tag(v_x_3175_) == 0)
{
return v_x_3174_;
}
else
{
lean_object* v_head_3176_; lean_object* v_tail_3177_; lean_object* v_dTXs_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; uint8_t v___x_3199_; 
v_head_3176_ = lean_ctor_get(v_x_3175_, 0);
v_tail_3177_ = lean_ctor_get(v_x_3175_, 1);
v_dTXs_3178_ = lean_ctor_get(v_s5_3173_, 3);
v___x_3179_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_3180_ = l_G2Num_CertSJ3Y_sq2C;
v___x_3181_ = l_Int_instInhabited;
v___x_3182_ = lean_array_get_borrowed(v___x_3179_, v_res_3167_, v_head_3176_);
lean_inc(v___x_3182_);
v___x_3183_ = l_G2Num_PilotS3c_vnorm(v_c_3168_, v___x_3182_);
v___x_3184_ = lean_int_mul(v_lhi0_3169_, v___x_3180_);
v___x_3185_ = lean_int_neg(v___x_3184_);
lean_dec(v___x_3184_);
v___x_3186_ = l_G2Num_PilotS3c_SQ;
v___x_3187_ = lean_int_ediv(v___x_3185_, v___x_3186_);
lean_dec(v___x_3185_);
v___x_3188_ = lean_int_neg(v___x_3187_);
lean_dec(v___x_3187_);
v___x_3189_ = lean_array_get_borrowed(v___x_3181_, v___x_3170_, v_l_3171_);
v___x_3190_ = lean_int_mul(v___x_3188_, v___x_3189_);
lean_dec(v___x_3188_);
v___x_3191_ = lean_int_neg(v___x_3190_);
lean_dec(v___x_3190_);
v___x_3192_ = lean_int_ediv(v___x_3191_, v___x_3186_);
lean_dec(v___x_3191_);
v___x_3193_ = lean_int_neg(v___x_3192_);
lean_dec(v___x_3192_);
v___x_3194_ = lean_int_add(v___x_3183_, v___x_3193_);
lean_dec(v___x_3193_);
lean_dec(v___x_3183_);
v___x_3195_ = lean_obj_once(&l_G2Num_CertSJ3Y_schurS___closed__0, &l_G2Num_CertSJ3Y_schurS___closed__0_once, _init_l_G2Num_CertSJ3Y_schurS___closed__0);
v___x_3196_ = lean_int_mul(v___x_3195_, v___x_3172_);
v___x_3197_ = lean_int_add(v___x_3194_, v___x_3196_);
lean_dec(v___x_3196_);
lean_dec(v___x_3194_);
v___x_3198_ = lean_int_add(v___x_3197_, v_dTXs_3178_);
lean_dec(v___x_3197_);
v___x_3199_ = lean_int_dec_le(v_x_3174_, v___x_3198_);
if (v___x_3199_ == 0)
{
lean_dec(v___x_3198_);
v_x_3175_ = v_tail_3177_;
goto _start;
}
else
{
lean_dec(v_x_3174_);
v_x_3174_ = v___x_3198_;
v_x_3175_ = v_tail_3177_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__0___boxed(lean_object* v_res_3202_, lean_object* v_c_3203_, lean_object* v_lhi0_3204_, lean_object* v___x_3205_, lean_object* v_l_3206_, lean_object* v___x_3207_, lean_object* v_s5_3208_, lean_object* v_x_3209_, lean_object* v_x_3210_){
_start:
{
lean_object* v_res_3211_; 
v_res_3211_ = l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__0(v_res_3202_, v_c_3203_, v_lhi0_3204_, v___x_3205_, v_l_3206_, v___x_3207_, v_s5_3208_, v_x_3209_, v_x_3210_);
lean_dec(v_x_3210_);
lean_dec_ref(v_s5_3208_);
lean_dec(v___x_3207_);
lean_dec(v_l_3206_);
lean_dec_ref(v___x_3205_);
lean_dec(v_lhi0_3204_);
lean_dec_ref(v_c_3203_);
lean_dec_ref(v_res_3202_);
return v_res_3211_;
}
}
static lean_object* _init_l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__3___closed__1(void){
_start:
{
lean_object* v___x_3220_; lean_object* v___x_3221_; lean_object* v___x_3222_; lean_object* v___x_3223_; 
v___x_3220_ = lean_box(0);
v___x_3221_ = lean_unsigned_to_nat(2u);
v___x_3222_ = lean_unsigned_to_nat(1u);
v___x_3223_ = l_List_range_x27TR_go(v___x_3222_, v___x_3221_, v___x_3221_, v___x_3220_);
return v___x_3223_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__3(lean_object* v_r_3224_, lean_object* v_a_3225_, lean_object* v_c_3226_, lean_object* v_lhi0_3227_, lean_object* v___x_3228_, lean_object* v___x_3229_, lean_object* v_s5_3230_, lean_object* v_x_3231_, lean_object* v_x_3232_){
_start:
{
if (lean_obj_tag(v_x_3232_) == 0)
{
return v_x_3231_;
}
else
{
lean_object* v_head_3233_; lean_object* v_tail_3234_; lean_object* v_PT_3235_; lean_object* v_BL_3236_; lean_object* v_vln_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v_fst_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; 
v_head_3233_ = lean_ctor_get(v_x_3232_, 0);
v_tail_3234_ = lean_ctor_get(v_x_3232_, 1);
v_PT_3235_ = lean_ctor_get(v_r_3224_, 18);
v_BL_3236_ = lean_ctor_get(v_r_3224_, 19);
v_vln_3237_ = lean_ctor_get(v_a_3225_, 2);
v___x_3238_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_3239_ = ((lean_object*)(l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__3___closed__0));
v___x_3240_ = lean_array_get_borrowed(v___x_3238_, v_vln_3237_, v_head_3233_);
lean_inc(v___x_3240_);
v___x_3241_ = l_G2Num_PilotS3c_vtmv(v_c_3226_, v_PT_3235_, v_BL_3236_, v___x_3239_, v___x_3240_);
v_fst_3242_ = lean_ctor_get(v___x_3241_, 0);
lean_inc(v_fst_3242_);
lean_dec_ref(v___x_3241_);
v___x_3243_ = lean_obj_once(&l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__3___closed__1, &l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__3___closed__1_once, _init_l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__3___closed__1);
v___x_3244_ = l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__0(v_fst_3242_, v_c_3226_, v_lhi0_3227_, v___x_3228_, v_head_3233_, v___x_3229_, v_s5_3230_, v_x_3231_, v___x_3243_);
lean_dec(v_fst_3242_);
v_x_3231_ = v___x_3244_;
v_x_3232_ = v_tail_3234_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__3___boxed(lean_object* v_r_3246_, lean_object* v_a_3247_, lean_object* v_c_3248_, lean_object* v_lhi0_3249_, lean_object* v___x_3250_, lean_object* v___x_3251_, lean_object* v_s5_3252_, lean_object* v_x_3253_, lean_object* v_x_3254_){
_start:
{
lean_object* v_res_3255_; 
v_res_3255_ = l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__3(v_r_3246_, v_a_3247_, v_c_3248_, v_lhi0_3249_, v___x_3250_, v___x_3251_, v_s5_3252_, v_x_3253_, v_x_3254_);
lean_dec(v_x_3254_);
lean_dec_ref(v_s5_3252_);
lean_dec(v___x_3251_);
lean_dec_ref(v___x_3250_);
lean_dec(v_lhi0_3249_);
lean_dec_ref(v_c_3248_);
lean_dec_ref(v_a_3247_);
lean_dec_ref(v_r_3246_);
return v_res_3255_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_classTruncS_spec__4(lean_object* v_s_3256_, lean_object* v_c_3257_, lean_object* v_as_3258_, size_t v_i_3259_, size_t v_stop_3260_, lean_object* v_b_3261_){
_start:
{
lean_object* v___y_3263_; uint8_t v___x_3267_; 
v___x_3267_ = lean_usize_dec_eq(v_i_3259_, v_stop_3260_);
if (v___x_3267_ == 0)
{
lean_object* v_snd_3268_; lean_object* v_snd_3269_; lean_object* v_fst_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; uint8_t v___x_3277_; 
v_snd_3268_ = lean_ctor_get(v_s_3256_, 1);
v_snd_3269_ = lean_ctor_get(v_snd_3268_, 1);
v_fst_3270_ = lean_ctor_get(v_snd_3269_, 0);
v___x_3271_ = lean_unsigned_to_nat(1u);
v___x_3272_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_3273_ = lean_array_uget_borrowed(v_as_3258_, v_i_3259_);
v___x_3274_ = lean_nat_add(v___x_3273_, v___x_3271_);
v___x_3275_ = lean_array_get_borrowed(v___x_3272_, v_fst_3270_, v___x_3274_);
lean_dec(v___x_3274_);
lean_inc(v___x_3275_);
v___x_3276_ = l_G2Num_PilotS3c_TM_lower(v_c_3257_, v___x_3275_);
v___x_3277_ = lean_int_dec_le(v_b_3261_, v___x_3276_);
if (v___x_3277_ == 0)
{
lean_dec(v_b_3261_);
v___y_3263_ = v___x_3276_;
goto v___jp_3262_;
}
else
{
lean_dec(v___x_3276_);
v___y_3263_ = v_b_3261_;
goto v___jp_3262_;
}
}
else
{
return v_b_3261_;
}
v___jp_3262_:
{
size_t v___x_3264_; size_t v___x_3265_; 
v___x_3264_ = ((size_t)1ULL);
v___x_3265_ = lean_usize_add(v_i_3259_, v___x_3264_);
v_i_3259_ = v___x_3265_;
v_b_3261_ = v___y_3263_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_classTruncS_spec__4___boxed(lean_object* v_s_3278_, lean_object* v_c_3279_, lean_object* v_as_3280_, lean_object* v_i_3281_, lean_object* v_stop_3282_, lean_object* v_b_3283_){
_start:
{
size_t v_i_boxed_3284_; size_t v_stop_boxed_3285_; lean_object* v_res_3286_; 
v_i_boxed_3284_ = lean_unbox_usize(v_i_3281_);
lean_dec(v_i_3281_);
v_stop_boxed_3285_ = lean_unbox_usize(v_stop_3282_);
lean_dec(v_stop_3282_);
v_res_3286_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_classTruncS_spec__4(v_s_3278_, v_c_3279_, v_as_3280_, v_i_boxed_3284_, v_stop_boxed_3285_, v_b_3283_);
lean_dec_ref(v_as_3280_);
lean_dec_ref(v_c_3279_);
lean_dec_ref(v_s_3278_);
return v_res_3286_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_classTruncS(lean_object* v_r_3287_, lean_object* v_tc_3288_, lean_object* v_s5_3289_, lean_object* v_a_3290_, lean_object* v_b_3291_, lean_object* v_s_3292_, lean_object* v_data0_3293_){
_start:
{
lean_object* v_c_3294_; lean_object* v_hq_3295_; lean_object* v_kb_3296_; lean_object* v_II_3297_; lean_object* v___y_3299_; lean_object* v___y_3300_; lean_object* v___y_3301_; lean_object* v___y_3302_; lean_object* v___y_3303_; lean_object* v___y_3304_; lean_object* v___y_3305_; lean_object* v___y_3306_; lean_object* v___y_3307_; lean_object* v___y_3308_; lean_object* v___y_3309_; lean_object* v___y_3310_; lean_object* v___y_3311_; lean_object* v___y_3312_; lean_object* v___y_3313_; lean_object* v___y_3314_; lean_object* v___y_3315_; lean_object* v___y_3316_; lean_object* v___y_3317_; lean_object* v___y_3318_; lean_object* v___y_3319_; lean_object* v___y_3320_; lean_object* v___y_3321_; lean_object* v___y_3322_; lean_object* v___y_3323_; lean_object* v___y_3324_; lean_object* v___y_3325_; lean_object* v___y_3326_; lean_object* v___y_3327_; lean_object* v___y_3328_; lean_object* v___y_3329_; lean_object* v___y_3330_; lean_object* v___y_3331_; lean_object* v___y_3332_; lean_object* v___y_3333_; lean_object* v___y_3334_; lean_object* v_taus_3490_; lean_object* v_epsVs_3491_; lean_object* v_dTXs_3492_; lean_object* v_cQs_3493_; lean_object* v_cQ2_3494_; lean_object* v_llo_3495_; lean_object* v_lhi_3496_; lean_object* v___x_3497_; lean_object* v___x_3498_; lean_object* v_lhi0_3499_; lean_object* v___y_3501_; lean_object* v___y_3502_; lean_object* v___y_3503_; lean_object* v___y_3504_; lean_object* v___y_3505_; lean_object* v___y_3506_; lean_object* v___y_3507_; lean_object* v___y_3508_; lean_object* v___y_3509_; lean_object* v___y_3510_; lean_object* v___y_3511_; lean_object* v___y_3512_; lean_object* v___y_3513_; lean_object* v___y_3514_; lean_object* v___y_3515_; lean_object* v___y_3516_; lean_object* v___y_3517_; lean_object* v___y_3518_; lean_object* v___y_3519_; lean_object* v___y_3520_; lean_object* v___y_3521_; lean_object* v___y_3522_; lean_object* v___y_3523_; lean_object* v___y_3524_; lean_object* v___y_3525_; lean_object* v___y_3526_; lean_object* v___y_3527_; lean_object* v_llo0_3601_; lean_object* v___x_3602_; lean_object* v___y_3604_; lean_object* v___y_3605_; lean_object* v___y_3606_; lean_object* v___y_3607_; lean_object* v___y_3608_; lean_object* v___y_3609_; lean_object* v___y_3610_; lean_object* v___y_3611_; lean_object* v___y_3612_; lean_object* v___y_3613_; lean_object* v___y_3614_; lean_object* v___y_3615_; lean_object* v___y_3616_; lean_object* v___y_3617_; lean_object* v___y_3618_; lean_object* v___y_3619_; lean_object* v___y_3620_; lean_object* v___y_3621_; lean_object* v___y_3622_; lean_object* v___y_3623_; lean_object* v___y_3624_; lean_object* v___y_3625_; lean_object* v___y_3626_; lean_object* v___y_3627_; lean_object* v___y_3628_; lean_object* v___y_3629_; lean_object* v___y_3630_; lean_object* v___y_3631_; lean_object* v___y_3632_; lean_object* v___y_3734_; lean_object* v___y_3735_; lean_object* v___y_3736_; lean_object* v___y_3737_; lean_object* v___y_3738_; lean_object* v___y_3739_; lean_object* v___y_3740_; lean_object* v___y_3741_; lean_object* v___y_3742_; lean_object* v___y_3743_; lean_object* v___y_3744_; lean_object* v___y_3745_; lean_object* v___y_3746_; lean_object* v___y_3747_; lean_object* v___y_3748_; lean_object* v___y_3749_; lean_object* v___y_3750_; lean_object* v___y_3751_; lean_object* v___y_3752_; lean_object* v___y_3753_; lean_object* v___y_3754_; lean_object* v___y_3755_; lean_object* v___y_3756_; lean_object* v___y_3757_; lean_object* v___y_3758_; lean_object* v___y_3759_; lean_object* v___y_3760_; lean_object* v___y_3761_; lean_object* v___y_3762_; lean_object* v___y_3763_; lean_object* v___y_3764_; lean_object* v___y_3804_; lean_object* v___x_3948_; uint8_t v___x_3949_; 
v_c_3294_ = lean_ctor_get(v_r_3287_, 4);
lean_inc_ref(v_c_3294_);
v_hq_3295_ = lean_ctor_get(v_r_3287_, 6);
v_kb_3296_ = lean_ctor_get(v_r_3287_, 9);
v_II_3297_ = lean_ctor_get(v_r_3287_, 24);
lean_inc(v_II_3297_);
v_taus_3490_ = lean_ctor_get(v_s5_3289_, 1);
v_epsVs_3491_ = lean_ctor_get(v_s5_3289_, 2);
lean_inc(v_epsVs_3491_);
v_dTXs_3492_ = lean_ctor_get(v_s5_3289_, 3);
lean_inc(v_dTXs_3492_);
v_cQs_3493_ = lean_ctor_get(v_s5_3289_, 6);
lean_inc(v_cQs_3493_);
v_cQ2_3494_ = lean_ctor_get(v_s5_3289_, 7);
v_llo_3495_ = lean_ctor_get(v_s5_3289_, 11);
v_lhi_3496_ = lean_ctor_get(v_s5_3289_, 12);
v___x_3497_ = l_Int_instInhabited;
v___x_3498_ = lean_unsigned_to_nat(0u);
v_lhi0_3499_ = lean_array_get(v___x_3497_, v_lhi_3496_, v___x_3498_);
v_llo0_3601_ = lean_array_get_borrowed(v___x_3497_, v_llo_3495_, v___x_3498_);
v___x_3602_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_3948_ = lean_array_get_size(v_data0_3293_);
v___x_3949_ = lean_nat_dec_lt(v___x_3498_, v___x_3948_);
if (v___x_3949_ == 0)
{
v___y_3804_ = v___x_3602_;
goto v___jp_3803_;
}
else
{
uint8_t v___x_3950_; 
v___x_3950_ = lean_nat_dec_le(v___x_3948_, v___x_3948_);
if (v___x_3950_ == 0)
{
if (v___x_3949_ == 0)
{
v___y_3804_ = v___x_3602_;
goto v___jp_3803_;
}
else
{
size_t v___x_3951_; size_t v___x_3952_; lean_object* v___x_3953_; 
v___x_3951_ = ((size_t)0ULL);
v___x_3952_ = lean_usize_of_nat(v___x_3948_);
v___x_3953_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_PilotS3c_checkInterval_spec__69(v_data0_3293_, v___x_3951_, v___x_3952_, v___x_3602_);
v___y_3804_ = v___x_3953_;
goto v___jp_3803_;
}
}
else
{
size_t v___x_3954_; size_t v___x_3955_; lean_object* v___x_3956_; 
v___x_3954_ = ((size_t)0ULL);
v___x_3955_ = lean_usize_of_nat(v___x_3948_);
v___x_3956_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_PilotS3c_checkInterval_spec__69(v_data0_3293_, v___x_3954_, v___x_3955_, v___x_3602_);
v___y_3804_ = v___x_3956_;
goto v___jp_3803_;
}
}
v___jp_3298_:
{
lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v_hi_3337_; lean_object* v___x_3339_; uint8_t v_isShared_3340_; uint8_t v_isSharedCheck_3488_; 
lean_inc_ref(v___y_3301_);
lean_inc_ref(v___y_3329_);
v___x_3335_ = l_G2Num_PilotS3c_SI_div(v___y_3329_, v___y_3301_);
lean_inc(v___y_3306_);
v___x_3336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3336_, 0, v___y_3306_);
lean_ctor_set(v___x_3336_, 1, v___y_3306_);
v_hi_3337_ = lean_ctor_get(v___x_3335_, 1);
v_isSharedCheck_3488_ = !lean_is_exclusive(v___x_3335_);
if (v_isSharedCheck_3488_ == 0)
{
lean_object* v_unused_3489_; 
v_unused_3489_ = lean_ctor_get(v___x_3335_, 0);
lean_dec(v_unused_3489_);
v___x_3339_ = v___x_3335_;
v_isShared_3340_ = v_isSharedCheck_3488_;
goto v_resetjp_3338_;
}
else
{
lean_inc(v_hi_3337_);
lean_dec(v___x_3335_);
v___x_3339_ = lean_box(0);
v_isShared_3340_ = v_isSharedCheck_3488_;
goto v_resetjp_3338_;
}
v_resetjp_3338_:
{
lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v_hi_3344_; lean_object* v___x_3346_; uint8_t v_isShared_3347_; uint8_t v_isSharedCheck_3486_; 
lean_inc_ref(v___y_3300_);
v___x_3341_ = l_G2Num_PilotS3c_SI_mul(v___x_3336_, v___y_3300_);
lean_dec_ref_known(v___x_3336_, 2);
lean_inc_ref(v___y_3322_);
v___x_3342_ = l_G2Num_PilotS3c_SI_div(v___x_3341_, v___y_3322_);
lean_inc_ref(v___y_3301_);
lean_inc_ref(v___x_3342_);
v___x_3343_ = l_G2Num_PilotS3c_SI_div(v___x_3342_, v___y_3301_);
v_hi_3344_ = lean_ctor_get(v___x_3343_, 1);
v_isSharedCheck_3486_ = !lean_is_exclusive(v___x_3343_);
if (v_isSharedCheck_3486_ == 0)
{
lean_object* v_unused_3487_; 
v_unused_3487_ = lean_ctor_get(v___x_3343_, 0);
lean_dec(v_unused_3487_);
v___x_3346_ = v___x_3343_;
v_isShared_3347_ = v_isSharedCheck_3486_;
goto v_resetjp_3345_;
}
else
{
lean_inc(v_hi_3344_);
lean_dec(v___x_3343_);
v___x_3346_ = lean_box(0);
v_isShared_3347_ = v_isSharedCheck_3486_;
goto v_resetjp_3345_;
}
v_resetjp_3345_:
{
lean_object* v___x_3349_; 
lean_inc_n(v___y_3303_, 2);
if (v_isShared_3347_ == 0)
{
lean_ctor_set(v___x_3346_, 1, v___y_3303_);
lean_ctor_set(v___x_3346_, 0, v___y_3303_);
v___x_3349_ = v___x_3346_;
goto v_reusejp_3348_;
}
else
{
lean_object* v_reuseFailAlloc_3485_; 
v_reuseFailAlloc_3485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3485_, 0, v___y_3303_);
lean_ctor_set(v_reuseFailAlloc_3485_, 1, v___y_3303_);
v___x_3349_ = v_reuseFailAlloc_3485_;
goto v_reusejp_3348_;
}
v_reusejp_3348_:
{
lean_object* v___x_3350_; lean_object* v___x_3352_; 
v___x_3350_ = lean_int_add(v___y_3303_, v___y_3325_);
lean_dec(v___y_3303_);
lean_inc(v___x_3350_);
if (v_isShared_3340_ == 0)
{
lean_ctor_set(v___x_3339_, 1, v___x_3350_);
lean_ctor_set(v___x_3339_, 0, v___x_3350_);
v___x_3352_ = v___x_3339_;
goto v_reusejp_3351_;
}
else
{
lean_object* v_reuseFailAlloc_3484_; 
v_reuseFailAlloc_3484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3484_, 0, v___x_3350_);
lean_ctor_set(v_reuseFailAlloc_3484_, 1, v___x_3350_);
v___x_3352_ = v_reuseFailAlloc_3484_;
goto v_reusejp_3351_;
}
v_reusejp_3351_:
{
lean_object* v___x_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v_hi_3356_; lean_object* v___x_3358_; uint8_t v_isShared_3359_; uint8_t v_isSharedCheck_3482_; 
v___x_3353_ = l_G2Num_PilotS3c_SI_mul(v___y_3329_, v___x_3352_);
lean_dec_ref(v___y_3329_);
lean_inc_ref_n(v___y_3301_, 2);
v___x_3354_ = l_G2Num_PilotS3c_SI_div(v___x_3353_, v___y_3301_);
v___x_3355_ = l_G2Num_PilotS3c_SI_div(v___x_3354_, v___y_3301_);
v_hi_3356_ = lean_ctor_get(v___x_3355_, 1);
v_isSharedCheck_3482_ = !lean_is_exclusive(v___x_3355_);
if (v_isSharedCheck_3482_ == 0)
{
lean_object* v_unused_3483_; 
v_unused_3483_ = lean_ctor_get(v___x_3355_, 0);
lean_dec(v_unused_3483_);
v___x_3358_ = v___x_3355_;
v_isShared_3359_ = v_isSharedCheck_3482_;
goto v_resetjp_3357_;
}
else
{
lean_inc(v_hi_3356_);
lean_dec(v___x_3355_);
v___x_3358_ = lean_box(0);
v_isShared_3359_ = v_isSharedCheck_3482_;
goto v_resetjp_3357_;
}
v_resetjp_3357_:
{
lean_object* v___x_3361_; 
lean_inc(v___y_3320_);
if (v_isShared_3359_ == 0)
{
lean_ctor_set(v___x_3358_, 1, v___y_3320_);
lean_ctor_set(v___x_3358_, 0, v___y_3320_);
v___x_3361_ = v___x_3358_;
goto v_reusejp_3360_;
}
else
{
lean_object* v_reuseFailAlloc_3481_; 
v_reuseFailAlloc_3481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3481_, 0, v___y_3320_);
lean_ctor_set(v_reuseFailAlloc_3481_, 1, v___y_3320_);
v___x_3361_ = v_reuseFailAlloc_3481_;
goto v_reusejp_3360_;
}
v_reusejp_3360_:
{
lean_object* v___x_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v_hi_3365_; lean_object* v___x_3366_; lean_object* v_lo_3367_; lean_object* v_hi_3368_; lean_object* v___x_3370_; uint8_t v_isShared_3371_; uint8_t v_isSharedCheck_3480_; 
lean_inc_ref(v___y_3300_);
v___x_3362_ = l_G2Num_PilotS3c_SI_mul(v___x_3361_, v___y_3300_);
lean_inc_ref_n(v___y_3301_, 2);
v___x_3363_ = l_G2Num_PilotS3c_SI_div(v___x_3362_, v___y_3301_);
v___x_3364_ = l_G2Num_PilotS3c_SI_div(v___x_3363_, v___y_3301_);
v_hi_3365_ = lean_ctor_get(v___x_3364_, 1);
lean_inc(v_hi_3365_);
lean_dec_ref(v___x_3364_);
lean_inc_ref(v___y_3322_);
v___x_3366_ = l_G2Num_PilotS3c_SI_smulN(v___y_3313_, v___y_3322_);
v_lo_3367_ = lean_ctor_get(v___x_3366_, 0);
v_hi_3368_ = lean_ctor_get(v___x_3366_, 1);
v_isSharedCheck_3480_ = !lean_is_exclusive(v___x_3366_);
if (v_isSharedCheck_3480_ == 0)
{
v___x_3370_ = v___x_3366_;
v_isShared_3371_ = v_isSharedCheck_3480_;
goto v_resetjp_3369_;
}
else
{
lean_inc(v_hi_3368_);
lean_inc(v_lo_3367_);
lean_dec(v___x_3366_);
v___x_3370_ = lean_box(0);
v_isShared_3371_ = v_isSharedCheck_3480_;
goto v_resetjp_3369_;
}
v_resetjp_3369_:
{
lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3377_; 
lean_inc_ref(v___x_3349_);
v___x_3372_ = l_G2Num_PilotS3c_SI_mul(v___x_3361_, v___x_3349_);
lean_dec_ref(v___x_3361_);
lean_inc_ref(v___y_3300_);
v___x_3373_ = l_G2Num_PilotS3c_SI_mul(v___x_3372_, v___y_3300_);
lean_dec_ref(v___x_3372_);
v___x_3374_ = lean_int_add(v_lo_3367_, v___y_3325_);
lean_dec(v_lo_3367_);
v___x_3375_ = lean_int_add(v_hi_3368_, v___y_3325_);
lean_dec(v_hi_3368_);
if (v_isShared_3371_ == 0)
{
lean_ctor_set(v___x_3370_, 1, v___x_3375_);
lean_ctor_set(v___x_3370_, 0, v___x_3374_);
v___x_3377_ = v___x_3370_;
goto v_reusejp_3376_;
}
else
{
lean_object* v_reuseFailAlloc_3479_; 
v_reuseFailAlloc_3479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3479_, 0, v___x_3374_);
lean_ctor_set(v_reuseFailAlloc_3479_, 1, v___x_3375_);
v___x_3377_ = v_reuseFailAlloc_3479_;
goto v_reusejp_3376_;
}
v_reusejp_3376_:
{
lean_object* v___x_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v_hi_3383_; lean_object* v___x_3385_; uint8_t v_isShared_3386_; uint8_t v_isSharedCheck_3477_; 
v___x_3378_ = l_G2Num_PilotS3c_SI_mul(v___x_3373_, v___x_3377_);
lean_dec_ref(v___x_3373_);
lean_inc_ref_n(v___y_3322_, 2);
v___x_3379_ = l_G2Num_PilotS3c_SI_div(v___x_3378_, v___y_3322_);
v___x_3380_ = l_G2Num_PilotS3c_SI_div(v___x_3379_, v___y_3322_);
lean_inc_ref_n(v___y_3301_, 2);
v___x_3381_ = l_G2Num_PilotS3c_SI_div(v___x_3380_, v___y_3301_);
v___x_3382_ = l_G2Num_PilotS3c_SI_div(v___x_3381_, v___y_3301_);
v_hi_3383_ = lean_ctor_get(v___x_3382_, 1);
v_isSharedCheck_3477_ = !lean_is_exclusive(v___x_3382_);
if (v_isSharedCheck_3477_ == 0)
{
lean_object* v_unused_3478_; 
v_unused_3478_ = lean_ctor_get(v___x_3382_, 0);
lean_dec(v_unused_3478_);
v___x_3385_ = v___x_3382_;
v_isShared_3386_ = v_isSharedCheck_3477_;
goto v_resetjp_3384_;
}
else
{
lean_inc(v_hi_3383_);
lean_dec(v___x_3382_);
v___x_3385_ = lean_box(0);
v_isShared_3386_ = v_isSharedCheck_3477_;
goto v_resetjp_3384_;
}
v_resetjp_3384_:
{
lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v_lo_3389_; lean_object* v_hi_3390_; lean_object* v___x_3392_; uint8_t v_isShared_3393_; uint8_t v_isSharedCheck_3476_; 
v___x_3387_ = l_G2Num_PilotS3c_SI_mul(v___x_3349_, v___y_3300_);
lean_dec_ref(v___x_3349_);
v___x_3388_ = l_G2Num_PilotS3c_SI_div(v___x_3387_, v___y_3322_);
v_lo_3389_ = lean_ctor_get(v___x_3388_, 0);
v_hi_3390_ = lean_ctor_get(v___x_3388_, 1);
v_isSharedCheck_3476_ = !lean_is_exclusive(v___x_3388_);
if (v_isSharedCheck_3476_ == 0)
{
v___x_3392_ = v___x_3388_;
v_isShared_3393_ = v_isSharedCheck_3476_;
goto v_resetjp_3391_;
}
else
{
lean_inc(v_hi_3390_);
lean_inc(v_lo_3389_);
lean_dec(v___x_3388_);
v___x_3392_ = lean_box(0);
v_isShared_3393_ = v_isSharedCheck_3476_;
goto v_resetjp_3391_;
}
v_resetjp_3391_:
{
lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3397_; 
v___x_3394_ = lean_int_add(v___y_3325_, v_lo_3389_);
lean_dec(v_lo_3389_);
v___x_3395_ = lean_int_add(v___y_3325_, v_hi_3390_);
lean_dec(v_hi_3390_);
lean_dec(v___y_3325_);
if (v_isShared_3393_ == 0)
{
lean_ctor_set(v___x_3392_, 1, v___x_3395_);
lean_ctor_set(v___x_3392_, 0, v___x_3394_);
v___x_3397_ = v___x_3392_;
goto v_reusejp_3396_;
}
else
{
lean_object* v_reuseFailAlloc_3475_; 
v_reuseFailAlloc_3475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3475_, 0, v___x_3394_);
lean_ctor_set(v_reuseFailAlloc_3475_, 1, v___x_3395_);
v___x_3397_ = v_reuseFailAlloc_3475_;
goto v_reusejp_3396_;
}
v_reusejp_3396_:
{
lean_object* v___x_3398_; lean_object* v_hi_3399_; lean_object* v___x_3401_; uint8_t v_isShared_3402_; uint8_t v_isSharedCheck_3473_; 
lean_inc_ref(v___y_3301_);
v___x_3398_ = l_G2Num_PilotS3c_SI_div(v___x_3397_, v___y_3301_);
v_hi_3399_ = lean_ctor_get(v___x_3398_, 1);
v_isSharedCheck_3473_ = !lean_is_exclusive(v___x_3398_);
if (v_isSharedCheck_3473_ == 0)
{
lean_object* v_unused_3474_; 
v_unused_3474_ = lean_ctor_get(v___x_3398_, 0);
lean_dec(v_unused_3474_);
v___x_3401_ = v___x_3398_;
v_isShared_3402_ = v_isSharedCheck_3473_;
goto v_resetjp_3400_;
}
else
{
lean_inc(v_hi_3399_);
lean_dec(v___x_3398_);
v___x_3401_ = lean_box(0);
v_isShared_3402_ = v_isSharedCheck_3473_;
goto v_resetjp_3400_;
}
v_resetjp_3400_:
{
lean_object* v_lo_3403_; lean_object* v_hi_3404_; lean_object* v___x_3406_; uint8_t v_isShared_3407_; uint8_t v_isSharedCheck_3472_; 
v_lo_3403_ = lean_ctor_get(v___x_3342_, 0);
v_hi_3404_ = lean_ctor_get(v___x_3342_, 1);
v_isSharedCheck_3472_ = !lean_is_exclusive(v___x_3342_);
if (v_isSharedCheck_3472_ == 0)
{
v___x_3406_ = v___x_3342_;
v_isShared_3407_ = v_isSharedCheck_3472_;
goto v_resetjp_3405_;
}
else
{
lean_inc(v_hi_3404_);
lean_inc(v_lo_3403_);
lean_dec(v___x_3342_);
v___x_3406_ = lean_box(0);
v_isShared_3407_ = v_isSharedCheck_3472_;
goto v_resetjp_3405_;
}
v_resetjp_3405_:
{
lean_object* v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3411_; 
v___x_3408_ = lean_int_add(v___y_3299_, v_lo_3403_);
lean_dec(v_lo_3403_);
v___x_3409_ = lean_int_add(v___y_3299_, v_hi_3404_);
lean_dec(v_hi_3404_);
lean_dec(v___y_3299_);
if (v_isShared_3407_ == 0)
{
lean_ctor_set(v___x_3406_, 1, v___x_3409_);
lean_ctor_set(v___x_3406_, 0, v___x_3408_);
v___x_3411_ = v___x_3406_;
goto v_reusejp_3410_;
}
else
{
lean_object* v_reuseFailAlloc_3471_; 
v_reuseFailAlloc_3471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3471_, 0, v___x_3408_);
lean_ctor_set(v_reuseFailAlloc_3471_, 1, v___x_3409_);
v___x_3411_ = v_reuseFailAlloc_3471_;
goto v_reusejp_3410_;
}
v_reusejp_3410_:
{
lean_object* v___x_3412_; lean_object* v_hi_3413_; lean_object* v___x_3415_; uint8_t v_isShared_3416_; uint8_t v_isSharedCheck_3469_; 
v___x_3412_ = l_G2Num_PilotS3c_SI_div(v___x_3411_, v___y_3301_);
v_hi_3413_ = lean_ctor_get(v___x_3412_, 1);
v_isSharedCheck_3469_ = !lean_is_exclusive(v___x_3412_);
if (v_isSharedCheck_3469_ == 0)
{
lean_object* v_unused_3470_; 
v_unused_3470_ = lean_ctor_get(v___x_3412_, 0);
lean_dec(v_unused_3470_);
v___x_3415_ = v___x_3412_;
v_isShared_3416_ = v_isSharedCheck_3469_;
goto v_resetjp_3414_;
}
else
{
lean_inc(v_hi_3413_);
lean_dec(v___x_3412_);
v___x_3415_ = lean_box(0);
v_isShared_3416_ = v_isSharedCheck_3469_;
goto v_resetjp_3414_;
}
v_resetjp_3414_:
{
lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3420_; 
v___x_3417_ = lean_int_add(v___y_3330_, v___y_3328_);
v___x_3418_ = lean_int_add(v___y_3318_, v___y_3328_);
if (v_isShared_3416_ == 0)
{
lean_ctor_set(v___x_3415_, 1, v___x_3418_);
lean_ctor_set(v___x_3415_, 0, v___x_3417_);
v___x_3420_ = v___x_3415_;
goto v_reusejp_3419_;
}
else
{
lean_object* v_reuseFailAlloc_3468_; 
v_reuseFailAlloc_3468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3468_, 0, v___x_3417_);
lean_ctor_set(v_reuseFailAlloc_3468_, 1, v___x_3418_);
v___x_3420_ = v_reuseFailAlloc_3468_;
goto v_reusejp_3419_;
}
v_reusejp_3419_:
{
lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3426_; 
v___x_3421_ = l_G2Num_PilotS3c_SI_smulN(v___y_3313_, v___x_3420_);
lean_dec(v___y_3313_);
lean_inc(v___y_3319_);
v___x_3422_ = l_G2Num_CertSJ3Y_r21PS(v_a_3290_, v___y_3319_);
v___x_3423_ = l_G2Num_CertSJ3Y_r21PS(v_a_3290_, v___y_3326_);
v___x_3424_ = lean_int_add(v___x_3422_, v___x_3423_);
lean_dec(v___x_3423_);
lean_inc(v___x_3424_);
if (v_isShared_3402_ == 0)
{
lean_ctor_set(v___x_3401_, 1, v___x_3424_);
lean_ctor_set(v___x_3401_, 0, v___x_3424_);
v___x_3426_ = v___x_3401_;
goto v_reusejp_3425_;
}
else
{
lean_object* v_reuseFailAlloc_3467_; 
v_reuseFailAlloc_3467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3467_, 0, v___x_3424_);
lean_ctor_set(v_reuseFailAlloc_3467_, 1, v___x_3424_);
v___x_3426_ = v_reuseFailAlloc_3467_;
goto v_reusejp_3425_;
}
v_reusejp_3425_:
{
lean_object* v___x_3427_; lean_object* v___x_3428_; lean_object* v___x_3430_; 
v___x_3427_ = l_G2Num_PilotS3c_SI_mul(v___x_3421_, v___x_3426_);
lean_inc_ref(v___y_3302_);
v___x_3428_ = l_G2Num_PilotS3c_SI_mul(v___x_3427_, v___y_3302_);
lean_dec_ref(v___x_3427_);
lean_inc_n(v___y_3315_, 2);
if (v_isShared_3386_ == 0)
{
lean_ctor_set(v___x_3385_, 1, v___y_3315_);
lean_ctor_set(v___x_3385_, 0, v___y_3315_);
v___x_3430_ = v___x_3385_;
goto v_reusejp_3429_;
}
else
{
lean_object* v_reuseFailAlloc_3466_; 
v_reuseFailAlloc_3466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3466_, 0, v___y_3315_);
lean_ctor_set(v_reuseFailAlloc_3466_, 1, v___y_3315_);
v___x_3430_ = v_reuseFailAlloc_3466_;
goto v_reusejp_3429_;
}
v_reusejp_3429_:
{
lean_object* v___x_3431_; lean_object* v_hi_3432_; lean_object* v___x_3434_; uint8_t v_isShared_3435_; uint8_t v_isSharedCheck_3464_; 
lean_inc_ref(v___x_3430_);
v___x_3431_ = l_G2Num_PilotS3c_SI_div(v___x_3428_, v___x_3430_);
v_hi_3432_ = lean_ctor_get(v___x_3431_, 1);
v_isSharedCheck_3464_ = !lean_is_exclusive(v___x_3431_);
if (v_isSharedCheck_3464_ == 0)
{
lean_object* v_unused_3465_; 
v_unused_3465_ = lean_ctor_get(v___x_3431_, 0);
lean_dec(v_unused_3465_);
v___x_3434_ = v___x_3431_;
v_isShared_3435_ = v_isSharedCheck_3464_;
goto v_resetjp_3433_;
}
else
{
lean_inc(v_hi_3432_);
lean_dec(v___x_3431_);
v___x_3434_ = lean_box(0);
v_isShared_3435_ = v_isSharedCheck_3464_;
goto v_resetjp_3433_;
}
v_resetjp_3433_:
{
lean_object* v___x_3436_; lean_object* v___x_3437_; lean_object* v___x_3439_; 
lean_inc(v_II_3297_);
v___x_3436_ = l_G2Num_CertSJ3Y_r21PS(v_a_3290_, v_II_3297_);
v___x_3437_ = lean_int_add(v___x_3436_, v___x_3422_);
lean_dec(v___x_3422_);
lean_dec(v___x_3436_);
lean_inc(v___x_3437_);
if (v_isShared_3435_ == 0)
{
lean_ctor_set(v___x_3434_, 1, v___x_3437_);
lean_ctor_set(v___x_3434_, 0, v___x_3437_);
v___x_3439_ = v___x_3434_;
goto v_reusejp_3438_;
}
else
{
lean_object* v_reuseFailAlloc_3463_; 
v_reuseFailAlloc_3463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3463_, 0, v___x_3437_);
lean_ctor_set(v_reuseFailAlloc_3463_, 1, v___x_3437_);
v___x_3439_ = v_reuseFailAlloc_3463_;
goto v_reusejp_3438_;
}
v_reusejp_3438_:
{
lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v_hi_3443_; lean_object* v___x_3445_; uint8_t v_isShared_3446_; uint8_t v_isSharedCheck_3461_; 
v___x_3440_ = l_G2Num_PilotS3c_SI_mul(v___x_3421_, v___x_3439_);
lean_dec_ref(v___x_3421_);
v___x_3441_ = l_G2Num_PilotS3c_SI_mul(v___x_3440_, v___y_3302_);
lean_dec_ref(v___x_3440_);
v___x_3442_ = l_G2Num_PilotS3c_SI_div(v___x_3441_, v___x_3430_);
v_hi_3443_ = lean_ctor_get(v___x_3442_, 1);
v_isSharedCheck_3461_ = !lean_is_exclusive(v___x_3442_);
if (v_isSharedCheck_3461_ == 0)
{
lean_object* v_unused_3462_; 
v_unused_3462_ = lean_ctor_get(v___x_3442_, 0);
lean_dec(v_unused_3462_);
v___x_3445_ = v___x_3442_;
v_isShared_3446_ = v_isSharedCheck_3461_;
goto v_resetjp_3444_;
}
else
{
lean_inc(v_hi_3443_);
lean_dec(v___x_3442_);
v___x_3445_ = lean_box(0);
v_isShared_3446_ = v_isSharedCheck_3461_;
goto v_resetjp_3444_;
}
v_resetjp_3444_:
{
lean_object* v___x_3447_; lean_object* v___x_3448_; lean_object* v___x_3449_; lean_object* v___x_3450_; lean_object* v___x_3452_; 
v___x_3447_ = lean_int_add(v_hi_3337_, v_hi_3344_);
lean_dec(v_hi_3344_);
lean_dec(v_hi_3337_);
v___x_3448_ = lean_int_add(v___x_3447_, v_hi_3356_);
lean_dec(v_hi_3356_);
lean_dec(v___x_3447_);
v___x_3449_ = lean_int_add(v___x_3448_, v_hi_3365_);
lean_dec(v_hi_3365_);
lean_dec(v___x_3448_);
v___x_3450_ = lean_int_add(v___x_3449_, v_hi_3383_);
lean_dec(v_hi_3383_);
lean_dec(v___x_3449_);
if (v_isShared_3446_ == 0)
{
lean_ctor_set(v___x_3445_, 1, v_hi_3413_);
lean_ctor_set(v___x_3445_, 0, v_hi_3399_);
v___x_3452_ = v___x_3445_;
goto v_reusejp_3451_;
}
else
{
lean_object* v_reuseFailAlloc_3460_; 
v_reuseFailAlloc_3460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3460_, 0, v_hi_3399_);
lean_ctor_set(v_reuseFailAlloc_3460_, 1, v_hi_3413_);
v___x_3452_ = v_reuseFailAlloc_3460_;
goto v_reusejp_3451_;
}
v_reusejp_3451_:
{
lean_object* v___x_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___x_3457_; lean_object* v___x_3458_; lean_object* v___x_3459_; 
lean_inc_n(v___y_3315_, 2);
lean_inc_n(v___y_3328_, 2);
v___x_3453_ = l_G2Num_CertSJ3Y_geoG(v_a_3290_, v___y_3328_, v___y_3315_, v___y_3314_, v___y_3319_);
v___x_3454_ = lean_int_add(v___y_3332_, v___x_3453_);
lean_dec(v___x_3453_);
v___x_3455_ = lean_int_add(v___x_3454_, v___y_3323_);
lean_dec(v___x_3454_);
v___x_3456_ = l_G2Num_CertSJ3Y_geoG(v_a_3290_, v___y_3328_, v___y_3315_, v___y_3314_, v_II_3297_);
v___x_3457_ = lean_int_add(v___y_3332_, v___x_3456_);
lean_dec(v___x_3456_);
lean_dec(v___y_3332_);
v___x_3458_ = lean_int_add(v___x_3457_, v___y_3323_);
lean_dec(v___y_3323_);
lean_dec(v___x_3457_);
v___x_3459_ = lean_alloc_ctor(0, 25, 0);
lean_ctor_set(v___x_3459_, 0, v___y_3308_);
lean_ctor_set(v___x_3459_, 1, v___y_3311_);
lean_ctor_set(v___x_3459_, 2, v___y_3333_);
lean_ctor_set(v___x_3459_, 3, v___y_3307_);
lean_ctor_set(v___x_3459_, 4, v___y_3312_);
lean_ctor_set(v___x_3459_, 5, v___y_3317_);
lean_ctor_set(v___x_3459_, 6, v___y_3327_);
lean_ctor_set(v___x_3459_, 7, v___y_3331_);
lean_ctor_set(v___x_3459_, 8, v___y_3328_);
lean_ctor_set(v___x_3459_, 9, v___y_3305_);
lean_ctor_set(v___x_3459_, 10, v___y_3315_);
lean_ctor_set(v___x_3459_, 11, v___y_3314_);
lean_ctor_set(v___x_3459_, 12, v___y_3309_);
lean_ctor_set(v___x_3459_, 13, v___y_3310_);
lean_ctor_set(v___x_3459_, 14, v___y_3304_);
lean_ctor_set(v___x_3459_, 15, v___y_3334_);
lean_ctor_set(v___x_3459_, 16, v___y_3324_);
lean_ctor_set(v___x_3459_, 17, v___y_3321_);
lean_ctor_set(v___x_3459_, 18, v___y_3316_);
lean_ctor_set(v___x_3459_, 19, v___x_3450_);
lean_ctor_set(v___x_3459_, 20, v___x_3452_);
lean_ctor_set(v___x_3459_, 21, v_hi_3432_);
lean_ctor_set(v___x_3459_, 22, v_hi_3443_);
lean_ctor_set(v___x_3459_, 23, v___x_3455_);
lean_ctor_set(v___x_3459_, 24, v___x_3458_);
return v___x_3459_;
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
v___jp_3500_:
{
lean_object* v___x_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; lean_object* v_dAl_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v_lo_3546_; lean_object* v___x_3548_; uint8_t v_isShared_3549_; uint8_t v_isSharedCheck_3599_; 
v___x_3528_ = lean_int_mul(v___y_3519_, v___y_3510_);
v___x_3529_ = lean_int_neg(v___x_3528_);
lean_dec(v___x_3528_);
v___x_3530_ = lean_int_ediv(v___x_3529_, v___y_3524_);
lean_dec(v___x_3529_);
v___x_3531_ = lean_int_neg(v___x_3530_);
lean_dec(v___x_3530_);
v___x_3532_ = lean_int_add(v___y_3523_, v___x_3531_);
v___x_3533_ = lean_int_add(v___y_3517_, v___x_3531_);
lean_dec(v___x_3531_);
v_dAl_3534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_dAl_3534_, 0, v___x_3532_);
lean_ctor_set(v_dAl_3534_, 1, v___x_3533_);
v___x_3535_ = lean_int_mul(v___y_3519_, v_lhi0_3499_);
v___x_3536_ = lean_int_neg(v___x_3535_);
lean_dec(v___x_3535_);
v___x_3537_ = lean_int_ediv(v___x_3536_, v___y_3524_);
lean_dec(v___x_3536_);
v___x_3538_ = lean_int_neg(v___x_3537_);
lean_dec(v___x_3537_);
v___x_3539_ = lean_int_mul(v___x_3538_, v___y_3510_);
lean_dec(v___y_3510_);
lean_dec(v___x_3538_);
v___x_3540_ = lean_int_neg(v___x_3539_);
lean_dec(v___x_3539_);
v___x_3541_ = lean_int_ediv(v___x_3540_, v___y_3524_);
lean_dec(v___x_3540_);
v___x_3542_ = lean_int_neg(v___x_3541_);
lean_dec(v___x_3541_);
v___x_3543_ = lean_int_sub(v___y_3527_, v___x_3542_);
lean_dec(v___x_3542_);
lean_dec(v___y_3527_);
lean_inc(v___x_3543_);
v___x_3544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3544_, 0, v___x_3543_);
lean_ctor_set(v___x_3544_, 1, v___x_3543_);
lean_inc_ref(v_dAl_3534_);
v___x_3545_ = l_G2Num_PilotS3c_SI_div(v___x_3544_, v_dAl_3534_);
v_lo_3546_ = lean_ctor_get(v___x_3545_, 0);
v_isSharedCheck_3599_ = !lean_is_exclusive(v___x_3545_);
if (v_isSharedCheck_3599_ == 0)
{
lean_object* v_unused_3600_; 
v_unused_3600_ = lean_ctor_get(v___x_3545_, 1);
lean_dec(v_unused_3600_);
v___x_3548_ = v___x_3545_;
v_isShared_3549_ = v_isSharedCheck_3599_;
goto v_resetjp_3547_;
}
else
{
lean_inc(v_lo_3546_);
lean_dec(v___x_3545_);
v___x_3548_ = lean_box(0);
v_isShared_3549_ = v_isSharedCheck_3599_;
goto v_resetjp_3547_;
}
v_resetjp_3547_:
{
lean_object* v___x_3550_; lean_object* v___x_3551_; lean_object* v___x_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; lean_object* v___x_3556_; lean_object* v___x_3557_; lean_object* v_d1_3558_; lean_object* v___x_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v_dE_3566_; lean_object* v_am_3567_; lean_object* v___x_3568_; lean_object* v___x_3569_; lean_object* v___x_3570_; lean_object* v___x_3571_; lean_object* v_L1n_3572_; lean_object* v___x_3573_; lean_object* v___x_3574_; lean_object* v___x_3575_; lean_object* v___x_3576_; lean_object* v_LEn_3577_; lean_object* v___x_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; lean_object* v_eabs_3581_; lean_object* v_Ai_3583_; 
v___x_3550_ = lean_int_mul(v_lhi0_3499_, v___y_3516_);
v___x_3551_ = lean_int_neg(v___x_3550_);
lean_dec(v___x_3550_);
v___x_3552_ = lean_int_ediv(v___x_3551_, v___y_3524_);
lean_dec(v___x_3551_);
v___x_3553_ = lean_int_neg(v___x_3552_);
lean_dec(v___x_3552_);
v___x_3554_ = lean_int_mul(v___y_3502_, v___y_3512_);
lean_dec(v___y_3502_);
v___x_3555_ = lean_int_neg(v___x_3554_);
lean_dec(v___x_3554_);
v___x_3556_ = lean_int_ediv(v___x_3555_, v___y_3524_);
lean_dec(v___x_3555_);
v___x_3557_ = lean_int_neg(v___x_3556_);
lean_dec(v___x_3556_);
v_d1_3558_ = lean_int_add(v___x_3553_, v___x_3557_);
lean_dec(v___x_3557_);
v___x_3559_ = lean_nat_to_int(v___y_3515_);
v___x_3560_ = lean_int_mul(v___x_3559_, v_cQs_3493_);
lean_dec(v_cQs_3493_);
v___x_3561_ = lean_int_add(v_dTXs_3492_, v___x_3560_);
lean_dec(v___x_3560_);
v___x_3562_ = lean_int_mul(v___x_3561_, v___y_3512_);
lean_dec(v___x_3561_);
v___x_3563_ = lean_int_neg(v___x_3562_);
lean_dec(v___x_3562_);
v___x_3564_ = lean_int_ediv(v___x_3563_, v___y_3524_);
lean_dec(v___x_3563_);
v___x_3565_ = lean_int_neg(v___x_3564_);
lean_dec(v___x_3564_);
v_dE_3566_ = lean_int_add(v___x_3553_, v___x_3565_);
lean_dec(v___x_3565_);
lean_dec(v___x_3553_);
v_am_3567_ = lean_int_sub(v_lo_3546_, v_d1_3558_);
v___x_3568_ = lean_int_add(v_lhi0_3499_, v_epsVs_3491_);
lean_dec(v_epsVs_3491_);
v___x_3569_ = lean_int_mul(v___x_3568_, v___y_3512_);
lean_dec(v___x_3568_);
v___x_3570_ = lean_int_neg(v___x_3569_);
lean_dec(v___x_3569_);
v___x_3571_ = lean_int_ediv(v___x_3570_, v___y_3524_);
lean_dec(v___x_3570_);
v_L1n_3572_ = lean_int_neg(v___x_3571_);
lean_dec(v___x_3571_);
v___x_3573_ = lean_int_add(v_lhi0_3499_, v_dTXs_3492_);
lean_dec(v_dTXs_3492_);
lean_dec(v_lhi0_3499_);
v___x_3574_ = lean_int_mul(v___x_3573_, v___y_3512_);
lean_dec(v___x_3573_);
v___x_3575_ = lean_int_neg(v___x_3574_);
lean_dec(v___x_3574_);
v___x_3576_ = lean_int_ediv(v___x_3575_, v___y_3524_);
lean_dec(v___x_3575_);
v_LEn_3577_ = lean_int_neg(v___x_3576_);
lean_dec(v___x_3576_);
v___x_3578_ = lean_int_mul(v___y_3509_, v___y_3512_);
v___x_3579_ = lean_int_neg(v___x_3578_);
lean_dec(v___x_3578_);
v___x_3580_ = lean_int_ediv(v___x_3579_, v___y_3524_);
lean_dec(v___x_3579_);
v_eabs_3581_ = lean_int_neg(v___x_3580_);
lean_dec(v___x_3580_);
lean_inc_n(v_lo_3546_, 2);
if (v_isShared_3549_ == 0)
{
lean_ctor_set(v___x_3548_, 1, v_lo_3546_);
v_Ai_3583_ = v___x_3548_;
goto v_reusejp_3582_;
}
else
{
lean_object* v_reuseFailAlloc_3598_; 
v_reuseFailAlloc_3598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3598_, 0, v_lo_3546_);
lean_ctor_set(v_reuseFailAlloc_3598_, 1, v_lo_3546_);
v_Ai_3583_ = v_reuseFailAlloc_3598_;
goto v_reusejp_3582_;
}
v_reusejp_3582_:
{
lean_object* v_Mi_3584_; lean_object* v_D1_3585_; lean_object* v_DE_3586_; lean_object* v___x_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; lean_object* v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; uint8_t v___x_3597_; 
lean_inc_n(v_am_3567_, 2);
v_Mi_3584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_Mi_3584_, 0, v_am_3567_);
lean_ctor_set(v_Mi_3584_, 1, v_am_3567_);
lean_inc_n(v_d1_3558_, 2);
v_D1_3585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_D1_3585_, 0, v_d1_3558_);
lean_ctor_set(v_D1_3585_, 1, v_d1_3558_);
lean_inc_n(v_dE_3566_, 2);
v_DE_3586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_DE_3586_, 0, v_dE_3566_);
lean_ctor_set(v_DE_3586_, 1, v_dE_3566_);
v___x_3587_ = lean_int_mul(v___y_3516_, v___y_3508_);
v___x_3588_ = lean_int_neg(v___x_3587_);
lean_dec(v___x_3587_);
v___x_3589_ = lean_int_ediv(v___x_3588_, v___y_3524_);
lean_dec(v___x_3588_);
v___x_3590_ = lean_int_neg(v___x_3589_);
lean_dec(v___x_3589_);
v___x_3591_ = lean_int_add(v___y_3506_, v___y_3516_);
lean_dec(v___y_3506_);
v___x_3592_ = lean_int_add(v___x_3591_, v___y_3512_);
lean_dec(v___x_3591_);
v___x_3593_ = lean_int_mul(v___x_3590_, v___x_3592_);
lean_dec(v___x_3592_);
lean_dec(v___x_3590_);
v___x_3594_ = lean_int_neg(v___x_3593_);
lean_dec(v___x_3593_);
v___x_3595_ = lean_int_ediv(v___x_3594_, v___y_3524_);
lean_dec(v___x_3594_);
v___x_3596_ = lean_int_neg(v___x_3595_);
lean_dec(v___x_3595_);
v___x_3597_ = lean_int_dec_le(v___y_3504_, v___x_3596_);
if (v___x_3597_ == 0)
{
v___y_3299_ = v_dE_3566_;
v___y_3300_ = v_D1_3585_;
v___y_3301_ = v_Mi_3584_;
v___y_3302_ = v___y_3501_;
v___y_3303_ = v_L1n_3572_;
v___y_3304_ = v___y_3504_;
v___y_3305_ = v___y_3503_;
v___y_3306_ = v_LEn_3577_;
v___y_3307_ = v___y_3505_;
v___y_3308_ = v___y_3507_;
v___y_3309_ = v___y_3508_;
v___y_3310_ = v___y_3509_;
v___y_3311_ = v___y_3511_;
v___y_3312_ = v___y_3512_;
v___y_3313_ = v___x_3559_;
v___y_3314_ = v___y_3513_;
v___y_3315_ = v___y_3514_;
v___y_3316_ = v_am_3567_;
v___y_3317_ = v___y_3516_;
v___y_3318_ = v___y_3517_;
v___y_3319_ = v___y_3518_;
v___y_3320_ = v_eabs_3581_;
v___y_3321_ = v_lo_3546_;
v___y_3322_ = v_Ai_3583_;
v___y_3323_ = v___y_3519_;
v___y_3324_ = v_dAl_3534_;
v___y_3325_ = v_d1_3558_;
v___y_3326_ = v___y_3520_;
v___y_3327_ = v___y_3521_;
v___y_3328_ = v___y_3522_;
v___y_3329_ = v_DE_3586_;
v___y_3330_ = v___y_3523_;
v___y_3331_ = v___y_3525_;
v___y_3332_ = v___y_3524_;
v___y_3333_ = v___y_3526_;
v___y_3334_ = v___x_3596_;
goto v___jp_3298_;
}
else
{
lean_dec(v___x_3596_);
lean_inc(v___y_3504_);
v___y_3299_ = v_dE_3566_;
v___y_3300_ = v_D1_3585_;
v___y_3301_ = v_Mi_3584_;
v___y_3302_ = v___y_3501_;
v___y_3303_ = v_L1n_3572_;
v___y_3304_ = v___y_3504_;
v___y_3305_ = v___y_3503_;
v___y_3306_ = v_LEn_3577_;
v___y_3307_ = v___y_3505_;
v___y_3308_ = v___y_3507_;
v___y_3309_ = v___y_3508_;
v___y_3310_ = v___y_3509_;
v___y_3311_ = v___y_3511_;
v___y_3312_ = v___y_3512_;
v___y_3313_ = v___x_3559_;
v___y_3314_ = v___y_3513_;
v___y_3315_ = v___y_3514_;
v___y_3316_ = v_am_3567_;
v___y_3317_ = v___y_3516_;
v___y_3318_ = v___y_3517_;
v___y_3319_ = v___y_3518_;
v___y_3320_ = v_eabs_3581_;
v___y_3321_ = v_lo_3546_;
v___y_3322_ = v_Ai_3583_;
v___y_3323_ = v___y_3519_;
v___y_3324_ = v_dAl_3534_;
v___y_3325_ = v_d1_3558_;
v___y_3326_ = v___y_3520_;
v___y_3327_ = v___y_3521_;
v___y_3328_ = v___y_3522_;
v___y_3329_ = v_DE_3586_;
v___y_3330_ = v___y_3523_;
v___y_3331_ = v___y_3525_;
v___y_3332_ = v___y_3524_;
v___y_3333_ = v___y_3526_;
v___y_3334_ = v___y_3504_;
goto v___jp_3298_;
}
}
}
}
v___jp_3603_:
{
lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v_hi_3635_; lean_object* v___x_3637_; uint8_t v_isShared_3638_; uint8_t v_isSharedCheck_3731_; 
lean_inc(v___y_3632_);
v___x_3633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3633_, 0, v___y_3632_);
lean_ctor_set(v___x_3633_, 1, v___y_3632_);
lean_inc(v___y_3604_);
v___x_3634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3634_, 0, v___y_3604_);
lean_ctor_set(v___x_3634_, 1, v___y_3604_);
v_hi_3635_ = lean_ctor_get(v___y_3614_, 1);
v_isSharedCheck_3731_ = !lean_is_exclusive(v___y_3614_);
if (v_isSharedCheck_3731_ == 0)
{
lean_object* v_unused_3732_; 
v_unused_3732_ = lean_ctor_get(v___y_3614_, 0);
lean_dec(v_unused_3732_);
v___x_3637_ = v___y_3614_;
v_isShared_3638_ = v_isSharedCheck_3731_;
goto v_resetjp_3636_;
}
else
{
lean_inc(v_hi_3635_);
lean_dec(v___y_3614_);
v___x_3637_ = lean_box(0);
v_isShared_3638_ = v_isSharedCheck_3731_;
goto v_resetjp_3636_;
}
v_resetjp_3636_:
{
lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v_hi_3641_; lean_object* v___x_3643_; uint8_t v_isShared_3644_; uint8_t v_isSharedCheck_3729_; 
v___x_3639_ = l_G2Num_PilotS3c_SI_mul(v___x_3633_, v___x_3634_);
lean_dec_ref_known(v___x_3633_, 2);
v___x_3640_ = l_G2Num_PilotS3c_SI_div(v___x_3639_, v___y_3606_);
v_hi_3641_ = lean_ctor_get(v___x_3640_, 1);
v_isSharedCheck_3729_ = !lean_is_exclusive(v___x_3640_);
if (v_isSharedCheck_3729_ == 0)
{
lean_object* v_unused_3730_; 
v_unused_3730_ = lean_ctor_get(v___x_3640_, 0);
lean_dec(v_unused_3730_);
v___x_3643_ = v___x_3640_;
v_isShared_3644_ = v_isSharedCheck_3729_;
goto v_resetjp_3642_;
}
else
{
lean_inc(v_hi_3641_);
lean_dec(v___x_3640_);
v___x_3643_ = lean_box(0);
v_isShared_3644_ = v_isSharedCheck_3729_;
goto v_resetjp_3642_;
}
v_resetjp_3642_:
{
lean_object* v___x_3646_; 
lean_inc_n(v___y_3607_, 2);
if (v_isShared_3644_ == 0)
{
lean_ctor_set(v___x_3643_, 1, v___y_3607_);
lean_ctor_set(v___x_3643_, 0, v___y_3607_);
v___x_3646_ = v___x_3643_;
goto v_reusejp_3645_;
}
else
{
lean_object* v_reuseFailAlloc_3728_; 
v_reuseFailAlloc_3728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3728_, 0, v___y_3607_);
lean_ctor_set(v_reuseFailAlloc_3728_, 1, v___y_3607_);
v___x_3646_ = v_reuseFailAlloc_3728_;
goto v_reusejp_3645_;
}
v_reusejp_3645_:
{
lean_object* v___x_3647_; lean_object* v___x_3648_; lean_object* v_lo_3649_; lean_object* v_hi_3650_; lean_object* v___x_3652_; uint8_t v_isShared_3653_; uint8_t v_isSharedCheck_3727_; 
v___x_3647_ = l_G2Num_PilotS3c_SI_mul(v___x_3646_, v___y_3631_);
lean_dec_ref(v___x_3646_);
v___x_3648_ = l_G2Num_PilotS3c_SI_mul(v___x_3647_, v___y_3605_);
lean_dec_ref(v___x_3647_);
v_lo_3649_ = lean_ctor_get(v___x_3648_, 0);
v_hi_3650_ = lean_ctor_get(v___x_3648_, 1);
v_isSharedCheck_3727_ = !lean_is_exclusive(v___x_3648_);
if (v_isSharedCheck_3727_ == 0)
{
v___x_3652_ = v___x_3648_;
v_isShared_3653_ = v_isSharedCheck_3727_;
goto v_resetjp_3651_;
}
else
{
lean_inc(v_hi_3650_);
lean_inc(v_lo_3649_);
lean_dec(v___x_3648_);
v___x_3652_ = lean_box(0);
v_isShared_3653_ = v_isSharedCheck_3727_;
goto v_resetjp_3651_;
}
v_resetjp_3651_:
{
lean_object* v_RdLraw_3654_; lean_object* v___x_3655_; lean_object* v___x_3656_; lean_object* v___x_3658_; 
v_RdLraw_3654_ = lean_int_add(v_hi_3635_, v_hi_3641_);
lean_dec(v_hi_3641_);
lean_dec(v_hi_3635_);
v___x_3655_ = lean_int_add(v_RdLraw_3654_, v_lo_3649_);
lean_dec(v_lo_3649_);
v___x_3656_ = lean_int_add(v_RdLraw_3654_, v_hi_3650_);
lean_dec(v_hi_3650_);
lean_dec(v_RdLraw_3654_);
if (v_isShared_3653_ == 0)
{
lean_ctor_set(v___x_3652_, 1, v___x_3656_);
lean_ctor_set(v___x_3652_, 0, v___x_3655_);
v___x_3658_ = v___x_3652_;
goto v_reusejp_3657_;
}
else
{
lean_object* v_reuseFailAlloc_3726_; 
v_reuseFailAlloc_3726_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3726_, 0, v___x_3655_);
lean_ctor_set(v_reuseFailAlloc_3726_, 1, v___x_3656_);
v___x_3658_ = v_reuseFailAlloc_3726_;
goto v_reusejp_3657_;
}
v_reusejp_3657_:
{
lean_object* v___x_3659_; lean_object* v_hi_3660_; lean_object* v___x_3662_; uint8_t v_isShared_3663_; uint8_t v_isSharedCheck_3724_; 
v___x_3659_ = l_G2Num_PilotS3c_SI_div(v___x_3658_, v___y_3625_);
v_hi_3660_ = lean_ctor_get(v___x_3659_, 1);
v_isSharedCheck_3724_ = !lean_is_exclusive(v___x_3659_);
if (v_isSharedCheck_3724_ == 0)
{
lean_object* v_unused_3725_; 
v_unused_3725_ = lean_ctor_get(v___x_3659_, 0);
lean_dec(v_unused_3725_);
v___x_3662_ = v___x_3659_;
v_isShared_3663_ = v_isSharedCheck_3724_;
goto v_resetjp_3661_;
}
else
{
lean_inc(v_hi_3660_);
lean_dec(v___x_3659_);
v___x_3662_ = lean_box(0);
v_isShared_3663_ = v_isSharedCheck_3724_;
goto v_resetjp_3661_;
}
v_resetjp_3661_:
{
lean_object* v_eps0f_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v___x_3668_; 
v_eps0f_3664_ = lean_int_add(v___y_3612_, v___y_3621_);
v___x_3665_ = lean_int_sub(v___y_3628_, v___y_3611_);
v___x_3666_ = lean_int_sub(v___y_3620_, v___y_3611_);
lean_inc_n(v_eps0f_3664_, 2);
if (v_isShared_3663_ == 0)
{
lean_ctor_set(v___x_3662_, 1, v_eps0f_3664_);
lean_ctor_set(v___x_3662_, 0, v_eps0f_3664_);
v___x_3668_ = v___x_3662_;
goto v_reusejp_3667_;
}
else
{
lean_object* v_reuseFailAlloc_3723_; 
v_reuseFailAlloc_3723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3723_, 0, v_eps0f_3664_);
lean_ctor_set(v_reuseFailAlloc_3723_, 1, v_eps0f_3664_);
v___x_3668_ = v_reuseFailAlloc_3723_;
goto v_reusejp_3667_;
}
v_reusejp_3667_:
{
lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v_ve_3672_; 
v___x_3669_ = lean_int_sub(v___x_3665_, v_eps0f_3664_);
lean_dec(v___x_3665_);
v___x_3670_ = lean_int_sub(v___x_3666_, v_eps0f_3664_);
lean_dec(v___x_3666_);
if (v_isShared_3638_ == 0)
{
lean_ctor_set(v___x_3637_, 1, v___x_3670_);
lean_ctor_set(v___x_3637_, 0, v___x_3669_);
v_ve_3672_ = v___x_3637_;
goto v_reusejp_3671_;
}
else
{
lean_object* v_reuseFailAlloc_3722_; 
v_reuseFailAlloc_3722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3722_, 0, v___x_3669_);
lean_ctor_set(v_reuseFailAlloc_3722_, 1, v___x_3670_);
v_ve_3672_ = v_reuseFailAlloc_3722_;
goto v_reusejp_3671_;
}
v_reusejp_3671_:
{
lean_object* v___x_3673_; lean_object* v_lo_3674_; lean_object* v___x_3676_; uint8_t v_isShared_3677_; uint8_t v_isSharedCheck_3720_; 
lean_inc_ref(v_ve_3672_);
v___x_3673_ = l_G2Num_PilotS3c_SI_mul(v_ve_3672_, v_ve_3672_);
v_lo_3674_ = lean_ctor_get(v___x_3673_, 0);
v_isSharedCheck_3720_ = !lean_is_exclusive(v___x_3673_);
if (v_isSharedCheck_3720_ == 0)
{
lean_object* v_unused_3721_; 
v_unused_3721_ = lean_ctor_get(v___x_3673_, 1);
lean_dec(v_unused_3721_);
v___x_3676_ = v___x_3673_;
v_isShared_3677_ = v_isSharedCheck_3720_;
goto v_resetjp_3675_;
}
else
{
lean_inc(v_lo_3674_);
lean_dec(v___x_3673_);
v___x_3676_ = lean_box(0);
v_isShared_3677_ = v_isSharedCheck_3720_;
goto v_resetjp_3675_;
}
v_resetjp_3675_:
{
lean_object* v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3681_; 
v___x_3678_ = lean_int_sub(v___y_3628_, v___y_3609_);
v___x_3679_ = lean_int_sub(v___y_3620_, v___y_3609_);
if (v_isShared_3677_ == 0)
{
lean_ctor_set(v___x_3676_, 1, v___x_3679_);
lean_ctor_set(v___x_3676_, 0, v___x_3678_);
v___x_3681_ = v___x_3676_;
goto v_reusejp_3680_;
}
else
{
lean_object* v_reuseFailAlloc_3719_; 
v_reuseFailAlloc_3719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3719_, 0, v___x_3678_);
lean_ctor_set(v_reuseFailAlloc_3719_, 1, v___x_3679_);
v___x_3681_ = v_reuseFailAlloc_3719_;
goto v_reusejp_3680_;
}
v_reusejp_3680_:
{
lean_object* v___x_3682_; lean_object* v_hi_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v_Rq_3687_; lean_object* v_Tqa_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; lean_object* v___x_3699_; lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v_nfzh_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v_yvf_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; uint8_t v___x_3711_; 
v___x_3682_ = l_G2Num_PilotS3c_SI_div(v___y_3616_, v___x_3681_);
v_hi_3683_ = lean_ctor_get(v___x_3682_, 1);
lean_inc(v_hi_3683_);
lean_dec_ref(v___x_3682_);
v___x_3684_ = lean_unsigned_to_nat(4u);
v___x_3685_ = lean_box(0);
v___x_3686_ = l_List_range_x27TR_go(v___y_3615_, v___x_3684_, v___x_3684_, v___x_3685_);
v_Rq_3687_ = l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__2(v_b_3291_, v_a_3290_, v_c_3294_, v___y_3607_, v___y_3619_, v___y_3624_, v___y_3613_, v_llo_3495_, v___x_3602_, v___x_3686_);
lean_dec_ref(v___y_3624_);
lean_dec(v___y_3607_);
lean_dec_ref(v_b_3291_);
v_Tqa_3688_ = l_List_foldl___at___00G2Num_CertSJ3Y_classTruncS_spec__3(v_r_3287_, v_a_3290_, v_c_3294_, v_lhi0_3499_, v___y_3619_, v_cQs_3493_, v_s5_3289_, v___x_3602_, v___x_3686_);
lean_dec(v___x_3686_);
lean_dec_ref(v_s5_3289_);
lean_dec_ref(v_r_3287_);
v___x_3689_ = lean_int_add(v___y_3629_, v___y_3618_);
v___x_3690_ = lean_int_add(v___x_3689_, v___y_3621_);
lean_dec(v___x_3689_);
v___x_3691_ = lean_int_mul(v_hi_3660_, v___x_3690_);
lean_dec(v___x_3690_);
v___x_3692_ = lean_int_neg(v___x_3691_);
lean_dec(v___x_3691_);
v___x_3693_ = lean_int_ediv(v___x_3692_, v___y_3629_);
lean_dec(v___x_3692_);
v___x_3694_ = lean_int_neg(v___x_3693_);
lean_dec(v___x_3693_);
v___x_3695_ = lean_int_mul(v_Rq_3687_, v___y_3618_);
v___x_3696_ = lean_int_neg(v___x_3695_);
lean_dec(v___x_3695_);
v___x_3697_ = lean_int_ediv(v___x_3696_, v___y_3629_);
lean_dec(v___x_3696_);
v___x_3698_ = lean_int_neg(v___x_3697_);
lean_dec(v___x_3697_);
v___x_3699_ = lean_int_mul(v___x_3698_, v___y_3621_);
lean_dec(v___x_3698_);
v___x_3700_ = lean_int_neg(v___x_3699_);
lean_dec(v___x_3699_);
v___x_3701_ = lean_int_ediv(v___x_3700_, v___y_3629_);
lean_dec(v___x_3700_);
v___x_3702_ = lean_int_neg(v___x_3701_);
lean_dec(v___x_3701_);
v_nfzh_3703_ = lean_int_add(v___x_3694_, v___x_3702_);
lean_dec(v___x_3702_);
lean_dec(v___x_3694_);
lean_inc(v_lo_3674_);
lean_inc(v_eps0f_3664_);
v___x_3704_ = l_G2Num_CertSJ3Y_geoG(v_a_3290_, v_eps0f_3664_, v_lo_3674_, v_hi_3683_, v___x_3498_);
v___x_3705_ = lean_int_add(v___y_3629_, v___x_3704_);
lean_dec(v___x_3704_);
v_yvf_3706_ = lean_int_add(v___x_3705_, v___y_3623_);
v___x_3707_ = l_G2Num_PilotS3c_SI_BIG;
v___x_3708_ = lean_nat_add(v_II_3297_, v___y_3615_);
lean_inc(v___x_3708_);
v___x_3709_ = l_Array_range(v___x_3708_);
v___x_3710_ = lean_array_get_size(v___x_3709_);
v___x_3711_ = lean_nat_dec_lt(v___x_3498_, v___x_3710_);
if (v___x_3711_ == 0)
{
lean_dec_ref(v___x_3709_);
lean_dec_ref(v_c_3294_);
v___y_3501_ = v___x_3668_;
v___y_3502_ = v___y_3608_;
v___y_3503_ = v_ve_3672_;
v___y_3504_ = v_nfzh_3703_;
v___y_3505_ = v___y_3610_;
v___y_3506_ = v___x_3705_;
v___y_3507_ = v___y_3612_;
v___y_3508_ = v_Rq_3687_;
v___y_3509_ = v_Tqa_3688_;
v___y_3510_ = v_yvf_3706_;
v___y_3511_ = v___y_3617_;
v___y_3512_ = v___y_3618_;
v___y_3513_ = v_hi_3683_;
v___y_3514_ = v_lo_3674_;
v___y_3515_ = v___y_3622_;
v___y_3516_ = v___y_3621_;
v___y_3517_ = v___y_3620_;
v___y_3518_ = v___x_3708_;
v___y_3519_ = v___y_3623_;
v___y_3520_ = v___y_3626_;
v___y_3521_ = v___y_3627_;
v___y_3522_ = v_eps0f_3664_;
v___y_3523_ = v___y_3628_;
v___y_3524_ = v___y_3629_;
v___y_3525_ = v_hi_3660_;
v___y_3526_ = v___y_3630_;
v___y_3527_ = v___x_3707_;
goto v___jp_3500_;
}
else
{
uint8_t v___x_3712_; 
v___x_3712_ = lean_nat_dec_le(v___x_3710_, v___x_3710_);
if (v___x_3712_ == 0)
{
if (v___x_3711_ == 0)
{
lean_dec_ref(v___x_3709_);
lean_dec_ref(v_c_3294_);
v___y_3501_ = v___x_3668_;
v___y_3502_ = v___y_3608_;
v___y_3503_ = v_ve_3672_;
v___y_3504_ = v_nfzh_3703_;
v___y_3505_ = v___y_3610_;
v___y_3506_ = v___x_3705_;
v___y_3507_ = v___y_3612_;
v___y_3508_ = v_Rq_3687_;
v___y_3509_ = v_Tqa_3688_;
v___y_3510_ = v_yvf_3706_;
v___y_3511_ = v___y_3617_;
v___y_3512_ = v___y_3618_;
v___y_3513_ = v_hi_3683_;
v___y_3514_ = v_lo_3674_;
v___y_3515_ = v___y_3622_;
v___y_3516_ = v___y_3621_;
v___y_3517_ = v___y_3620_;
v___y_3518_ = v___x_3708_;
v___y_3519_ = v___y_3623_;
v___y_3520_ = v___y_3626_;
v___y_3521_ = v___y_3627_;
v___y_3522_ = v_eps0f_3664_;
v___y_3523_ = v___y_3628_;
v___y_3524_ = v___y_3629_;
v___y_3525_ = v_hi_3660_;
v___y_3526_ = v___y_3630_;
v___y_3527_ = v___x_3707_;
goto v___jp_3500_;
}
else
{
size_t v___x_3713_; size_t v___x_3714_; lean_object* v___x_3715_; 
v___x_3713_ = ((size_t)0ULL);
v___x_3714_ = lean_usize_of_nat(v___x_3710_);
v___x_3715_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_classTruncS_spec__4(v_s_3292_, v_c_3294_, v___x_3709_, v___x_3713_, v___x_3714_, v___x_3707_);
lean_dec_ref(v___x_3709_);
lean_dec_ref(v_c_3294_);
v___y_3501_ = v___x_3668_;
v___y_3502_ = v___y_3608_;
v___y_3503_ = v_ve_3672_;
v___y_3504_ = v_nfzh_3703_;
v___y_3505_ = v___y_3610_;
v___y_3506_ = v___x_3705_;
v___y_3507_ = v___y_3612_;
v___y_3508_ = v_Rq_3687_;
v___y_3509_ = v_Tqa_3688_;
v___y_3510_ = v_yvf_3706_;
v___y_3511_ = v___y_3617_;
v___y_3512_ = v___y_3618_;
v___y_3513_ = v_hi_3683_;
v___y_3514_ = v_lo_3674_;
v___y_3515_ = v___y_3622_;
v___y_3516_ = v___y_3621_;
v___y_3517_ = v___y_3620_;
v___y_3518_ = v___x_3708_;
v___y_3519_ = v___y_3623_;
v___y_3520_ = v___y_3626_;
v___y_3521_ = v___y_3627_;
v___y_3522_ = v_eps0f_3664_;
v___y_3523_ = v___y_3628_;
v___y_3524_ = v___y_3629_;
v___y_3525_ = v_hi_3660_;
v___y_3526_ = v___y_3630_;
v___y_3527_ = v___x_3715_;
goto v___jp_3500_;
}
}
else
{
size_t v___x_3716_; size_t v___x_3717_; lean_object* v___x_3718_; 
v___x_3716_ = ((size_t)0ULL);
v___x_3717_ = lean_usize_of_nat(v___x_3710_);
v___x_3718_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00G2Num_CertSJ3Y_classTruncS_spec__4(v_s_3292_, v_c_3294_, v___x_3709_, v___x_3716_, v___x_3717_, v___x_3707_);
lean_dec_ref(v___x_3709_);
lean_dec_ref(v_c_3294_);
v___y_3501_ = v___x_3668_;
v___y_3502_ = v___y_3608_;
v___y_3503_ = v_ve_3672_;
v___y_3504_ = v_nfzh_3703_;
v___y_3505_ = v___y_3610_;
v___y_3506_ = v___x_3705_;
v___y_3507_ = v___y_3612_;
v___y_3508_ = v_Rq_3687_;
v___y_3509_ = v_Tqa_3688_;
v___y_3510_ = v_yvf_3706_;
v___y_3511_ = v___y_3617_;
v___y_3512_ = v___y_3618_;
v___y_3513_ = v_hi_3683_;
v___y_3514_ = v_lo_3674_;
v___y_3515_ = v___y_3622_;
v___y_3516_ = v___y_3621_;
v___y_3517_ = v___y_3620_;
v___y_3518_ = v___x_3708_;
v___y_3519_ = v___y_3623_;
v___y_3520_ = v___y_3626_;
v___y_3521_ = v___y_3627_;
v___y_3522_ = v_eps0f_3664_;
v___y_3523_ = v___y_3628_;
v___y_3524_ = v___y_3629_;
v___y_3525_ = v_hi_3660_;
v___y_3526_ = v___y_3630_;
v___y_3527_ = v___x_3718_;
goto v___jp_3500_;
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
v___jp_3733_:
{
lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v_lo_3769_; lean_object* v_hi_3770_; lean_object* v___x_3772_; uint8_t v_isShared_3773_; uint8_t v_isSharedCheck_3802_; 
lean_inc(v___y_3764_);
v___x_3765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3765_, 0, v___y_3764_);
lean_ctor_set(v___x_3765_, 1, v___y_3764_);
v___x_3766_ = lean_int_add(v_cQs_3493_, v_taus_3490_);
lean_inc(v___x_3766_);
v___x_3767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3767_, 0, v___x_3766_);
lean_ctor_set(v___x_3767_, 1, v___x_3766_);
lean_inc_ref(v___x_3767_);
v___x_3768_ = l_G2Num_PilotS3c_SI_div(v___x_3767_, v___y_3740_);
v_lo_3769_ = lean_ctor_get(v___x_3768_, 0);
v_hi_3770_ = lean_ctor_get(v___x_3768_, 1);
v_isSharedCheck_3802_ = !lean_is_exclusive(v___x_3768_);
if (v_isSharedCheck_3802_ == 0)
{
v___x_3772_ = v___x_3768_;
v_isShared_3773_ = v_isSharedCheck_3802_;
goto v_resetjp_3771_;
}
else
{
lean_inc(v_hi_3770_);
lean_inc(v_lo_3769_);
lean_dec(v___x_3768_);
v___x_3772_ = lean_box(0);
v_isShared_3773_ = v_isSharedCheck_3802_;
goto v_resetjp_3771_;
}
v_resetjp_3771_:
{
lean_object* v___x_3774_; lean_object* v___x_3775_; lean_object* v___x_3777_; 
v___x_3774_ = lean_int_add(v___y_3760_, v_lo_3769_);
lean_dec(v_lo_3769_);
v___x_3775_ = lean_int_add(v___y_3751_, v_hi_3770_);
lean_dec(v_hi_3770_);
if (v_isShared_3773_ == 0)
{
lean_ctor_set(v___x_3772_, 1, v___x_3775_);
lean_ctor_set(v___x_3772_, 0, v___x_3774_);
v___x_3777_ = v___x_3772_;
goto v_reusejp_3776_;
}
else
{
lean_object* v_reuseFailAlloc_3801_; 
v_reuseFailAlloc_3801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3801_, 0, v___x_3774_);
lean_ctor_set(v_reuseFailAlloc_3801_, 1, v___x_3775_);
v___x_3777_ = v_reuseFailAlloc_3801_;
goto v_reusejp_3776_;
}
v_reusejp_3776_:
{
lean_object* v___x_3778_; lean_object* v_hi_3779_; lean_object* v___x_3781_; uint8_t v_isShared_3782_; uint8_t v_isSharedCheck_3799_; 
v___x_3778_ = l_G2Num_PilotS3c_SI_mul(v___x_3765_, v___x_3777_);
v_hi_3779_ = lean_ctor_get(v___x_3778_, 1);
v_isSharedCheck_3799_ = !lean_is_exclusive(v___x_3778_);
if (v_isSharedCheck_3799_ == 0)
{
lean_object* v_unused_3800_; 
v_unused_3800_ = lean_ctor_get(v___x_3778_, 0);
lean_dec(v_unused_3800_);
v___x_3781_ = v___x_3778_;
v_isShared_3782_ = v_isSharedCheck_3799_;
goto v_resetjp_3780_;
}
else
{
lean_inc(v_hi_3779_);
lean_dec(v___x_3778_);
v___x_3781_ = lean_box(0);
v_isShared_3782_ = v_isSharedCheck_3799_;
goto v_resetjp_3780_;
}
v_resetjp_3780_:
{
lean_object* v___x_3784_; 
lean_inc_n(v_hi_3779_, 2);
if (v_isShared_3782_ == 0)
{
lean_ctor_set(v___x_3781_, 0, v_hi_3779_);
v___x_3784_ = v___x_3781_;
goto v_reusejp_3783_;
}
else
{
lean_object* v_reuseFailAlloc_3798_; 
v_reuseFailAlloc_3798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3798_, 0, v_hi_3779_);
lean_ctor_set(v_reuseFailAlloc_3798_, 1, v_hi_3779_);
v___x_3784_ = v_reuseFailAlloc_3798_;
goto v_reusejp_3783_;
}
v_reusejp_3783_:
{
lean_object* v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; uint8_t v___x_3797_; 
lean_inc(v___y_3742_);
v___x_3785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3785_, 0, v___y_3742_);
lean_ctor_set(v___x_3785_, 1, v___y_3742_);
v___x_3786_ = l_G2Num_PilotS3c_SI_mul(v___x_3784_, v___x_3785_);
lean_dec_ref(v___x_3784_);
lean_inc(v___y_3754_);
v___x_3787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3787_, 0, v___y_3754_);
lean_ctor_set(v___x_3787_, 1, v___y_3754_);
v___x_3788_ = l_G2Num_PilotS3c_SI_mul(v___x_3786_, v___x_3787_);
lean_dec_ref(v___x_3786_);
v___x_3789_ = lean_int_mul(v_hi_3779_, v___y_3759_);
lean_dec(v___y_3759_);
v___x_3790_ = lean_int_neg(v___x_3789_);
lean_dec(v___x_3789_);
v___x_3791_ = lean_int_ediv(v___x_3790_, v___y_3761_);
lean_dec(v___x_3790_);
v___x_3792_ = lean_int_neg(v___x_3791_);
lean_dec(v___x_3791_);
v___x_3793_ = lean_int_mul(v___x_3792_, v___y_3738_);
lean_dec(v___y_3738_);
lean_dec(v___x_3792_);
v___x_3794_ = lean_int_neg(v___x_3793_);
lean_dec(v___x_3793_);
v___x_3795_ = lean_int_ediv(v___x_3794_, v___y_3761_);
lean_dec(v___x_3794_);
v___x_3796_ = lean_int_neg(v___x_3795_);
lean_dec(v___x_3795_);
v___x_3797_ = lean_int_dec_le(v___y_3757_, v___x_3796_);
if (v___x_3797_ == 0)
{
lean_dec(v___x_3796_);
v___y_3604_ = v___y_3734_;
v___y_3605_ = v___y_3735_;
v___y_3606_ = v___y_3736_;
v___y_3607_ = v___y_3737_;
v___y_3608_ = v___y_3739_;
v___y_3609_ = v___y_3741_;
v___y_3610_ = v___y_3743_;
v___y_3611_ = v___y_3744_;
v___y_3612_ = v___y_3745_;
v___y_3613_ = v___x_3767_;
v___y_3614_ = v___x_3788_;
v___y_3615_ = v___y_3746_;
v___y_3616_ = v___y_3747_;
v___y_3617_ = v___y_3748_;
v___y_3618_ = v___y_3749_;
v___y_3619_ = v___y_3750_;
v___y_3620_ = v___y_3751_;
v___y_3621_ = v___y_3752_;
v___y_3622_ = v___y_3753_;
v___y_3623_ = v___y_3755_;
v___y_3624_ = v___x_3765_;
v___y_3625_ = v___y_3756_;
v___y_3626_ = v___y_3758_;
v___y_3627_ = v_hi_3779_;
v___y_3628_ = v___y_3760_;
v___y_3629_ = v___y_3761_;
v___y_3630_ = v___y_3763_;
v___y_3631_ = v___y_3762_;
v___y_3632_ = v___y_3757_;
goto v___jp_3603_;
}
else
{
lean_dec(v___y_3757_);
v___y_3604_ = v___y_3734_;
v___y_3605_ = v___y_3735_;
v___y_3606_ = v___y_3736_;
v___y_3607_ = v___y_3737_;
v___y_3608_ = v___y_3739_;
v___y_3609_ = v___y_3741_;
v___y_3610_ = v___y_3743_;
v___y_3611_ = v___y_3744_;
v___y_3612_ = v___y_3745_;
v___y_3613_ = v___x_3767_;
v___y_3614_ = v___x_3788_;
v___y_3615_ = v___y_3746_;
v___y_3616_ = v___y_3747_;
v___y_3617_ = v___y_3748_;
v___y_3618_ = v___y_3749_;
v___y_3619_ = v___y_3750_;
v___y_3620_ = v___y_3751_;
v___y_3621_ = v___y_3752_;
v___y_3622_ = v___y_3753_;
v___y_3623_ = v___y_3755_;
v___y_3624_ = v___x_3765_;
v___y_3625_ = v___y_3756_;
v___y_3626_ = v___y_3758_;
v___y_3627_ = v_hi_3779_;
v___y_3628_ = v___y_3760_;
v___y_3629_ = v___y_3761_;
v___y_3630_ = v___y_3763_;
v___y_3631_ = v___y_3762_;
v___y_3632_ = v___x_3796_;
goto v___jp_3603_;
}
}
}
}
}
}
v___jp_3803_:
{
lean_object* v_rmax_3805_; lean_object* v_bvt_3806_; lean_object* v_thTr_3807_; lean_object* v_theta_3808_; lean_object* v___x_3809_; lean_object* v___x_3810_; lean_object* v___x_3811_; lean_object* v___x_3812_; lean_object* v_lo_3813_; lean_object* v_hi_3814_; lean_object* v___x_3816_; uint8_t v_isShared_3817_; uint8_t v_isSharedCheck_3947_; 
v_rmax_3805_ = lean_ctor_get(v_b_3291_, 1);
v_bvt_3806_ = lean_ctor_get(v_b_3291_, 2);
v_thTr_3807_ = lean_ctor_get(v_a_3290_, 3);
v_theta_3808_ = lean_ctor_get(v_a_3290_, 4);
lean_inc_n(v_llo0_3601_, 2);
v___x_3809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3809_, 0, v_llo0_3601_);
lean_ctor_set(v___x_3809_, 1, v_llo0_3601_);
v___x_3810_ = lean_int_sub(v_llo0_3601_, v_taus_3490_);
lean_inc(v___x_3810_);
v___x_3811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3811_, 0, v___x_3810_);
lean_ctor_set(v___x_3811_, 1, v___x_3810_);
lean_inc_ref(v_cQ2_3494_);
v___x_3812_ = l_G2Num_PilotS3c_SI_div(v_cQ2_3494_, v___x_3811_);
v_lo_3813_ = lean_ctor_get(v___x_3812_, 0);
v_hi_3814_ = lean_ctor_get(v___x_3812_, 1);
v_isSharedCheck_3947_ = !lean_is_exclusive(v___x_3812_);
if (v_isSharedCheck_3947_ == 0)
{
v___x_3816_ = v___x_3812_;
v_isShared_3817_ = v_isSharedCheck_3947_;
goto v_resetjp_3815_;
}
else
{
lean_inc(v_hi_3814_);
lean_inc(v_lo_3813_);
lean_dec(v___x_3812_);
v___x_3816_ = lean_box(0);
v_isShared_3817_ = v_isSharedCheck_3947_;
goto v_resetjp_3815_;
}
v_resetjp_3815_:
{
lean_object* v___x_3818_; lean_object* v_lo_3819_; lean_object* v_hi_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___x_3824_; 
v___x_3818_ = l_G2Num_PilotS3c_SI_one;
v_lo_3819_ = lean_ctor_get(v___x_3818_, 0);
v_hi_3820_ = lean_ctor_get(v___x_3818_, 1);
v___x_3821_ = lean_int_add(v_epsVs_3491_, v_lo_3813_);
lean_dec(v_lo_3813_);
v___x_3822_ = lean_int_add(v_epsVs_3491_, v_hi_3814_);
lean_dec(v_hi_3814_);
if (v_isShared_3817_ == 0)
{
lean_ctor_set(v___x_3816_, 1, v___x_3822_);
lean_ctor_set(v___x_3816_, 0, v___x_3821_);
v___x_3824_ = v___x_3816_;
goto v_reusejp_3823_;
}
else
{
lean_object* v_reuseFailAlloc_3946_; 
v_reuseFailAlloc_3946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3946_, 0, v___x_3821_);
lean_ctor_set(v_reuseFailAlloc_3946_, 1, v___x_3822_);
v___x_3824_ = v_reuseFailAlloc_3946_;
goto v_reusejp_3823_;
}
v_reusejp_3823_:
{
lean_object* v___x_3825_; lean_object* v_hi_3826_; lean_object* v___x_3828_; uint8_t v_isShared_3829_; uint8_t v_isSharedCheck_3944_; 
lean_inc_ref(v___x_3809_);
v___x_3825_ = l_G2Num_PilotS3c_SI_div(v___x_3824_, v___x_3809_);
v_hi_3826_ = lean_ctor_get(v___x_3825_, 1);
v_isSharedCheck_3944_ = !lean_is_exclusive(v___x_3825_);
if (v_isSharedCheck_3944_ == 0)
{
lean_object* v_unused_3945_; 
v_unused_3945_ = lean_ctor_get(v___x_3825_, 0);
lean_dec(v_unused_3945_);
v___x_3828_ = v___x_3825_;
v_isShared_3829_ = v_isSharedCheck_3944_;
goto v_resetjp_3827_;
}
else
{
lean_inc(v_hi_3826_);
lean_dec(v___x_3825_);
v___x_3828_ = lean_box(0);
v_isShared_3829_ = v_isSharedCheck_3944_;
goto v_resetjp_3827_;
}
v_resetjp_3827_:
{
lean_object* v___x_3830_; lean_object* v_rho_3831_; lean_object* v___x_3832_; lean_object* v_ii_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; lean_object* v___x_3839_; 
v___x_3830_ = l_G2Num_PilotS3c_SQ;
v_rho_3831_ = lean_int_add(v_hi_3820_, v_hi_3826_);
lean_dec(v_hi_3826_);
v___x_3832_ = lean_unsigned_to_nat(2u);
v_ii_3833_ = lean_nat_add(v_II_3297_, v___x_3832_);
lean_inc(v_ii_3833_);
v___x_3834_ = lean_nat_to_int(v_ii_3833_);
v___x_3835_ = lean_unsigned_to_nat(1u);
v___x_3836_ = lean_nat_sub(v_ii_3833_, v___x_3835_);
v___x_3837_ = l_G2Num_CertSJ3Y_classTruncS___lam__0(v___x_3498_, v___x_3830_, v_rho_3831_, v___x_3836_);
lean_inc(v___x_3837_);
if (v_isShared_3829_ == 0)
{
lean_ctor_set(v___x_3828_, 1, v___x_3837_);
lean_ctor_set(v___x_3828_, 0, v___x_3837_);
v___x_3839_ = v___x_3828_;
goto v_reusejp_3838_;
}
else
{
lean_object* v_reuseFailAlloc_3943_; 
v_reuseFailAlloc_3943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3943_, 0, v___x_3837_);
lean_ctor_set(v_reuseFailAlloc_3943_, 1, v___x_3837_);
v___x_3839_ = v_reuseFailAlloc_3943_;
goto v_reusejp_3838_;
}
v_reusejp_3838_:
{
lean_object* v___x_3840_; lean_object* v___x_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; lean_object* v___x_3844_; lean_object* v___x_3845_; lean_object* v___x_3846_; lean_object* v___x_3847_; lean_object* v___x_3848_; lean_object* v_hi_3849_; lean_object* v___x_3851_; uint8_t v_isShared_3852_; uint8_t v_isSharedCheck_3941_; 
v___x_3840_ = l_G2Num_PilotS3c_SI_smulN(v___x_3834_, v___x_3839_);
lean_dec(v___x_3834_);
v___x_3841_ = lean_int_add(v_epsVs_3491_, v_cQs_3493_);
lean_inc_n(v___x_3841_, 2);
v___x_3842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3842_, 0, v___x_3841_);
lean_ctor_set(v___x_3842_, 1, v___x_3841_);
v___x_3843_ = l_G2Num_PilotS3c_SI_mul(v___x_3840_, v___x_3842_);
lean_dec_ref(v___x_3840_);
lean_inc_ref(v___x_3809_);
v___x_3844_ = l_G2Num_PilotS3c_SI_div(v___x_3843_, v___x_3809_);
v___x_3845_ = lean_int_add(v_lo_3819_, v___y_3804_);
v___x_3846_ = lean_int_add(v_hi_3820_, v___y_3804_);
v___x_3847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3847_, 0, v___x_3845_);
lean_ctor_set(v___x_3847_, 1, v___x_3846_);
lean_inc_ref(v___x_3847_);
v___x_3848_ = l_G2Num_PilotS3c_SI_mul(v___x_3844_, v___x_3847_);
lean_dec_ref(v___x_3844_);
v_hi_3849_ = lean_ctor_get(v___x_3848_, 1);
v_isSharedCheck_3941_ = !lean_is_exclusive(v___x_3848_);
if (v_isSharedCheck_3941_ == 0)
{
lean_object* v_unused_3942_; 
v_unused_3942_ = lean_ctor_get(v___x_3848_, 0);
lean_dec(v_unused_3942_);
v___x_3851_ = v___x_3848_;
v_isShared_3852_ = v_isSharedCheck_3941_;
goto v_resetjp_3850_;
}
else
{
lean_inc(v_hi_3849_);
lean_dec(v___x_3848_);
v___x_3851_ = lean_box(0);
v_isShared_3852_ = v_isSharedCheck_3941_;
goto v_resetjp_3850_;
}
v_resetjp_3850_:
{
lean_object* v___x_3853_; lean_object* v___x_3854_; lean_object* v___x_3855_; lean_object* v___x_3856_; lean_object* v___x_3857_; lean_object* v___x_3858_; lean_object* v_hi_3859_; lean_object* v___x_3861_; uint8_t v_isShared_3862_; uint8_t v_isSharedCheck_3939_; 
v___x_3853_ = l_G2Num_PilotS3c_SI_mag(v_kb_3296_);
v___x_3854_ = lean_int_mul(v___x_3853_, v_hq_3295_);
lean_dec(v___x_3853_);
v___x_3855_ = lean_int_neg(v___x_3854_);
lean_dec(v___x_3854_);
v___x_3856_ = lean_int_ediv(v___x_3855_, v___x_3830_);
lean_dec(v___x_3855_);
v___x_3857_ = lean_int_neg(v___x_3856_);
lean_dec(v___x_3856_);
v___x_3858_ = l_G2Num_PilotS3c_expPt(v___x_3857_);
lean_dec(v___x_3857_);
v_hi_3859_ = lean_ctor_get(v___x_3858_, 1);
v_isSharedCheck_3939_ = !lean_is_exclusive(v___x_3858_);
if (v_isSharedCheck_3939_ == 0)
{
lean_object* v_unused_3940_; 
v_unused_3940_ = lean_ctor_get(v___x_3858_, 0);
lean_dec(v_unused_3940_);
v___x_3861_ = v___x_3858_;
v_isShared_3862_ = v_isSharedCheck_3939_;
goto v_resetjp_3860_;
}
else
{
lean_inc(v_hi_3859_);
lean_dec(v___x_3858_);
v___x_3861_ = lean_box(0);
v_isShared_3862_ = v_isSharedCheck_3939_;
goto v_resetjp_3860_;
}
v_resetjp_3860_:
{
lean_object* v_Qb_3863_; lean_object* v_RQb_3864_; lean_object* v_rQ_3865_; lean_object* v_phi0_3866_; lean_object* v___x_3867_; lean_object* v___x_3868_; lean_object* v___x_3869_; lean_object* v___x_3870_; lean_object* v___x_3871_; lean_object* v___x_3872_; lean_object* v___x_3873_; lean_object* v___x_3874_; lean_object* v___x_3875_; lean_object* v___x_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v___x_3879_; lean_object* v_u0b_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; lean_object* v___x_3885_; lean_object* v___x_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3891_; 
v_Qb_3863_ = lean_ctor_get(v_tc_3288_, 5);
lean_inc(v_Qb_3863_);
v_RQb_3864_ = lean_ctor_get(v_tc_3288_, 6);
lean_inc(v_RQb_3864_);
v_rQ_3865_ = lean_ctor_get(v_tc_3288_, 8);
lean_inc(v_rQ_3865_);
lean_dec_ref(v_tc_3288_);
lean_inc_ref(v_r_3287_);
v_phi0_3866_ = l_G2Num_CertSJ3Y_phi0S(v_r_3287_, v_a_3290_);
lean_inc_ref_n(v_bvt_3806_, 2);
v___x_3867_ = l_G2Num_PilotS3c_vdot(v_c_3294_, v_phi0_3866_, v_bvt_3806_);
v___x_3868_ = l_G2Num_PilotS3c_TM_lower(v_c_3294_, v___x_3867_);
v___x_3869_ = l_G2Num_CertSJ3Y_sq2C;
v___x_3870_ = lean_array_get_borrowed(v___x_3497_, v_theta_3808_, v___x_3498_);
v___x_3871_ = lean_int_mul(v___x_3869_, v___x_3870_);
v___x_3872_ = lean_int_neg(v___x_3871_);
lean_dec(v___x_3871_);
v___x_3873_ = lean_int_ediv(v___x_3872_, v___x_3830_);
lean_dec(v___x_3872_);
v___x_3874_ = lean_int_neg(v___x_3873_);
lean_dec(v___x_3873_);
v___x_3875_ = l_G2Num_PilotS3c_vnorm(v_c_3294_, v_bvt_3806_);
v___x_3876_ = lean_int_mul(v___x_3874_, v___x_3875_);
lean_dec(v___x_3875_);
v___x_3877_ = lean_int_neg(v___x_3876_);
lean_dec(v___x_3876_);
v___x_3878_ = lean_int_ediv(v___x_3877_, v___x_3830_);
lean_dec(v___x_3877_);
v___x_3879_ = lean_int_neg(v___x_3878_);
lean_dec(v___x_3878_);
v_u0b_3880_ = lean_int_sub(v___x_3868_, v___x_3879_);
lean_dec(v___x_3879_);
lean_dec(v___x_3868_);
lean_inc(v_ii_3833_);
v___x_3881_ = l_G2Num_CertSJ3Y_classTruncS___lam__0(v___x_3498_, v___x_3830_, v_rho_3831_, v_ii_3833_);
v___x_3882_ = lean_int_mul(v___x_3881_, v_Qb_3863_);
v___x_3883_ = lean_int_neg(v___x_3882_);
lean_dec(v___x_3882_);
v___x_3884_ = lean_int_ediv(v___x_3883_, v___x_3830_);
lean_dec(v___x_3883_);
v___x_3885_ = lean_int_neg(v___x_3884_);
lean_dec(v___x_3884_);
v___x_3886_ = lean_int_mul(v___x_3885_, v_hi_3859_);
lean_dec(v___x_3885_);
v___x_3887_ = lean_int_neg(v___x_3886_);
lean_dec(v___x_3886_);
v___x_3888_ = lean_int_ediv(v___x_3887_, v___x_3830_);
lean_dec(v___x_3887_);
v___x_3889_ = lean_int_neg(v___x_3888_);
lean_dec(v___x_3888_);
lean_inc(v___x_3889_);
if (v_isShared_3862_ == 0)
{
lean_ctor_set(v___x_3861_, 1, v___x_3889_);
lean_ctor_set(v___x_3861_, 0, v___x_3889_);
v___x_3891_ = v___x_3861_;
goto v_reusejp_3890_;
}
else
{
lean_object* v_reuseFailAlloc_3938_; 
v_reuseFailAlloc_3938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3938_, 0, v___x_3889_);
lean_ctor_set(v_reuseFailAlloc_3938_, 1, v___x_3889_);
v___x_3891_ = v_reuseFailAlloc_3938_;
goto v_reusejp_3890_;
}
v_reusejp_3890_:
{
lean_object* v___x_3893_; 
lean_inc_n(v_u0b_3880_, 2);
if (v_isShared_3852_ == 0)
{
lean_ctor_set(v___x_3851_, 1, v_u0b_3880_);
lean_ctor_set(v___x_3851_, 0, v_u0b_3880_);
v___x_3893_ = v___x_3851_;
goto v_reusejp_3892_;
}
else
{
lean_object* v_reuseFailAlloc_3937_; 
v_reuseFailAlloc_3937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3937_, 0, v_u0b_3880_);
lean_ctor_set(v_reuseFailAlloc_3937_, 1, v_u0b_3880_);
v___x_3893_ = v_reuseFailAlloc_3937_;
goto v_reusejp_3892_;
}
v_reusejp_3892_:
{
lean_object* v___x_3894_; lean_object* v_hi_3895_; lean_object* v___x_3897_; uint8_t v_isShared_3898_; uint8_t v_isSharedCheck_3935_; 
lean_inc_ref(v___x_3893_);
v___x_3894_ = l_G2Num_PilotS3c_SI_div(v___x_3891_, v___x_3893_);
v_hi_3895_ = lean_ctor_get(v___x_3894_, 1);
v_isSharedCheck_3935_ = !lean_is_exclusive(v___x_3894_);
if (v_isSharedCheck_3935_ == 0)
{
lean_object* v_unused_3936_; 
v_unused_3936_ = lean_ctor_get(v___x_3894_, 0);
lean_dec(v_unused_3936_);
v___x_3897_ = v___x_3894_;
v_isShared_3898_ = v_isSharedCheck_3935_;
goto v_resetjp_3896_;
}
else
{
lean_inc(v_hi_3895_);
lean_dec(v___x_3894_);
v___x_3897_ = lean_box(0);
v_isShared_3898_ = v_isSharedCheck_3935_;
goto v_resetjp_3896_;
}
v_resetjp_3896_:
{
lean_object* v___x_3899_; lean_object* v___x_3901_; 
v___x_3899_ = lean_array_get_borrowed(v___x_3497_, v_thTr_3807_, v___x_3498_);
lean_inc_n(v___x_3899_, 2);
if (v_isShared_3898_ == 0)
{
lean_ctor_set(v___x_3897_, 1, v___x_3899_);
lean_ctor_set(v___x_3897_, 0, v___x_3899_);
v___x_3901_ = v___x_3897_;
goto v_reusejp_3900_;
}
else
{
lean_object* v_reuseFailAlloc_3934_; 
v_reuseFailAlloc_3934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3934_, 0, v___x_3899_);
lean_ctor_set(v_reuseFailAlloc_3934_, 1, v___x_3899_);
v___x_3901_ = v_reuseFailAlloc_3934_;
goto v_reusejp_3900_;
}
v_reusejp_3900_:
{
lean_object* v___x_3902_; lean_object* v_hi_3903_; lean_object* v___x_3905_; uint8_t v_isShared_3906_; uint8_t v_isSharedCheck_3932_; 
lean_inc_ref(v___x_3847_);
v___x_3902_ = l_G2Num_PilotS3c_SI_mul(v___x_3901_, v___x_3847_);
v_hi_3903_ = lean_ctor_get(v___x_3902_, 1);
v_isSharedCheck_3932_ = !lean_is_exclusive(v___x_3902_);
if (v_isSharedCheck_3932_ == 0)
{
lean_object* v_unused_3933_; 
v_unused_3933_ = lean_ctor_get(v___x_3902_, 0);
lean_dec(v_unused_3933_);
v___x_3905_ = v___x_3902_;
v_isShared_3906_ = v_isSharedCheck_3932_;
goto v_resetjp_3904_;
}
else
{
lean_inc(v_hi_3903_);
lean_dec(v___x_3902_);
v___x_3905_ = lean_box(0);
v_isShared_3906_ = v_isSharedCheck_3932_;
goto v_resetjp_3904_;
}
v_resetjp_3904_:
{
lean_object* v_kap0_3907_; lean_object* v___x_3909_; 
v_kap0_3907_ = lean_int_sub(v_lo_3819_, v_hi_3903_);
lean_dec(v_hi_3903_);
lean_inc_n(v_kap0_3907_, 2);
if (v_isShared_3906_ == 0)
{
lean_ctor_set(v___x_3905_, 1, v_kap0_3907_);
lean_ctor_set(v___x_3905_, 0, v_kap0_3907_);
v___x_3909_ = v___x_3905_;
goto v_reusejp_3908_;
}
else
{
lean_object* v_reuseFailAlloc_3931_; 
v_reuseFailAlloc_3931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3931_, 0, v_kap0_3907_);
lean_ctor_set(v_reuseFailAlloc_3931_, 1, v_kap0_3907_);
v___x_3909_ = v_reuseFailAlloc_3931_;
goto v_reusejp_3908_;
}
v_reusejp_3908_:
{
lean_object* v___x_3910_; lean_object* v_hi_3911_; lean_object* v___x_3913_; uint8_t v_isShared_3914_; uint8_t v_isSharedCheck_3929_; 
v___x_3910_ = l_G2Num_PilotS3c_SI_div(v___x_3847_, v___x_3909_);
v_hi_3911_ = lean_ctor_get(v___x_3910_, 1);
v_isSharedCheck_3929_ = !lean_is_exclusive(v___x_3910_);
if (v_isSharedCheck_3929_ == 0)
{
lean_object* v_unused_3930_; 
v_unused_3930_ = lean_ctor_get(v___x_3910_, 0);
lean_dec(v_unused_3930_);
v___x_3913_ = v___x_3910_;
v_isShared_3914_ = v_isSharedCheck_3929_;
goto v_resetjp_3912_;
}
else
{
lean_inc(v_hi_3911_);
lean_dec(v___x_3910_);
v___x_3913_ = lean_box(0);
v_isShared_3914_ = v_isSharedCheck_3929_;
goto v_resetjp_3912_;
}
v_resetjp_3912_:
{
lean_object* v_trel_3915_; lean_object* v___x_3917_; 
v_trel_3915_ = lean_int_add(v_hi_3849_, v_hi_3895_);
lean_dec(v_hi_3895_);
lean_inc_n(v_trel_3915_, 2);
if (v_isShared_3914_ == 0)
{
lean_ctor_set(v___x_3913_, 1, v_trel_3915_);
lean_ctor_set(v___x_3913_, 0, v_trel_3915_);
v___x_3917_ = v___x_3913_;
goto v_reusejp_3916_;
}
else
{
lean_object* v_reuseFailAlloc_3928_; 
v_reuseFailAlloc_3928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3928_, 0, v_trel_3915_);
lean_ctor_set(v_reuseFailAlloc_3928_, 1, v_trel_3915_);
v___x_3917_ = v_reuseFailAlloc_3928_;
goto v_reusejp_3916_;
}
v_reusejp_3916_:
{
lean_object* v___x_3918_; lean_object* v___x_3919_; lean_object* v___x_3920_; lean_object* v___x_3921_; lean_object* v___x_3922_; lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v_hi_3926_; uint8_t v___x_3927_; 
lean_inc_n(v_hi_3911_, 2);
v___x_3918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3918_, 0, v_hi_3911_);
lean_ctor_set(v___x_3918_, 1, v_hi_3911_);
v___x_3919_ = lean_int_add(v_lo_3819_, v_hi_3911_);
v___x_3920_ = lean_int_add(v_hi_3820_, v_hi_3911_);
v___x_3921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3921_, 0, v___x_3919_);
lean_ctor_set(v___x_3921_, 1, v___x_3920_);
v___x_3922_ = l_G2Num_PilotS3c_SI_mul(v___x_3917_, v___x_3921_);
v___x_3923_ = lean_int_sub(v_kap0_3907_, v_trel_3915_);
lean_inc(v___x_3923_);
v___x_3924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3924_, 0, v___x_3923_);
lean_ctor_set(v___x_3924_, 1, v___x_3923_);
lean_inc_ref(v___x_3924_);
v___x_3925_ = l_G2Num_PilotS3c_SI_div(v___x_3922_, v___x_3924_);
v_hi_3926_ = lean_ctor_get(v___x_3925_, 1);
lean_inc(v_hi_3926_);
lean_dec_ref(v___x_3925_);
v___x_3927_ = lean_int_dec_le(v_rmax_3805_, v_rQ_3865_);
if (v___x_3927_ == 0)
{
lean_dec(v_rQ_3865_);
lean_inc_n(v_rmax_3805_, 2);
v___y_3734_ = v_hi_3859_;
v___y_3735_ = v___x_3917_;
v___y_3736_ = v___x_3893_;
v___y_3737_ = v_rmax_3805_;
v___y_3738_ = v_Qb_3863_;
v___y_3739_ = v___x_3841_;
v___y_3740_ = v___x_3809_;
v___y_3741_ = v___x_3899_;
v___y_3742_ = v_rho_3831_;
v___y_3743_ = v_kap0_3907_;
v___y_3744_ = v___x_3870_;
v___y_3745_ = v___y_3804_;
v___y_3746_ = v___x_3835_;
v___y_3747_ = v___x_3901_;
v___y_3748_ = v_u0b_3880_;
v___y_3749_ = v_hi_3911_;
v___y_3750_ = v_theta_3808_;
v___y_3751_ = v_hi_3820_;
v___y_3752_ = v_hi_3926_;
v___y_3753_ = v___x_3832_;
v___y_3754_ = v_hi_3849_;
v___y_3755_ = v___x_3874_;
v___y_3756_ = v___x_3924_;
v___y_3757_ = v_RQb_3864_;
v___y_3758_ = v_ii_3833_;
v___y_3759_ = v___x_3881_;
v___y_3760_ = v_lo_3819_;
v___y_3761_ = v___x_3830_;
v___y_3762_ = v___x_3918_;
v___y_3763_ = v_trel_3915_;
v___y_3764_ = v_rmax_3805_;
goto v___jp_3733_;
}
else
{
lean_inc(v_rmax_3805_);
v___y_3734_ = v_hi_3859_;
v___y_3735_ = v___x_3917_;
v___y_3736_ = v___x_3893_;
v___y_3737_ = v_rmax_3805_;
v___y_3738_ = v_Qb_3863_;
v___y_3739_ = v___x_3841_;
v___y_3740_ = v___x_3809_;
v___y_3741_ = v___x_3899_;
v___y_3742_ = v_rho_3831_;
v___y_3743_ = v_kap0_3907_;
v___y_3744_ = v___x_3870_;
v___y_3745_ = v___y_3804_;
v___y_3746_ = v___x_3835_;
v___y_3747_ = v___x_3901_;
v___y_3748_ = v_u0b_3880_;
v___y_3749_ = v_hi_3911_;
v___y_3750_ = v_theta_3808_;
v___y_3751_ = v_hi_3820_;
v___y_3752_ = v_hi_3926_;
v___y_3753_ = v___x_3832_;
v___y_3754_ = v_hi_3849_;
v___y_3755_ = v___x_3874_;
v___y_3756_ = v___x_3924_;
v___y_3757_ = v_RQb_3864_;
v___y_3758_ = v_ii_3833_;
v___y_3759_ = v___x_3881_;
v___y_3760_ = v_lo_3819_;
v___y_3761_ = v___x_3830_;
v___y_3762_ = v___x_3918_;
v___y_3763_ = v_trel_3915_;
v___y_3764_ = v_rQ_3865_;
goto v___jp_3733_;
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
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_classTruncS___boxed(lean_object* v_r_3957_, lean_object* v_tc_3958_, lean_object* v_s5_3959_, lean_object* v_a_3960_, lean_object* v_b_3961_, lean_object* v_s_3962_, lean_object* v_data0_3963_){
_start:
{
lean_object* v_res_3964_; 
v_res_3964_ = l_G2Num_CertSJ3Y_classTruncS(v_r_3957_, v_tc_3958_, v_s5_3959_, v_a_3960_, v_b_3961_, v_s_3962_, v_data0_3963_);
lean_dec_ref(v_data0_3963_);
lean_dec_ref(v_s_3962_);
lean_dec_ref(v_a_3960_);
return v_res_3964_;
}
}
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_truncClassOkR(lean_object* v_a_3965_, lean_object* v_t_3966_){
_start:
{
lean_object* v_u0b_3967_; lean_object* v_trel_3968_; lean_object* v_kap0_3969_; lean_object* v_ve_3970_; lean_object* v_dene_3971_; lean_object* v___x_3972_; lean_object* v___x_3973_; uint8_t v___x_3974_; 
v_u0b_3967_ = lean_ctor_get(v_t_3966_, 1);
v_trel_3968_ = lean_ctor_get(v_t_3966_, 2);
v_kap0_3969_ = lean_ctor_get(v_t_3966_, 3);
v_ve_3970_ = lean_ctor_get(v_t_3966_, 9);
v_dene_3971_ = lean_ctor_get(v_t_3966_, 10);
v___x_3972_ = lean_unsigned_to_nat(0u);
v___x_3973_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_3974_ = lean_int_dec_lt(v___x_3973_, v_u0b_3967_);
if (v___x_3974_ == 0)
{
return v___x_3974_;
}
else
{
lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; uint8_t v___x_3979_; 
v___x_3975_ = l_G2Num_PilotS3c_SQ;
v___x_3976_ = lean_obj_once(&l_G2Num_CertSJ3Y_schurS___closed__0, &l_G2Num_CertSJ3Y_schurS___closed__0_once, _init_l_G2Num_CertSJ3Y_schurS___closed__0);
v___x_3977_ = lean_int_sub(v_kap0_3969_, v_trel_3968_);
v___x_3978_ = lean_int_mul(v___x_3976_, v___x_3977_);
lean_dec(v___x_3977_);
v___x_3979_ = lean_int_dec_lt(v___x_3975_, v___x_3978_);
lean_dec(v___x_3978_);
if (v___x_3979_ == 0)
{
return v___x_3979_;
}
else
{
uint8_t v___x_3980_; 
v___x_3980_ = lean_int_dec_lt(v___x_3973_, v_kap0_3969_);
if (v___x_3980_ == 0)
{
return v___x_3980_;
}
else
{
lean_object* v_lo_3981_; uint8_t v___x_3982_; 
v_lo_3981_ = lean_ctor_get(v_ve_3970_, 0);
v___x_3982_ = lean_int_dec_lt(v___x_3973_, v_lo_3981_);
if (v___x_3982_ == 0)
{
return v___x_3982_;
}
else
{
lean_object* v___x_3983_; uint8_t v___x_3984_; 
v___x_3983_ = lean_int_mul(v___x_3976_, v_dene_3971_);
v___x_3984_ = lean_int_dec_lt(v___x_3975_, v___x_3983_);
lean_dec(v___x_3983_);
if (v___x_3984_ == 0)
{
return v___x_3984_;
}
else
{
lean_object* v_thTr_3985_; lean_object* v___x_3986_; lean_object* v_lo_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; uint8_t v___x_3991_; 
v_thTr_3985_ = lean_ctor_get(v_a_3965_, 3);
v___x_3986_ = l_G2Num_PilotS3c_SI_one;
v_lo_3987_ = lean_ctor_get(v___x_3986_, 0);
v___x_3988_ = l_Int_instInhabited;
v___x_3989_ = lean_array_get_borrowed(v___x_3988_, v_thTr_3985_, v___x_3972_);
v___x_3990_ = lean_int_sub(v_lo_3987_, v___x_3989_);
v___x_3991_ = lean_int_dec_lt(v___x_3973_, v___x_3990_);
lean_dec(v___x_3990_);
return v___x_3991_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_truncClassOkR___boxed(lean_object* v_a_3992_, lean_object* v_t_3993_){
_start:
{
uint8_t v_res_3994_; lean_object* v_r_3995_; 
v_res_3994_ = l_G2Num_CertSJ3Y_truncClassOkR(v_a_3992_, v_t_3993_);
lean_dec_ref(v_t_3993_);
lean_dec_ref(v_a_3992_);
v_r_3995_ = lean_box(v_res_3994_);
return v_r_3995_;
}
}
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_vertNormOkR(lean_object* v_t_3996_){
_start:
{
lean_object* v_dAl_3997_; lean_object* v_alo_3998_; lean_object* v_am_3999_; lean_object* v_lo_4000_; lean_object* v___x_4001_; uint8_t v___x_4002_; 
v_dAl_3997_ = lean_ctor_get(v_t_3996_, 16);
v_alo_3998_ = lean_ctor_get(v_t_3996_, 17);
v_am_3999_ = lean_ctor_get(v_t_3996_, 18);
v_lo_4000_ = lean_ctor_get(v_dAl_3997_, 0);
v___x_4001_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_4002_ = lean_int_dec_lt(v___x_4001_, v_lo_4000_);
if (v___x_4002_ == 0)
{
return v___x_4002_;
}
else
{
uint8_t v___x_4003_; 
v___x_4003_ = lean_int_dec_lt(v___x_4001_, v_am_3999_);
if (v___x_4003_ == 0)
{
return v___x_4003_;
}
else
{
uint8_t v___x_4004_; 
v___x_4004_ = lean_int_dec_lt(v___x_4001_, v_alo_3998_);
return v___x_4004_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_vertNormOkR___boxed(lean_object* v_t_4005_){
_start:
{
uint8_t v_res_4006_; lean_object* v_r_4007_; 
v_res_4006_ = l_G2Num_CertSJ3Y_vertNormOkR(v_t_4005_);
lean_dec_ref(v_t_4005_);
v_r_4007_ = lean_box(v_res_4006_);
return v_r_4007_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_deepS(lean_object* v_s5_4008_, lean_object* v_a_4009_, lean_object* v_t_4010_, lean_object* v_arep_4011_){
_start:
{
lean_object* v_lhi_4012_; lean_object* v_theta_4013_; lean_object* v_dy_4014_; lean_object* v_edv_4015_; lean_object* v_yv_4016_; lean_object* v___x_4017_; lean_object* v_lo_4018_; lean_object* v_hi_4019_; lean_object* v___x_4020_; lean_object* v___x_4021_; lean_object* v_Sn_4022_; lean_object* v___x_4023_; lean_object* v___x_4024_; lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; lean_object* v___x_4030_; lean_object* v___x_4031_; lean_object* v___x_4032_; lean_object* v___x_4033_; lean_object* v___x_4034_; lean_object* v___x_4035_; uint8_t v___x_4036_; 
v_lhi_4012_ = lean_ctor_get(v_s5_4008_, 12);
v_theta_4013_ = lean_ctor_get(v_a_4009_, 4);
v_dy_4014_ = lean_ctor_get(v_t_4010_, 5);
v_edv_4015_ = lean_ctor_get(v_t_4010_, 22);
v_yv_4016_ = lean_ctor_get(v_t_4010_, 24);
v___x_4017_ = l_G2Num_PilotS3c_SI_one;
v_lo_4018_ = lean_ctor_get(v___x_4017_, 0);
v_hi_4019_ = lean_ctor_get(v___x_4017_, 1);
v___x_4020_ = l_Int_instInhabited;
v___x_4021_ = lean_unsigned_to_nat(0u);
v_Sn_4022_ = lean_array_get_borrowed(v___x_4020_, v_lhi_4012_, v___x_4021_);
v___x_4023_ = l_G2Num_CertSJ3Y_sq2C;
v___x_4024_ = lean_array_get_borrowed(v___x_4020_, v_theta_4013_, v___x_4021_);
v___x_4025_ = lean_int_mul(v___x_4023_, v___x_4024_);
v___x_4026_ = lean_int_neg(v___x_4025_);
lean_dec(v___x_4025_);
v___x_4027_ = l_G2Num_PilotS3c_SQ;
v___x_4028_ = lean_int_ediv(v___x_4026_, v___x_4027_);
lean_dec(v___x_4026_);
v___x_4029_ = lean_int_neg(v___x_4028_);
lean_dec(v___x_4028_);
v___x_4030_ = lean_int_mul(v___x_4029_, v_yv_4016_);
v___x_4031_ = lean_int_neg(v___x_4030_);
lean_dec(v___x_4030_);
v___x_4032_ = lean_int_ediv(v___x_4031_, v___x_4027_);
lean_dec(v___x_4031_);
v___x_4033_ = lean_int_neg(v___x_4032_);
lean_dec(v___x_4032_);
v___x_4034_ = lean_int_add(v_lo_4018_, v___x_4033_);
v___x_4035_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_4036_ = lean_int_dec_lt(v___x_4035_, v___x_4034_);
if (v___x_4036_ == 0)
{
lean_object* v___x_4037_; 
lean_dec(v___x_4034_);
lean_dec(v___x_4033_);
lean_dec(v___x_4029_);
v___x_4037_ = lean_box(0);
return v___x_4037_;
}
else
{
lean_object* v___x_4038_; lean_object* v_dAa_4039_; lean_object* v___x_4040_; lean_object* v___x_4041_; lean_object* v___x_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___x_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; lean_object* v___x_4048_; lean_object* v___x_4049_; lean_object* v___x_4050_; lean_object* v_lo_4051_; lean_object* v___x_4053_; uint8_t v_isShared_4054_; uint8_t v_isSharedCheck_4147_; 
v___x_4038_ = lean_int_add(v_hi_4019_, v___x_4033_);
lean_dec(v___x_4033_);
v_dAa_4039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_dAa_4039_, 0, v___x_4034_);
lean_ctor_set(v_dAa_4039_, 1, v___x_4038_);
v___x_4040_ = lean_int_mul(v___x_4029_, v_Sn_4022_);
lean_dec(v___x_4029_);
v___x_4041_ = lean_int_neg(v___x_4040_);
lean_dec(v___x_4040_);
v___x_4042_ = lean_int_ediv(v___x_4041_, v___x_4027_);
lean_dec(v___x_4041_);
v___x_4043_ = lean_int_neg(v___x_4042_);
lean_dec(v___x_4042_);
v___x_4044_ = lean_int_mul(v___x_4043_, v_yv_4016_);
lean_dec(v___x_4043_);
v___x_4045_ = lean_int_neg(v___x_4044_);
lean_dec(v___x_4044_);
v___x_4046_ = lean_int_ediv(v___x_4045_, v___x_4027_);
lean_dec(v___x_4045_);
v___x_4047_ = lean_int_neg(v___x_4046_);
lean_dec(v___x_4046_);
v___x_4048_ = lean_int_sub(v_arep_4011_, v___x_4047_);
lean_dec(v___x_4047_);
lean_inc(v___x_4048_);
v___x_4049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4049_, 0, v___x_4048_);
lean_ctor_set(v___x_4049_, 1, v___x_4048_);
v___x_4050_ = l_G2Num_PilotS3c_SI_div(v___x_4049_, v_dAa_4039_);
v_lo_4051_ = lean_ctor_get(v___x_4050_, 0);
v_isSharedCheck_4147_ = !lean_is_exclusive(v___x_4050_);
if (v_isSharedCheck_4147_ == 0)
{
lean_object* v_unused_4148_; 
v_unused_4148_ = lean_ctor_get(v___x_4050_, 1);
lean_dec(v_unused_4148_);
v___x_4053_ = v___x_4050_;
v_isShared_4054_ = v_isSharedCheck_4147_;
goto v_resetjp_4052_;
}
else
{
lean_inc(v_lo_4051_);
lean_dec(v___x_4050_);
v___x_4053_ = lean_box(0);
v_isShared_4054_ = v_isSharedCheck_4147_;
goto v_resetjp_4052_;
}
v_resetjp_4052_:
{
lean_object* v___x_4055_; lean_object* v___x_4056_; lean_object* v___x_4057_; lean_object* v___x_4058_; lean_object* v_x_4059_; lean_object* v___x_4060_; lean_object* v___x_4061_; lean_object* v___x_4062_; lean_object* v___x_4063_; lean_object* v_am_x27_4064_; uint8_t v___x_4065_; 
v___x_4055_ = lean_int_mul(v_Sn_4022_, v_dy_4014_);
v___x_4056_ = lean_int_neg(v___x_4055_);
lean_dec(v___x_4055_);
v___x_4057_ = lean_int_ediv(v___x_4056_, v___x_4027_);
lean_dec(v___x_4056_);
v___x_4058_ = lean_int_neg(v___x_4057_);
lean_dec(v___x_4057_);
v_x_4059_ = lean_int_sub(v_lo_4051_, v___x_4058_);
lean_dec(v___x_4058_);
lean_dec(v_lo_4051_);
v___x_4060_ = lean_int_mul(v_Sn_4022_, v_edv_4015_);
v___x_4061_ = lean_int_neg(v___x_4060_);
lean_dec(v___x_4060_);
v___x_4062_ = lean_int_ediv(v___x_4061_, v___x_4027_);
lean_dec(v___x_4061_);
v___x_4063_ = lean_int_neg(v___x_4062_);
lean_dec(v___x_4062_);
v_am_x27_4064_ = lean_int_sub(v_x_4059_, v___x_4063_);
lean_dec(v___x_4063_);
v___x_4065_ = lean_int_dec_le(v_am_x27_4064_, v___x_4035_);
if (v___x_4065_ == 0)
{
uint8_t v___x_4066_; 
v___x_4066_ = lean_int_dec_le(v_x_4059_, v___x_4035_);
if (v___x_4066_ == 0)
{
lean_object* v_Aa_4068_; 
lean_inc_n(v_x_4059_, 2);
if (v_isShared_4054_ == 0)
{
lean_ctor_set(v___x_4053_, 1, v_x_4059_);
lean_ctor_set(v___x_4053_, 0, v_x_4059_);
v_Aa_4068_ = v___x_4053_;
goto v_reusejp_4067_;
}
else
{
lean_object* v_reuseFailAlloc_4144_; 
v_reuseFailAlloc_4144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4144_, 0, v_x_4059_);
lean_ctor_set(v_reuseFailAlloc_4144_, 1, v_x_4059_);
v_Aa_4068_ = v_reuseFailAlloc_4144_;
goto v_reusejp_4067_;
}
v_reusejp_4067_:
{
lean_object* v_Ma_4069_; lean_object* v_SnI_4070_; lean_object* v_yvI_4071_; lean_object* v_edvI_4072_; lean_object* v___x_4073_; lean_object* v___x_4074_; lean_object* v_hi_4075_; lean_object* v___x_4077_; uint8_t v_isShared_4078_; uint8_t v_isSharedCheck_4142_; 
lean_inc_n(v_am_x27_4064_, 2);
v_Ma_4069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_Ma_4069_, 0, v_am_x27_4064_);
lean_ctor_set(v_Ma_4069_, 1, v_am_x27_4064_);
lean_inc_n(v_Sn_4022_, 2);
v_SnI_4070_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_SnI_4070_, 0, v_Sn_4022_);
lean_ctor_set(v_SnI_4070_, 1, v_Sn_4022_);
lean_inc_n(v_yv_4016_, 2);
v_yvI_4071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_yvI_4071_, 0, v_yv_4016_);
lean_ctor_set(v_yvI_4071_, 1, v_yv_4016_);
lean_inc_n(v_edv_4015_, 2);
v_edvI_4072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_edvI_4072_, 0, v_edv_4015_);
lean_ctor_set(v_edvI_4072_, 1, v_edv_4015_);
lean_inc_ref(v_SnI_4070_);
v___x_4073_ = l_G2Num_PilotS3c_SI_mul(v_yvI_4071_, v_SnI_4070_);
lean_inc_ref(v_Ma_4069_);
v___x_4074_ = l_G2Num_PilotS3c_SI_div(v___x_4073_, v_Ma_4069_);
v_hi_4075_ = lean_ctor_get(v___x_4074_, 1);
v_isSharedCheck_4142_ = !lean_is_exclusive(v___x_4074_);
if (v_isSharedCheck_4142_ == 0)
{
lean_object* v_unused_4143_; 
v_unused_4143_ = lean_ctor_get(v___x_4074_, 0);
lean_dec(v_unused_4143_);
v___x_4077_ = v___x_4074_;
v_isShared_4078_ = v_isSharedCheck_4142_;
goto v_resetjp_4076_;
}
else
{
lean_inc(v_hi_4075_);
lean_dec(v___x_4074_);
v___x_4077_ = lean_box(0);
v_isShared_4078_ = v_isSharedCheck_4142_;
goto v_resetjp_4076_;
}
v_resetjp_4076_:
{
lean_object* v___x_4079_; lean_object* v___x_4081_; 
v___x_4079_ = lean_int_add(v_yv_4016_, v_edv_4015_);
lean_inc(v___x_4079_);
if (v_isShared_4078_ == 0)
{
lean_ctor_set(v___x_4077_, 1, v___x_4079_);
lean_ctor_set(v___x_4077_, 0, v___x_4079_);
v___x_4081_ = v___x_4077_;
goto v_reusejp_4080_;
}
else
{
lean_object* v_reuseFailAlloc_4141_; 
v_reuseFailAlloc_4141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4141_, 0, v___x_4079_);
lean_ctor_set(v_reuseFailAlloc_4141_, 1, v___x_4079_);
v___x_4081_ = v_reuseFailAlloc_4141_;
goto v_reusejp_4080_;
}
v_reusejp_4080_:
{
lean_object* v___x_4082_; lean_object* v___x_4083_; lean_object* v_hi_4084_; lean_object* v___x_4086_; uint8_t v_isShared_4087_; uint8_t v_isSharedCheck_4139_; 
v___x_4082_ = l_G2Num_PilotS3c_SI_mul(v_SnI_4070_, v___x_4081_);
lean_inc_ref(v_Ma_4069_);
v___x_4083_ = l_G2Num_PilotS3c_SI_div(v___x_4082_, v_Ma_4069_);
v_hi_4084_ = lean_ctor_get(v___x_4083_, 1);
v_isSharedCheck_4139_ = !lean_is_exclusive(v___x_4083_);
if (v_isSharedCheck_4139_ == 0)
{
lean_object* v_unused_4140_; 
v_unused_4140_ = lean_ctor_get(v___x_4083_, 0);
lean_dec(v_unused_4140_);
v___x_4086_ = v___x_4083_;
v_isShared_4087_ = v_isSharedCheck_4139_;
goto v_resetjp_4085_;
}
else
{
lean_inc(v_hi_4084_);
lean_dec(v___x_4083_);
v___x_4086_ = lean_box(0);
v_isShared_4087_ = v_isSharedCheck_4139_;
goto v_resetjp_4085_;
}
v_resetjp_4085_:
{
lean_object* v___x_4088_; lean_object* v___x_4089_; lean_object* v_lo_4090_; lean_object* v_hi_4091_; lean_object* v___x_4093_; uint8_t v_isShared_4094_; uint8_t v_isSharedCheck_4138_; 
v___x_4088_ = lean_obj_once(&l_G2Num_CertSJ3Y_schurS___closed__0, &l_G2Num_CertSJ3Y_schurS___closed__0_once, _init_l_G2Num_CertSJ3Y_schurS___closed__0);
lean_inc_ref(v_Aa_4068_);
v___x_4089_ = l_G2Num_PilotS3c_SI_smulN(v___x_4088_, v_Aa_4068_);
v_lo_4090_ = lean_ctor_get(v___x_4089_, 0);
v_hi_4091_ = lean_ctor_get(v___x_4089_, 1);
v_isSharedCheck_4138_ = !lean_is_exclusive(v___x_4089_);
if (v_isSharedCheck_4138_ == 0)
{
v___x_4093_ = v___x_4089_;
v_isShared_4094_ = v_isSharedCheck_4138_;
goto v_resetjp_4092_;
}
else
{
lean_inc(v_hi_4091_);
lean_inc(v_lo_4090_);
lean_dec(v___x_4089_);
v___x_4093_ = lean_box(0);
v_isShared_4094_ = v_isSharedCheck_4138_;
goto v_resetjp_4092_;
}
v_resetjp_4092_:
{
lean_object* v___x_4095_; lean_object* v_lo_4096_; lean_object* v_hi_4097_; lean_object* v___x_4098_; lean_object* v___x_4099_; lean_object* v___x_4100_; lean_object* v___x_4101_; lean_object* v___x_4102_; lean_object* v___x_4104_; 
v___x_4095_ = l_G2Num_PilotS3c_SI_mul(v_SnI_4070_, v_edvI_4072_);
v_lo_4096_ = lean_ctor_get(v___x_4095_, 0);
lean_inc(v_lo_4096_);
v_hi_4097_ = lean_ctor_get(v___x_4095_, 1);
lean_inc(v_hi_4097_);
lean_inc_ref(v_yvI_4071_);
v___x_4098_ = l_G2Num_PilotS3c_SI_mul(v_yvI_4071_, v_yvI_4071_);
lean_dec_ref_known(v_yvI_4071_, 2);
lean_inc_ref(v_SnI_4070_);
v___x_4099_ = l_G2Num_PilotS3c_SI_mul(v___x_4098_, v_SnI_4070_);
lean_dec_ref(v___x_4098_);
v___x_4100_ = l_G2Num_PilotS3c_SI_mul(v___x_4099_, v_SnI_4070_);
lean_dec_ref(v___x_4099_);
v___x_4101_ = lean_int_add(v_lo_4090_, v_lo_4096_);
lean_dec(v_lo_4096_);
lean_dec(v_lo_4090_);
v___x_4102_ = lean_int_add(v_hi_4091_, v_hi_4097_);
lean_dec(v_hi_4097_);
lean_dec(v_hi_4091_);
if (v_isShared_4094_ == 0)
{
lean_ctor_set(v___x_4093_, 1, v___x_4102_);
lean_ctor_set(v___x_4093_, 0, v___x_4101_);
v___x_4104_ = v___x_4093_;
goto v_reusejp_4103_;
}
else
{
lean_object* v_reuseFailAlloc_4137_; 
v_reuseFailAlloc_4137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4137_, 0, v___x_4101_);
lean_ctor_set(v_reuseFailAlloc_4137_, 1, v___x_4102_);
v___x_4104_ = v_reuseFailAlloc_4137_;
goto v_reusejp_4103_;
}
v_reusejp_4103_:
{
lean_object* v___x_4105_; lean_object* v___x_4106_; lean_object* v___x_4107_; lean_object* v___x_4108_; lean_object* v_hi_4109_; lean_object* v___x_4111_; uint8_t v_isShared_4112_; uint8_t v_isSharedCheck_4135_; 
v___x_4105_ = l_G2Num_PilotS3c_SI_mul(v___x_4100_, v___x_4104_);
lean_dec_ref(v___x_4100_);
lean_inc_ref(v_Aa_4068_);
v___x_4106_ = l_G2Num_PilotS3c_SI_div(v___x_4105_, v_Aa_4068_);
v___x_4107_ = l_G2Num_PilotS3c_SI_div(v___x_4106_, v_Aa_4068_);
lean_inc_ref(v_Ma_4069_);
v___x_4108_ = l_G2Num_PilotS3c_SI_div(v___x_4107_, v_Ma_4069_);
v_hi_4109_ = lean_ctor_get(v___x_4108_, 1);
v_isSharedCheck_4135_ = !lean_is_exclusive(v___x_4108_);
if (v_isSharedCheck_4135_ == 0)
{
lean_object* v_unused_4136_; 
v_unused_4136_ = lean_ctor_get(v___x_4108_, 0);
lean_dec(v_unused_4136_);
v___x_4111_ = v___x_4108_;
v_isShared_4112_ = v_isSharedCheck_4135_;
goto v_resetjp_4110_;
}
else
{
lean_inc(v_hi_4109_);
lean_dec(v___x_4108_);
v___x_4111_ = lean_box(0);
v_isShared_4112_ = v_isSharedCheck_4135_;
goto v_resetjp_4110_;
}
v_resetjp_4110_:
{
lean_object* v___x_4113_; lean_object* v___x_4114_; lean_object* v___x_4115_; lean_object* v_br_4116_; lean_object* v___x_4117_; lean_object* v___x_4119_; 
v___x_4113_ = lean_int_add(v_hi_4019_, v_hi_4075_);
v___x_4114_ = lean_int_add(v___x_4113_, v_hi_4084_);
lean_dec(v_hi_4084_);
lean_dec(v___x_4113_);
v___x_4115_ = lean_int_add(v___x_4114_, v_hi_4075_);
lean_dec(v_hi_4075_);
lean_dec(v___x_4114_);
v_br_4116_ = lean_int_add(v___x_4115_, v_hi_4109_);
lean_dec(v_hi_4109_);
lean_dec(v___x_4115_);
v___x_4117_ = l_G2Num_PilotS3c_SI_div(v___x_4095_, v_Ma_4069_);
lean_inc(v_br_4116_);
if (v_isShared_4112_ == 0)
{
lean_ctor_set(v___x_4111_, 1, v_br_4116_);
lean_ctor_set(v___x_4111_, 0, v_br_4116_);
v___x_4119_ = v___x_4111_;
goto v_reusejp_4118_;
}
else
{
lean_object* v_reuseFailAlloc_4134_; 
v_reuseFailAlloc_4134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4134_, 0, v_br_4116_);
lean_ctor_set(v_reuseFailAlloc_4134_, 1, v_br_4116_);
v___x_4119_ = v_reuseFailAlloc_4134_;
goto v_reusejp_4118_;
}
v_reusejp_4118_:
{
lean_object* v___x_4120_; lean_object* v_hi_4121_; lean_object* v___x_4123_; uint8_t v_isShared_4124_; uint8_t v_isSharedCheck_4132_; 
v___x_4120_ = l_G2Num_PilotS3c_SI_mul(v___x_4117_, v___x_4119_);
lean_dec_ref(v___x_4117_);
v_hi_4121_ = lean_ctor_get(v___x_4120_, 1);
v_isSharedCheck_4132_ = !lean_is_exclusive(v___x_4120_);
if (v_isSharedCheck_4132_ == 0)
{
lean_object* v_unused_4133_; 
v_unused_4133_ = lean_ctor_get(v___x_4120_, 0);
lean_dec(v_unused_4133_);
v___x_4123_ = v___x_4120_;
v_isShared_4124_ = v_isSharedCheck_4132_;
goto v_resetjp_4122_;
}
else
{
lean_inc(v_hi_4121_);
lean_dec(v___x_4120_);
v___x_4123_ = lean_box(0);
v_isShared_4124_ = v_isSharedCheck_4132_;
goto v_resetjp_4122_;
}
v_resetjp_4122_:
{
lean_object* v___x_4126_; 
if (v_isShared_4124_ == 0)
{
lean_ctor_set(v___x_4123_, 0, v_am_x27_4064_);
v___x_4126_ = v___x_4123_;
goto v_reusejp_4125_;
}
else
{
lean_object* v_reuseFailAlloc_4131_; 
v_reuseFailAlloc_4131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4131_, 0, v_am_x27_4064_);
lean_ctor_set(v_reuseFailAlloc_4131_, 1, v_hi_4121_);
v___x_4126_ = v_reuseFailAlloc_4131_;
goto v_reusejp_4125_;
}
v_reusejp_4125_:
{
lean_object* v___x_4128_; 
if (v_isShared_4087_ == 0)
{
lean_ctor_set(v___x_4086_, 1, v___x_4126_);
lean_ctor_set(v___x_4086_, 0, v_x_4059_);
v___x_4128_ = v___x_4086_;
goto v_reusejp_4127_;
}
else
{
lean_object* v_reuseFailAlloc_4130_; 
v_reuseFailAlloc_4130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4130_, 0, v_x_4059_);
lean_ctor_set(v_reuseFailAlloc_4130_, 1, v___x_4126_);
v___x_4128_ = v_reuseFailAlloc_4130_;
goto v_reusejp_4127_;
}
v_reusejp_4127_:
{
lean_object* v___x_4129_; 
v___x_4129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4129_, 0, v___x_4128_);
return v___x_4129_;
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
else
{
lean_object* v___x_4145_; 
lean_dec(v_am_x27_4064_);
lean_dec(v_x_4059_);
lean_del_object(v___x_4053_);
v___x_4145_ = lean_box(0);
return v___x_4145_;
}
}
else
{
lean_object* v___x_4146_; 
lean_dec(v_am_x27_4064_);
lean_dec(v_x_4059_);
lean_del_object(v___x_4053_);
v___x_4146_ = lean_box(0);
return v___x_4146_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_deepS___boxed(lean_object* v_s5_4149_, lean_object* v_a_4150_, lean_object* v_t_4151_, lean_object* v_arep_4152_){
_start:
{
lean_object* v_res_4153_; 
v_res_4153_ = l_G2Num_CertSJ3Y_deepS(v_s5_4149_, v_a_4150_, v_t_4151_, v_arep_4152_);
lean_dec(v_arep_4152_);
lean_dec_ref(v_t_4151_);
lean_dec_ref(v_a_4150_);
lean_dec_ref(v_s5_4149_);
return v_res_4153_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_CertSJ3Y_deepFoldS_spec__0(lean_object* v_s5_4154_, lean_object* v_a_4155_, lean_object* v_t_4156_, lean_object* v_x_4157_, lean_object* v_x_4158_){
_start:
{
if (lean_obj_tag(v_x_4158_) == 0)
{
lean_object* v___x_4159_; 
v___x_4159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4159_, 0, v_x_4157_);
return v___x_4159_;
}
else
{
lean_object* v_head_4160_; lean_object* v_tail_4161_; lean_object* v___x_4163_; uint8_t v_isShared_4164_; uint8_t v_isSharedCheck_4198_; 
v_head_4160_ = lean_ctor_get(v_x_4158_, 0);
v_tail_4161_ = lean_ctor_get(v_x_4158_, 1);
v_isSharedCheck_4198_ = !lean_is_exclusive(v_x_4158_);
if (v_isSharedCheck_4198_ == 0)
{
v___x_4163_ = v_x_4158_;
v_isShared_4164_ = v_isSharedCheck_4198_;
goto v_resetjp_4162_;
}
else
{
lean_inc(v_tail_4161_);
lean_inc(v_head_4160_);
lean_dec(v_x_4158_);
v___x_4163_ = lean_box(0);
v_isShared_4164_ = v_isSharedCheck_4198_;
goto v_resetjp_4162_;
}
v_resetjp_4162_:
{
lean_object* v___y_4166_; lean_object* v___y_4167_; lean_object* v___y_4168_; lean_object* v_arep_4174_; 
v_arep_4174_ = lean_ctor_get(v_head_4160_, 10);
lean_inc(v_arep_4174_);
lean_dec(v_head_4160_);
if (lean_obj_tag(v_arep_4174_) == 0)
{
lean_del_object(v___x_4163_);
v_x_4158_ = v_tail_4161_;
goto _start;
}
else
{
lean_object* v_val_4176_; lean_object* v___x_4177_; 
v_val_4176_ = lean_ctor_get(v_arep_4174_, 0);
lean_inc(v_val_4176_);
lean_dec_ref_known(v_arep_4174_, 1);
v___x_4177_ = l_G2Num_CertSJ3Y_deepS(v_s5_4154_, v_a_4155_, v_t_4156_, v_val_4176_);
lean_dec(v_val_4176_);
if (lean_obj_tag(v___x_4177_) == 0)
{
lean_del_object(v___x_4163_);
lean_dec_ref(v_x_4157_);
if (lean_obj_tag(v___x_4177_) == 0)
{
lean_dec(v_tail_4161_);
return v___x_4177_;
}
else
{
lean_object* v_val_4178_; 
v_val_4178_ = lean_ctor_get(v___x_4177_, 0);
lean_inc(v_val_4178_);
lean_dec_ref_known(v___x_4177_, 1);
v_x_4157_ = v_val_4178_;
v_x_4158_ = v_tail_4161_;
goto _start;
}
}
else
{
lean_object* v_val_4180_; lean_object* v_snd_4181_; lean_object* v_fst_4182_; lean_object* v_fst_4183_; lean_object* v_snd_4184_; lean_object* v_snd_4186_; lean_object* v___y_4187_; lean_object* v___y_4188_; lean_object* v_fst_4190_; lean_object* v_snd_4191_; lean_object* v___y_4193_; uint8_t v___x_4197_; 
v_val_4180_ = lean_ctor_get(v___x_4177_, 0);
lean_inc(v_val_4180_);
lean_dec_ref_known(v___x_4177_, 1);
v_snd_4181_ = lean_ctor_get(v_val_4180_, 1);
lean_inc(v_snd_4181_);
v_fst_4182_ = lean_ctor_get(v_val_4180_, 0);
lean_inc(v_fst_4182_);
lean_dec(v_val_4180_);
v_fst_4183_ = lean_ctor_get(v_snd_4181_, 0);
lean_inc(v_fst_4183_);
v_snd_4184_ = lean_ctor_get(v_snd_4181_, 1);
lean_inc(v_snd_4184_);
lean_dec(v_snd_4181_);
v_fst_4190_ = lean_ctor_get(v_x_4157_, 0);
lean_inc(v_fst_4190_);
v_snd_4191_ = lean_ctor_get(v_x_4157_, 1);
lean_inc(v_snd_4191_);
lean_dec_ref(v_x_4157_);
v___x_4197_ = lean_int_dec_le(v_fst_4190_, v_snd_4184_);
if (v___x_4197_ == 0)
{
lean_dec(v_snd_4184_);
v___y_4193_ = v_fst_4190_;
goto v___jp_4192_;
}
else
{
lean_dec(v_fst_4190_);
v___y_4193_ = v_snd_4184_;
goto v___jp_4192_;
}
v___jp_4185_:
{
uint8_t v___x_4189_; 
v___x_4189_ = lean_int_dec_le(v_snd_4186_, v_fst_4183_);
if (v___x_4189_ == 0)
{
lean_dec(v_snd_4186_);
v___y_4166_ = v___y_4188_;
v___y_4167_ = v___y_4187_;
v___y_4168_ = v_fst_4183_;
goto v___jp_4165_;
}
else
{
lean_dec(v_fst_4183_);
v___y_4166_ = v___y_4188_;
v___y_4167_ = v___y_4187_;
v___y_4168_ = v_snd_4186_;
goto v___jp_4165_;
}
}
v___jp_4192_:
{
lean_object* v_fst_4194_; lean_object* v_snd_4195_; uint8_t v___x_4196_; 
v_fst_4194_ = lean_ctor_get(v_snd_4191_, 0);
lean_inc(v_fst_4194_);
v_snd_4195_ = lean_ctor_get(v_snd_4191_, 1);
lean_inc(v_snd_4195_);
lean_dec(v_snd_4191_);
v___x_4196_ = lean_int_dec_le(v_fst_4194_, v_fst_4182_);
if (v___x_4196_ == 0)
{
lean_dec(v_fst_4194_);
v_snd_4186_ = v_snd_4195_;
v___y_4187_ = v___y_4193_;
v___y_4188_ = v_fst_4182_;
goto v___jp_4185_;
}
else
{
lean_dec(v_fst_4182_);
v_snd_4186_ = v_snd_4195_;
v___y_4187_ = v___y_4193_;
v___y_4188_ = v_fst_4194_;
goto v___jp_4185_;
}
}
}
}
v___jp_4165_:
{
lean_object* v___x_4170_; 
if (v_isShared_4164_ == 0)
{
lean_ctor_set_tag(v___x_4163_, 0);
lean_ctor_set(v___x_4163_, 1, v___y_4168_);
lean_ctor_set(v___x_4163_, 0, v___y_4166_);
v___x_4170_ = v___x_4163_;
goto v_reusejp_4169_;
}
else
{
lean_object* v_reuseFailAlloc_4173_; 
v_reuseFailAlloc_4173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4173_, 0, v___y_4166_);
lean_ctor_set(v_reuseFailAlloc_4173_, 1, v___y_4168_);
v___x_4170_ = v_reuseFailAlloc_4173_;
goto v_reusejp_4169_;
}
v_reusejp_4169_:
{
lean_object* v___x_4171_; 
v___x_4171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4171_, 0, v___y_4167_);
lean_ctor_set(v___x_4171_, 1, v___x_4170_);
v_x_4157_ = v___x_4171_;
v_x_4158_ = v_tail_4161_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_CertSJ3Y_deepFoldS_spec__0___boxed(lean_object* v_s5_4199_, lean_object* v_a_4200_, lean_object* v_t_4201_, lean_object* v_x_4202_, lean_object* v_x_4203_){
_start:
{
lean_object* v_res_4204_; 
v_res_4204_ = l_List_foldlM___at___00G2Num_CertSJ3Y_deepFoldS_spec__0(v_s5_4199_, v_a_4200_, v_t_4201_, v_x_4202_, v_x_4203_);
lean_dec_ref(v_t_4201_);
lean_dec_ref(v_a_4200_);
lean_dec_ref(v_s5_4199_);
return v_res_4204_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_deepFoldS___closed__0(void){
_start:
{
lean_object* v___x_4205_; lean_object* v___x_4206_; 
v___x_4205_ = l_G2Num_PilotS3c_SI_BIG;
v___x_4206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4206_, 0, v___x_4205_);
lean_ctor_set(v___x_4206_, 1, v___x_4205_);
return v___x_4206_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_deepFoldS___closed__1(void){
_start:
{
lean_object* v___x_4207_; lean_object* v___x_4208_; lean_object* v___x_4209_; 
v___x_4207_ = lean_obj_once(&l_G2Num_CertSJ3Y_deepFoldS___closed__0, &l_G2Num_CertSJ3Y_deepFoldS___closed__0_once, _init_l_G2Num_CertSJ3Y_deepFoldS___closed__0);
v___x_4208_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_4209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4209_, 0, v___x_4208_);
lean_ctor_set(v___x_4209_, 1, v___x_4207_);
return v___x_4209_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_deepFoldS(lean_object* v_s5_4210_, lean_object* v_a_4211_, lean_object* v_t_4212_, lean_object* v_data0_4213_){
_start:
{
lean_object* v___x_4214_; lean_object* v___x_4215_; lean_object* v___x_4216_; 
v___x_4214_ = lean_obj_once(&l_G2Num_CertSJ3Y_deepFoldS___closed__1, &l_G2Num_CertSJ3Y_deepFoldS___closed__1_once, _init_l_G2Num_CertSJ3Y_deepFoldS___closed__1);
v___x_4215_ = lean_array_to_list(v_data0_4213_);
v___x_4216_ = l_List_foldlM___at___00G2Num_CertSJ3Y_deepFoldS_spec__0(v_s5_4210_, v_a_4211_, v_t_4212_, v___x_4214_, v___x_4215_);
return v___x_4216_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_deepFoldS___boxed(lean_object* v_s5_4217_, lean_object* v_a_4218_, lean_object* v_t_4219_, lean_object* v_data0_4220_){
_start:
{
lean_object* v_res_4221_; 
v_res_4221_ = l_G2Num_CertSJ3Y_deepFoldS(v_s5_4217_, v_a_4218_, v_t_4219_, v_data0_4220_);
lean_dec_ref(v_t_4219_);
lean_dec_ref(v_a_4218_);
lean_dec_ref(v_s5_4217_);
return v_res_4221_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_dRyS(lean_object* v_s5_4222_, lean_object* v_t_4223_, lean_object* v_av_4224_, lean_object* v_amv_4225_){
_start:
{
lean_object* v_rTf_4226_; lean_object* v_edv_4227_; lean_object* v_yv_4228_; lean_object* v___x_4229_; lean_object* v_lhi_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4238_; lean_object* v_lo_4239_; lean_object* v_hi_4240_; lean_object* v___x_4241_; lean_object* v___x_4242_; lean_object* v_lo_4243_; lean_object* v_hi_4244_; lean_object* v___x_4246_; uint8_t v_isShared_4247_; uint8_t v_isSharedCheck_4259_; 
v_rTf_4226_ = lean_ctor_get(v_t_4223_, 6);
v_edv_4227_ = lean_ctor_get(v_t_4223_, 22);
v_yv_4228_ = lean_ctor_get(v_t_4223_, 24);
lean_inc_n(v_rTf_4226_, 2);
v___x_4229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4229_, 0, v_rTf_4226_);
lean_ctor_set(v___x_4229_, 1, v_rTf_4226_);
v_lhi_4230_ = lean_ctor_get(v_s5_4222_, 12);
v___x_4231_ = l_Int_instInhabited;
v___x_4232_ = lean_unsigned_to_nat(0u);
v___x_4233_ = lean_array_get_borrowed(v___x_4231_, v_lhi_4230_, v___x_4232_);
lean_inc_n(v___x_4233_, 2);
v___x_4234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4234_, 0, v___x_4233_);
lean_ctor_set(v___x_4234_, 1, v___x_4233_);
lean_inc(v_amv_4225_);
v___x_4235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4235_, 0, v_amv_4225_);
lean_ctor_set(v___x_4235_, 1, v_amv_4225_);
v___x_4236_ = l_G2Num_PilotS3c_SI_one;
lean_inc_n(v_yv_4228_, 2);
v___x_4237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4237_, 0, v_yv_4228_);
lean_ctor_set(v___x_4237_, 1, v_yv_4228_);
lean_inc(v_av_4224_);
v___x_4238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4238_, 0, v_av_4224_);
lean_ctor_set(v___x_4238_, 1, v_av_4224_);
v_lo_4239_ = lean_ctor_get(v___x_4236_, 0);
v_hi_4240_ = lean_ctor_get(v___x_4236_, 1);
v___x_4241_ = l_G2Num_PilotS3c_SI_mul(v___x_4234_, v___x_4237_);
v___x_4242_ = l_G2Num_PilotS3c_SI_div(v___x_4241_, v___x_4238_);
v_lo_4243_ = lean_ctor_get(v___x_4242_, 0);
v_hi_4244_ = lean_ctor_get(v___x_4242_, 1);
v_isSharedCheck_4259_ = !lean_is_exclusive(v___x_4242_);
if (v_isSharedCheck_4259_ == 0)
{
v___x_4246_ = v___x_4242_;
v_isShared_4247_ = v_isSharedCheck_4259_;
goto v_resetjp_4245_;
}
else
{
lean_inc(v_hi_4244_);
lean_inc(v_lo_4243_);
lean_dec(v___x_4242_);
v___x_4246_ = lean_box(0);
v_isShared_4247_ = v_isSharedCheck_4259_;
goto v_resetjp_4245_;
}
v_resetjp_4245_:
{
lean_object* v___x_4248_; lean_object* v___x_4249_; lean_object* v___x_4250_; lean_object* v___x_4251_; lean_object* v___x_4253_; 
v___x_4248_ = l_G2Num_PilotS3c_SI_mul(v___x_4229_, v___x_4234_);
lean_dec_ref_known(v___x_4229_, 2);
v___x_4249_ = l_G2Num_PilotS3c_SI_div(v___x_4248_, v___x_4235_);
v___x_4250_ = lean_int_add(v_lo_4239_, v_lo_4243_);
lean_dec(v_lo_4243_);
v___x_4251_ = lean_int_add(v_hi_4240_, v_hi_4244_);
lean_dec(v_hi_4244_);
if (v_isShared_4247_ == 0)
{
lean_ctor_set(v___x_4246_, 1, v___x_4251_);
lean_ctor_set(v___x_4246_, 0, v___x_4250_);
v___x_4253_ = v___x_4246_;
goto v_reusejp_4252_;
}
else
{
lean_object* v_reuseFailAlloc_4258_; 
v_reuseFailAlloc_4258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4258_, 0, v___x_4250_);
lean_ctor_set(v_reuseFailAlloc_4258_, 1, v___x_4251_);
v___x_4253_ = v_reuseFailAlloc_4258_;
goto v_reusejp_4252_;
}
v_reusejp_4252_:
{
lean_object* v___x_4254_; lean_object* v___x_4255_; lean_object* v___x_4256_; lean_object* v_hi_4257_; 
v___x_4254_ = l_G2Num_PilotS3c_SI_mul(v___x_4249_, v___x_4253_);
lean_dec_ref(v___x_4249_);
lean_inc_n(v_edv_4227_, 2);
v___x_4255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4255_, 0, v_edv_4227_);
lean_ctor_set(v___x_4255_, 1, v_edv_4227_);
v___x_4256_ = l_G2Num_PilotS3c_SI_mul(v___x_4254_, v___x_4255_);
lean_dec_ref(v___x_4254_);
v_hi_4257_ = lean_ctor_get(v___x_4256_, 1);
lean_inc(v_hi_4257_);
lean_dec_ref(v___x_4256_);
return v_hi_4257_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_dRyS___boxed(lean_object* v_s5_4260_, lean_object* v_t_4261_, lean_object* v_av_4262_, lean_object* v_amv_4263_){
_start:
{
lean_object* v_res_4264_; 
v_res_4264_ = l_G2Num_CertSJ3Y_dRyS(v_s5_4260_, v_t_4261_, v_av_4262_, v_amv_4263_);
lean_dec_ref(v_t_4261_);
lean_dec_ref(v_s5_4260_);
return v_res_4264_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_dataFS_spec__1(lean_object* v_r_4265_, lean_object* v_t_4266_, lean_object* v_a_4267_, lean_object* v___x_4268_, lean_object* v___x_4269_, lean_object* v___x_4270_, lean_object* v_etah_4271_, lean_object* v_etav_4272_, size_t v_sz_4273_, size_t v_i_4274_, lean_object* v_bs_4275_){
_start:
{
uint8_t v___x_4276_; 
v___x_4276_ = lean_usize_dec_lt(v_i_4274_, v_sz_4273_);
if (v___x_4276_ == 0)
{
lean_dec(v___x_4269_);
lean_dec(v___x_4268_);
return v_bs_4275_;
}
else
{
lean_object* v_v_4277_; lean_object* v_typ_4278_; lean_object* v_pos_4279_; lean_object* v_al_4280_; lean_object* v_alf_4281_; lean_object* v_nut_4282_; lean_object* v_neps_4283_; lean_object* v_q5_4284_; lean_object* v_nutf_4285_; lean_object* v_du_4286_; lean_object* v_arep_4287_; lean_object* v_L1_4288_; lean_object* v_LE_4289_; lean_object* v___x_4291_; uint8_t v_isShared_4292_; uint8_t v_isSharedCheck_4343_; 
v_v_4277_ = lean_array_uget(v_bs_4275_, v_i_4274_);
v_typ_4278_ = lean_ctor_get(v_v_4277_, 0);
v_pos_4279_ = lean_ctor_get(v_v_4277_, 1);
v_al_4280_ = lean_ctor_get(v_v_4277_, 2);
v_alf_4281_ = lean_ctor_get(v_v_4277_, 3);
v_nut_4282_ = lean_ctor_get(v_v_4277_, 4);
v_neps_4283_ = lean_ctor_get(v_v_4277_, 5);
v_q5_4284_ = lean_ctor_get(v_v_4277_, 6);
v_nutf_4285_ = lean_ctor_get(v_v_4277_, 7);
v_du_4286_ = lean_ctor_get(v_v_4277_, 8);
v_arep_4287_ = lean_ctor_get(v_v_4277_, 10);
v_L1_4288_ = lean_ctor_get(v_v_4277_, 11);
v_LE_4289_ = lean_ctor_get(v_v_4277_, 12);
v_isSharedCheck_4343_ = !lean_is_exclusive(v_v_4277_);
if (v_isSharedCheck_4343_ == 0)
{
lean_object* v_unused_4344_; 
v_unused_4344_ = lean_ctor_get(v_v_4277_, 9);
lean_dec(v_unused_4344_);
v___x_4291_ = v_v_4277_;
v_isShared_4292_ = v_isSharedCheck_4343_;
goto v_resetjp_4290_;
}
else
{
lean_inc(v_LE_4289_);
lean_inc(v_L1_4288_);
lean_inc(v_arep_4287_);
lean_inc(v_du_4286_);
lean_inc(v_nutf_4285_);
lean_inc(v_q5_4284_);
lean_inc(v_neps_4283_);
lean_inc(v_nut_4282_);
lean_inc(v_alf_4281_);
lean_inc(v_al_4280_);
lean_inc(v_pos_4279_);
lean_inc(v_typ_4278_);
lean_dec(v_v_4277_);
v___x_4291_ = lean_box(0);
v_isShared_4292_ = v_isSharedCheck_4343_;
goto v_resetjp_4290_;
}
v_resetjp_4290_:
{
lean_object* v_II_4293_; lean_object* v___x_4294_; lean_object* v_bs_x27_4295_; lean_object* v___y_4297_; lean_object* v___y_4298_; lean_object* v___y_4299_; lean_object* v___y_4300_; lean_object* v___y_4301_; lean_object* v___x_4315_; lean_object* v___x_4316_; uint8_t v___x_4317_; lean_object* v___y_4319_; lean_object* v___y_4320_; lean_object* v___y_4321_; uint8_t v___y_4329_; lean_object* v___y_4330_; lean_object* v___y_4331_; lean_object* v___y_4335_; 
v_II_4293_ = lean_ctor_get(v_r_4265_, 24);
v___x_4294_ = lean_unsigned_to_nat(0u);
v_bs_x27_4295_ = lean_array_uset(v_bs_4275_, v_i_4274_, v___x_4294_);
v___x_4315_ = lean_unsigned_to_nat(1u);
v___x_4316_ = lean_nat_add(v_II_4293_, v___x_4315_);
v___x_4317_ = lean_nat_dec_eq(v_pos_4279_, v___x_4316_);
if (v___x_4317_ == 0)
{
lean_object* v___x_4340_; 
v___x_4340_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___y_4335_ = v___x_4340_;
goto v___jp_4334_;
}
else
{
lean_object* v___x_4341_; uint8_t v___x_4342_; 
v___x_4341_ = lean_unsigned_to_nat(3u);
v___x_4342_ = lean_nat_dec_le(v___x_4341_, v_typ_4278_);
if (v___x_4342_ == 0)
{
v___y_4335_ = v_etah_4271_;
goto v___jp_4334_;
}
else
{
v___y_4335_ = v_etav_4272_;
goto v___jp_4334_;
}
}
v___jp_4296_:
{
lean_object* v_dy_4302_; lean_object* v___x_4303_; lean_object* v___x_4304_; lean_object* v___x_4305_; lean_object* v___x_4306_; lean_object* v___x_4307_; lean_object* v___x_4309_; 
v_dy_4302_ = lean_ctor_get(v_t_4266_, 5);
v___x_4303_ = lean_int_add(v___y_4301_, v_dy_4302_);
lean_dec(v___y_4301_);
v___x_4304_ = lean_int_add(v_q5_4284_, v___y_4297_);
lean_dec(v_q5_4284_);
v___x_4305_ = lean_int_add(v___x_4304_, v___y_4298_);
lean_dec(v___x_4304_);
v___x_4306_ = lean_int_add(v_du_4286_, v___y_4297_);
v___x_4307_ = lean_int_add(v___x_4306_, v___y_4298_);
lean_dec(v___x_4306_);
if (v_isShared_4292_ == 0)
{
lean_ctor_set(v___x_4291_, 9, v___x_4307_);
lean_ctor_set(v___x_4291_, 6, v___x_4305_);
lean_ctor_set(v___x_4291_, 5, v___x_4303_);
lean_ctor_set(v___x_4291_, 4, v___y_4299_);
lean_ctor_set(v___x_4291_, 2, v___y_4300_);
v___x_4309_ = v___x_4291_;
goto v_reusejp_4308_;
}
else
{
lean_object* v_reuseFailAlloc_4314_; 
v_reuseFailAlloc_4314_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_4314_, 0, v_typ_4278_);
lean_ctor_set(v_reuseFailAlloc_4314_, 1, v_pos_4279_);
lean_ctor_set(v_reuseFailAlloc_4314_, 2, v___y_4300_);
lean_ctor_set(v_reuseFailAlloc_4314_, 3, v_alf_4281_);
lean_ctor_set(v_reuseFailAlloc_4314_, 4, v___y_4299_);
lean_ctor_set(v_reuseFailAlloc_4314_, 5, v___x_4303_);
lean_ctor_set(v_reuseFailAlloc_4314_, 6, v___x_4305_);
lean_ctor_set(v_reuseFailAlloc_4314_, 7, v_nutf_4285_);
lean_ctor_set(v_reuseFailAlloc_4314_, 8, v_du_4286_);
lean_ctor_set(v_reuseFailAlloc_4314_, 9, v___x_4307_);
lean_ctor_set(v_reuseFailAlloc_4314_, 10, v_arep_4287_);
lean_ctor_set(v_reuseFailAlloc_4314_, 11, v_L1_4288_);
lean_ctor_set(v_reuseFailAlloc_4314_, 12, v_LE_4289_);
v___x_4309_ = v_reuseFailAlloc_4314_;
goto v_reusejp_4308_;
}
v_reusejp_4308_:
{
size_t v___x_4310_; size_t v___x_4311_; lean_object* v___x_4312_; 
v___x_4310_ = ((size_t)1ULL);
v___x_4311_ = lean_usize_add(v_i_4274_, v___x_4310_);
v___x_4312_ = lean_array_uset(v_bs_x27_4295_, v_i_4274_, v___x_4309_);
v_i_4274_ = v___x_4311_;
v_bs_4275_ = v___x_4312_;
goto _start;
}
}
v___jp_4318_:
{
size_t v_sz_4322_; size_t v___x_4323_; lean_object* v___x_4324_; lean_object* v___x_4325_; lean_object* v___x_4326_; 
v_sz_4322_ = lean_array_size(v_al_4280_);
v___x_4323_ = ((size_t)0ULL);
v___x_4324_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotS3c_checkInterval_spec__50(v___y_4320_, v___y_4319_, v_sz_4322_, v___x_4323_, v_al_4280_);
v___x_4325_ = lean_int_add(v_nut_4282_, v___y_4321_);
lean_dec(v_nut_4282_);
v___x_4326_ = lean_int_add(v___x_4325_, v___y_4319_);
lean_dec(v___x_4325_);
if (v___x_4317_ == 0)
{
lean_dec(v___x_4316_);
v___y_4297_ = v___y_4321_;
v___y_4298_ = v___y_4319_;
v___y_4299_ = v___x_4326_;
v___y_4300_ = v___x_4324_;
v___y_4301_ = v_neps_4283_;
goto v___jp_4296_;
}
else
{
lean_object* v___x_4327_; 
lean_dec(v_neps_4283_);
lean_inc(v___x_4269_);
lean_inc(v___x_4268_);
v___x_4327_ = l_G2Num_CertSJ3Y_geoG(v_a_4267_, v___x_4268_, v___x_4269_, v___x_4270_, v___x_4316_);
v___y_4297_ = v___y_4321_;
v___y_4298_ = v___y_4319_;
v___y_4299_ = v___x_4326_;
v___y_4300_ = v___x_4324_;
v___y_4301_ = v___x_4327_;
goto v___jp_4296_;
}
}
v___jp_4328_:
{
if (v___y_4329_ == 0)
{
lean_object* v_nfzh_4332_; 
v_nfzh_4332_ = lean_ctor_get(v_t_4266_, 14);
v___y_4319_ = v___y_4330_;
v___y_4320_ = v___y_4331_;
v___y_4321_ = v_nfzh_4332_;
goto v___jp_4318_;
}
else
{
lean_object* v_nfzv_4333_; 
v_nfzv_4333_ = lean_ctor_get(v_t_4266_, 19);
v___y_4319_ = v___y_4330_;
v___y_4320_ = v___y_4331_;
v___y_4321_ = v_nfzv_4333_;
goto v___jp_4318_;
}
}
v___jp_4334_:
{
lean_object* v___x_4336_; uint8_t v___x_4337_; 
v___x_4336_ = lean_unsigned_to_nat(3u);
v___x_4337_ = lean_nat_dec_le(v___x_4336_, v_typ_4278_);
if (v___x_4337_ == 0)
{
lean_object* v_tfzh_4338_; 
v_tfzh_4338_ = lean_ctor_get(v_t_4266_, 15);
v___y_4329_ = v___x_4337_;
v___y_4330_ = v___y_4335_;
v___y_4331_ = v_tfzh_4338_;
goto v___jp_4328_;
}
else
{
lean_object* v_nfzv_4339_; 
v_nfzv_4339_ = lean_ctor_get(v_t_4266_, 19);
v___y_4329_ = v___x_4337_;
v___y_4330_ = v___y_4335_;
v___y_4331_ = v_nfzv_4339_;
goto v___jp_4328_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_dataFS_spec__1___boxed(lean_object* v_r_4345_, lean_object* v_t_4346_, lean_object* v_a_4347_, lean_object* v___x_4348_, lean_object* v___x_4349_, lean_object* v___x_4350_, lean_object* v_etah_4351_, lean_object* v_etav_4352_, lean_object* v_sz_4353_, lean_object* v_i_4354_, lean_object* v_bs_4355_){
_start:
{
size_t v_sz_boxed_4356_; size_t v_i_boxed_4357_; lean_object* v_res_4358_; 
v_sz_boxed_4356_ = lean_unbox_usize(v_sz_4353_);
lean_dec(v_sz_4353_);
v_i_boxed_4357_ = lean_unbox_usize(v_i_4354_);
lean_dec(v_i_4354_);
v_res_4358_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_dataFS_spec__1(v_r_4345_, v_t_4346_, v_a_4347_, v___x_4348_, v___x_4349_, v___x_4350_, v_etah_4351_, v_etav_4352_, v_sz_boxed_4356_, v_i_boxed_4357_, v_bs_4355_);
lean_dec(v_etav_4352_);
lean_dec(v_etah_4351_);
lean_dec(v___x_4350_);
lean_dec_ref(v_a_4347_);
lean_dec_ref(v_t_4346_);
lean_dec_ref(v_r_4345_);
return v_res_4358_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_dataFS_spec__0(lean_object* v_a_4359_, lean_object* v___x_4360_, lean_object* v___x_4361_, lean_object* v___x_4362_, size_t v_sz_4363_, size_t v_i_4364_, lean_object* v_bs_4365_){
_start:
{
uint8_t v___x_4366_; 
v___x_4366_ = lean_usize_dec_lt(v_i_4364_, v_sz_4363_);
if (v___x_4366_ == 0)
{
lean_dec(v___x_4361_);
lean_dec(v___x_4360_);
return v_bs_4365_;
}
else
{
lean_object* v_v_4367_; lean_object* v_typ_4368_; lean_object* v_pos_4369_; lean_object* v_al_4370_; lean_object* v_alf_4371_; lean_object* v_nut_4372_; lean_object* v_neps_4373_; lean_object* v_q5_4374_; lean_object* v_nutf_4375_; lean_object* v_du_4376_; lean_object* v_dB_4377_; lean_object* v_arep_4378_; lean_object* v_L1_4379_; lean_object* v_LE_4380_; lean_object* v___x_4382_; uint8_t v_isShared_4383_; uint8_t v_isSharedCheck_4397_; 
v_v_4367_ = lean_array_uget(v_bs_4365_, v_i_4364_);
v_typ_4368_ = lean_ctor_get(v_v_4367_, 0);
v_pos_4369_ = lean_ctor_get(v_v_4367_, 1);
v_al_4370_ = lean_ctor_get(v_v_4367_, 2);
v_alf_4371_ = lean_ctor_get(v_v_4367_, 3);
v_nut_4372_ = lean_ctor_get(v_v_4367_, 4);
v_neps_4373_ = lean_ctor_get(v_v_4367_, 5);
v_q5_4374_ = lean_ctor_get(v_v_4367_, 6);
v_nutf_4375_ = lean_ctor_get(v_v_4367_, 7);
v_du_4376_ = lean_ctor_get(v_v_4367_, 8);
v_dB_4377_ = lean_ctor_get(v_v_4367_, 9);
v_arep_4378_ = lean_ctor_get(v_v_4367_, 10);
v_L1_4379_ = lean_ctor_get(v_v_4367_, 11);
v_LE_4380_ = lean_ctor_get(v_v_4367_, 12);
v_isSharedCheck_4397_ = !lean_is_exclusive(v_v_4367_);
if (v_isSharedCheck_4397_ == 0)
{
v___x_4382_ = v_v_4367_;
v_isShared_4383_ = v_isSharedCheck_4397_;
goto v_resetjp_4381_;
}
else
{
lean_inc(v_LE_4380_);
lean_inc(v_L1_4379_);
lean_inc(v_arep_4378_);
lean_inc(v_dB_4377_);
lean_inc(v_du_4376_);
lean_inc(v_nutf_4375_);
lean_inc(v_q5_4374_);
lean_inc(v_neps_4373_);
lean_inc(v_nut_4372_);
lean_inc(v_alf_4371_);
lean_inc(v_al_4370_);
lean_inc(v_pos_4369_);
lean_inc(v_typ_4368_);
lean_dec(v_v_4367_);
v___x_4382_ = lean_box(0);
v_isShared_4383_ = v_isSharedCheck_4397_;
goto v_resetjp_4381_;
}
v_resetjp_4381_:
{
lean_object* v___x_4384_; lean_object* v_bs_x27_4385_; lean_object* v___y_4387_; lean_object* v___x_4395_; uint8_t v___x_4396_; 
v___x_4384_ = lean_unsigned_to_nat(0u);
v_bs_x27_4385_ = lean_array_uset(v_bs_4365_, v_i_4364_, v___x_4384_);
lean_inc(v_pos_4369_);
lean_inc(v___x_4361_);
lean_inc(v___x_4360_);
v___x_4395_ = l_G2Num_CertSJ3Y_geoG(v_a_4359_, v___x_4360_, v___x_4361_, v___x_4362_, v_pos_4369_);
v___x_4396_ = lean_int_dec_le(v_neps_4373_, v___x_4395_);
if (v___x_4396_ == 0)
{
lean_dec(v_neps_4373_);
v___y_4387_ = v___x_4395_;
goto v___jp_4386_;
}
else
{
lean_dec(v___x_4395_);
v___y_4387_ = v_neps_4373_;
goto v___jp_4386_;
}
v___jp_4386_:
{
lean_object* v___x_4389_; 
if (v_isShared_4383_ == 0)
{
lean_ctor_set(v___x_4382_, 5, v___y_4387_);
v___x_4389_ = v___x_4382_;
goto v_reusejp_4388_;
}
else
{
lean_object* v_reuseFailAlloc_4394_; 
v_reuseFailAlloc_4394_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_4394_, 0, v_typ_4368_);
lean_ctor_set(v_reuseFailAlloc_4394_, 1, v_pos_4369_);
lean_ctor_set(v_reuseFailAlloc_4394_, 2, v_al_4370_);
lean_ctor_set(v_reuseFailAlloc_4394_, 3, v_alf_4371_);
lean_ctor_set(v_reuseFailAlloc_4394_, 4, v_nut_4372_);
lean_ctor_set(v_reuseFailAlloc_4394_, 5, v___y_4387_);
lean_ctor_set(v_reuseFailAlloc_4394_, 6, v_q5_4374_);
lean_ctor_set(v_reuseFailAlloc_4394_, 7, v_nutf_4375_);
lean_ctor_set(v_reuseFailAlloc_4394_, 8, v_du_4376_);
lean_ctor_set(v_reuseFailAlloc_4394_, 9, v_dB_4377_);
lean_ctor_set(v_reuseFailAlloc_4394_, 10, v_arep_4378_);
lean_ctor_set(v_reuseFailAlloc_4394_, 11, v_L1_4379_);
lean_ctor_set(v_reuseFailAlloc_4394_, 12, v_LE_4380_);
v___x_4389_ = v_reuseFailAlloc_4394_;
goto v_reusejp_4388_;
}
v_reusejp_4388_:
{
size_t v___x_4390_; size_t v___x_4391_; lean_object* v___x_4392_; 
v___x_4390_ = ((size_t)1ULL);
v___x_4391_ = lean_usize_add(v_i_4364_, v___x_4390_);
v___x_4392_ = lean_array_uset(v_bs_x27_4385_, v_i_4364_, v___x_4389_);
v_i_4364_ = v___x_4391_;
v_bs_4365_ = v___x_4392_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_dataFS_spec__0___boxed(lean_object* v_a_4398_, lean_object* v___x_4399_, lean_object* v___x_4400_, lean_object* v___x_4401_, lean_object* v_sz_4402_, lean_object* v_i_4403_, lean_object* v_bs_4404_){
_start:
{
size_t v_sz_boxed_4405_; size_t v_i_boxed_4406_; lean_object* v_res_4407_; 
v_sz_boxed_4405_ = lean_unbox_usize(v_sz_4402_);
lean_dec(v_sz_4402_);
v_i_boxed_4406_ = lean_unbox_usize(v_i_4403_);
lean_dec(v_i_4403_);
v_res_4407_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_dataFS_spec__0(v_a_4398_, v___x_4399_, v___x_4400_, v___x_4401_, v_sz_boxed_4405_, v_i_boxed_4406_, v_bs_4404_);
lean_dec(v___x_4401_);
lean_dec_ref(v_a_4398_);
return v_res_4407_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_dataFS(lean_object* v_r_4408_, lean_object* v_s5_4409_, lean_object* v_a_4410_, lean_object* v_t_4411_, lean_object* v_data0_4412_, lean_object* v_etav_4413_, lean_object* v_av_4414_, lean_object* v_amv_4415_){
_start:
{
lean_object* v_rTf_4416_; lean_object* v_eps0f_4417_; lean_object* v_dene_4418_; lean_object* v_thtr0_4419_; lean_object* v_ed_4420_; lean_object* v_yh_4421_; lean_object* v_yv_4422_; lean_object* v___x_4423_; lean_object* v_lhi_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v___x_4427_; lean_object* v___x_4428_; lean_object* v___x_4429_; lean_object* v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4432_; lean_object* v___x_4433_; lean_object* v___x_4434_; lean_object* v___x_4435_; lean_object* v___x_4436_; lean_object* v___x_4437_; lean_object* v___x_4438_; lean_object* v___x_4439_; lean_object* v_hi_4440_; lean_object* v___x_4441_; lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; lean_object* v_etah_4445_; size_t v_sz_4446_; size_t v___x_4447_; lean_object* v___x_4448_; size_t v_sz_4449_; lean_object* v___x_4450_; 
v_rTf_4416_ = lean_ctor_get(v_t_4411_, 6);
v_eps0f_4417_ = lean_ctor_get(v_t_4411_, 8);
lean_inc_n(v_eps0f_4417_, 2);
v_dene_4418_ = lean_ctor_get(v_t_4411_, 10);
lean_inc_n(v_dene_4418_, 2);
v_thtr0_4419_ = lean_ctor_get(v_t_4411_, 11);
lean_inc(v_thtr0_4419_);
v_ed_4420_ = lean_ctor_get(v_t_4411_, 21);
v_yh_4421_ = lean_ctor_get(v_t_4411_, 23);
v_yv_4422_ = lean_ctor_get(v_t_4411_, 24);
lean_inc_n(v_rTf_4416_, 2);
v___x_4423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4423_, 0, v_rTf_4416_);
lean_ctor_set(v___x_4423_, 1, v_rTf_4416_);
v_lhi_4424_ = lean_ctor_get(v_s5_4409_, 12);
v___x_4425_ = l_Int_instInhabited;
lean_inc_n(v_av_4414_, 2);
v___x_4426_ = l_G2Num_CertSJ3Y_dRyS(v_s5_4409_, v_t_4411_, v_av_4414_, v_amv_4415_);
v___x_4427_ = l_G2Num_PilotS3c_SQ;
v___x_4428_ = lean_int_add(v___x_4427_, v_yh_4421_);
v___x_4429_ = lean_int_add(v___x_4428_, v_ed_4420_);
lean_dec(v___x_4428_);
v___x_4430_ = lean_unsigned_to_nat(0u);
v___x_4431_ = lean_array_get_borrowed(v___x_4425_, v_lhi_4424_, v___x_4430_);
lean_inc_n(v___x_4431_, 2);
v___x_4432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4432_, 0, v___x_4431_);
lean_ctor_set(v___x_4432_, 1, v___x_4431_);
v___x_4433_ = l_G2Num_PilotS3c_SI_mul(v___x_4423_, v___x_4432_);
lean_dec_ref_known(v___x_4423_, 2);
lean_inc_n(v_yv_4422_, 2);
v___x_4434_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4434_, 0, v_yv_4422_);
lean_ctor_set(v___x_4434_, 1, v_yv_4422_);
v___x_4435_ = l_G2Num_PilotS3c_SI_mul(v___x_4433_, v___x_4434_);
lean_dec_ref(v___x_4433_);
v___x_4436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4436_, 0, v_av_4414_);
lean_ctor_set(v___x_4436_, 1, v_av_4414_);
v___x_4437_ = l_G2Num_PilotS3c_SI_div(v___x_4435_, v___x_4436_);
lean_inc_n(v_ed_4420_, 2);
v___x_4438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4438_, 0, v_ed_4420_);
lean_ctor_set(v___x_4438_, 1, v_ed_4420_);
v___x_4439_ = l_G2Num_PilotS3c_SI_mul(v___x_4437_, v___x_4438_);
lean_dec_ref(v___x_4437_);
v_hi_4440_ = lean_ctor_get(v___x_4439_, 1);
lean_inc(v_hi_4440_);
lean_dec_ref(v___x_4439_);
v___x_4441_ = lean_int_mul(v___x_4426_, v___x_4429_);
lean_dec(v___x_4429_);
lean_dec(v___x_4426_);
v___x_4442_ = lean_int_neg(v___x_4441_);
lean_dec(v___x_4441_);
v___x_4443_ = lean_int_ediv(v___x_4442_, v___x_4427_);
lean_dec(v___x_4442_);
v___x_4444_ = lean_int_neg(v___x_4443_);
lean_dec(v___x_4443_);
v_etah_4445_ = lean_int_add(v___x_4444_, v_hi_4440_);
lean_dec(v_hi_4440_);
lean_dec(v___x_4444_);
v_sz_4446_ = lean_array_size(v_data0_4412_);
v___x_4447_ = ((size_t)0ULL);
v___x_4448_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_dataFS_spec__0(v_a_4410_, v_eps0f_4417_, v_dene_4418_, v_thtr0_4419_, v_sz_4446_, v___x_4447_, v_data0_4412_);
v_sz_4449_ = lean_array_size(v___x_4448_);
v___x_4450_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_dataFS_spec__1(v_r_4408_, v_t_4411_, v_a_4410_, v_eps0f_4417_, v_dene_4418_, v_thtr0_4419_, v_etah_4445_, v_etav_4413_, v_sz_4449_, v___x_4447_, v___x_4448_);
lean_dec(v_etah_4445_);
lean_dec(v_thtr0_4419_);
lean_dec_ref(v_t_4411_);
return v___x_4450_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_dataFS___boxed(lean_object* v_r_4451_, lean_object* v_s5_4452_, lean_object* v_a_4453_, lean_object* v_t_4454_, lean_object* v_data0_4455_, lean_object* v_etav_4456_, lean_object* v_av_4457_, lean_object* v_amv_4458_){
_start:
{
lean_object* v_res_4459_; 
v_res_4459_ = l_G2Num_CertSJ3Y_dataFS(v_r_4451_, v_s5_4452_, v_a_4453_, v_t_4454_, v_data0_4455_, v_etav_4456_, v_av_4457_, v_amv_4458_);
lean_dec(v_etav_4456_);
lean_dec_ref(v_a_4453_);
lean_dec_ref(v_s5_4452_);
lean_dec_ref(v_r_4451_);
return v_res_4459_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_sgnC___closed__0(void){
_start:
{
lean_object* v___x_4460_; lean_object* v___x_4461_; 
v___x_4460_ = lean_obj_once(&l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__0, &l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__0_once, _init_l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__0);
v___x_4461_ = lean_int_neg(v___x_4460_);
return v___x_4461_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_sgnC(lean_object* v_x_4462_){
_start:
{
lean_object* v___x_4463_; uint8_t v___x_4464_; 
v___x_4463_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_4464_ = lean_int_dec_le(v___x_4463_, v_x_4462_);
if (v___x_4464_ == 0)
{
lean_object* v___x_4465_; 
v___x_4465_ = lean_obj_once(&l_G2Num_CertSJ3Y_sgnC___closed__0, &l_G2Num_CertSJ3Y_sgnC___closed__0_once, _init_l_G2Num_CertSJ3Y_sgnC___closed__0);
return v___x_4465_;
}
else
{
lean_object* v___x_4466_; 
v___x_4466_ = lean_obj_once(&l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__0, &l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__0_once, _init_l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_anglesS_spec__0_spec__0___closed__0);
return v___x_4466_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_sgnC___boxed(lean_object* v_x_4467_){
_start:
{
lean_object* v_res_4468_; 
v_res_4468_ = l_G2Num_CertSJ3Y_sgnC(v_x_4467_);
lean_dec(v_x_4467_);
return v_res_4468_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_findCOf(lean_object* v_data_4472_, lean_object* v_typ_4473_, lean_object* v_pos_4474_){
_start:
{
lean_object* v___x_4475_; size_t v_sz_4476_; size_t v___x_4477_; lean_object* v___x_4478_; lean_object* v_fst_4479_; 
v___x_4475_ = ((lean_object*)(l_G2Num_CertSJ3Y_findCOf___closed__0));
v_sz_4476_ = lean_array_size(v_data_4472_);
v___x_4477_ = ((size_t)0ULL);
v___x_4478_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00G2Num_PilotS3c_checkInterval_spec__52(v_typ_4473_, v_pos_4474_, v_data_4472_, v_sz_4476_, v___x_4477_, v___x_4475_);
v_fst_4479_ = lean_ctor_get(v___x_4478_, 0);
lean_inc(v_fst_4479_);
lean_dec_ref(v___x_4478_);
if (lean_obj_tag(v_fst_4479_) == 0)
{
lean_object* v___x_4480_; 
v___x_4480_ = l_G2Num_PilotS3c_instInhabitedCData_default;
return v___x_4480_;
}
else
{
lean_object* v_val_4481_; 
v_val_4481_ = lean_ctor_get(v_fst_4479_, 0);
lean_inc(v_val_4481_);
lean_dec_ref_known(v_fst_4479_, 1);
if (lean_obj_tag(v_val_4481_) == 0)
{
lean_object* v___x_4482_; 
v___x_4482_ = l_G2Num_PilotS3c_instInhabitedCData_default;
return v___x_4482_;
}
else
{
lean_object* v_val_4483_; 
v_val_4483_ = lean_ctor_get(v_val_4481_, 0);
lean_inc(v_val_4483_);
lean_dec_ref_known(v_val_4481_, 1);
return v_val_4483_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_findCOf___boxed(lean_object* v_data_4484_, lean_object* v_typ_4485_, lean_object* v_pos_4486_){
_start:
{
lean_object* v_res_4487_; 
v_res_4487_ = l_G2Num_CertSJ3Y_findCOf(v_data_4484_, v_typ_4485_, v_pos_4486_);
lean_dec(v_pos_4486_);
lean_dec(v_typ_4485_);
lean_dec_ref(v_data_4484_);
return v_res_4487_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_mLoopC(lean_object* v_base_4488_, lean_object* v_q55_4489_, lean_object* v_AA_4490_, lean_object* v_ra_4491_, lean_object* v_rb_4492_, lean_object* v_x_4493_, lean_object* v_x_4494_, lean_object* v_x_4495_, lean_object* v_x_4496_){
_start:
{
lean_object* v_zero_4497_; uint8_t v_isZero_4498_; 
v_zero_4497_ = lean_unsigned_to_nat(0u);
v_isZero_4498_ = lean_nat_dec_eq(v_x_4493_, v_zero_4497_);
if (v_isZero_4498_ == 1)
{
lean_dec(v_x_4495_);
lean_dec(v_x_4494_);
lean_dec(v_x_4493_);
return v_x_4496_;
}
else
{
lean_object* v_one_4499_; lean_object* v_n_4500_; lean_object* v___x_4513_; uint8_t v___x_4514_; 
v_one_4499_ = lean_unsigned_to_nat(1u);
v_n_4500_ = lean_nat_sub(v_x_4493_, v_one_4499_);
lean_dec(v_x_4493_);
v___x_4513_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_4514_ = lean_int_dec_le(v_base_4488_, v___x_4513_);
if (v___x_4514_ == 0)
{
lean_object* v___x_4515_; lean_object* v___x_4516_; lean_object* v___x_4517_; lean_object* v___x_4518_; lean_object* v___x_4519_; lean_object* v___x_4520_; lean_object* v___x_4521_; lean_object* v___x_4522_; lean_object* v___x_4523_; lean_object* v___x_4524_; uint8_t v___x_4525_; 
v___x_4515_ = lean_int_mul(v_q55_4489_, v_x_4494_);
v___x_4516_ = lean_int_neg(v___x_4515_);
lean_dec(v___x_4515_);
v___x_4517_ = l_G2Num_PilotS3c_SQ;
v___x_4518_ = lean_int_ediv(v___x_4516_, v___x_4517_);
lean_dec(v___x_4516_);
v___x_4519_ = lean_int_neg(v___x_4518_);
lean_dec(v___x_4518_);
v___x_4520_ = lean_int_mul(v_AA_4490_, v_x_4495_);
v___x_4521_ = lean_int_neg(v___x_4520_);
lean_dec(v___x_4520_);
v___x_4522_ = lean_int_ediv(v___x_4521_, v___x_4517_);
lean_dec(v___x_4521_);
v___x_4523_ = lean_int_neg(v___x_4522_);
lean_dec(v___x_4522_);
v___x_4524_ = lean_int_add(v___x_4519_, v___x_4523_);
lean_dec(v___x_4523_);
lean_dec(v___x_4519_);
v___x_4525_ = lean_int_dec_le(v_base_4488_, v___x_4524_);
lean_dec(v___x_4524_);
if (v___x_4525_ == 0)
{
lean_dec(v_n_4500_);
lean_dec(v_x_4495_);
lean_dec(v_x_4494_);
return v_x_4496_;
}
else
{
goto v___jp_4501_;
}
}
else
{
goto v___jp_4501_;
}
v___jp_4501_:
{
lean_object* v___x_4502_; lean_object* v___x_4503_; lean_object* v___x_4504_; lean_object* v___x_4505_; lean_object* v___x_4506_; lean_object* v___x_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; lean_object* v___x_4510_; lean_object* v___x_4511_; 
v___x_4502_ = lean_int_mul(v_x_4494_, v_ra_4491_);
lean_dec(v_x_4494_);
v___x_4503_ = lean_int_neg(v___x_4502_);
lean_dec(v___x_4502_);
v___x_4504_ = l_G2Num_PilotS3c_SQ;
v___x_4505_ = lean_int_ediv(v___x_4503_, v___x_4504_);
lean_dec(v___x_4503_);
v___x_4506_ = lean_int_neg(v___x_4505_);
lean_dec(v___x_4505_);
v___x_4507_ = lean_int_mul(v_x_4495_, v_rb_4492_);
lean_dec(v_x_4495_);
v___x_4508_ = lean_int_neg(v___x_4507_);
lean_dec(v___x_4507_);
v___x_4509_ = lean_int_ediv(v___x_4508_, v___x_4504_);
lean_dec(v___x_4508_);
v___x_4510_ = lean_int_neg(v___x_4509_);
lean_dec(v___x_4509_);
v___x_4511_ = lean_nat_add(v_x_4496_, v_one_4499_);
lean_dec(v_x_4496_);
v_x_4493_ = v_n_4500_;
v_x_4494_ = v___x_4506_;
v_x_4495_ = v___x_4510_;
v_x_4496_ = v___x_4511_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_mLoopC___boxed(lean_object* v_base_4526_, lean_object* v_q55_4527_, lean_object* v_AA_4528_, lean_object* v_ra_4529_, lean_object* v_rb_4530_, lean_object* v_x_4531_, lean_object* v_x_4532_, lean_object* v_x_4533_, lean_object* v_x_4534_){
_start:
{
lean_object* v_res_4535_; 
v_res_4535_ = l_G2Num_CertSJ3Y_mLoopC(v_base_4526_, v_q55_4527_, v_AA_4528_, v_ra_4529_, v_rb_4530_, v_x_4531_, v_x_4532_, v_x_4533_, v_x_4534_);
lean_dec(v_rb_4530_);
lean_dec(v_ra_4529_);
lean_dec(v_AA_4528_);
lean_dec(v_q55_4527_);
lean_dec(v_base_4526_);
return v_res_4535_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_pairS(lean_object* v_c_4536_, lean_object* v_a_4537_, lean_object* v_dX_4538_, lean_object* v_dY_4539_){
_start:
{
lean_object* v_typ_4540_; lean_object* v_al_4541_; lean_object* v_alf_4542_; lean_object* v_nut_4543_; lean_object* v_neps_4544_; lean_object* v_q5_4545_; lean_object* v_nutf_4546_; lean_object* v_dB_4547_; lean_object* v_typ_4548_; lean_object* v_al_4549_; lean_object* v_alf_4550_; lean_object* v_nut_4551_; lean_object* v_neps_4552_; lean_object* v_q5_4553_; lean_object* v_nutf_4554_; lean_object* v_dB_4555_; lean_object* v___x_4556_; lean_object* v___x_4557_; lean_object* v___y_4559_; uint8_t v___y_4560_; lean_object* v___y_4561_; lean_object* v___y_4562_; lean_object* v___y_4563_; lean_object* v___y_4564_; lean_object* v___x_4570_; lean_object* v___x_4571_; lean_object* v_p2_4572_; lean_object* v___x_4573_; lean_object* v___x_4574_; lean_object* v___x_4575_; lean_object* v_p4_4576_; lean_object* v___x_4577_; uint8_t v___y_4579_; lean_object* v___y_4580_; uint8_t v___y_4652_; uint8_t v___x_4658_; 
v_typ_4540_ = lean_ctor_get(v_dX_4538_, 0);
v_al_4541_ = lean_ctor_get(v_dX_4538_, 2);
v_alf_4542_ = lean_ctor_get(v_dX_4538_, 3);
v_nut_4543_ = lean_ctor_get(v_dX_4538_, 4);
v_neps_4544_ = lean_ctor_get(v_dX_4538_, 5);
v_q5_4545_ = lean_ctor_get(v_dX_4538_, 6);
v_nutf_4546_ = lean_ctor_get(v_dX_4538_, 7);
v_dB_4547_ = lean_ctor_get(v_dX_4538_, 9);
v_typ_4548_ = lean_ctor_get(v_dY_4539_, 0);
v_al_4549_ = lean_ctor_get(v_dY_4539_, 2);
v_alf_4550_ = lean_ctor_get(v_dY_4539_, 3);
v_nut_4551_ = lean_ctor_get(v_dY_4539_, 4);
v_neps_4552_ = lean_ctor_get(v_dY_4539_, 5);
v_q5_4553_ = lean_ctor_get(v_dY_4539_, 6);
v_nutf_4554_ = lean_ctor_get(v_dY_4539_, 7);
v_dB_4555_ = lean_ctor_get(v_dY_4539_, 9);
v___x_4556_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_4557_ = lean_unsigned_to_nat(0u);
v___x_4570_ = lean_array_get_borrowed(v___x_4556_, v_al_4541_, v___x_4557_);
v___x_4571_ = lean_array_get_borrowed(v___x_4556_, v_al_4549_, v___x_4557_);
lean_inc(v___x_4571_);
lean_inc(v___x_4570_);
lean_inc_ref_n(v_c_4536_, 2);
v_p2_4572_ = l_G2Num_PilotS3c_TM_mul(v_c_4536_, v___x_4570_, v___x_4571_);
v___x_4573_ = lean_unsigned_to_nat(2u);
v___x_4574_ = lean_array_get_borrowed(v___x_4556_, v_al_4541_, v___x_4573_);
v___x_4575_ = lean_array_get_borrowed(v___x_4556_, v_al_4549_, v___x_4573_);
lean_inc(v___x_4575_);
lean_inc(v___x_4574_);
v_p4_4576_ = l_G2Num_PilotS3c_TM_mul(v_c_4536_, v___x_4574_, v___x_4575_);
v___x_4577_ = lean_unsigned_to_nat(1u);
v___x_4658_ = lean_nat_dec_eq(v_typ_4540_, v___x_4577_);
if (v___x_4658_ == 0)
{
uint8_t v___x_4659_; 
v___x_4659_ = lean_nat_dec_eq(v_typ_4548_, v___x_4577_);
v___y_4652_ = v___x_4659_;
goto v___jp_4651_;
}
else
{
v___y_4652_ = v___x_4658_;
goto v___jp_4651_;
}
v___jp_4558_:
{
lean_object* v_r51__3_4565_; lean_object* v_00x22__3_4566_; lean_object* v___x_4567_; lean_object* v___x_4568_; lean_object* v___x_4569_; 
v_r51__3_4565_ = lean_ctor_get(v_a_4537_, 12);
v_00x22__3_4566_ = lean_ctor_get(v_a_4537_, 14);
v___x_4567_ = lean_unsigned_to_nat(61u);
lean_inc(v___y_4561_);
v___x_4568_ = l_G2Num_CertSJ3Y_mLoopC(v___y_4564_, v___y_4562_, v___y_4563_, v_r51__3_4565_, v_00x22__3_4566_, v___x_4567_, v___y_4561_, v___y_4561_, v___x_4557_);
lean_inc(v_00x22__3_4566_);
lean_inc(v_r51__3_4565_);
lean_inc(v___y_4564_);
v___x_4569_ = lean_alloc_ctor(0, 8, 1);
lean_ctor_set(v___x_4569_, 0, v___y_4564_);
lean_ctor_set(v___x_4569_, 1, v___y_4564_);
lean_ctor_set(v___x_4569_, 2, v___y_4559_);
lean_ctor_set(v___x_4569_, 3, v___y_4562_);
lean_ctor_set(v___x_4569_, 4, v___y_4563_);
lean_ctor_set(v___x_4569_, 5, v_r51__3_4565_);
lean_ctor_set(v___x_4569_, 6, v_00x22__3_4566_);
lean_ctor_set(v___x_4569_, 7, v___x_4568_);
lean_ctor_set_uint8(v___x_4569_, sizeof(void*)*8, v___y_4560_);
return v___x_4569_;
}
v___jp_4578_:
{
lean_object* v___x_4581_; lean_object* v___x_4582_; lean_object* v___x_4583_; lean_object* v___x_4584_; lean_object* v_q55_4585_; lean_object* v___x_4586_; lean_object* v___x_4587_; lean_object* v___x_4588_; lean_object* v___x_4589_; lean_object* v___x_4590_; lean_object* v___x_4591_; lean_object* v___x_4592_; lean_object* v___x_4593_; lean_object* v___x_4594_; lean_object* v___x_4595_; lean_object* v___x_4596_; lean_object* v_AA_4597_; lean_object* v___x_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; lean_object* v___x_4601_; uint8_t v___x_4602_; 
v___x_4581_ = lean_int_mul(v_q5_4545_, v_q5_4553_);
v___x_4582_ = lean_int_neg(v___x_4581_);
lean_dec(v___x_4581_);
v___x_4583_ = l_G2Num_PilotS3c_SQ;
v___x_4584_ = lean_int_ediv(v___x_4582_, v___x_4583_);
lean_dec(v___x_4582_);
v_q55_4585_ = lean_int_neg(v___x_4584_);
lean_dec(v___x_4584_);
v___x_4586_ = lean_int_mul(v_nut_4543_, v_neps_4544_);
v___x_4587_ = lean_int_neg(v___x_4586_);
lean_dec(v___x_4586_);
v___x_4588_ = lean_int_ediv(v___x_4587_, v___x_4583_);
lean_dec(v___x_4587_);
v___x_4589_ = lean_int_neg(v___x_4588_);
lean_dec(v___x_4588_);
v___x_4590_ = lean_int_mul(v___x_4589_, v_nut_4551_);
lean_dec(v___x_4589_);
v___x_4591_ = lean_int_neg(v___x_4590_);
lean_dec(v___x_4590_);
v___x_4592_ = lean_int_ediv(v___x_4591_, v___x_4583_);
lean_dec(v___x_4591_);
v___x_4593_ = lean_int_neg(v___x_4592_);
lean_dec(v___x_4592_);
v___x_4594_ = lean_int_mul(v___x_4593_, v_neps_4552_);
lean_dec(v___x_4593_);
v___x_4595_ = lean_int_neg(v___x_4594_);
lean_dec(v___x_4594_);
v___x_4596_ = lean_int_ediv(v___x_4595_, v___x_4583_);
lean_dec(v___x_4595_);
v_AA_4597_ = lean_int_neg(v___x_4596_);
lean_dec(v___x_4596_);
v___x_4598_ = l_G2Num_PilotS3c_sideOf(v_typ_4540_);
v___x_4599_ = l_G2Num_PilotS3c_sideOf(v_typ_4548_);
v___x_4600_ = lean_int_mul(v___x_4598_, v___x_4599_);
lean_dec(v___x_4599_);
lean_dec(v___x_4598_);
v___x_4601_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_4602_ = lean_int_dec_lt(v___x_4600_, v___x_4601_);
lean_dec(v___x_4600_);
if (v___x_4602_ == 0)
{
lean_object* v_r51__4_4603_; lean_object* v_00x22__4_4604_; lean_object* v___x_4605_; lean_object* v_base_4606_; lean_object* v___x_4607_; lean_object* v___x_4608_; lean_object* v___x_4609_; 
lean_dec_ref(v___y_4580_);
v_r51__4_4603_ = lean_ctor_get(v_a_4537_, 11);
v_00x22__4_4604_ = lean_ctor_get(v_a_4537_, 13);
v___x_4605_ = l_G2Num_PilotS3c_TM_add(v_p2_4572_, v_p4_4576_);
v_base_4606_ = l_G2Num_PilotS3c_TM_lower(v_c_4536_, v___x_4605_);
lean_dec_ref(v_c_4536_);
v___x_4607_ = lean_unsigned_to_nat(61u);
v___x_4608_ = l_G2Num_CertSJ3Y_mLoopC(v_base_4606_, v_q55_4585_, v_AA_4597_, v_r51__4_4603_, v_00x22__4_4604_, v___x_4607_, v___x_4583_, v___x_4583_, v___x_4557_);
lean_inc(v_00x22__4_4604_);
lean_inc(v_r51__4_4603_);
v___x_4609_ = lean_alloc_ctor(0, 8, 1);
lean_ctor_set(v___x_4609_, 0, v_base_4606_);
lean_ctor_set(v___x_4609_, 1, v___x_4601_);
lean_ctor_set(v___x_4609_, 2, v___x_4601_);
lean_ctor_set(v___x_4609_, 3, v_q55_4585_);
lean_ctor_set(v___x_4609_, 4, v_AA_4597_);
lean_ctor_set(v___x_4609_, 5, v_r51__4_4603_);
lean_ctor_set(v___x_4609_, 6, v_00x22__4_4604_);
lean_ctor_set(v___x_4609_, 7, v___x_4608_);
lean_ctor_set_uint8(v___x_4609_, sizeof(void*)*8, v___x_4602_);
return v___x_4609_;
}
else
{
lean_object* v___x_4610_; lean_object* v___x_4611_; lean_object* v_F0a_4612_; lean_object* v___x_4613_; lean_object* v_pp_4614_; lean_object* v___x_4615_; lean_object* v___x_4616_; lean_object* v___x_4617_; lean_object* v_thB_4618_; lean_object* v_efB_4619_; lean_object* v___x_4620_; lean_object* v___x_4621_; lean_object* v___x_4622_; lean_object* v___x_4623_; lean_object* v___x_4624_; lean_object* v___x_4625_; lean_object* v___x_4626_; lean_object* v_FBs_4627_; lean_object* v___x_4628_; lean_object* v___x_4629_; lean_object* v___x_4630_; lean_object* v___x_4631_; lean_object* v___x_4632_; lean_object* v___x_4633_; lean_object* v___x_4634_; lean_object* v___x_4635_; lean_object* v___x_4636_; lean_object* v___x_4637_; lean_object* v___x_4638_; lean_object* v___x_4639_; lean_object* v___x_4640_; lean_object* v___x_4641_; lean_object* v___x_4642_; lean_object* v___x_4643_; lean_object* v___x_4644_; lean_object* v___x_4645_; lean_object* v___x_4646_; lean_object* v___x_4647_; lean_object* v___x_4648_; lean_object* v_FB_4649_; uint8_t v___x_4650_; 
lean_inc_ref(v_p4_4576_);
lean_inc_ref(v_p2_4572_);
v___x_4610_ = l_G2Num_PilotS3c_TM_add(v_p2_4572_, v_p4_4576_);
v___x_4611_ = l_G2Num_PilotS3c_TM_add(v___x_4610_, v___y_4580_);
v_F0a_4612_ = l_G2Num_PilotS3c_TM_lower(v_c_4536_, v___x_4611_);
v___x_4613_ = l_G2Num_PilotS3c_TM_sub(v_p2_4572_, v_p4_4576_);
v_pp_4614_ = l_G2Num_PilotS3c_TM_lower(v_c_4536_, v___x_4613_);
v___x_4615_ = lean_array_get_borrowed(v___x_4556_, v_alf_4542_, v___x_4557_);
v___x_4616_ = lean_array_get_borrowed(v___x_4556_, v_alf_4550_, v___x_4557_);
lean_inc(v___x_4616_);
lean_inc(v___x_4615_);
lean_inc_ref_n(v_c_4536_, 3);
v___x_4617_ = l_G2Num_PilotS3c_TM_mul(v_c_4536_, v___x_4615_, v___x_4616_);
v_thB_4618_ = lean_ctor_get(v_a_4537_, 7);
v_efB_4619_ = lean_ctor_get(v_a_4537_, 8);
v___x_4620_ = lean_array_get_borrowed(v___x_4556_, v_alf_4542_, v___x_4577_);
v___x_4621_ = lean_array_get_borrowed(v___x_4556_, v_alf_4550_, v___x_4577_);
lean_inc(v___x_4621_);
lean_inc(v___x_4620_);
v___x_4622_ = l_G2Num_PilotS3c_TM_mul(v_c_4536_, v___x_4620_, v___x_4621_);
v___x_4623_ = l_G2Num_PilotS3c_TM_add(v___x_4617_, v___x_4622_);
v___x_4624_ = lean_array_get_borrowed(v___x_4556_, v_alf_4542_, v___x_4573_);
v___x_4625_ = lean_array_get_borrowed(v___x_4556_, v_alf_4550_, v___x_4573_);
lean_inc(v___x_4625_);
lean_inc(v___x_4624_);
v___x_4626_ = l_G2Num_PilotS3c_TM_mul(v_c_4536_, v___x_4624_, v___x_4625_);
v_FBs_4627_ = l_G2Num_PilotS3c_TM_add(v___x_4623_, v___x_4626_);
v___x_4628_ = l_G2Num_PilotS3c_TM_lower(v_c_4536_, v_FBs_4627_);
lean_dec_ref(v_c_4536_);
v___x_4629_ = lean_int_add(v_efB_4619_, v_thB_4618_);
v___x_4630_ = lean_int_mul(v___x_4629_, v_nutf_4546_);
lean_dec(v___x_4629_);
v___x_4631_ = lean_int_neg(v___x_4630_);
lean_dec(v___x_4630_);
v___x_4632_ = lean_int_ediv(v___x_4631_, v___x_4583_);
lean_dec(v___x_4631_);
v___x_4633_ = lean_int_neg(v___x_4632_);
lean_dec(v___x_4632_);
v___x_4634_ = lean_int_mul(v___x_4633_, v_nutf_4554_);
lean_dec(v___x_4633_);
v___x_4635_ = lean_int_neg(v___x_4634_);
lean_dec(v___x_4634_);
v___x_4636_ = lean_int_ediv(v___x_4635_, v___x_4583_);
lean_dec(v___x_4635_);
v___x_4637_ = lean_int_neg(v___x_4636_);
lean_dec(v___x_4636_);
v___x_4638_ = lean_int_add(v_nutf_4554_, v_dB_4555_);
v___x_4639_ = lean_int_mul(v_dB_4547_, v___x_4638_);
lean_dec(v___x_4638_);
v___x_4640_ = lean_int_neg(v___x_4639_);
lean_dec(v___x_4639_);
v___x_4641_ = lean_int_ediv(v___x_4640_, v___x_4583_);
lean_dec(v___x_4640_);
v___x_4642_ = lean_int_neg(v___x_4641_);
lean_dec(v___x_4641_);
v___x_4643_ = lean_int_add(v___x_4637_, v___x_4642_);
lean_dec(v___x_4642_);
lean_dec(v___x_4637_);
v___x_4644_ = lean_int_mul(v_dB_4555_, v_nutf_4546_);
v___x_4645_ = lean_int_neg(v___x_4644_);
lean_dec(v___x_4644_);
v___x_4646_ = lean_int_ediv(v___x_4645_, v___x_4583_);
lean_dec(v___x_4645_);
v___x_4647_ = lean_int_neg(v___x_4646_);
lean_dec(v___x_4646_);
v___x_4648_ = lean_int_add(v___x_4643_, v___x_4647_);
lean_dec(v___x_4647_);
lean_dec(v___x_4643_);
v_FB_4649_ = lean_int_sub(v___x_4628_, v___x_4648_);
lean_dec(v___x_4648_);
lean_dec(v___x_4628_);
v___x_4650_ = lean_int_dec_le(v_F0a_4612_, v_FB_4649_);
if (v___x_4650_ == 0)
{
lean_dec(v_FB_4649_);
v___y_4559_ = v_pp_4614_;
v___y_4560_ = v___y_4579_;
v___y_4561_ = v___x_4583_;
v___y_4562_ = v_q55_4585_;
v___y_4563_ = v_AA_4597_;
v___y_4564_ = v_F0a_4612_;
goto v___jp_4558_;
}
else
{
lean_dec(v_F0a_4612_);
v___y_4559_ = v_pp_4614_;
v___y_4560_ = v___y_4579_;
v___y_4561_ = v___x_4583_;
v___y_4562_ = v_q55_4585_;
v___y_4563_ = v_AA_4597_;
v___y_4564_ = v_FB_4649_;
goto v___jp_4558_;
}
}
}
v___jp_4651_:
{
uint8_t v___x_4653_; 
v___x_4653_ = 1;
if (v___y_4652_ == 0)
{
lean_object* v___x_4654_; lean_object* v___x_4655_; lean_object* v___x_4656_; 
v___x_4654_ = lean_array_get_borrowed(v___x_4556_, v_al_4541_, v___x_4577_);
v___x_4655_ = lean_array_get_borrowed(v___x_4556_, v_al_4549_, v___x_4577_);
lean_inc(v___x_4655_);
lean_inc(v___x_4654_);
lean_inc_ref(v_c_4536_);
v___x_4656_ = l_G2Num_PilotS3c_TM_mul(v_c_4536_, v___x_4654_, v___x_4655_);
v___y_4579_ = v___x_4653_;
v___y_4580_ = v___x_4656_;
goto v___jp_4578_;
}
else
{
lean_object* v___x_4657_; 
v___x_4657_ = lean_obj_once(&l_G2Num_CertSJ3Y_iterS___closed__1, &l_G2Num_CertSJ3Y_iterS___closed__1_once, _init_l_G2Num_CertSJ3Y_iterS___closed__1);
v___y_4579_ = v___x_4653_;
v___y_4580_ = v___x_4657_;
goto v___jp_4578_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_pairS___boxed(lean_object* v_c_4660_, lean_object* v_a_4661_, lean_object* v_dX_4662_, lean_object* v_dY_4663_){
_start:
{
lean_object* v_res_4664_; 
v_res_4664_ = l_G2Num_CertSJ3Y_pairS(v_c_4660_, v_a_4661_, v_dX_4662_, v_dY_4663_);
lean_dec_ref(v_dY_4663_);
lean_dec_ref(v_dX_4662_);
lean_dec_ref(v_a_4661_);
return v_res_4664_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_pairLoopS_spec__0(lean_object* v_data_4665_, lean_object* v_iX_4666_, lean_object* v_c_4667_, lean_object* v_a_4668_, lean_object* v_x_4669_, lean_object* v_x_4670_){
_start:
{
if (lean_obj_tag(v_x_4670_) == 0)
{
lean_dec_ref(v_c_4667_);
lean_dec(v_iX_4666_);
return v_x_4669_;
}
else
{
lean_object* v_head_4671_; lean_object* v_tail_4672_; lean_object* v___x_4674_; uint8_t v_isShared_4675_; uint8_t v_isSharedCheck_4751_; 
v_head_4671_ = lean_ctor_get(v_x_4670_, 0);
v_tail_4672_ = lean_ctor_get(v_x_4670_, 1);
v_isSharedCheck_4751_ = !lean_is_exclusive(v_x_4670_);
if (v_isSharedCheck_4751_ == 0)
{
v___x_4674_ = v_x_4670_;
v_isShared_4675_ = v_isSharedCheck_4751_;
goto v_resetjp_4673_;
}
else
{
lean_inc(v_tail_4672_);
lean_inc(v_head_4671_);
lean_dec(v_x_4670_);
v___x_4674_ = lean_box(0);
v_isShared_4675_ = v_isSharedCheck_4751_;
goto v_resetjp_4673_;
}
v_resetjp_4673_:
{
lean_object* v___y_4677_; lean_object* v___y_4678_; lean_object* v___y_4679_; lean_object* v___y_4680_; lean_object* v___y_4681_; lean_object* v_snd_4689_; lean_object* v_snd_4690_; lean_object* v_snd_4691_; lean_object* v_fst_4692_; lean_object* v_fst_4693_; lean_object* v_fst_4694_; lean_object* v___x_4696_; uint8_t v_isShared_4697_; uint8_t v_isSharedCheck_4749_; 
v_snd_4689_ = lean_ctor_get(v_x_4669_, 1);
lean_inc(v_snd_4689_);
v_snd_4690_ = lean_ctor_get(v_snd_4689_, 1);
lean_inc(v_snd_4690_);
v_snd_4691_ = lean_ctor_get(v_snd_4690_, 1);
lean_inc(v_snd_4691_);
v_fst_4692_ = lean_ctor_get(v_x_4669_, 0);
lean_inc(v_fst_4692_);
lean_dec_ref(v_x_4669_);
v_fst_4693_ = lean_ctor_get(v_snd_4689_, 0);
lean_inc(v_fst_4693_);
lean_dec(v_snd_4689_);
v_fst_4694_ = lean_ctor_get(v_snd_4690_, 0);
v_isSharedCheck_4749_ = !lean_is_exclusive(v_snd_4690_);
if (v_isSharedCheck_4749_ == 0)
{
lean_object* v_unused_4750_; 
v_unused_4750_ = lean_ctor_get(v_snd_4690_, 1);
lean_dec(v_unused_4750_);
v___x_4696_ = v_snd_4690_;
v_isShared_4697_ = v_isSharedCheck_4749_;
goto v_resetjp_4695_;
}
else
{
lean_inc(v_fst_4694_);
lean_dec(v_snd_4690_);
v___x_4696_ = lean_box(0);
v_isShared_4697_ = v_isSharedCheck_4749_;
goto v_resetjp_4695_;
}
v___jp_4676_:
{
lean_object* v___x_4683_; 
if (v_isShared_4675_ == 0)
{
lean_ctor_set_tag(v___x_4674_, 0);
lean_ctor_set(v___x_4674_, 1, v___y_4681_);
lean_ctor_set(v___x_4674_, 0, v___y_4679_);
v___x_4683_ = v___x_4674_;
goto v_reusejp_4682_;
}
else
{
lean_object* v_reuseFailAlloc_4688_; 
v_reuseFailAlloc_4688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4688_, 0, v___y_4679_);
lean_ctor_set(v_reuseFailAlloc_4688_, 1, v___y_4681_);
v___x_4683_ = v_reuseFailAlloc_4688_;
goto v_reusejp_4682_;
}
v_reusejp_4682_:
{
lean_object* v___x_4684_; lean_object* v___x_4685_; lean_object* v___x_4686_; 
v___x_4684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4684_, 0, v___y_4678_);
lean_ctor_set(v___x_4684_, 1, v___x_4683_);
v___x_4685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4685_, 0, v___y_4677_);
lean_ctor_set(v___x_4685_, 1, v___x_4684_);
v___x_4686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4686_, 0, v___y_4680_);
lean_ctor_set(v___x_4686_, 1, v___x_4685_);
v_x_4669_ = v___x_4686_;
v_x_4670_ = v_tail_4672_;
goto _start;
}
}
v_resetjp_4695_:
{
lean_object* v_fst_4698_; lean_object* v_snd_4699_; lean_object* v___x_4701_; uint8_t v_isShared_4702_; uint8_t v_isSharedCheck_4748_; 
v_fst_4698_ = lean_ctor_get(v_snd_4691_, 0);
v_snd_4699_ = lean_ctor_get(v_snd_4691_, 1);
v_isSharedCheck_4748_ = !lean_is_exclusive(v_snd_4691_);
if (v_isSharedCheck_4748_ == 0)
{
v___x_4701_ = v_snd_4691_;
v_isShared_4702_ = v_isSharedCheck_4748_;
goto v_resetjp_4700_;
}
else
{
lean_inc(v_snd_4699_);
lean_inc(v_fst_4698_);
lean_dec(v_snd_4691_);
v___x_4701_ = lean_box(0);
v_isShared_4702_ = v_isSharedCheck_4748_;
goto v_resetjp_4700_;
}
v_resetjp_4700_:
{
lean_object* v___y_4704_; lean_object* v___y_4705_; lean_object* v___y_4706_; lean_object* v___y_4707_; lean_object* v___y_4708_; lean_object* v___x_4716_; lean_object* v___x_4717_; lean_object* v___x_4718_; lean_object* v_pr_4719_; uint8_t v_opp_4720_; lean_object* v_base_4721_; lean_object* v_F0_4722_; lean_object* v_pp_4723_; lean_object* v_m_4724_; lean_object* v___y_4726_; lean_object* v___y_4727_; lean_object* v___y_4728_; lean_object* v___y_4729_; lean_object* v___y_4736_; lean_object* v___y_4737_; lean_object* v___y_4738_; lean_object* v___y_4741_; lean_object* v___y_4742_; lean_object* v___y_4745_; 
v___x_4716_ = l_G2Num_PilotS3c_instInhabitedCData_default;
v___x_4717_ = lean_array_get_borrowed(v___x_4716_, v_data_4665_, v_iX_4666_);
v___x_4718_ = lean_array_get_borrowed(v___x_4716_, v_data_4665_, v_head_4671_);
lean_inc_ref(v_c_4667_);
v_pr_4719_ = l_G2Num_CertSJ3Y_pairS(v_c_4667_, v_a_4668_, v___x_4717_, v___x_4718_);
v_opp_4720_ = lean_ctor_get_uint8(v_pr_4719_, sizeof(void*)*8);
v_base_4721_ = lean_ctor_get(v_pr_4719_, 0);
lean_inc(v_base_4721_);
v_F0_4722_ = lean_ctor_get(v_pr_4719_, 1);
lean_inc(v_F0_4722_);
v_pp_4723_ = lean_ctor_get(v_pr_4719_, 2);
lean_inc(v_pp_4723_);
v_m_4724_ = lean_ctor_get(v_pr_4719_, 7);
lean_inc(v_m_4724_);
lean_dec_ref(v_pr_4719_);
if (v_opp_4720_ == 0)
{
lean_dec(v_F0_4722_);
v___y_4745_ = v_fst_4692_;
goto v___jp_4744_;
}
else
{
uint8_t v___x_4747_; 
v___x_4747_ = lean_int_dec_le(v_fst_4692_, v_F0_4722_);
if (v___x_4747_ == 0)
{
lean_dec(v_fst_4692_);
v___y_4745_ = v_F0_4722_;
goto v___jp_4744_;
}
else
{
lean_dec(v_F0_4722_);
v___y_4745_ = v_fst_4692_;
goto v___jp_4744_;
}
}
v___jp_4703_:
{
lean_object* v___x_4710_; 
if (v_isShared_4702_ == 0)
{
lean_ctor_set(v___x_4701_, 1, v___y_4708_);
lean_ctor_set(v___x_4701_, 0, v_head_4671_);
v___x_4710_ = v___x_4701_;
goto v_reusejp_4709_;
}
else
{
lean_object* v_reuseFailAlloc_4715_; 
v_reuseFailAlloc_4715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4715_, 0, v_head_4671_);
lean_ctor_set(v_reuseFailAlloc_4715_, 1, v___y_4708_);
v___x_4710_ = v_reuseFailAlloc_4715_;
goto v_reusejp_4709_;
}
v_reusejp_4709_:
{
lean_object* v___x_4712_; 
lean_inc(v_iX_4666_);
if (v_isShared_4697_ == 0)
{
lean_ctor_set(v___x_4696_, 1, v___x_4710_);
lean_ctor_set(v___x_4696_, 0, v_iX_4666_);
v___x_4712_ = v___x_4696_;
goto v_reusejp_4711_;
}
else
{
lean_object* v_reuseFailAlloc_4714_; 
v_reuseFailAlloc_4714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4714_, 0, v_iX_4666_);
lean_ctor_set(v_reuseFailAlloc_4714_, 1, v___x_4710_);
v___x_4712_ = v_reuseFailAlloc_4714_;
goto v_reusejp_4711_;
}
v_reusejp_4711_:
{
lean_object* v___x_4713_; 
v___x_4713_ = lean_array_push(v_snd_4699_, v___x_4712_);
v___y_4677_ = v___y_4704_;
v___y_4678_ = v___y_4705_;
v___y_4679_ = v___y_4706_;
v___y_4680_ = v___y_4707_;
v___y_4681_ = v___x_4713_;
goto v___jp_4676_;
}
}
}
v___jp_4725_:
{
lean_object* v___x_4730_; uint8_t v___x_4731_; 
v___x_4730_ = lean_unsigned_to_nat(0u);
v___x_4731_ = lean_nat_dec_lt(v___x_4730_, v_m_4724_);
if (v___x_4731_ == 0)
{
lean_dec(v_m_4724_);
lean_dec(v_base_4721_);
lean_del_object(v___x_4701_);
lean_del_object(v___x_4696_);
lean_dec(v_head_4671_);
v___y_4677_ = v___y_4726_;
v___y_4678_ = v___y_4727_;
v___y_4679_ = v___y_4729_;
v___y_4680_ = v___y_4728_;
v___y_4681_ = v_snd_4699_;
goto v___jp_4676_;
}
else
{
lean_object* v___x_4732_; uint8_t v___x_4733_; 
v___x_4732_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_4733_ = lean_int_dec_lt(v___x_4732_, v_base_4721_);
lean_dec(v_base_4721_);
if (v___x_4733_ == 0)
{
lean_object* v___x_4734_; 
lean_dec(v_m_4724_);
v___x_4734_ = lean_unsigned_to_nat(99u);
v___y_4704_ = v___y_4726_;
v___y_4705_ = v___y_4727_;
v___y_4706_ = v___y_4729_;
v___y_4707_ = v___y_4728_;
v___y_4708_ = v___x_4734_;
goto v___jp_4703_;
}
else
{
v___y_4704_ = v___y_4726_;
v___y_4705_ = v___y_4727_;
v___y_4706_ = v___y_4729_;
v___y_4707_ = v___y_4728_;
v___y_4708_ = v_m_4724_;
goto v___jp_4703_;
}
}
}
v___jp_4735_:
{
uint8_t v___x_4739_; 
v___x_4739_ = lean_nat_dec_le(v_fst_4698_, v_m_4724_);
if (v___x_4739_ == 0)
{
v___y_4726_ = v___y_4736_;
v___y_4727_ = v___y_4738_;
v___y_4728_ = v___y_4737_;
v___y_4729_ = v_fst_4698_;
goto v___jp_4725_;
}
else
{
lean_dec(v_fst_4698_);
lean_inc(v_m_4724_);
v___y_4726_ = v___y_4736_;
v___y_4727_ = v___y_4738_;
v___y_4728_ = v___y_4737_;
v___y_4729_ = v_m_4724_;
goto v___jp_4725_;
}
}
v___jp_4740_:
{
if (v_opp_4720_ == 0)
{
uint8_t v___x_4743_; 
v___x_4743_ = lean_int_dec_le(v_fst_4694_, v_base_4721_);
if (v___x_4743_ == 0)
{
lean_dec(v_fst_4694_);
lean_inc(v_base_4721_);
v___y_4736_ = v___y_4742_;
v___y_4737_ = v___y_4741_;
v___y_4738_ = v_base_4721_;
goto v___jp_4735_;
}
else
{
v___y_4736_ = v___y_4742_;
v___y_4737_ = v___y_4741_;
v___y_4738_ = v_fst_4694_;
goto v___jp_4735_;
}
}
else
{
v___y_4736_ = v___y_4742_;
v___y_4737_ = v___y_4741_;
v___y_4738_ = v_fst_4694_;
goto v___jp_4735_;
}
}
v___jp_4744_:
{
if (v_opp_4720_ == 0)
{
lean_dec(v_pp_4723_);
v___y_4741_ = v___y_4745_;
v___y_4742_ = v_fst_4693_;
goto v___jp_4740_;
}
else
{
uint8_t v___x_4746_; 
v___x_4746_ = lean_int_dec_le(v_fst_4693_, v_pp_4723_);
if (v___x_4746_ == 0)
{
lean_dec(v_fst_4693_);
v___y_4741_ = v___y_4745_;
v___y_4742_ = v_pp_4723_;
goto v___jp_4740_;
}
else
{
lean_dec(v_pp_4723_);
v___y_4741_ = v___y_4745_;
v___y_4742_ = v_fst_4693_;
goto v___jp_4740_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_pairLoopS_spec__0___boxed(lean_object* v_data_4752_, lean_object* v_iX_4753_, lean_object* v_c_4754_, lean_object* v_a_4755_, lean_object* v_x_4756_, lean_object* v_x_4757_){
_start:
{
lean_object* v_res_4758_; 
v_res_4758_ = l_List_foldl___at___00G2Num_CertSJ3Y_pairLoopS_spec__0(v_data_4752_, v_iX_4753_, v_c_4754_, v_a_4755_, v_x_4756_, v_x_4757_);
lean_dec_ref(v_a_4755_);
lean_dec_ref(v_data_4752_);
return v_res_4758_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_pairLoopS_spec__1(lean_object* v_data_4759_, lean_object* v_c_4760_, lean_object* v_a_4761_, lean_object* v_x_4762_, lean_object* v_x_4763_){
_start:
{
if (lean_obj_tag(v_x_4763_) == 0)
{
lean_dec_ref(v_c_4760_);
return v_x_4762_;
}
else
{
lean_object* v_head_4764_; lean_object* v_tail_4765_; lean_object* v___x_4766_; lean_object* v___x_4767_; lean_object* v___x_4768_; lean_object* v___x_4769_; lean_object* v___x_4770_; 
v_head_4764_ = lean_ctor_get(v_x_4763_, 0);
lean_inc(v_head_4764_);
v_tail_4765_ = lean_ctor_get(v_x_4763_, 1);
lean_inc(v_tail_4765_);
lean_dec_ref_known(v_x_4763_, 2);
v___x_4766_ = lean_array_get_size(v_data_4759_);
v___x_4767_ = lean_unsigned_to_nat(1u);
v___x_4768_ = lean_box(0);
v___x_4769_ = l_List_range_x27TR_go(v___x_4767_, v___x_4766_, v___x_4766_, v___x_4768_);
lean_inc_ref(v_c_4760_);
v___x_4770_ = l_List_foldl___at___00G2Num_CertSJ3Y_pairLoopS_spec__0(v_data_4759_, v_head_4764_, v_c_4760_, v_a_4761_, v_x_4762_, v___x_4769_);
v_x_4762_ = v___x_4770_;
v_x_4763_ = v_tail_4765_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_pairLoopS_spec__1___boxed(lean_object* v_data_4772_, lean_object* v_c_4773_, lean_object* v_a_4774_, lean_object* v_x_4775_, lean_object* v_x_4776_){
_start:
{
lean_object* v_res_4777_; 
v_res_4777_ = l_List_foldl___at___00G2Num_CertSJ3Y_pairLoopS_spec__1(v_data_4772_, v_c_4773_, v_a_4774_, v_x_4775_, v_x_4776_);
lean_dec_ref(v_a_4774_);
lean_dec_ref(v_data_4772_);
return v_res_4777_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_pairLoopS___closed__2(void){
_start:
{
lean_object* v___x_4783_; lean_object* v___x_4784_; lean_object* v___x_4785_; 
v___x_4783_ = ((lean_object*)(l_G2Num_CertSJ3Y_pairLoopS___closed__1));
v___x_4784_ = l_G2Num_PilotS3c_SI_BIG;
v___x_4785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4785_, 0, v___x_4784_);
lean_ctor_set(v___x_4785_, 1, v___x_4783_);
return v___x_4785_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_pairLoopS___closed__3(void){
_start:
{
lean_object* v___x_4786_; lean_object* v___x_4787_; lean_object* v___x_4788_; 
v___x_4786_ = lean_obj_once(&l_G2Num_CertSJ3Y_pairLoopS___closed__2, &l_G2Num_CertSJ3Y_pairLoopS___closed__2_once, _init_l_G2Num_CertSJ3Y_pairLoopS___closed__2);
v___x_4787_ = l_G2Num_PilotS3c_SI_BIG;
v___x_4788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4788_, 0, v___x_4787_);
lean_ctor_set(v___x_4788_, 1, v___x_4786_);
return v___x_4788_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_pairLoopS___closed__4(void){
_start:
{
lean_object* v___x_4789_; lean_object* v___x_4790_; lean_object* v___x_4791_; 
v___x_4789_ = lean_obj_once(&l_G2Num_CertSJ3Y_pairLoopS___closed__3, &l_G2Num_CertSJ3Y_pairLoopS___closed__3_once, _init_l_G2Num_CertSJ3Y_pairLoopS___closed__3);
v___x_4790_ = l_G2Num_PilotS3c_SI_BIG;
v___x_4791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4791_, 0, v___x_4790_);
lean_ctor_set(v___x_4791_, 1, v___x_4789_);
return v___x_4791_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_pairLoopS(lean_object* v_c_4792_, lean_object* v_a_4793_, lean_object* v_data_4794_){
_start:
{
lean_object* v___x_4795_; lean_object* v___x_4796_; lean_object* v___x_4797_; lean_object* v___x_4798_; lean_object* v___x_4799_; lean_object* v___x_4800_; 
v___x_4795_ = lean_obj_once(&l_G2Num_CertSJ3Y_pairLoopS___closed__4, &l_G2Num_CertSJ3Y_pairLoopS___closed__4_once, _init_l_G2Num_CertSJ3Y_pairLoopS___closed__4);
v___x_4796_ = lean_array_get_size(v_data_4794_);
v___x_4797_ = lean_unsigned_to_nat(1u);
v___x_4798_ = lean_box(0);
v___x_4799_ = l_List_range_x27TR_go(v___x_4797_, v___x_4796_, v___x_4796_, v___x_4798_);
v___x_4800_ = l_List_foldl___at___00G2Num_CertSJ3Y_pairLoopS_spec__1(v_data_4794_, v_c_4792_, v_a_4793_, v___x_4795_, v___x_4799_);
return v___x_4800_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_pairLoopS___boxed(lean_object* v_c_4801_, lean_object* v_a_4802_, lean_object* v_data_4803_){
_start:
{
lean_object* v_res_4804_; 
v_res_4804_ = l_G2Num_CertSJ3Y_pairLoopS(v_c_4801_, v_a_4802_, v_data_4803_);
lean_dec_ref(v_data_4803_);
lean_dec_ref(v_a_4802_);
return v_res_4804_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__2(lean_object* v_s2_4805_, lean_object* v_c_4806_, lean_object* v___x_4807_, lean_object* v_as_4808_, size_t v_i_4809_, size_t v_stop_4810_){
_start:
{
uint8_t v___x_4815_; 
v___x_4815_ = lean_usize_dec_eq(v_i_4809_, v_stop_4810_);
if (v___x_4815_ == 0)
{
lean_object* v___x_4816_; lean_object* v_al_4817_; lean_object* v___x_4818_; uint8_t v___x_4819_; lean_object* v___x_4820_; lean_object* v___x_4821_; lean_object* v___x_4822_; lean_object* v___x_4823_; lean_object* v___x_4824_; uint8_t v___x_4825_; 
v___x_4816_ = lean_array_uget_borrowed(v_as_4808_, v_i_4809_);
v_al_4817_ = lean_ctor_get(v___x_4816_, 2);
v___x_4818_ = lean_unsigned_to_nat(0u);
v___x_4819_ = lean_nat_dec_lt(v___x_4818_, v___x_4807_);
v___x_4820_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_4821_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_4822_ = lean_array_get_borrowed(v___x_4820_, v_al_4817_, v___x_4818_);
lean_inc(v___x_4822_);
v___x_4823_ = l_G2Num_PilotS3c_TM_smulN(v_s2_4805_, v___x_4822_);
v___x_4824_ = l_G2Num_PilotS3c_TM_lower(v_c_4806_, v___x_4823_);
v___x_4825_ = lean_int_dec_lt(v___x_4821_, v___x_4824_);
lean_dec(v___x_4824_);
if (v___x_4825_ == 0)
{
if (v___x_4819_ == 0)
{
goto v___jp_4811_;
}
else
{
return v___x_4819_;
}
}
else
{
goto v___jp_4811_;
}
}
else
{
uint8_t v___x_4826_; 
v___x_4826_ = 0;
return v___x_4826_;
}
v___jp_4811_:
{
size_t v___x_4812_; size_t v___x_4813_; 
v___x_4812_ = ((size_t)1ULL);
v___x_4813_ = lean_usize_add(v_i_4809_, v___x_4812_);
v_i_4809_ = v___x_4813_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__2___boxed(lean_object* v_s2_4827_, lean_object* v_c_4828_, lean_object* v___x_4829_, lean_object* v_as_4830_, lean_object* v_i_4831_, lean_object* v_stop_4832_){
_start:
{
size_t v_i_boxed_4833_; size_t v_stop_boxed_4834_; uint8_t v_res_4835_; lean_object* v_r_4836_; 
v_i_boxed_4833_ = lean_unbox_usize(v_i_4831_);
lean_dec(v_i_4831_);
v_stop_boxed_4834_ = lean_unbox_usize(v_stop_4832_);
lean_dec(v_stop_4832_);
v_res_4835_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__2(v_s2_4827_, v_c_4828_, v___x_4829_, v_as_4830_, v_i_boxed_4833_, v_stop_boxed_4834_);
lean_dec_ref(v_as_4830_);
lean_dec(v___x_4829_);
lean_dec_ref(v_c_4828_);
lean_dec(v_s2_4827_);
v_r_4836_ = lean_box(v_res_4835_);
return v_r_4836_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__0(lean_object* v_s4_4837_, lean_object* v_c_4838_, lean_object* v_as_4839_, size_t v_i_4840_, size_t v_stop_4841_){
_start:
{
uint8_t v___x_4842_; 
v___x_4842_ = lean_usize_dec_eq(v_i_4840_, v_stop_4841_);
if (v___x_4842_ == 0)
{
lean_object* v___x_4843_; lean_object* v_al_4844_; lean_object* v___x_4845_; lean_object* v___x_4846_; lean_object* v___x_4847_; lean_object* v___x_4848_; lean_object* v___x_4849_; lean_object* v___x_4850_; uint8_t v___x_4851_; 
v___x_4843_ = lean_array_uget_borrowed(v_as_4839_, v_i_4840_);
v_al_4844_ = lean_ctor_get(v___x_4843_, 2);
v___x_4845_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_4846_ = lean_unsigned_to_nat(2u);
v___x_4847_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_4848_ = lean_array_get_borrowed(v___x_4845_, v_al_4844_, v___x_4846_);
lean_inc(v___x_4848_);
v___x_4849_ = l_G2Num_PilotS3c_TM_smulN(v_s4_4837_, v___x_4848_);
v___x_4850_ = l_G2Num_PilotS3c_TM_lower(v_c_4838_, v___x_4849_);
v___x_4851_ = lean_int_dec_lt(v___x_4847_, v___x_4850_);
lean_dec(v___x_4850_);
if (v___x_4851_ == 0)
{
uint8_t v___x_4852_; 
v___x_4852_ = 1;
return v___x_4852_;
}
else
{
size_t v___x_4853_; size_t v___x_4854_; 
v___x_4853_ = ((size_t)1ULL);
v___x_4854_ = lean_usize_add(v_i_4840_, v___x_4853_);
v_i_4840_ = v___x_4854_;
goto _start;
}
}
else
{
uint8_t v___x_4856_; 
v___x_4856_ = 0;
return v___x_4856_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__0___boxed(lean_object* v_s4_4857_, lean_object* v_c_4858_, lean_object* v_as_4859_, lean_object* v_i_4860_, lean_object* v_stop_4861_){
_start:
{
size_t v_i_boxed_4862_; size_t v_stop_boxed_4863_; uint8_t v_res_4864_; lean_object* v_r_4865_; 
v_i_boxed_4862_ = lean_unbox_usize(v_i_4860_);
lean_dec(v_i_4860_);
v_stop_boxed_4863_ = lean_unbox_usize(v_stop_4861_);
lean_dec(v_stop_4861_);
v_res_4864_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__0(v_s4_4857_, v_c_4858_, v_as_4859_, v_i_boxed_4862_, v_stop_boxed_4863_);
lean_dec_ref(v_as_4859_);
lean_dec_ref(v_c_4858_);
lean_dec(v_s4_4857_);
v_r_4865_ = lean_box(v_res_4864_);
return v_r_4865_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__1(lean_object* v_s3_4866_, lean_object* v_c_4867_, uint8_t v___y_4868_, lean_object* v_as_4869_, size_t v_i_4870_, size_t v_stop_4871_){
_start:
{
uint8_t v___x_4876_; 
v___x_4876_ = lean_usize_dec_eq(v_i_4870_, v_stop_4871_);
if (v___x_4876_ == 0)
{
lean_object* v___x_4877_; lean_object* v_typ_4878_; lean_object* v_al_4879_; lean_object* v___x_4880_; lean_object* v___x_4881_; uint8_t v___x_4882_; 
v___x_4877_ = lean_array_uget_borrowed(v_as_4869_, v_i_4870_);
v_typ_4878_ = lean_ctor_get(v___x_4877_, 0);
v_al_4879_ = lean_ctor_get(v___x_4877_, 2);
v___x_4880_ = l_G2Num_PilotS3c_sideOf(v_typ_4878_);
v___x_4881_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_4882_ = lean_int_dec_eq(v___x_4880_, v___x_4881_);
if (v___x_4882_ == 0)
{
lean_object* v___x_4883_; lean_object* v___x_4884_; lean_object* v___x_4885_; lean_object* v___x_4886_; lean_object* v___x_4887_; lean_object* v___x_4888_; uint8_t v___x_4889_; 
v___x_4883_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_4884_ = lean_unsigned_to_nat(1u);
v___x_4885_ = lean_int_mul(v_s3_4866_, v___x_4880_);
lean_dec(v___x_4880_);
v___x_4886_ = lean_array_get_borrowed(v___x_4883_, v_al_4879_, v___x_4884_);
lean_inc(v___x_4886_);
v___x_4887_ = l_G2Num_PilotS3c_TM_smulN(v___x_4885_, v___x_4886_);
lean_dec(v___x_4885_);
v___x_4888_ = l_G2Num_PilotS3c_TM_lower(v_c_4867_, v___x_4887_);
v___x_4889_ = lean_int_dec_lt(v___x_4881_, v___x_4888_);
lean_dec(v___x_4888_);
if (v___x_4889_ == 0)
{
if (v___y_4868_ == 0)
{
goto v___jp_4872_;
}
else
{
return v___y_4868_;
}
}
else
{
goto v___jp_4872_;
}
}
else
{
lean_dec(v___x_4880_);
goto v___jp_4872_;
}
}
else
{
uint8_t v___x_4890_; 
v___x_4890_ = 0;
return v___x_4890_;
}
v___jp_4872_:
{
size_t v___x_4873_; size_t v___x_4874_; 
v___x_4873_ = ((size_t)1ULL);
v___x_4874_ = lean_usize_add(v_i_4870_, v___x_4873_);
v_i_4870_ = v___x_4874_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__1___boxed(lean_object* v_s3_4891_, lean_object* v_c_4892_, lean_object* v___y_4893_, lean_object* v_as_4894_, lean_object* v_i_4895_, lean_object* v_stop_4896_){
_start:
{
uint8_t v___y_1135__boxed_4897_; size_t v_i_boxed_4898_; size_t v_stop_boxed_4899_; uint8_t v_res_4900_; lean_object* v_r_4901_; 
v___y_1135__boxed_4897_ = lean_unbox(v___y_4893_);
v_i_boxed_4898_ = lean_unbox_usize(v_i_4895_);
lean_dec(v_i_4895_);
v_stop_boxed_4899_ = lean_unbox_usize(v_stop_4896_);
lean_dec(v_stop_4896_);
v_res_4900_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__1(v_s3_4891_, v_c_4892_, v___y_1135__boxed_4897_, v_as_4894_, v_i_boxed_4898_, v_stop_boxed_4899_);
lean_dec_ref(v_as_4894_);
lean_dec_ref(v_c_4892_);
lean_dec(v_s3_4891_);
v_r_4901_ = lean_box(v_res_4900_);
return v_r_4901_;
}
}
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_signsOkS(lean_object* v_r_4902_, lean_object* v_data_4903_){
_start:
{
lean_object* v_c_4904_; lean_object* v_II_4905_; lean_object* v___x_4906_; lean_object* v_dt0_4907_; lean_object* v_al_4908_; lean_object* v___x_4909_; lean_object* v___x_4910_; lean_object* v___x_4911_; lean_object* v_a0_4912_; lean_object* v___x_4913_; lean_object* v___x_4914_; lean_object* v___x_4915_; lean_object* v_al_4916_; lean_object* v___x_4917_; lean_object* v_a0_4918_; lean_object* v___x_4919_; lean_object* v_s4_4920_; lean_object* v___x_4929_; lean_object* v_s3_4930_; uint8_t v___y_4932_; lean_object* v___x_4939_; uint8_t v___x_4940_; 
v_c_4904_ = lean_ctor_get(v_r_4902_, 4);
v_II_4905_ = lean_ctor_get(v_r_4902_, 24);
v___x_4906_ = lean_unsigned_to_nat(0u);
v_dt0_4907_ = l_G2Num_CertSJ3Y_findCOf(v_data_4903_, v___x_4906_, v___x_4906_);
v_al_4908_ = lean_ctor_get(v_dt0_4907_, 2);
lean_inc_ref(v_al_4908_);
lean_dec_ref(v_dt0_4907_);
v___x_4909_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_4910_ = lean_unsigned_to_nat(2u);
v___x_4911_ = lean_array_get_borrowed(v___x_4909_, v_al_4908_, v___x_4910_);
v_a0_4912_ = lean_ctor_get(v___x_4911_, 0);
v___x_4913_ = lean_unsigned_to_nat(1u);
v___x_4914_ = lean_nat_add(v_II_4905_, v___x_4913_);
v___x_4915_ = l_G2Num_CertSJ3Y_findCOf(v_data_4903_, v___x_4906_, v___x_4914_);
lean_dec(v___x_4914_);
v_al_4916_ = lean_ctor_get(v___x_4915_, 2);
lean_inc_ref(v_al_4916_);
lean_dec_ref(v___x_4915_);
v___x_4917_ = lean_array_get(v___x_4909_, v_al_4916_, v___x_4913_);
lean_dec_ref(v_al_4916_);
v_a0_4918_ = lean_ctor_get(v___x_4917_, 0);
lean_inc_ref(v_a0_4918_);
lean_dec(v___x_4917_);
v___x_4919_ = l_G2Num_PilotS3c_TM_mid(v_a0_4912_);
v_s4_4920_ = l_G2Num_CertSJ3Y_sgnC(v___x_4919_);
lean_dec(v___x_4919_);
v___x_4929_ = l_G2Num_PilotS3c_TM_mid(v_a0_4918_);
lean_dec_ref(v_a0_4918_);
v_s3_4930_ = l_G2Num_CertSJ3Y_sgnC(v___x_4929_);
lean_dec(v___x_4929_);
v___x_4939_ = lean_array_get_size(v_data_4903_);
v___x_4940_ = lean_nat_dec_lt(v___x_4906_, v___x_4939_);
if (v___x_4940_ == 0)
{
uint8_t v___x_4941_; 
lean_dec_ref(v_al_4908_);
v___x_4941_ = 1;
v___y_4932_ = v___x_4941_;
goto v___jp_4931_;
}
else
{
lean_object* v___x_4942_; 
v___x_4942_ = lean_array_get(v___x_4909_, v_al_4908_, v___x_4906_);
lean_dec_ref(v_al_4908_);
if (v___x_4940_ == 0)
{
lean_dec(v___x_4942_);
v___y_4932_ = v___x_4940_;
goto v___jp_4931_;
}
else
{
lean_object* v_a0_4943_; lean_object* v___x_4944_; lean_object* v_s2_4945_; size_t v___x_4946_; size_t v___x_4947_; uint8_t v___x_4948_; 
v_a0_4943_ = lean_ctor_get(v___x_4942_, 0);
lean_inc_ref(v_a0_4943_);
lean_dec(v___x_4942_);
v___x_4944_ = l_G2Num_PilotS3c_TM_mid(v_a0_4943_);
lean_dec_ref(v_a0_4943_);
v_s2_4945_ = l_G2Num_CertSJ3Y_sgnC(v___x_4944_);
lean_dec(v___x_4944_);
v___x_4946_ = ((size_t)0ULL);
v___x_4947_ = lean_usize_of_nat(v___x_4939_);
v___x_4948_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__2(v_s2_4945_, v_c_4904_, v___x_4939_, v_data_4903_, v___x_4946_, v___x_4947_);
lean_dec(v_s2_4945_);
if (v___x_4948_ == 0)
{
v___y_4932_ = v___x_4940_;
goto v___jp_4931_;
}
else
{
uint8_t v___x_4949_; 
lean_dec(v_s3_4930_);
lean_dec(v_s4_4920_);
v___x_4949_ = 0;
return v___x_4949_;
}
}
}
v___jp_4921_:
{
lean_object* v___x_4922_; uint8_t v___x_4923_; 
v___x_4922_ = lean_array_get_size(v_data_4903_);
v___x_4923_ = lean_nat_dec_lt(v___x_4906_, v___x_4922_);
if (v___x_4923_ == 0)
{
uint8_t v___x_4924_; 
lean_dec(v_s4_4920_);
v___x_4924_ = 1;
return v___x_4924_;
}
else
{
if (v___x_4923_ == 0)
{
lean_dec(v_s4_4920_);
return v___x_4923_;
}
else
{
size_t v___x_4925_; size_t v___x_4926_; uint8_t v___x_4927_; 
v___x_4925_ = ((size_t)0ULL);
v___x_4926_ = lean_usize_of_nat(v___x_4922_);
v___x_4927_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__0(v_s4_4920_, v_c_4904_, v_data_4903_, v___x_4925_, v___x_4926_);
lean_dec(v_s4_4920_);
if (v___x_4927_ == 0)
{
return v___x_4923_;
}
else
{
uint8_t v___x_4928_; 
v___x_4928_ = 0;
return v___x_4928_;
}
}
}
}
v___jp_4931_:
{
lean_object* v___x_4933_; uint8_t v___x_4934_; 
v___x_4933_ = lean_array_get_size(v_data_4903_);
v___x_4934_ = lean_nat_dec_lt(v___x_4906_, v___x_4933_);
if (v___x_4934_ == 0)
{
lean_dec(v_s3_4930_);
goto v___jp_4921_;
}
else
{
if (v___x_4934_ == 0)
{
lean_dec(v_s3_4930_);
goto v___jp_4921_;
}
else
{
size_t v___x_4935_; size_t v___x_4936_; uint8_t v___x_4937_; 
v___x_4935_ = ((size_t)0ULL);
v___x_4936_ = lean_usize_of_nat(v___x_4933_);
v___x_4937_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_signsOkS_spec__1(v_s3_4930_, v_c_4904_, v___y_4932_, v_data_4903_, v___x_4935_, v___x_4936_);
lean_dec(v_s3_4930_);
if (v___x_4937_ == 0)
{
goto v___jp_4921_;
}
else
{
uint8_t v___x_4938_; 
lean_dec(v_s4_4920_);
v___x_4938_ = 0;
return v___x_4938_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_signsOkS___boxed(lean_object* v_r_4950_, lean_object* v_data_4951_){
_start:
{
uint8_t v_res_4952_; lean_object* v_r_4953_; 
v_res_4952_ = l_G2Num_CertSJ3Y_signsOkS(v_r_4950_, v_data_4951_);
lean_dec_ref(v_data_4951_);
lean_dec_ref(v_r_4950_);
v_r_4953_ = lean_box(v_res_4952_);
return v_r_4953_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_devS(lean_object* v_r_4954_, lean_object* v_s5_4955_, lean_object* v_t_4956_, lean_object* v_data_4957_, lean_object* v_av_4958_, lean_object* v_amv_4959_, lean_object* v_i_4960_){
_start:
{
lean_object* v_lhi_4961_; lean_object* v___x_4962_; lean_object* v_d_4963_; lean_object* v_fst_4965_; lean_object* v_snd_4966_; lean_object* v_typ_4980_; lean_object* v_pos_4981_; lean_object* v___x_4982_; lean_object* v___x_4983_; lean_object* v_Sn_4984_; lean_object* v___x_4985_; uint8_t v___x_4986_; lean_object* v___y_4988_; 
v_lhi_4961_ = lean_ctor_get(v_s5_4955_, 12);
v___x_4962_ = l_G2Num_PilotS3c_instInhabitedCData_default;
v_d_4963_ = lean_array_get_borrowed(v___x_4962_, v_data_4957_, v_i_4960_);
v_typ_4980_ = lean_ctor_get(v_d_4963_, 0);
v_pos_4981_ = lean_ctor_get(v_d_4963_, 1);
v___x_4982_ = l_Int_instInhabited;
v___x_4983_ = lean_unsigned_to_nat(0u);
v_Sn_4984_ = lean_array_get_borrowed(v___x_4982_, v_lhi_4961_, v___x_4983_);
v___x_4985_ = lean_unsigned_to_nat(3u);
v___x_4986_ = lean_nat_dec_le(v___x_4985_, v_typ_4980_);
if (v___x_4986_ == 0)
{
lean_object* v_dy_5036_; lean_object* v_RdY_5037_; lean_object* v___x_5038_; 
v_dy_5036_ = lean_ctor_get(v_t_4956_, 5);
v_RdY_5037_ = lean_ctor_get(v_t_4956_, 7);
lean_inc(v_RdY_5037_);
lean_inc(v_dy_5036_);
v___x_5038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5038_, 0, v_dy_5036_);
lean_ctor_set(v___x_5038_, 1, v_RdY_5037_);
v___y_4988_ = v___x_5038_;
goto v___jp_4987_;
}
else
{
lean_object* v_dvv_5039_; 
v_dvv_5039_ = lean_ctor_get(v_t_4956_, 20);
lean_inc_ref(v_dvv_5039_);
v___y_4988_ = v_dvv_5039_;
goto v___jp_4987_;
}
v___jp_4964_:
{
lean_object* v_c_4967_; lean_object* v_L1_4968_; lean_object* v___x_4969_; lean_object* v___x_4970_; lean_object* v___x_4971_; lean_object* v___x_4972_; lean_object* v___x_4973_; lean_object* v___x_4974_; lean_object* v___x_4975_; lean_object* v___x_4976_; lean_object* v___x_4977_; lean_object* v___x_4978_; lean_object* v___x_4979_; 
v_c_4967_ = lean_ctor_get(v_r_4954_, 4);
v_L1_4968_ = lean_ctor_get(v_d_4963_, 11);
lean_inc_ref(v_L1_4968_);
v___x_4969_ = l_G2Num_PilotS3c_vnorm(v_c_4967_, v_L1_4968_);
v___x_4970_ = lean_int_mul(v_fst_4965_, v___x_4969_);
lean_dec(v_fst_4965_);
v___x_4971_ = lean_int_neg(v___x_4970_);
lean_dec(v___x_4970_);
v___x_4972_ = l_G2Num_PilotS3c_SQ;
v___x_4973_ = lean_int_ediv(v___x_4971_, v___x_4972_);
lean_dec(v___x_4971_);
v___x_4974_ = lean_int_neg(v___x_4973_);
lean_dec(v___x_4973_);
v___x_4975_ = lean_int_mul(v_snd_4966_, v___x_4969_);
lean_dec(v___x_4969_);
lean_dec(v_snd_4966_);
v___x_4976_ = lean_int_neg(v___x_4975_);
lean_dec(v___x_4975_);
v___x_4977_ = lean_int_ediv(v___x_4976_, v___x_4972_);
lean_dec(v___x_4976_);
v___x_4978_ = lean_int_neg(v___x_4977_);
lean_dec(v___x_4977_);
v___x_4979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4979_, 0, v___x_4974_);
lean_ctor_set(v___x_4979_, 1, v___x_4978_);
return v___x_4979_;
}
v___jp_4987_:
{
lean_object* v___x_4989_; lean_object* v_ed_4990_; lean_object* v_edv_4991_; lean_object* v_yv_4992_; lean_object* v___x_4993_; lean_object* v___x_4994_; lean_object* v___x_4995_; lean_object* v___x_4996_; lean_object* v_II_4997_; lean_object* v___x_4998_; lean_object* v___x_4999_; uint8_t v___x_5000_; 
lean_inc_n(v_Sn_4984_, 2);
v___x_4989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4989_, 0, v_Sn_4984_);
lean_ctor_set(v___x_4989_, 1, v_Sn_4984_);
v_ed_4990_ = lean_ctor_get(v_t_4956_, 21);
v_edv_4991_ = lean_ctor_get(v_t_4956_, 22);
v_yv_4992_ = lean_ctor_get(v_t_4956_, 24);
lean_inc_n(v_yv_4992_, 2);
v___x_4993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4993_, 0, v_yv_4992_);
lean_ctor_set(v___x_4993_, 1, v_yv_4992_);
lean_inc_n(v_av_4958_, 2);
v___x_4994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4994_, 0, v_av_4958_);
lean_ctor_set(v___x_4994_, 1, v_av_4958_);
lean_inc_n(v_amv_4959_, 2);
v___x_4995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4995_, 0, v_amv_4959_);
lean_ctor_set(v___x_4995_, 1, v_amv_4959_);
lean_inc_n(v_edv_4991_, 2);
v___x_4996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4996_, 0, v_edv_4991_);
lean_ctor_set(v___x_4996_, 1, v_edv_4991_);
v_II_4997_ = lean_ctor_get(v_r_4954_, 24);
v___x_4998_ = lean_unsigned_to_nat(1u);
v___x_4999_ = lean_nat_add(v_II_4997_, v___x_4998_);
v___x_5000_ = lean_nat_dec_eq(v_pos_4981_, v___x_4999_);
lean_dec(v___x_4999_);
if (v___x_5000_ == 0)
{
lean_object* v_fst_5001_; lean_object* v_snd_5002_; 
lean_dec_ref_known(v___x_4996_, 2);
lean_dec_ref_known(v___x_4995_, 2);
lean_dec_ref_known(v___x_4994_, 2);
lean_dec_ref_known(v___x_4993_, 2);
lean_dec_ref_known(v___x_4989_, 2);
lean_dec(v_amv_4959_);
lean_dec(v_av_4958_);
lean_dec_ref(v_t_4956_);
v_fst_5001_ = lean_ctor_get(v___y_4988_, 0);
lean_inc(v_fst_5001_);
v_snd_5002_ = lean_ctor_get(v___y_4988_, 1);
lean_inc(v_snd_5002_);
lean_dec_ref(v___y_4988_);
v_fst_4965_ = v_fst_5001_;
v_snd_4966_ = v_snd_5002_;
goto v___jp_4964_;
}
else
{
if (v___x_4986_ == 0)
{
lean_object* v_fst_5003_; lean_object* v_snd_5004_; lean_object* v___x_5005_; lean_object* v___x_5006_; lean_object* v___x_5007_; 
lean_dec_ref_known(v___x_4996_, 2);
lean_dec_ref_known(v___x_4995_, 2);
lean_dec_ref_known(v___x_4994_, 2);
lean_dec_ref_known(v___x_4993_, 2);
lean_dec_ref_known(v___x_4989_, 2);
v_fst_5003_ = lean_ctor_get(v___y_4988_, 0);
lean_inc(v_fst_5003_);
v_snd_5004_ = lean_ctor_get(v___y_4988_, 1);
lean_inc(v_snd_5004_);
lean_dec_ref(v___y_4988_);
v___x_5005_ = lean_int_add(v_fst_5003_, v_ed_4990_);
lean_dec(v_fst_5003_);
v___x_5006_ = l_G2Num_CertSJ3Y_dRyS(v_s5_4955_, v_t_4956_, v_av_4958_, v_amv_4959_);
lean_dec_ref(v_t_4956_);
v___x_5007_ = lean_int_add(v_snd_5004_, v___x_5006_);
lean_dec(v___x_5006_);
lean_dec(v_snd_5004_);
v_fst_4965_ = v___x_5005_;
v_snd_4966_ = v___x_5007_;
goto v___jp_4964_;
}
else
{
lean_object* v___x_5008_; lean_object* v_lo_5009_; lean_object* v_hi_5010_; lean_object* v___x_5011_; lean_object* v___x_5012_; lean_object* v_lo_5013_; lean_object* v_hi_5014_; lean_object* v___x_5016_; uint8_t v_isShared_5017_; uint8_t v_isSharedCheck_5035_; 
lean_dec(v_amv_4959_);
lean_dec(v_av_4958_);
lean_dec_ref(v_t_4956_);
v___x_5008_ = l_G2Num_PilotS3c_SI_one;
v_lo_5009_ = lean_ctor_get(v___x_5008_, 0);
v_hi_5010_ = lean_ctor_get(v___x_5008_, 1);
v___x_5011_ = l_G2Num_PilotS3c_SI_mul(v___x_4989_, v___x_4993_);
lean_dec_ref_known(v___x_4989_, 2);
v___x_5012_ = l_G2Num_PilotS3c_SI_div(v___x_5011_, v___x_4994_);
v_lo_5013_ = lean_ctor_get(v___x_5012_, 0);
v_hi_5014_ = lean_ctor_get(v___x_5012_, 1);
v_isSharedCheck_5035_ = !lean_is_exclusive(v___x_5012_);
if (v_isSharedCheck_5035_ == 0)
{
v___x_5016_ = v___x_5012_;
v_isShared_5017_ = v_isSharedCheck_5035_;
goto v_resetjp_5015_;
}
else
{
lean_inc(v_hi_5014_);
lean_inc(v_lo_5013_);
lean_dec(v___x_5012_);
v___x_5016_ = lean_box(0);
v_isShared_5017_ = v_isSharedCheck_5035_;
goto v_resetjp_5015_;
}
v_resetjp_5015_:
{
lean_object* v___x_5018_; lean_object* v___x_5019_; lean_object* v___x_5021_; 
v___x_5018_ = lean_int_add(v_lo_5009_, v_lo_5013_);
lean_dec(v_lo_5013_);
v___x_5019_ = lean_int_add(v_hi_5010_, v_hi_5014_);
lean_dec(v_hi_5014_);
if (v_isShared_5017_ == 0)
{
lean_ctor_set(v___x_5016_, 1, v___x_5019_);
lean_ctor_set(v___x_5016_, 0, v___x_5018_);
v___x_5021_ = v___x_5016_;
goto v_reusejp_5020_;
}
else
{
lean_object* v_reuseFailAlloc_5034_; 
v_reuseFailAlloc_5034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5034_, 0, v___x_5018_);
lean_ctor_set(v_reuseFailAlloc_5034_, 1, v___x_5019_);
v___x_5021_ = v_reuseFailAlloc_5034_;
goto v_reusejp_5020_;
}
v_reusejp_5020_:
{
lean_object* v___x_5022_; lean_object* v___x_5023_; lean_object* v_hi_5024_; lean_object* v_fst_5025_; lean_object* v_snd_5026_; lean_object* v___x_5027_; lean_object* v___x_5028_; lean_object* v___x_5029_; lean_object* v___x_5030_; lean_object* v___x_5031_; lean_object* v___x_5032_; lean_object* v___x_5033_; 
v___x_5022_ = l_G2Num_PilotS3c_SI_div(v___x_5021_, v___x_4995_);
v___x_5023_ = l_G2Num_PilotS3c_SI_mul(v___x_5022_, v___x_4996_);
lean_dec_ref(v___x_5022_);
v_hi_5024_ = lean_ctor_get(v___x_5023_, 1);
lean_inc(v_hi_5024_);
lean_dec_ref(v___x_5023_);
v_fst_5025_ = lean_ctor_get(v___y_4988_, 0);
lean_inc(v_fst_5025_);
v_snd_5026_ = lean_ctor_get(v___y_4988_, 1);
lean_inc(v_snd_5026_);
lean_dec_ref(v___y_4988_);
v___x_5027_ = lean_int_mul(v_Sn_4984_, v_hi_5024_);
lean_dec(v_hi_5024_);
v___x_5028_ = lean_int_neg(v___x_5027_);
lean_dec(v___x_5027_);
v___x_5029_ = l_G2Num_PilotS3c_SQ;
v___x_5030_ = lean_int_ediv(v___x_5028_, v___x_5029_);
lean_dec(v___x_5028_);
v___x_5031_ = lean_int_neg(v___x_5030_);
lean_dec(v___x_5030_);
v___x_5032_ = lean_int_add(v_fst_5025_, v___x_5031_);
lean_dec(v_fst_5025_);
v___x_5033_ = lean_int_add(v_snd_5026_, v___x_5031_);
lean_dec(v___x_5031_);
lean_dec(v_snd_5026_);
v_fst_4965_ = v___x_5032_;
v_snd_4966_ = v___x_5033_;
goto v___jp_4964_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_devS___boxed(lean_object* v_r_5040_, lean_object* v_s5_5041_, lean_object* v_t_5042_, lean_object* v_data_5043_, lean_object* v_av_5044_, lean_object* v_amv_5045_, lean_object* v_i_5046_){
_start:
{
lean_object* v_res_5047_; 
v_res_5047_ = l_G2Num_CertSJ3Y_devS(v_r_5040_, v_s5_5041_, v_t_5042_, v_data_5043_, v_av_5044_, v_amv_5045_, v_i_5046_);
lean_dec(v_i_5046_);
lean_dec_ref(v_data_5043_);
lean_dec_ref(v_s5_5041_);
lean_dec_ref(v_r_5040_);
return v_res_5047_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_c6StepS(lean_object* v_r_5048_, lean_object* v_s5_5049_, lean_object* v_phi0_5050_, lean_object* v_data_5051_, lean_object* v_iX_5052_, lean_object* v_iY_5053_, lean_object* v_dX1_5054_, lean_object* v_dXE_5055_, lean_object* v_stt_5056_, lean_object* v_mm_5057_){
_start:
{
lean_object* v___y_5059_; lean_object* v___y_5060_; lean_object* v___y_5061_; lean_object* v___y_5062_; lean_object* v___y_5063_; lean_object* v___y_5064_; lean_object* v___y_5065_; lean_object* v_snd_5073_; lean_object* v_snd_5074_; lean_object* v_snd_5075_; lean_object* v_snd_5076_; lean_object* v_snd_5077_; lean_object* v_fst_5078_; lean_object* v___x_5080_; uint8_t v_isShared_5081_; uint8_t v_isSharedCheck_5297_; 
v_snd_5073_ = lean_ctor_get(v_stt_5056_, 1);
lean_inc(v_snd_5073_);
v_snd_5074_ = lean_ctor_get(v_snd_5073_, 1);
lean_inc(v_snd_5074_);
v_snd_5075_ = lean_ctor_get(v_snd_5074_, 1);
lean_inc(v_snd_5075_);
v_snd_5076_ = lean_ctor_get(v_snd_5075_, 1);
lean_inc(v_snd_5076_);
v_snd_5077_ = lean_ctor_get(v_snd_5076_, 1);
lean_inc(v_snd_5077_);
v_fst_5078_ = lean_ctor_get(v_stt_5056_, 0);
v_isSharedCheck_5297_ = !lean_is_exclusive(v_stt_5056_);
if (v_isSharedCheck_5297_ == 0)
{
lean_object* v_unused_5298_; 
v_unused_5298_ = lean_ctor_get(v_stt_5056_, 1);
lean_dec(v_unused_5298_);
v___x_5080_ = v_stt_5056_;
v_isShared_5081_ = v_isSharedCheck_5297_;
goto v_resetjp_5079_;
}
else
{
lean_inc(v_fst_5078_);
lean_dec(v_stt_5056_);
v___x_5080_ = lean_box(0);
v_isShared_5081_ = v_isSharedCheck_5297_;
goto v_resetjp_5079_;
}
v___jp_5058_:
{
lean_object* v___x_5066_; lean_object* v___x_5067_; lean_object* v___x_5068_; lean_object* v___x_5069_; lean_object* v___x_5070_; lean_object* v___x_5071_; lean_object* v___x_5072_; 
v___x_5066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5066_, 0, v___y_5064_);
lean_ctor_set(v___x_5066_, 1, v___y_5065_);
v___x_5067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5067_, 0, v___y_5060_);
lean_ctor_set(v___x_5067_, 1, v___x_5066_);
v___x_5068_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5068_, 0, v___y_5061_);
lean_ctor_set(v___x_5068_, 1, v___x_5067_);
v___x_5069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5069_, 0, v___y_5059_);
lean_ctor_set(v___x_5069_, 1, v___x_5068_);
v___x_5070_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5070_, 0, v___y_5062_);
lean_ctor_set(v___x_5070_, 1, v___x_5069_);
v___x_5071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5071_, 0, v___y_5063_);
lean_ctor_set(v___x_5071_, 1, v___x_5070_);
v___x_5072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5072_, 0, v___x_5071_);
return v___x_5072_;
}
v_resetjp_5079_:
{
lean_object* v_fst_5082_; lean_object* v___x_5084_; uint8_t v_isShared_5085_; uint8_t v_isSharedCheck_5295_; 
v_fst_5082_ = lean_ctor_get(v_snd_5073_, 0);
v_isSharedCheck_5295_ = !lean_is_exclusive(v_snd_5073_);
if (v_isSharedCheck_5295_ == 0)
{
lean_object* v_unused_5296_; 
v_unused_5296_ = lean_ctor_get(v_snd_5073_, 1);
lean_dec(v_unused_5296_);
v___x_5084_ = v_snd_5073_;
v_isShared_5085_ = v_isSharedCheck_5295_;
goto v_resetjp_5083_;
}
else
{
lean_inc(v_fst_5082_);
lean_dec(v_snd_5073_);
v___x_5084_ = lean_box(0);
v_isShared_5085_ = v_isSharedCheck_5295_;
goto v_resetjp_5083_;
}
v_resetjp_5083_:
{
lean_object* v_fst_5086_; lean_object* v___x_5088_; uint8_t v_isShared_5089_; uint8_t v_isSharedCheck_5293_; 
v_fst_5086_ = lean_ctor_get(v_snd_5074_, 0);
v_isSharedCheck_5293_ = !lean_is_exclusive(v_snd_5074_);
if (v_isSharedCheck_5293_ == 0)
{
lean_object* v_unused_5294_; 
v_unused_5294_ = lean_ctor_get(v_snd_5074_, 1);
lean_dec(v_unused_5294_);
v___x_5088_ = v_snd_5074_;
v_isShared_5089_ = v_isSharedCheck_5293_;
goto v_resetjp_5087_;
}
else
{
lean_inc(v_fst_5086_);
lean_dec(v_snd_5074_);
v___x_5088_ = lean_box(0);
v_isShared_5089_ = v_isSharedCheck_5293_;
goto v_resetjp_5087_;
}
v_resetjp_5087_:
{
lean_object* v_fst_5090_; lean_object* v___x_5092_; uint8_t v_isShared_5093_; uint8_t v_isSharedCheck_5291_; 
v_fst_5090_ = lean_ctor_get(v_snd_5075_, 0);
v_isSharedCheck_5291_ = !lean_is_exclusive(v_snd_5075_);
if (v_isSharedCheck_5291_ == 0)
{
lean_object* v_unused_5292_; 
v_unused_5292_ = lean_ctor_get(v_snd_5075_, 1);
lean_dec(v_unused_5292_);
v___x_5092_ = v_snd_5075_;
v_isShared_5093_ = v_isSharedCheck_5291_;
goto v_resetjp_5091_;
}
else
{
lean_inc(v_fst_5090_);
lean_dec(v_snd_5075_);
v___x_5092_ = lean_box(0);
v_isShared_5093_ = v_isSharedCheck_5291_;
goto v_resetjp_5091_;
}
v_resetjp_5091_:
{
lean_object* v_fst_5094_; lean_object* v___x_5096_; uint8_t v_isShared_5097_; uint8_t v_isSharedCheck_5289_; 
v_fst_5094_ = lean_ctor_get(v_snd_5076_, 0);
v_isSharedCheck_5289_ = !lean_is_exclusive(v_snd_5076_);
if (v_isSharedCheck_5289_ == 0)
{
lean_object* v_unused_5290_; 
v_unused_5290_ = lean_ctor_get(v_snd_5076_, 1);
lean_dec(v_unused_5290_);
v___x_5096_ = v_snd_5076_;
v_isShared_5097_ = v_isSharedCheck_5289_;
goto v_resetjp_5095_;
}
else
{
lean_inc(v_fst_5094_);
lean_dec(v_snd_5076_);
v___x_5096_ = lean_box(0);
v_isShared_5097_ = v_isSharedCheck_5289_;
goto v_resetjp_5095_;
}
v_resetjp_5095_:
{
lean_object* v_fst_5098_; lean_object* v_snd_5099_; lean_object* v___x_5101_; uint8_t v_isShared_5102_; uint8_t v_isSharedCheck_5288_; 
v_fst_5098_ = lean_ctor_get(v_snd_5077_, 0);
v_snd_5099_ = lean_ctor_get(v_snd_5077_, 1);
v_isSharedCheck_5288_ = !lean_is_exclusive(v_snd_5077_);
if (v_isSharedCheck_5288_ == 0)
{
v___x_5101_ = v_snd_5077_;
v_isShared_5102_ = v_isSharedCheck_5288_;
goto v_resetjp_5100_;
}
else
{
lean_inc(v_snd_5099_);
lean_inc(v_fst_5098_);
lean_dec(v_snd_5077_);
v___x_5101_ = lean_box(0);
v_isShared_5102_ = v_isSharedCheck_5288_;
goto v_resetjp_5100_;
}
v_resetjp_5100_:
{
lean_object* v___y_5104_; lean_object* v___y_5105_; lean_object* v___y_5106_; lean_object* v___y_5107_; lean_object* v___y_5108_; lean_object* v___y_5109_; lean_object* v_c_5112_; lean_object* v_PT_5113_; lean_object* v_BL_5114_; lean_object* v___x_5115_; lean_object* v___x_5116_; lean_object* v___y_5118_; lean_object* v___y_5119_; lean_object* v___y_5120_; lean_object* v___y_5121_; lean_object* v___y_5122_; lean_object* v___y_5123_; uint8_t v___y_5124_; lean_object* v_fst_5202_; lean_object* v_fst_5203_; lean_object* v_fst_5204_; lean_object* v_fst_5205_; lean_object* v_fst_5206_; lean_object* v_snd_5207_; uint8_t v___x_5235_; 
v_c_5112_ = lean_ctor_get(v_r_5048_, 4);
lean_inc_ref(v_c_5112_);
v_PT_5113_ = lean_ctor_get(v_r_5048_, 18);
lean_inc_ref(v_PT_5113_);
v_BL_5114_ = lean_ctor_get(v_r_5048_, 19);
lean_inc_ref(v_BL_5114_);
lean_dec_ref(v_r_5048_);
v___x_5115_ = l_G2Num_PilotS3c_instInhabitedCData_default;
v___x_5116_ = lean_unsigned_to_nat(0u);
v___x_5235_ = lean_nat_dec_lt(v___x_5116_, v_mm_5057_);
if (v___x_5235_ == 0)
{
lean_dec_ref(v_BL_5114_);
lean_dec_ref(v_PT_5113_);
lean_dec_ref(v_phi0_5050_);
v_fst_5202_ = v_fst_5078_;
v_fst_5203_ = v_fst_5082_;
v_fst_5204_ = v_fst_5086_;
v_fst_5205_ = v_fst_5090_;
v_fst_5206_ = v_fst_5094_;
v_snd_5207_ = v_fst_5098_;
goto v___jp_5201_;
}
else
{
lean_object* v___x_5236_; lean_object* v___x_5237_; lean_object* v___x_5238_; lean_object* v___x_5239_; lean_object* v_fst_5240_; lean_object* v___x_5241_; lean_object* v___x_5242_; lean_object* v___x_5243_; lean_object* v___x_5244_; lean_object* v___x_5245_; 
v___x_5236_ = lean_unsigned_to_nat(1u);
v___x_5237_ = lean_mk_empty_array_with_capacity(v___x_5236_);
lean_dec_ref(v___x_5237_);
v___x_5238_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_frameS_spec__0___closed__0));
v___x_5239_ = l_G2Num_PilotS3c_vtmv(v_c_5112_, v_PT_5113_, v_BL_5114_, v___x_5238_, v_fst_5078_);
v_fst_5240_ = lean_ctor_get(v___x_5239_, 0);
lean_inc(v_fst_5240_);
lean_dec_ref(v___x_5239_);
v___x_5241_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_5242_ = l_G2Num_PilotS3c_vtmv(v_c_5112_, v_PT_5113_, v_BL_5114_, v___x_5238_, v_fst_5082_);
lean_dec_ref(v_BL_5114_);
lean_dec_ref(v_PT_5113_);
v___x_5243_ = lean_array_get(v___x_5241_, v_fst_5240_, v___x_5116_);
lean_dec(v_fst_5240_);
lean_inc(v___x_5243_);
v___x_5244_ = l_G2Num_PilotS3c_vdot(v_c_5112_, v_phi0_5050_, v___x_5243_);
lean_inc_ref(v_c_5112_);
v___x_5245_ = l_G2Num_CertSJ3Y_qpolyC(v_c_5112_, v___x_5244_);
if (lean_obj_tag(v___x_5245_) == 0)
{
lean_object* v___x_5246_; 
lean_dec(v___x_5243_);
lean_dec_ref(v___x_5242_);
lean_dec_ref(v_c_5112_);
lean_del_object(v___x_5101_);
lean_dec(v_snd_5099_);
lean_dec(v_fst_5098_);
lean_del_object(v___x_5096_);
lean_dec(v_fst_5094_);
lean_del_object(v___x_5092_);
lean_dec(v_fst_5090_);
lean_del_object(v___x_5088_);
lean_dec(v_fst_5086_);
lean_del_object(v___x_5084_);
lean_del_object(v___x_5080_);
v___x_5246_ = lean_box(0);
return v___x_5246_;
}
else
{
lean_object* v_val_5247_; lean_object* v_fst_5248_; lean_object* v_epsVs_5249_; lean_object* v_cQs_5250_; lean_object* v_lhi_5251_; lean_object* v___x_5252_; lean_object* v_qup_5253_; lean_object* v___x_5254_; lean_object* v___x_5255_; lean_object* v___x_5256_; lean_object* v___x_5257_; lean_object* v___x_5258_; lean_object* v_g_5259_; lean_object* v___x_5260_; lean_object* v___x_5261_; lean_object* v___x_5262_; lean_object* v___x_5263_; lean_object* v_tr_5264_; lean_object* v_r1_x27_5265_; lean_object* v___x_5266_; lean_object* v_rE_x27_5267_; lean_object* v___x_5268_; lean_object* v___x_5269_; lean_object* v___x_5270_; lean_object* v___x_5271_; lean_object* v___x_5272_; lean_object* v___x_5273_; lean_object* v___x_5274_; lean_object* v___x_5275_; lean_object* v___x_5276_; lean_object* v___x_5277_; lean_object* v___x_5278_; lean_object* v___x_5279_; lean_object* v___x_5280_; lean_object* v___x_5281_; lean_object* v___x_5282_; lean_object* v___x_5283_; lean_object* v___x_5284_; lean_object* v___x_5285_; lean_object* v___x_5286_; lean_object* v___x_5287_; 
v_val_5247_ = lean_ctor_get(v___x_5245_, 0);
lean_inc_n(v_val_5247_, 3);
lean_dec_ref_known(v___x_5245_, 1);
v_fst_5248_ = lean_ctor_get(v___x_5242_, 0);
lean_inc(v_fst_5248_);
lean_dec_ref(v___x_5242_);
v_epsVs_5249_ = lean_ctor_get(v_s5_5049_, 2);
v_cQs_5250_ = lean_ctor_get(v_s5_5049_, 6);
v_lhi_5251_ = lean_ctor_get(v_s5_5049_, 12);
v___x_5252_ = l_Int_instInhabited;
v_qup_5253_ = l_G2Num_PilotS3c_TM_upper(v_c_5112_, v_val_5247_);
v___x_5254_ = lean_array_get_borrowed(v___x_5252_, v_lhi_5251_, v___x_5116_);
v___x_5255_ = lean_int_mul(v___x_5254_, v_qup_5253_);
v___x_5256_ = lean_int_neg(v___x_5255_);
lean_dec(v___x_5255_);
v___x_5257_ = l_G2Num_PilotS3c_SQ;
v___x_5258_ = lean_int_ediv(v___x_5256_, v___x_5257_);
lean_dec(v___x_5256_);
v_g_5259_ = lean_int_neg(v___x_5258_);
lean_dec(v___x_5258_);
v___x_5260_ = lean_int_add(v_epsVs_5249_, v_cQs_5250_);
v___x_5261_ = lean_int_mul(v___x_5260_, v_qup_5253_);
lean_dec(v_qup_5253_);
lean_dec(v___x_5260_);
v___x_5262_ = lean_int_neg(v___x_5261_);
lean_dec(v___x_5261_);
v___x_5263_ = lean_int_ediv(v___x_5262_, v___x_5257_);
lean_dec(v___x_5262_);
v_tr_5264_ = lean_int_neg(v___x_5263_);
lean_dec(v___x_5263_);
lean_inc_ref_n(v_c_5112_, 2);
v_r1_x27_5265_ = l_G2Num_PilotS3c_vsmul(v_c_5112_, v_val_5247_, v___x_5243_);
v___x_5266_ = lean_array_get(v___x_5241_, v_fst_5248_, v___x_5116_);
lean_dec(v_fst_5248_);
v_rE_x27_5267_ = l_G2Num_PilotS3c_vsmul(v_c_5112_, v_val_5247_, v___x_5266_);
lean_inc_ref(v_r1_x27_5265_);
v___x_5268_ = l_G2Num_PilotS3c_vnorm(v_c_5112_, v_r1_x27_5265_);
lean_inc_ref(v_rE_x27_5267_);
v___x_5269_ = l_G2Num_PilotS3c_vnorm(v_c_5112_, v_rE_x27_5267_);
v___x_5270_ = lean_int_mul(v_g_5259_, v_fst_5094_);
lean_dec(v_fst_5094_);
v___x_5271_ = lean_int_neg(v___x_5270_);
lean_dec(v___x_5270_);
v___x_5272_ = lean_int_ediv(v___x_5271_, v___x_5257_);
lean_dec(v___x_5271_);
v___x_5273_ = lean_int_neg(v___x_5272_);
lean_dec(v___x_5272_);
v___x_5274_ = lean_int_mul(v_tr_5264_, v_fst_5086_);
lean_dec(v_fst_5086_);
v___x_5275_ = lean_int_neg(v___x_5274_);
lean_dec(v___x_5274_);
v___x_5276_ = lean_int_ediv(v___x_5275_, v___x_5257_);
lean_dec(v___x_5275_);
v___x_5277_ = lean_int_neg(v___x_5276_);
lean_dec(v___x_5276_);
v___x_5278_ = lean_int_add(v___x_5273_, v___x_5277_);
lean_dec(v___x_5277_);
lean_dec(v___x_5273_);
v___x_5279_ = lean_int_mul(v_g_5259_, v_fst_5098_);
lean_dec(v_fst_5098_);
lean_dec(v_g_5259_);
v___x_5280_ = lean_int_neg(v___x_5279_);
lean_dec(v___x_5279_);
v___x_5281_ = lean_int_ediv(v___x_5280_, v___x_5257_);
lean_dec(v___x_5280_);
v___x_5282_ = lean_int_neg(v___x_5281_);
lean_dec(v___x_5281_);
v___x_5283_ = lean_int_mul(v_tr_5264_, v_fst_5090_);
lean_dec(v_fst_5090_);
lean_dec(v_tr_5264_);
v___x_5284_ = lean_int_neg(v___x_5283_);
lean_dec(v___x_5283_);
v___x_5285_ = lean_int_ediv(v___x_5284_, v___x_5257_);
lean_dec(v___x_5284_);
v___x_5286_ = lean_int_neg(v___x_5285_);
lean_dec(v___x_5285_);
v___x_5287_ = lean_int_add(v___x_5282_, v___x_5286_);
lean_dec(v___x_5286_);
lean_dec(v___x_5282_);
v_fst_5202_ = v_r1_x27_5265_;
v_fst_5203_ = v_rE_x27_5267_;
v_fst_5204_ = v___x_5268_;
v_fst_5205_ = v___x_5269_;
v_fst_5206_ = v___x_5278_;
v_snd_5207_ = v___x_5287_;
goto v___jp_5201_;
}
}
v___jp_5103_:
{
lean_object* v___x_5110_; lean_object* v___x_5111_; 
v___x_5110_ = lean_unsigned_to_nat(1u);
v___x_5111_ = lean_nat_add(v_snd_5099_, v___x_5110_);
lean_dec(v_snd_5099_);
v___y_5059_ = v___y_5104_;
v___y_5060_ = v___y_5105_;
v___y_5061_ = v___y_5106_;
v___y_5062_ = v___y_5107_;
v___y_5063_ = v___y_5108_;
v___y_5064_ = v___y_5109_;
v___y_5065_ = v___x_5111_;
goto v___jp_5058_;
}
v___jp_5117_:
{
lean_object* v___x_5125_; lean_object* v_L1_5126_; lean_object* v_LE_5127_; lean_object* v_nl1X_5128_; lean_object* v_nlEX_5129_; lean_object* v___x_5130_; lean_object* v___x_5131_; lean_object* v___x_5132_; lean_object* v___x_5133_; lean_object* v___x_5134_; lean_object* v___x_5135_; lean_object* v___x_5136_; lean_object* v___x_5137_; lean_object* v___x_5138_; lean_object* v___x_5139_; lean_object* v___x_5140_; lean_object* v___x_5141_; lean_object* v___x_5142_; lean_object* v___x_5143_; lean_object* v___x_5144_; lean_object* v___x_5145_; lean_object* v_A_5146_; lean_object* v___x_5147_; lean_object* v___x_5148_; lean_object* v___x_5149_; lean_object* v___x_5150_; lean_object* v___x_5151_; lean_object* v___x_5152_; lean_object* v___x_5153_; lean_object* v___x_5154_; lean_object* v___x_5155_; lean_object* v___x_5156_; lean_object* v___x_5157_; lean_object* v___x_5158_; lean_object* v___x_5159_; lean_object* v___x_5160_; lean_object* v___x_5161_; lean_object* v_B_5162_; lean_object* v___x_5163_; lean_object* v___x_5164_; lean_object* v___x_5165_; lean_object* v___x_5166_; lean_object* v___x_5167_; lean_object* v___x_5168_; lean_object* v___x_5169_; lean_object* v___x_5170_; lean_object* v___x_5171_; lean_object* v___x_5172_; lean_object* v___x_5173_; lean_object* v___x_5174_; lean_object* v___x_5175_; lean_object* v___x_5176_; lean_object* v___x_5177_; lean_object* v_Cc_5178_; lean_object* v___x_5179_; lean_object* v___x_5180_; lean_object* v___x_5181_; lean_object* v___x_5182_; lean_object* v___x_5183_; lean_object* v___x_5184_; lean_object* v___x_5185_; lean_object* v___x_5186_; lean_object* v___x_5187_; lean_object* v___x_5188_; lean_object* v___x_5189_; lean_object* v___x_5190_; lean_object* v___x_5191_; lean_object* v___x_5192_; lean_object* v___x_5193_; lean_object* v_Dd_5194_; lean_object* v___x_5195_; lean_object* v___x_5196_; lean_object* v___x_5197_; lean_object* v_mn_5198_; lean_object* v___x_5199_; uint8_t v___x_5200_; 
v___x_5125_ = lean_array_get_borrowed(v___x_5115_, v_data_5051_, v_iX_5052_);
v_L1_5126_ = lean_ctor_get(v___x_5125_, 11);
v_LE_5127_ = lean_ctor_get(v___x_5125_, 12);
lean_inc_ref_n(v_L1_5126_, 3);
v_nl1X_5128_ = l_G2Num_PilotS3c_vnorm(v_c_5112_, v_L1_5126_);
lean_inc_ref_n(v_LE_5127_, 3);
v_nlEX_5129_ = l_G2Num_PilotS3c_vnorm(v_c_5112_, v_LE_5127_);
lean_inc_ref_n(v___y_5121_, 2);
v___x_5130_ = l_G2Num_PilotS3c_vdot(v_c_5112_, v_LE_5127_, v___y_5121_);
v___x_5131_ = lean_int_mul(v_dXE_5055_, v___y_5120_);
v___x_5132_ = lean_int_neg(v___x_5131_);
lean_dec(v___x_5131_);
v___x_5133_ = l_G2Num_PilotS3c_SQ;
v___x_5134_ = lean_int_ediv(v___x_5132_, v___x_5133_);
lean_dec(v___x_5132_);
v___x_5135_ = lean_int_neg(v___x_5134_);
lean_dec(v___x_5134_);
v___x_5136_ = lean_int_mul(v_nlEX_5129_, v___y_5123_);
v___x_5137_ = lean_int_neg(v___x_5136_);
lean_dec(v___x_5136_);
v___x_5138_ = lean_int_ediv(v___x_5137_, v___x_5133_);
lean_dec(v___x_5137_);
v___x_5139_ = lean_int_neg(v___x_5138_);
lean_dec(v___x_5138_);
v___x_5140_ = lean_int_add(v___x_5135_, v___x_5139_);
lean_dec(v___x_5139_);
lean_dec(v___x_5135_);
v___x_5141_ = lean_int_mul(v_dXE_5055_, v___y_5123_);
v___x_5142_ = lean_int_neg(v___x_5141_);
lean_dec(v___x_5141_);
v___x_5143_ = lean_int_ediv(v___x_5142_, v___x_5133_);
lean_dec(v___x_5142_);
v___x_5144_ = lean_int_neg(v___x_5143_);
lean_dec(v___x_5143_);
v___x_5145_ = lean_int_add(v___x_5140_, v___x_5144_);
lean_dec(v___x_5144_);
lean_dec(v___x_5140_);
v_A_5146_ = l_G2Num_PilotS3c_TM_addball(v___x_5130_, v___x_5145_);
lean_dec(v___x_5145_);
lean_inc_ref_n(v___y_5122_, 2);
v___x_5147_ = l_G2Num_PilotS3c_vdot(v_c_5112_, v_LE_5127_, v___y_5122_);
v___x_5148_ = lean_int_mul(v_dXE_5055_, v___y_5118_);
v___x_5149_ = lean_int_neg(v___x_5148_);
lean_dec(v___x_5148_);
v___x_5150_ = lean_int_ediv(v___x_5149_, v___x_5133_);
lean_dec(v___x_5149_);
v___x_5151_ = lean_int_neg(v___x_5150_);
lean_dec(v___x_5150_);
v___x_5152_ = lean_int_mul(v_nlEX_5129_, v___y_5119_);
lean_dec(v_nlEX_5129_);
v___x_5153_ = lean_int_neg(v___x_5152_);
lean_dec(v___x_5152_);
v___x_5154_ = lean_int_ediv(v___x_5153_, v___x_5133_);
lean_dec(v___x_5153_);
v___x_5155_ = lean_int_neg(v___x_5154_);
lean_dec(v___x_5154_);
v___x_5156_ = lean_int_add(v___x_5151_, v___x_5155_);
lean_dec(v___x_5155_);
lean_dec(v___x_5151_);
v___x_5157_ = lean_int_mul(v_dXE_5055_, v___y_5119_);
v___x_5158_ = lean_int_neg(v___x_5157_);
lean_dec(v___x_5157_);
v___x_5159_ = lean_int_ediv(v___x_5158_, v___x_5133_);
lean_dec(v___x_5158_);
v___x_5160_ = lean_int_neg(v___x_5159_);
lean_dec(v___x_5159_);
v___x_5161_ = lean_int_add(v___x_5156_, v___x_5160_);
lean_dec(v___x_5160_);
lean_dec(v___x_5156_);
v_B_5162_ = l_G2Num_PilotS3c_TM_addball(v___x_5147_, v___x_5161_);
lean_dec(v___x_5161_);
v___x_5163_ = l_G2Num_PilotS3c_vdot(v_c_5112_, v_L1_5126_, v___y_5121_);
v___x_5164_ = lean_int_mul(v_dX1_5054_, v___y_5120_);
v___x_5165_ = lean_int_neg(v___x_5164_);
lean_dec(v___x_5164_);
v___x_5166_ = lean_int_ediv(v___x_5165_, v___x_5133_);
lean_dec(v___x_5165_);
v___x_5167_ = lean_int_neg(v___x_5166_);
lean_dec(v___x_5166_);
v___x_5168_ = lean_int_mul(v_nl1X_5128_, v___y_5123_);
v___x_5169_ = lean_int_neg(v___x_5168_);
lean_dec(v___x_5168_);
v___x_5170_ = lean_int_ediv(v___x_5169_, v___x_5133_);
lean_dec(v___x_5169_);
v___x_5171_ = lean_int_neg(v___x_5170_);
lean_dec(v___x_5170_);
v___x_5172_ = lean_int_add(v___x_5167_, v___x_5171_);
lean_dec(v___x_5171_);
lean_dec(v___x_5167_);
v___x_5173_ = lean_int_mul(v_dX1_5054_, v___y_5123_);
v___x_5174_ = lean_int_neg(v___x_5173_);
lean_dec(v___x_5173_);
v___x_5175_ = lean_int_ediv(v___x_5174_, v___x_5133_);
lean_dec(v___x_5174_);
v___x_5176_ = lean_int_neg(v___x_5175_);
lean_dec(v___x_5175_);
v___x_5177_ = lean_int_add(v___x_5172_, v___x_5176_);
lean_dec(v___x_5176_);
lean_dec(v___x_5172_);
v_Cc_5178_ = l_G2Num_PilotS3c_TM_addball(v___x_5163_, v___x_5177_);
lean_dec(v___x_5177_);
v___x_5179_ = l_G2Num_PilotS3c_vdot(v_c_5112_, v_L1_5126_, v___y_5122_);
v___x_5180_ = lean_int_mul(v_dX1_5054_, v___y_5118_);
v___x_5181_ = lean_int_neg(v___x_5180_);
lean_dec(v___x_5180_);
v___x_5182_ = lean_int_ediv(v___x_5181_, v___x_5133_);
lean_dec(v___x_5181_);
v___x_5183_ = lean_int_neg(v___x_5182_);
lean_dec(v___x_5182_);
v___x_5184_ = lean_int_mul(v_nl1X_5128_, v___y_5119_);
lean_dec(v_nl1X_5128_);
v___x_5185_ = lean_int_neg(v___x_5184_);
lean_dec(v___x_5184_);
v___x_5186_ = lean_int_ediv(v___x_5185_, v___x_5133_);
lean_dec(v___x_5185_);
v___x_5187_ = lean_int_neg(v___x_5186_);
lean_dec(v___x_5186_);
v___x_5188_ = lean_int_add(v___x_5183_, v___x_5187_);
lean_dec(v___x_5187_);
lean_dec(v___x_5183_);
v___x_5189_ = lean_int_mul(v_dX1_5054_, v___y_5119_);
v___x_5190_ = lean_int_neg(v___x_5189_);
lean_dec(v___x_5189_);
v___x_5191_ = lean_int_ediv(v___x_5190_, v___x_5133_);
lean_dec(v___x_5190_);
v___x_5192_ = lean_int_neg(v___x_5191_);
lean_dec(v___x_5191_);
v___x_5193_ = lean_int_add(v___x_5188_, v___x_5192_);
lean_dec(v___x_5192_);
lean_dec(v___x_5188_);
v_Dd_5194_ = l_G2Num_PilotS3c_TM_addball(v___x_5179_, v___x_5193_);
lean_dec(v___x_5193_);
lean_inc_ref_n(v_c_5112_, 2);
v___x_5195_ = l_G2Num_PilotS3c_TM_mul(v_c_5112_, v_A_5146_, v_Dd_5194_);
v___x_5196_ = l_G2Num_PilotS3c_TM_mul(v_c_5112_, v_B_5162_, v_Cc_5178_);
v___x_5197_ = l_G2Num_PilotS3c_TM_sub(v___x_5195_, v___x_5196_);
v_mn_5198_ = l_G2Num_PilotS3c_TM_lower(v_c_5112_, v___x_5197_);
lean_dec_ref(v_c_5112_);
v___x_5199_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_5200_ = lean_int_dec_lt(v___x_5199_, v_mn_5198_);
lean_dec(v_mn_5198_);
if (v___x_5200_ == 0)
{
v___y_5104_ = v___y_5118_;
v___y_5105_ = v___y_5119_;
v___y_5106_ = v___y_5120_;
v___y_5107_ = v___y_5121_;
v___y_5108_ = v___y_5122_;
v___y_5109_ = v___y_5123_;
goto v___jp_5103_;
}
else
{
if (v___y_5124_ == 0)
{
v___y_5059_ = v___y_5118_;
v___y_5060_ = v___y_5119_;
v___y_5061_ = v___y_5120_;
v___y_5062_ = v___y_5121_;
v___y_5063_ = v___y_5122_;
v___y_5064_ = v___y_5123_;
v___y_5065_ = v_snd_5099_;
goto v___jp_5058_;
}
else
{
v___y_5104_ = v___y_5118_;
v___y_5105_ = v___y_5119_;
v___y_5106_ = v___y_5120_;
v___y_5107_ = v___y_5121_;
v___y_5108_ = v___y_5122_;
v___y_5109_ = v___y_5123_;
goto v___jp_5103_;
}
}
}
v___jp_5201_:
{
uint8_t v___x_5208_; 
v___x_5208_ = lean_nat_dec_eq(v_mm_5057_, v___x_5116_);
if (v___x_5208_ == 0)
{
lean_del_object(v___x_5101_);
lean_del_object(v___x_5096_);
lean_del_object(v___x_5092_);
lean_del_object(v___x_5088_);
lean_del_object(v___x_5084_);
lean_del_object(v___x_5080_);
v___y_5118_ = v_fst_5204_;
v___y_5119_ = v_fst_5206_;
v___y_5120_ = v_fst_5205_;
v___y_5121_ = v_fst_5203_;
v___y_5122_ = v_fst_5202_;
v___y_5123_ = v_snd_5207_;
v___y_5124_ = v___x_5208_;
goto v___jp_5117_;
}
else
{
lean_object* v___x_5209_; lean_object* v_typ_5210_; lean_object* v___x_5211_; lean_object* v_typ_5212_; uint8_t v___x_5213_; 
v___x_5209_ = lean_array_get_borrowed(v___x_5115_, v_data_5051_, v_iX_5052_);
v_typ_5210_ = lean_ctor_get(v___x_5209_, 0);
v___x_5211_ = lean_array_get_borrowed(v___x_5115_, v_data_5051_, v_iY_5053_);
v_typ_5212_ = lean_ctor_get(v___x_5211_, 0);
v___x_5213_ = lean_nat_dec_eq(v_typ_5210_, v_typ_5212_);
if (v___x_5213_ == 0)
{
lean_del_object(v___x_5101_);
lean_del_object(v___x_5096_);
lean_del_object(v___x_5092_);
lean_del_object(v___x_5088_);
lean_del_object(v___x_5084_);
lean_del_object(v___x_5080_);
v___y_5118_ = v_fst_5204_;
v___y_5119_ = v_fst_5206_;
v___y_5120_ = v_fst_5205_;
v___y_5121_ = v_fst_5203_;
v___y_5122_ = v_fst_5202_;
v___y_5123_ = v_snd_5207_;
v___y_5124_ = v___x_5213_;
goto v___jp_5117_;
}
else
{
lean_object* v___x_5214_; uint8_t v___x_5215_; 
v___x_5214_ = lean_unsigned_to_nat(2u);
v___x_5215_ = lean_nat_dec_le(v_typ_5210_, v___x_5214_);
if (v___x_5215_ == 0)
{
lean_del_object(v___x_5101_);
lean_del_object(v___x_5096_);
lean_del_object(v___x_5092_);
lean_del_object(v___x_5088_);
lean_del_object(v___x_5084_);
lean_del_object(v___x_5080_);
v___y_5118_ = v_fst_5204_;
v___y_5119_ = v_fst_5206_;
v___y_5120_ = v_fst_5205_;
v___y_5121_ = v_fst_5203_;
v___y_5122_ = v_fst_5202_;
v___y_5123_ = v_snd_5207_;
v___y_5124_ = v___x_5215_;
goto v___jp_5117_;
}
else
{
lean_object* v___x_5217_; 
lean_dec_ref(v_c_5112_);
if (v_isShared_5102_ == 0)
{
lean_ctor_set(v___x_5101_, 0, v_snd_5207_);
v___x_5217_ = v___x_5101_;
goto v_reusejp_5216_;
}
else
{
lean_object* v_reuseFailAlloc_5234_; 
v_reuseFailAlloc_5234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5234_, 0, v_snd_5207_);
lean_ctor_set(v_reuseFailAlloc_5234_, 1, v_snd_5099_);
v___x_5217_ = v_reuseFailAlloc_5234_;
goto v_reusejp_5216_;
}
v_reusejp_5216_:
{
lean_object* v___x_5219_; 
if (v_isShared_5097_ == 0)
{
lean_ctor_set(v___x_5096_, 1, v___x_5217_);
lean_ctor_set(v___x_5096_, 0, v_fst_5206_);
v___x_5219_ = v___x_5096_;
goto v_reusejp_5218_;
}
else
{
lean_object* v_reuseFailAlloc_5233_; 
v_reuseFailAlloc_5233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5233_, 0, v_fst_5206_);
lean_ctor_set(v_reuseFailAlloc_5233_, 1, v___x_5217_);
v___x_5219_ = v_reuseFailAlloc_5233_;
goto v_reusejp_5218_;
}
v_reusejp_5218_:
{
lean_object* v___x_5221_; 
if (v_isShared_5093_ == 0)
{
lean_ctor_set(v___x_5092_, 1, v___x_5219_);
lean_ctor_set(v___x_5092_, 0, v_fst_5205_);
v___x_5221_ = v___x_5092_;
goto v_reusejp_5220_;
}
else
{
lean_object* v_reuseFailAlloc_5232_; 
v_reuseFailAlloc_5232_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5232_, 0, v_fst_5205_);
lean_ctor_set(v_reuseFailAlloc_5232_, 1, v___x_5219_);
v___x_5221_ = v_reuseFailAlloc_5232_;
goto v_reusejp_5220_;
}
v_reusejp_5220_:
{
lean_object* v___x_5223_; 
if (v_isShared_5089_ == 0)
{
lean_ctor_set(v___x_5088_, 1, v___x_5221_);
lean_ctor_set(v___x_5088_, 0, v_fst_5204_);
v___x_5223_ = v___x_5088_;
goto v_reusejp_5222_;
}
else
{
lean_object* v_reuseFailAlloc_5231_; 
v_reuseFailAlloc_5231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5231_, 0, v_fst_5204_);
lean_ctor_set(v_reuseFailAlloc_5231_, 1, v___x_5221_);
v___x_5223_ = v_reuseFailAlloc_5231_;
goto v_reusejp_5222_;
}
v_reusejp_5222_:
{
lean_object* v___x_5225_; 
if (v_isShared_5085_ == 0)
{
lean_ctor_set(v___x_5084_, 1, v___x_5223_);
lean_ctor_set(v___x_5084_, 0, v_fst_5203_);
v___x_5225_ = v___x_5084_;
goto v_reusejp_5224_;
}
else
{
lean_object* v_reuseFailAlloc_5230_; 
v_reuseFailAlloc_5230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5230_, 0, v_fst_5203_);
lean_ctor_set(v_reuseFailAlloc_5230_, 1, v___x_5223_);
v___x_5225_ = v_reuseFailAlloc_5230_;
goto v_reusejp_5224_;
}
v_reusejp_5224_:
{
lean_object* v___x_5227_; 
if (v_isShared_5081_ == 0)
{
lean_ctor_set(v___x_5080_, 1, v___x_5225_);
lean_ctor_set(v___x_5080_, 0, v_fst_5202_);
v___x_5227_ = v___x_5080_;
goto v_reusejp_5226_;
}
else
{
lean_object* v_reuseFailAlloc_5229_; 
v_reuseFailAlloc_5229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5229_, 0, v_fst_5202_);
lean_ctor_set(v_reuseFailAlloc_5229_, 1, v___x_5225_);
v___x_5227_ = v_reuseFailAlloc_5229_;
goto v_reusejp_5226_;
}
v_reusejp_5226_:
{
lean_object* v___x_5228_; 
v___x_5228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5228_, 0, v___x_5227_);
return v___x_5228_;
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
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_c6StepS___boxed(lean_object* v_r_5299_, lean_object* v_s5_5300_, lean_object* v_phi0_5301_, lean_object* v_data_5302_, lean_object* v_iX_5303_, lean_object* v_iY_5304_, lean_object* v_dX1_5305_, lean_object* v_dXE_5306_, lean_object* v_stt_5307_, lean_object* v_mm_5308_){
_start:
{
lean_object* v_res_5309_; 
v_res_5309_ = l_G2Num_CertSJ3Y_c6StepS(v_r_5299_, v_s5_5300_, v_phi0_5301_, v_data_5302_, v_iX_5303_, v_iY_5304_, v_dX1_5305_, v_dXE_5306_, v_stt_5307_, v_mm_5308_);
lean_dec(v_mm_5308_);
lean_dec(v_dXE_5306_);
lean_dec(v_dX1_5305_);
lean_dec(v_iY_5304_);
lean_dec(v_iX_5303_);
lean_dec_ref(v_data_5302_);
lean_dec_ref(v_s5_5300_);
return v_res_5309_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_CertSJ3Y_c6S_spec__0(lean_object* v_r_5310_, lean_object* v_s5_5311_, lean_object* v___x_5312_, lean_object* v_data_5313_, lean_object* v_fst_5314_, lean_object* v_fst_5315_, lean_object* v_fst_5316_, lean_object* v_snd_5317_, lean_object* v_x_5318_, lean_object* v_x_5319_){
_start:
{
if (lean_obj_tag(v_x_5319_) == 0)
{
lean_object* v___x_5320_; 
lean_dec_ref(v___x_5312_);
lean_dec_ref(v_r_5310_);
v___x_5320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5320_, 0, v_x_5318_);
return v___x_5320_;
}
else
{
lean_object* v_head_5321_; lean_object* v_tail_5322_; lean_object* v___x_5323_; 
v_head_5321_ = lean_ctor_get(v_x_5319_, 0);
v_tail_5322_ = lean_ctor_get(v_x_5319_, 1);
lean_inc_ref(v___x_5312_);
lean_inc_ref(v_r_5310_);
v___x_5323_ = l_G2Num_CertSJ3Y_c6StepS(v_r_5310_, v_s5_5311_, v___x_5312_, v_data_5313_, v_fst_5314_, v_fst_5315_, v_fst_5316_, v_snd_5317_, v_x_5318_, v_head_5321_);
if (lean_obj_tag(v___x_5323_) == 0)
{
lean_dec_ref(v___x_5312_);
lean_dec_ref(v_r_5310_);
return v___x_5323_;
}
else
{
lean_object* v_val_5324_; 
v_val_5324_ = lean_ctor_get(v___x_5323_, 0);
lean_inc(v_val_5324_);
lean_dec_ref_known(v___x_5323_, 1);
v_x_5318_ = v_val_5324_;
v_x_5319_ = v_tail_5322_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_CertSJ3Y_c6S_spec__0___boxed(lean_object* v_r_5326_, lean_object* v_s5_5327_, lean_object* v___x_5328_, lean_object* v_data_5329_, lean_object* v_fst_5330_, lean_object* v_fst_5331_, lean_object* v_fst_5332_, lean_object* v_snd_5333_, lean_object* v_x_5334_, lean_object* v_x_5335_){
_start:
{
lean_object* v_res_5336_; 
v_res_5336_ = l_List_foldlM___at___00G2Num_CertSJ3Y_c6S_spec__0(v_r_5326_, v_s5_5327_, v___x_5328_, v_data_5329_, v_fst_5330_, v_fst_5331_, v_fst_5332_, v_snd_5333_, v_x_5334_, v_x_5335_);
lean_dec(v_x_5335_);
lean_dec(v_snd_5333_);
lean_dec(v_fst_5332_);
lean_dec(v_fst_5331_);
lean_dec(v_fst_5330_);
lean_dec_ref(v_data_5329_);
lean_dec_ref(v_s5_5327_);
return v_res_5336_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_CertSJ3Y_c6S_spec__1(lean_object* v_r_5337_, lean_object* v_s5_5338_, lean_object* v_t_5339_, lean_object* v_data_5340_, lean_object* v_av_5341_, lean_object* v_amv_5342_, lean_object* v_a_5343_, lean_object* v_x_5344_, lean_object* v_x_5345_){
_start:
{
if (lean_obj_tag(v_x_5345_) == 0)
{
lean_object* v___x_5346_; 
lean_dec(v_amv_5342_);
lean_dec(v_av_5341_);
lean_dec_ref(v_t_5339_);
lean_dec_ref(v_r_5337_);
v___x_5346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5346_, 0, v_x_5344_);
return v___x_5346_;
}
else
{
lean_object* v_head_5347_; lean_object* v_snd_5348_; lean_object* v_tail_5349_; lean_object* v___x_5351_; uint8_t v_isShared_5352_; uint8_t v_isSharedCheck_5416_; 
v_head_5347_ = lean_ctor_get(v_x_5345_, 0);
lean_inc(v_head_5347_);
v_snd_5348_ = lean_ctor_get(v_head_5347_, 1);
lean_inc(v_snd_5348_);
v_tail_5349_ = lean_ctor_get(v_x_5345_, 1);
v_isSharedCheck_5416_ = !lean_is_exclusive(v_x_5345_);
if (v_isSharedCheck_5416_ == 0)
{
lean_object* v_unused_5417_; 
v_unused_5417_ = lean_ctor_get(v_x_5345_, 0);
lean_dec(v_unused_5417_);
v___x_5351_ = v_x_5345_;
v_isShared_5352_ = v_isSharedCheck_5416_;
goto v_resetjp_5350_;
}
else
{
lean_inc(v_tail_5349_);
lean_dec(v_x_5345_);
v___x_5351_ = lean_box(0);
v_isShared_5352_ = v_isSharedCheck_5416_;
goto v_resetjp_5350_;
}
v_resetjp_5350_:
{
lean_object* v_fst_5353_; lean_object* v___x_5355_; uint8_t v_isShared_5356_; uint8_t v_isSharedCheck_5414_; 
v_fst_5353_ = lean_ctor_get(v_head_5347_, 0);
v_isSharedCheck_5414_ = !lean_is_exclusive(v_head_5347_);
if (v_isSharedCheck_5414_ == 0)
{
lean_object* v_unused_5415_; 
v_unused_5415_ = lean_ctor_get(v_head_5347_, 1);
lean_dec(v_unused_5415_);
v___x_5355_ = v_head_5347_;
v_isShared_5356_ = v_isSharedCheck_5414_;
goto v_resetjp_5354_;
}
else
{
lean_inc(v_fst_5353_);
lean_dec(v_head_5347_);
v___x_5355_ = lean_box(0);
v_isShared_5356_ = v_isSharedCheck_5414_;
goto v_resetjp_5354_;
}
v_resetjp_5354_:
{
lean_object* v_fst_5357_; lean_object* v_snd_5358_; lean_object* v___x_5360_; uint8_t v_isShared_5361_; uint8_t v_isSharedCheck_5413_; 
v_fst_5357_ = lean_ctor_get(v_snd_5348_, 0);
v_snd_5358_ = lean_ctor_get(v_snd_5348_, 1);
v_isSharedCheck_5413_ = !lean_is_exclusive(v_snd_5348_);
if (v_isSharedCheck_5413_ == 0)
{
v___x_5360_ = v_snd_5348_;
v_isShared_5361_ = v_isSharedCheck_5413_;
goto v_resetjp_5359_;
}
else
{
lean_inc(v_snd_5358_);
lean_inc(v_fst_5357_);
lean_dec(v_snd_5348_);
v___x_5360_ = lean_box(0);
v_isShared_5361_ = v_isSharedCheck_5413_;
goto v_resetjp_5359_;
}
v_resetjp_5359_:
{
lean_object* v___x_5362_; lean_object* v_fst_5363_; lean_object* v_snd_5364_; lean_object* v___x_5366_; uint8_t v_isShared_5367_; uint8_t v_isSharedCheck_5412_; 
lean_inc(v_amv_5342_);
lean_inc(v_av_5341_);
lean_inc_ref(v_t_5339_);
v___x_5362_ = l_G2Num_CertSJ3Y_devS(v_r_5337_, v_s5_5338_, v_t_5339_, v_data_5340_, v_av_5341_, v_amv_5342_, v_fst_5353_);
v_fst_5363_ = lean_ctor_get(v___x_5362_, 0);
v_snd_5364_ = lean_ctor_get(v___x_5362_, 1);
v_isSharedCheck_5412_ = !lean_is_exclusive(v___x_5362_);
if (v_isSharedCheck_5412_ == 0)
{
v___x_5366_ = v___x_5362_;
v_isShared_5367_ = v_isSharedCheck_5412_;
goto v_resetjp_5365_;
}
else
{
lean_inc(v_snd_5364_);
lean_inc(v_fst_5363_);
lean_dec(v___x_5362_);
v___x_5366_ = lean_box(0);
v_isShared_5367_ = v_isSharedCheck_5412_;
goto v_resetjp_5365_;
}
v_resetjp_5365_:
{
lean_object* v___x_5368_; lean_object* v_fst_5369_; lean_object* v_snd_5370_; lean_object* v___x_5372_; uint8_t v_isShared_5373_; uint8_t v_isSharedCheck_5411_; 
lean_inc(v_amv_5342_);
lean_inc(v_av_5341_);
lean_inc_ref(v_t_5339_);
v___x_5368_ = l_G2Num_CertSJ3Y_devS(v_r_5337_, v_s5_5338_, v_t_5339_, v_data_5340_, v_av_5341_, v_amv_5342_, v_fst_5357_);
v_fst_5369_ = lean_ctor_get(v___x_5368_, 0);
v_snd_5370_ = lean_ctor_get(v___x_5368_, 1);
v_isSharedCheck_5411_ = !lean_is_exclusive(v___x_5368_);
if (v_isSharedCheck_5411_ == 0)
{
v___x_5372_ = v___x_5368_;
v_isShared_5373_ = v_isSharedCheck_5411_;
goto v_resetjp_5371_;
}
else
{
lean_inc(v_snd_5370_);
lean_inc(v_fst_5369_);
lean_dec(v___x_5368_);
v___x_5372_ = lean_box(0);
v_isShared_5373_ = v_isSharedCheck_5411_;
goto v_resetjp_5371_;
}
v_resetjp_5371_:
{
lean_object* v___x_5374_; lean_object* v___x_5375_; lean_object* v_L1_5376_; lean_object* v_LE_5377_; lean_object* v_c_5378_; lean_object* v___x_5379_; lean_object* v___x_5380_; lean_object* v___x_5382_; 
v___x_5374_ = l_G2Num_PilotS3c_instInhabitedCData_default;
v___x_5375_ = lean_array_get_borrowed(v___x_5374_, v_data_5340_, v_fst_5357_);
v_L1_5376_ = lean_ctor_get(v___x_5375_, 11);
v_LE_5377_ = lean_ctor_get(v___x_5375_, 12);
v_c_5378_ = lean_ctor_get(v_r_5337_, 4);
lean_inc_ref(v_L1_5376_);
v___x_5379_ = l_G2Num_PilotS3c_vnorm(v_c_5378_, v_L1_5376_);
lean_inc_ref(v_LE_5377_);
v___x_5380_ = l_G2Num_PilotS3c_vnorm(v_c_5378_, v_LE_5377_);
if (v_isShared_5373_ == 0)
{
lean_ctor_set(v___x_5372_, 1, v_x_5344_);
lean_ctor_set(v___x_5372_, 0, v_snd_5370_);
v___x_5382_ = v___x_5372_;
goto v_reusejp_5381_;
}
else
{
lean_object* v_reuseFailAlloc_5410_; 
v_reuseFailAlloc_5410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5410_, 0, v_snd_5370_);
lean_ctor_set(v_reuseFailAlloc_5410_, 1, v_x_5344_);
v___x_5382_ = v_reuseFailAlloc_5410_;
goto v_reusejp_5381_;
}
v_reusejp_5381_:
{
lean_object* v___x_5384_; 
if (v_isShared_5367_ == 0)
{
lean_ctor_set(v___x_5366_, 1, v___x_5382_);
lean_ctor_set(v___x_5366_, 0, v_fst_5369_);
v___x_5384_ = v___x_5366_;
goto v_reusejp_5383_;
}
else
{
lean_object* v_reuseFailAlloc_5409_; 
v_reuseFailAlloc_5409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5409_, 0, v_fst_5369_);
lean_ctor_set(v_reuseFailAlloc_5409_, 1, v___x_5382_);
v___x_5384_ = v_reuseFailAlloc_5409_;
goto v_reusejp_5383_;
}
v_reusejp_5383_:
{
lean_object* v___x_5386_; 
if (v_isShared_5361_ == 0)
{
lean_ctor_set(v___x_5360_, 1, v___x_5384_);
lean_ctor_set(v___x_5360_, 0, v___x_5380_);
v___x_5386_ = v___x_5360_;
goto v_reusejp_5385_;
}
else
{
lean_object* v_reuseFailAlloc_5408_; 
v_reuseFailAlloc_5408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5408_, 0, v___x_5380_);
lean_ctor_set(v_reuseFailAlloc_5408_, 1, v___x_5384_);
v___x_5386_ = v_reuseFailAlloc_5408_;
goto v_reusejp_5385_;
}
v_reusejp_5385_:
{
lean_object* v___x_5388_; 
if (v_isShared_5356_ == 0)
{
lean_ctor_set(v___x_5355_, 1, v___x_5386_);
lean_ctor_set(v___x_5355_, 0, v___x_5379_);
v___x_5388_ = v___x_5355_;
goto v_reusejp_5387_;
}
else
{
lean_object* v_reuseFailAlloc_5407_; 
v_reuseFailAlloc_5407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5407_, 0, v___x_5379_);
lean_ctor_set(v_reuseFailAlloc_5407_, 1, v___x_5386_);
v___x_5388_ = v_reuseFailAlloc_5407_;
goto v_reusejp_5387_;
}
v_reusejp_5387_:
{
lean_object* v___x_5390_; 
lean_inc_ref(v_LE_5377_);
if (v_isShared_5352_ == 0)
{
lean_ctor_set_tag(v___x_5351_, 0);
lean_ctor_set(v___x_5351_, 1, v___x_5388_);
lean_ctor_set(v___x_5351_, 0, v_LE_5377_);
v___x_5390_ = v___x_5351_;
goto v_reusejp_5389_;
}
else
{
lean_object* v_reuseFailAlloc_5406_; 
v_reuseFailAlloc_5406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5406_, 0, v_LE_5377_);
lean_ctor_set(v_reuseFailAlloc_5406_, 1, v___x_5388_);
v___x_5390_ = v_reuseFailAlloc_5406_;
goto v_reusejp_5389_;
}
v_reusejp_5389_:
{
lean_object* v_st0_5391_; lean_object* v___x_5392_; lean_object* v___x_5393_; lean_object* v___x_5394_; lean_object* v___x_5395_; lean_object* v___x_5396_; 
lean_inc_ref(v_L1_5376_);
v_st0_5391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_st0_5391_, 0, v_L1_5376_);
lean_ctor_set(v_st0_5391_, 1, v___x_5390_);
lean_inc_ref_n(v_r_5337_, 2);
v___x_5392_ = l_G2Num_CertSJ3Y_phi0S(v_r_5337_, v_a_5343_);
v___x_5393_ = lean_unsigned_to_nat(1u);
v___x_5394_ = lean_box(0);
lean_inc(v_snd_5358_);
v___x_5395_ = l_List_range_x27TR_go(v___x_5393_, v_snd_5358_, v_snd_5358_, v___x_5394_);
v___x_5396_ = l_List_foldlM___at___00G2Num_CertSJ3Y_c6S_spec__0(v_r_5337_, v_s5_5338_, v___x_5392_, v_data_5340_, v_fst_5353_, v_fst_5357_, v_fst_5363_, v_snd_5364_, v_st0_5391_, v___x_5395_);
lean_dec(v___x_5395_);
lean_dec(v_snd_5364_);
lean_dec(v_fst_5363_);
lean_dec(v_fst_5357_);
lean_dec(v_fst_5353_);
if (lean_obj_tag(v___x_5396_) == 0)
{
lean_object* v___x_5397_; 
lean_dec(v_tail_5349_);
lean_dec(v_amv_5342_);
lean_dec(v_av_5341_);
lean_dec_ref(v_t_5339_);
lean_dec_ref(v_r_5337_);
v___x_5397_ = lean_box(0);
return v___x_5397_;
}
else
{
lean_object* v_val_5398_; lean_object* v_snd_5399_; lean_object* v_snd_5400_; lean_object* v_snd_5401_; lean_object* v_snd_5402_; lean_object* v_snd_5403_; lean_object* v_snd_5404_; 
v_val_5398_ = lean_ctor_get(v___x_5396_, 0);
lean_inc(v_val_5398_);
lean_dec_ref_known(v___x_5396_, 1);
v_snd_5399_ = lean_ctor_get(v_val_5398_, 1);
lean_inc(v_snd_5399_);
lean_dec(v_val_5398_);
v_snd_5400_ = lean_ctor_get(v_snd_5399_, 1);
lean_inc(v_snd_5400_);
lean_dec(v_snd_5399_);
v_snd_5401_ = lean_ctor_get(v_snd_5400_, 1);
lean_inc(v_snd_5401_);
lean_dec(v_snd_5400_);
v_snd_5402_ = lean_ctor_get(v_snd_5401_, 1);
lean_inc(v_snd_5402_);
lean_dec(v_snd_5401_);
v_snd_5403_ = lean_ctor_get(v_snd_5402_, 1);
lean_inc(v_snd_5403_);
lean_dec(v_snd_5402_);
v_snd_5404_ = lean_ctor_get(v_snd_5403_, 1);
lean_inc(v_snd_5404_);
lean_dec(v_snd_5403_);
v_x_5344_ = v_snd_5404_;
v_x_5345_ = v_tail_5349_;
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
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_CertSJ3Y_c6S_spec__1___boxed(lean_object* v_r_5418_, lean_object* v_s5_5419_, lean_object* v_t_5420_, lean_object* v_data_5421_, lean_object* v_av_5422_, lean_object* v_amv_5423_, lean_object* v_a_5424_, lean_object* v_x_5425_, lean_object* v_x_5426_){
_start:
{
lean_object* v_res_5427_; 
v_res_5427_ = l_List_foldlM___at___00G2Num_CertSJ3Y_c6S_spec__1(v_r_5418_, v_s5_5419_, v_t_5420_, v_data_5421_, v_av_5422_, v_amv_5423_, v_a_5424_, v_x_5425_, v_x_5426_);
lean_dec_ref(v_a_5424_);
lean_dec_ref(v_data_5421_);
lean_dec_ref(v_s5_5419_);
return v_res_5427_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_c6S_spec__2(lean_object* v_as_5428_, size_t v_i_5429_, size_t v_stop_5430_){
_start:
{
uint8_t v___x_5431_; 
v___x_5431_ = lean_usize_dec_eq(v_i_5429_, v_stop_5430_);
if (v___x_5431_ == 0)
{
lean_object* v___x_5432_; lean_object* v_snd_5433_; lean_object* v_snd_5434_; lean_object* v___x_5435_; uint8_t v___x_5436_; 
v___x_5432_ = lean_array_uget_borrowed(v_as_5428_, v_i_5429_);
v_snd_5433_ = lean_ctor_get(v___x_5432_, 1);
v_snd_5434_ = lean_ctor_get(v_snd_5433_, 1);
v___x_5435_ = lean_unsigned_to_nat(4u);
v___x_5436_ = lean_nat_dec_lt(v___x_5435_, v_snd_5434_);
if (v___x_5436_ == 0)
{
size_t v___x_5437_; size_t v___x_5438_; 
v___x_5437_ = ((size_t)1ULL);
v___x_5438_ = lean_usize_add(v_i_5429_, v___x_5437_);
v_i_5429_ = v___x_5438_;
goto _start;
}
else
{
return v___x_5436_;
}
}
else
{
uint8_t v___x_5440_; 
v___x_5440_ = 0;
return v___x_5440_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_c6S_spec__2___boxed(lean_object* v_as_5441_, lean_object* v_i_5442_, lean_object* v_stop_5443_){
_start:
{
size_t v_i_boxed_5444_; size_t v_stop_boxed_5445_; uint8_t v_res_5446_; lean_object* v_r_5447_; 
v_i_boxed_5444_ = lean_unbox_usize(v_i_5442_);
lean_dec(v_i_5442_);
v_stop_boxed_5445_ = lean_unbox_usize(v_stop_5443_);
lean_dec(v_stop_5443_);
v_res_5446_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_c6S_spec__2(v_as_5441_, v_i_boxed_5444_, v_stop_boxed_5445_);
lean_dec_ref(v_as_5441_);
v_r_5447_ = lean_box(v_res_5446_);
return v_r_5447_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_c6S(lean_object* v_r_5448_, lean_object* v_s5_5449_, lean_object* v_a_5450_, lean_object* v_t_5451_, lean_object* v_data_5452_, lean_object* v_av_5453_, lean_object* v_amv_5454_, lean_object* v_need_5455_){
_start:
{
lean_object* v___x_5456_; lean_object* v___x_5457_; uint8_t v___x_5472_; 
v___x_5456_ = lean_array_get_size(v_need_5455_);
v___x_5457_ = lean_unsigned_to_nat(0u);
v___x_5472_ = lean_nat_dec_eq(v___x_5456_, v___x_5457_);
if (v___x_5472_ == 0)
{
uint8_t v___x_5473_; 
v___x_5473_ = lean_nat_dec_lt(v___x_5457_, v___x_5456_);
if (v___x_5473_ == 0)
{
goto v___jp_5458_;
}
else
{
if (v___x_5473_ == 0)
{
goto v___jp_5458_;
}
else
{
size_t v___x_5474_; size_t v___x_5475_; uint8_t v___x_5476_; 
v___x_5474_ = ((size_t)0ULL);
v___x_5475_ = lean_usize_of_nat(v___x_5456_);
v___x_5476_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_c6S_spec__2(v_need_5455_, v___x_5474_, v___x_5475_);
if (v___x_5476_ == 0)
{
goto v___jp_5458_;
}
else
{
lean_object* v___x_5477_; lean_object* v___x_5478_; 
lean_dec_ref(v_need_5455_);
lean_dec(v_amv_5454_);
lean_dec(v_av_5453_);
lean_dec_ref(v_t_5451_);
lean_dec_ref(v_r_5448_);
v___x_5477_ = lean_box(v___x_5472_);
v___x_5478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5478_, 0, v___x_5477_);
return v___x_5478_;
}
}
}
}
else
{
lean_object* v___x_5479_; lean_object* v___x_5480_; 
lean_dec_ref(v_need_5455_);
lean_dec(v_amv_5454_);
lean_dec(v_av_5453_);
lean_dec_ref(v_t_5451_);
lean_dec_ref(v_r_5448_);
v___x_5479_ = lean_box(v___x_5472_);
v___x_5480_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5480_, 0, v___x_5479_);
return v___x_5480_;
}
v___jp_5458_:
{
lean_object* v___x_5459_; lean_object* v_total_5460_; 
v___x_5459_ = lean_array_to_list(v_need_5455_);
v_total_5460_ = l_List_foldlM___at___00G2Num_CertSJ3Y_c6S_spec__1(v_r_5448_, v_s5_5449_, v_t_5451_, v_data_5452_, v_av_5453_, v_amv_5454_, v_a_5450_, v___x_5457_, v___x_5459_);
if (lean_obj_tag(v_total_5460_) == 0)
{
lean_object* v___x_5461_; 
v___x_5461_ = lean_box(0);
return v___x_5461_;
}
else
{
lean_object* v_val_5462_; lean_object* v___x_5464_; uint8_t v_isShared_5465_; uint8_t v_isSharedCheck_5471_; 
v_val_5462_ = lean_ctor_get(v_total_5460_, 0);
v_isSharedCheck_5471_ = !lean_is_exclusive(v_total_5460_);
if (v_isSharedCheck_5471_ == 0)
{
v___x_5464_ = v_total_5460_;
v_isShared_5465_ = v_isSharedCheck_5471_;
goto v_resetjp_5463_;
}
else
{
lean_inc(v_val_5462_);
lean_dec(v_total_5460_);
v___x_5464_ = lean_box(0);
v_isShared_5465_ = v_isSharedCheck_5471_;
goto v_resetjp_5463_;
}
v_resetjp_5463_:
{
uint8_t v___x_5466_; lean_object* v___x_5467_; lean_object* v___x_5469_; 
v___x_5466_ = lean_nat_dec_eq(v_val_5462_, v___x_5457_);
lean_dec(v_val_5462_);
v___x_5467_ = lean_box(v___x_5466_);
if (v_isShared_5465_ == 0)
{
lean_ctor_set(v___x_5464_, 0, v___x_5467_);
v___x_5469_ = v___x_5464_;
goto v_reusejp_5468_;
}
else
{
lean_object* v_reuseFailAlloc_5470_; 
v_reuseFailAlloc_5470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5470_, 0, v___x_5467_);
v___x_5469_ = v_reuseFailAlloc_5470_;
goto v_reusejp_5468_;
}
v_reusejp_5468_:
{
return v___x_5469_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_c6S___boxed(lean_object* v_r_5481_, lean_object* v_s5_5482_, lean_object* v_a_5483_, lean_object* v_t_5484_, lean_object* v_data_5485_, lean_object* v_av_5486_, lean_object* v_amv_5487_, lean_object* v_need_5488_){
_start:
{
lean_object* v_res_5489_; 
v_res_5489_ = l_G2Num_CertSJ3Y_c6S(v_r_5481_, v_s5_5482_, v_a_5483_, v_t_5484_, v_data_5485_, v_av_5486_, v_amv_5487_, v_need_5488_);
lean_dec_ref(v_data_5485_);
lean_dec_ref(v_a_5483_);
lean_dec_ref(v_s5_5482_);
return v_res_5489_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_negcS_spec__0(lean_object* v_s_5490_, lean_object* v_c_5491_, size_t v_sz_5492_, size_t v_i_5493_, lean_object* v_bs_5494_){
_start:
{
uint8_t v___x_5495_; 
v___x_5495_ = lean_usize_dec_lt(v_i_5493_, v_sz_5492_);
if (v___x_5495_ == 0)
{
return v_bs_5494_;
}
else
{
lean_object* v_fst_5496_; lean_object* v_v_5497_; lean_object* v___x_5498_; lean_object* v___x_5499_; lean_object* v_bs_x27_5500_; lean_object* v___x_5501_; lean_object* v___x_5502_; size_t v___x_5503_; size_t v___x_5504_; lean_object* v___x_5505_; 
v_fst_5496_ = lean_ctor_get(v_s_5490_, 0);
v_v_5497_ = lean_array_uget(v_bs_5494_, v_i_5493_);
v___x_5498_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_5499_ = lean_unsigned_to_nat(0u);
v_bs_x27_5500_ = lean_array_uset(v_bs_5494_, v_i_5493_, v___x_5499_);
v___x_5501_ = lean_array_get_borrowed(v___x_5498_, v_fst_5496_, v_v_5497_);
lean_dec(v_v_5497_);
lean_inc(v___x_5501_);
v___x_5502_ = l_G2Num_PilotS3c_vnorm(v_c_5491_, v___x_5501_);
v___x_5503_ = ((size_t)1ULL);
v___x_5504_ = lean_usize_add(v_i_5493_, v___x_5503_);
v___x_5505_ = lean_array_uset(v_bs_x27_5500_, v_i_5493_, v___x_5502_);
v_i_5493_ = v___x_5504_;
v_bs_5494_ = v___x_5505_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_negcS_spec__0___boxed(lean_object* v_s_5507_, lean_object* v_c_5508_, lean_object* v_sz_5509_, lean_object* v_i_5510_, lean_object* v_bs_5511_){
_start:
{
size_t v_sz_boxed_5512_; size_t v_i_boxed_5513_; lean_object* v_res_5514_; 
v_sz_boxed_5512_ = lean_unbox_usize(v_sz_5509_);
lean_dec(v_sz_5509_);
v_i_boxed_5513_ = lean_unbox_usize(v_i_5510_);
lean_dec(v_i_5510_);
v_res_5514_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_negcS_spec__0(v_s_5507_, v_c_5508_, v_sz_boxed_5512_, v_i_boxed_5513_, v_bs_5511_);
lean_dec_ref(v_c_5508_);
lean_dec_ref(v_s_5507_);
return v_res_5514_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__1___lam__0(lean_object* v_s_5515_, lean_object* v___x_5516_, lean_object* v_iL_5517_, lean_object* v___x_5518_, lean_object* v_head_5519_, lean_object* v_c_5520_, lean_object* v___x_5521_, lean_object* v_vtl_5522_, lean_object* v___x_5523_, lean_object* v___x_5524_, lean_object* v___x_5525_, lean_object* v_e_5526_, lean_object* v_k_5527_){
_start:
{
lean_object* v_snd_5528_; lean_object* v_snd_5529_; lean_object* v_fst_5530_; lean_object* v_snd_5531_; lean_object* v___x_5532_; lean_object* v___x_5533_; lean_object* v___x_5534_; lean_object* v___x_5535_; lean_object* v___x_5536_; lean_object* v___x_5537_; lean_object* v___x_5538_; lean_object* v___x_5539_; lean_object* v___x_5540_; lean_object* v___x_5541_; lean_object* v___x_5542_; lean_object* v___x_5543_; lean_object* v___x_5544_; lean_object* v___x_5545_; lean_object* v___x_5546_; 
v_snd_5528_ = lean_ctor_get(v_s_5515_, 1);
v_snd_5529_ = lean_ctor_get(v_snd_5528_, 1);
v_fst_5530_ = lean_ctor_get(v_s_5515_, 0);
v_snd_5531_ = lean_ctor_get(v_snd_5529_, 1);
v___x_5532_ = lean_array_get_borrowed(v___x_5516_, v_fst_5530_, v_iL_5517_);
v___x_5533_ = lean_array_get_borrowed(v___x_5518_, v_snd_5531_, v_head_5519_);
v___x_5534_ = lean_array_get_borrowed(v___x_5516_, v___x_5533_, v_k_5527_);
lean_inc(v___x_5534_);
lean_inc(v___x_5532_);
v___x_5535_ = l_G2Num_PilotS3c_vdot(v_c_5520_, v___x_5532_, v___x_5534_);
v___x_5536_ = lean_array_get_borrowed(v___x_5521_, v_vtl_5522_, v_k_5527_);
v___x_5537_ = lean_int_mul(v___x_5536_, v___x_5523_);
v___x_5538_ = lean_int_neg(v___x_5537_);
lean_dec(v___x_5537_);
v___x_5539_ = lean_int_ediv(v___x_5538_, v___x_5524_);
lean_dec(v___x_5538_);
v___x_5540_ = lean_int_neg(v___x_5539_);
lean_dec(v___x_5539_);
v___x_5541_ = lean_int_mul(v___x_5540_, v___x_5525_);
lean_dec(v___x_5540_);
v___x_5542_ = lean_int_neg(v___x_5541_);
lean_dec(v___x_5541_);
v___x_5543_ = lean_int_ediv(v___x_5542_, v___x_5524_);
lean_dec(v___x_5542_);
v___x_5544_ = lean_int_neg(v___x_5543_);
lean_dec(v___x_5543_);
v___x_5545_ = lean_int_add(v_e_5526_, v___x_5544_);
lean_dec(v___x_5544_);
v___x_5546_ = l_G2Num_PilotS3c_TM_addball(v___x_5535_, v___x_5545_);
lean_dec(v___x_5545_);
return v___x_5546_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__1___lam__0___boxed(lean_object* v_s_5547_, lean_object* v___x_5548_, lean_object* v_iL_5549_, lean_object* v___x_5550_, lean_object* v_head_5551_, lean_object* v_c_5552_, lean_object* v___x_5553_, lean_object* v_vtl_5554_, lean_object* v___x_5555_, lean_object* v___x_5556_, lean_object* v___x_5557_, lean_object* v_e_5558_, lean_object* v_k_5559_){
_start:
{
lean_object* v_res_5560_; 
v_res_5560_ = l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__1___lam__0(v_s_5547_, v___x_5548_, v_iL_5549_, v___x_5550_, v_head_5551_, v_c_5552_, v___x_5553_, v_vtl_5554_, v___x_5555_, v___x_5556_, v___x_5557_, v_e_5558_, v_k_5559_);
lean_dec(v_k_5559_);
lean_dec(v_e_5558_);
lean_dec(v___x_5557_);
lean_dec(v___x_5556_);
lean_dec(v___x_5555_);
lean_dec_ref(v_vtl_5554_);
lean_dec(v___x_5553_);
lean_dec_ref(v_c_5552_);
lean_dec(v_head_5551_);
lean_dec_ref(v___x_5550_);
lean_dec(v_iL_5549_);
lean_dec_ref(v___x_5548_);
lean_dec_ref(v_s_5547_);
return v_res_5560_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__1(lean_object* v_t_5561_, lean_object* v___x_5562_, lean_object* v_nl_5563_, lean_object* v_iL_5564_, lean_object* v_s5_5565_, lean_object* v_s_5566_, lean_object* v_c_5567_, lean_object* v_x_5568_, lean_object* v_x_5569_){
_start:
{
if (lean_obj_tag(v_x_5569_) == 0)
{
lean_dec_ref(v_c_5567_);
lean_dec_ref(v_s5_5565_);
return v_x_5568_;
}
else
{
lean_object* v_head_5570_; lean_object* v_tail_5571_; lean_object* v_dy_5572_; lean_object* v_ed_5573_; lean_object* v___x_5574_; lean_object* v___x_5575_; lean_object* v___x_5576_; lean_object* v___x_5577_; lean_object* v___x_5578_; lean_object* v___y_5580_; lean_object* v___y_5581_; lean_object* v___y_5582_; lean_object* v___y_5583_; lean_object* v___x_5630_; lean_object* v___y_5632_; uint8_t v___x_5642_; 
v_head_5570_ = lean_ctor_get(v_x_5569_, 0);
v_tail_5571_ = lean_ctor_get(v_x_5569_, 1);
v_dy_5572_ = lean_ctor_get(v_t_5561_, 5);
v_ed_5573_ = lean_ctor_get(v_t_5561_, 21);
v___x_5574_ = l_Int_instInhabited;
v___x_5575_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_5576_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_setupS_spec__0___closed__0);
v___x_5577_ = lean_unsigned_to_nat(2u);
v___x_5578_ = lean_unsigned_to_nat(1u);
v___x_5630_ = lean_nat_add(v___x_5562_, v___x_5578_);
v___x_5642_ = lean_nat_dec_eq(v_iL_5564_, v___x_5630_);
if (v___x_5642_ == 0)
{
lean_object* v___x_5643_; 
v___x_5643_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___y_5632_ = v___x_5643_;
goto v___jp_5631_;
}
else
{
v___y_5632_ = v_ed_5573_;
goto v___jp_5631_;
}
v___jp_5579_:
{
lean_object* v_epsVs_5584_; lean_object* v_dTXs_5585_; lean_object* v_dTXYs_5586_; lean_object* v_lhi_5587_; lean_object* v___x_5588_; lean_object* v___x_5589_; lean_object* v___x_5590_; lean_object* v___x_5591_; lean_object* v___x_5592_; lean_object* v_dR_5593_; lean_object* v___x_5594_; lean_object* v___x_5595_; lean_object* v___x_5596_; lean_object* v___x_5597_; lean_object* v___x_5598_; lean_object* v___x_5599_; lean_object* v___x_5600_; lean_object* v___x_5601_; lean_object* v___x_5602_; lean_object* v___x_5603_; lean_object* v___x_5604_; lean_object* v___x_5605_; lean_object* v___x_5606_; lean_object* v___x_5607_; lean_object* v___x_5608_; lean_object* v_e_5609_; lean_object* v___x_5610_; lean_object* v___x_5611_; lean_object* v___x_5612_; lean_object* v___x_5613_; lean_object* v___x_5614_; lean_object* v_vtl_5615_; lean_object* v_vS_5616_; lean_object* v___x_5617_; lean_object* v___x_5618_; lean_object* v___x_5619_; lean_object* v___x_5620_; lean_object* v___x_5621_; lean_object* v___x_5622_; lean_object* v_cv_5623_; lean_object* v___x_5624_; lean_object* v___x_5625_; uint8_t v___x_5626_; 
v_epsVs_5584_ = lean_ctor_get(v_s5_5565_, 2);
v_dTXs_5585_ = lean_ctor_get(v_s5_5565_, 3);
v_dTXYs_5586_ = lean_ctor_get(v_s5_5565_, 4);
v_lhi_5587_ = lean_ctor_get(v_s5_5565_, 12);
v___x_5588_ = lean_int_add(v_dy_5572_, v___y_5583_);
v___x_5589_ = lean_array_get_borrowed(v___x_5574_, v_nl_5563_, v_head_5570_);
v___x_5590_ = lean_int_mul(v___x_5588_, v___x_5589_);
lean_dec(v___x_5588_);
v___x_5591_ = lean_int_neg(v___x_5590_);
lean_dec(v___x_5590_);
v___x_5592_ = lean_int_ediv(v___x_5591_, v___y_5581_);
lean_dec(v___x_5591_);
v_dR_5593_ = lean_int_neg(v___x_5592_);
lean_dec(v___x_5592_);
v___x_5594_ = lean_unsigned_to_nat(0u);
v___x_5595_ = lean_array_get_borrowed(v___x_5574_, v_lhi_5587_, v___x_5594_);
v___x_5596_ = lean_int_add(v___x_5589_, v_dR_5593_);
v___x_5597_ = lean_int_mul(v___y_5582_, v___x_5596_);
lean_dec(v___x_5596_);
lean_dec(v___y_5582_);
v___x_5598_ = lean_int_neg(v___x_5597_);
lean_dec(v___x_5597_);
v___x_5599_ = lean_int_ediv(v___x_5598_, v___y_5581_);
lean_dec(v___x_5598_);
v___x_5600_ = lean_int_neg(v___x_5599_);
lean_dec(v___x_5599_);
v___x_5601_ = lean_int_mul(v___y_5580_, v_dR_5593_);
lean_dec(v_dR_5593_);
v___x_5602_ = lean_int_neg(v___x_5601_);
lean_dec(v___x_5601_);
v___x_5603_ = lean_int_ediv(v___x_5602_, v___y_5581_);
lean_dec(v___x_5602_);
v___x_5604_ = lean_int_neg(v___x_5603_);
lean_dec(v___x_5603_);
v___x_5605_ = lean_int_add(v___x_5600_, v___x_5604_);
lean_dec(v___x_5604_);
lean_dec(v___x_5600_);
v___x_5606_ = lean_int_mul(v___x_5595_, v___x_5605_);
lean_dec(v___x_5605_);
v___x_5607_ = lean_int_neg(v___x_5606_);
lean_dec(v___x_5606_);
v___x_5608_ = lean_int_ediv(v___x_5607_, v___y_5581_);
lean_dec(v___x_5607_);
v_e_5609_ = lean_int_neg(v___x_5608_);
lean_dec(v___x_5608_);
v___x_5610_ = lean_unsigned_to_nat(4u);
v___x_5611_ = lean_mk_empty_array_with_capacity(v___x_5610_);
lean_inc(v_epsVs_5584_);
v___x_5612_ = lean_array_push(v___x_5611_, v_epsVs_5584_);
lean_inc_n(v_dTXs_5585_, 2);
v___x_5613_ = lean_array_push(v___x_5612_, v_dTXs_5585_);
v___x_5614_ = lean_array_push(v___x_5613_, v_dTXs_5585_);
lean_inc(v_dTXYs_5586_);
v_vtl_5615_ = lean_array_push(v___x_5614_, v_dTXYs_5586_);
v_vS_5616_ = l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__1___lam__0(v_s_5566_, v___x_5575_, v_iL_5564_, v___x_5576_, v_head_5570_, v_c_5567_, v___x_5574_, v_vtl_5615_, v___y_5580_, v___y_5581_, v___x_5589_, v_e_5609_, v___x_5594_);
v___x_5617_ = lean_unsigned_to_nat(3u);
v___x_5618_ = l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__1___lam__0(v_s_5566_, v___x_5575_, v_iL_5564_, v___x_5576_, v_head_5570_, v_c_5567_, v___x_5574_, v_vtl_5615_, v___y_5580_, v___y_5581_, v___x_5589_, v_e_5609_, v___x_5617_);
lean_inc_ref_n(v_c_5567_, 2);
v___x_5619_ = l_G2Num_PilotS3c_TM_mul(v_c_5567_, v___x_5618_, v_vS_5616_);
v___x_5620_ = l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__1___lam__0(v_s_5566_, v___x_5575_, v_iL_5564_, v___x_5576_, v_head_5570_, v_c_5567_, v___x_5574_, v_vtl_5615_, v___y_5580_, v___y_5581_, v___x_5589_, v_e_5609_, v___x_5578_);
v___x_5621_ = l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__1___lam__0(v_s_5566_, v___x_5575_, v_iL_5564_, v___x_5576_, v_head_5570_, v_c_5567_, v___x_5574_, v_vtl_5615_, v___y_5580_, v___y_5581_, v___x_5589_, v_e_5609_, v___x_5577_);
lean_dec(v_e_5609_);
lean_dec_ref(v_vtl_5615_);
v___x_5622_ = l_G2Num_PilotS3c_TM_mul(v_c_5567_, v___x_5620_, v___x_5621_);
v_cv_5623_ = l_G2Num_PilotS3c_TM_sub(v___x_5619_, v___x_5622_);
v___x_5624_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_5625_ = l_G2Num_PilotS3c_TM_lower(v_c_5567_, v_cv_5623_);
v___x_5626_ = lean_int_dec_lt(v___x_5624_, v___x_5625_);
lean_dec(v___x_5625_);
if (v___x_5626_ == 0)
{
lean_object* v___x_5627_; 
v___x_5627_ = lean_nat_add(v_x_5568_, v___x_5578_);
lean_dec(v_x_5568_);
v_x_5568_ = v___x_5627_;
v_x_5569_ = v_tail_5571_;
goto _start;
}
else
{
v_x_5569_ = v_tail_5571_;
goto _start;
}
}
v___jp_5631_:
{
lean_object* v___x_5633_; lean_object* v___x_5634_; lean_object* v___x_5635_; lean_object* v___x_5636_; lean_object* v___x_5637_; lean_object* v___x_5638_; lean_object* v_dL_5639_; uint8_t v___x_5640_; 
v___x_5633_ = lean_int_add(v_dy_5572_, v___y_5632_);
v___x_5634_ = lean_array_get_borrowed(v___x_5574_, v_nl_5563_, v_iL_5564_);
v___x_5635_ = lean_int_mul(v___x_5633_, v___x_5634_);
lean_dec(v___x_5633_);
v___x_5636_ = lean_int_neg(v___x_5635_);
lean_dec(v___x_5635_);
v___x_5637_ = l_G2Num_PilotS3c_SQ;
v___x_5638_ = lean_int_ediv(v___x_5636_, v___x_5637_);
lean_dec(v___x_5636_);
v_dL_5639_ = lean_int_neg(v___x_5638_);
lean_dec(v___x_5638_);
v___x_5640_ = lean_nat_dec_eq(v_head_5570_, v___x_5630_);
lean_dec(v___x_5630_);
if (v___x_5640_ == 0)
{
lean_object* v___x_5641_; 
v___x_5641_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___y_5580_ = v___x_5634_;
v___y_5581_ = v___x_5637_;
v___y_5582_ = v_dL_5639_;
v___y_5583_ = v___x_5641_;
goto v___jp_5579_;
}
else
{
v___y_5580_ = v___x_5634_;
v___y_5581_ = v___x_5637_;
v___y_5582_ = v_dL_5639_;
v___y_5583_ = v_ed_5573_;
goto v___jp_5579_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__1___boxed(lean_object* v_t_5644_, lean_object* v___x_5645_, lean_object* v_nl_5646_, lean_object* v_iL_5647_, lean_object* v_s5_5648_, lean_object* v_s_5649_, lean_object* v_c_5650_, lean_object* v_x_5651_, lean_object* v_x_5652_){
_start:
{
lean_object* v_res_5653_; 
v_res_5653_ = l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__1(v_t_5644_, v___x_5645_, v_nl_5646_, v_iL_5647_, v_s5_5648_, v_s_5649_, v_c_5650_, v_x_5651_, v_x_5652_);
lean_dec(v_x_5652_);
lean_dec_ref(v_s_5649_);
lean_dec(v_iL_5647_);
lean_dec_ref(v_nl_5646_);
lean_dec(v___x_5645_);
lean_dec_ref(v_t_5644_);
return v_res_5653_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__2_spec__2(lean_object* v___x_5654_, lean_object* v_t_5655_, lean_object* v___x_5656_, lean_object* v_nl_5657_, lean_object* v_s5_5658_, lean_object* v_s_5659_, lean_object* v_c_5660_, lean_object* v_x_5661_, lean_object* v_x_5662_){
_start:
{
if (lean_obj_tag(v_x_5662_) == 0)
{
lean_dec_ref(v_c_5660_);
lean_dec_ref(v_s5_5658_);
lean_dec(v___x_5654_);
return v_x_5661_;
}
else
{
lean_object* v_head_5663_; lean_object* v_tail_5664_; lean_object* v___x_5665_; lean_object* v___x_5666_; lean_object* v___x_5667_; lean_object* v___x_5668_; 
v_head_5663_ = lean_ctor_get(v_x_5662_, 0);
v_tail_5664_ = lean_ctor_get(v_x_5662_, 1);
v___x_5665_ = lean_unsigned_to_nat(1u);
v___x_5666_ = lean_box(0);
lean_inc_n(v___x_5654_, 2);
v___x_5667_ = l_List_range_x27TR_go(v___x_5665_, v___x_5654_, v___x_5654_, v___x_5666_);
lean_inc_ref(v_c_5660_);
lean_inc_ref(v_s5_5658_);
v___x_5668_ = l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__1(v_t_5655_, v___x_5656_, v_nl_5657_, v_head_5663_, v_s5_5658_, v_s_5659_, v_c_5660_, v_x_5661_, v___x_5667_);
lean_dec(v___x_5667_);
v_x_5661_ = v___x_5668_;
v_x_5662_ = v_tail_5664_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__2_spec__2___boxed(lean_object* v___x_5670_, lean_object* v_t_5671_, lean_object* v___x_5672_, lean_object* v_nl_5673_, lean_object* v_s5_5674_, lean_object* v_s_5675_, lean_object* v_c_5676_, lean_object* v_x_5677_, lean_object* v_x_5678_){
_start:
{
lean_object* v_res_5679_; 
v_res_5679_ = l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__2_spec__2(v___x_5670_, v_t_5671_, v___x_5672_, v_nl_5673_, v_s5_5674_, v_s_5675_, v_c_5676_, v_x_5677_, v_x_5678_);
lean_dec(v_x_5678_);
lean_dec_ref(v_s_5675_);
lean_dec_ref(v_nl_5673_);
lean_dec(v___x_5672_);
lean_dec_ref(v_t_5671_);
return v_res_5679_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__2(lean_object* v_t_5680_, lean_object* v___x_5681_, lean_object* v_nl_5682_, lean_object* v_s5_5683_, lean_object* v_s_5684_, lean_object* v_c_5685_, lean_object* v___x_5686_, lean_object* v_x_5687_, lean_object* v_x_5688_){
_start:
{
if (lean_obj_tag(v_x_5688_) == 0)
{
lean_dec(v___x_5686_);
lean_dec_ref(v_c_5685_);
lean_dec_ref(v_s5_5683_);
return v_x_5687_;
}
else
{
lean_object* v_head_5689_; lean_object* v_tail_5690_; lean_object* v___x_5691_; lean_object* v___x_5692_; lean_object* v___x_5693_; lean_object* v___x_5694_; lean_object* v___x_5695_; 
v_head_5689_ = lean_ctor_get(v_x_5688_, 0);
v_tail_5690_ = lean_ctor_get(v_x_5688_, 1);
v___x_5691_ = lean_unsigned_to_nat(1u);
v___x_5692_ = lean_box(0);
lean_inc_n(v___x_5686_, 2);
v___x_5693_ = l_List_range_x27TR_go(v___x_5691_, v___x_5686_, v___x_5686_, v___x_5692_);
lean_inc_ref(v_c_5685_);
lean_inc_ref(v_s5_5683_);
v___x_5694_ = l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__1(v_t_5680_, v___x_5681_, v_nl_5682_, v_head_5689_, v_s5_5683_, v_s_5684_, v_c_5685_, v_x_5687_, v___x_5693_);
lean_dec(v___x_5693_);
v___x_5695_ = l_List_foldl___at___00List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__2_spec__2(v___x_5686_, v_t_5680_, v___x_5681_, v_nl_5682_, v_s5_5683_, v_s_5684_, v_c_5685_, v___x_5694_, v_tail_5690_);
return v___x_5695_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__2___boxed(lean_object* v_t_5696_, lean_object* v___x_5697_, lean_object* v_nl_5698_, lean_object* v_s5_5699_, lean_object* v_s_5700_, lean_object* v_c_5701_, lean_object* v___x_5702_, lean_object* v_x_5703_, lean_object* v_x_5704_){
_start:
{
lean_object* v_res_5705_; 
v_res_5705_ = l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__2(v_t_5696_, v___x_5697_, v_nl_5698_, v_s5_5699_, v_s_5700_, v_c_5701_, v___x_5702_, v_x_5703_, v_x_5704_);
lean_dec(v_x_5704_);
lean_dec_ref(v_s_5700_);
lean_dec_ref(v_nl_5698_);
lean_dec(v___x_5697_);
lean_dec_ref(v_t_5696_);
return v_res_5705_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_negcS(lean_object* v_r_5706_, lean_object* v_s5_5707_, lean_object* v_t_5708_, lean_object* v_s_5709_){
_start:
{
lean_object* v_c_5710_; lean_object* v_II_5711_; lean_object* v___x_5712_; lean_object* v___x_5713_; lean_object* v___x_5714_; size_t v_sz_5715_; size_t v___x_5716_; lean_object* v_nl_5717_; lean_object* v___x_5718_; lean_object* v___x_5719_; lean_object* v___x_5720_; lean_object* v___x_5721_; lean_object* v___x_5722_; 
v_c_5710_ = lean_ctor_get(v_r_5706_, 4);
lean_inc_ref(v_c_5710_);
v_II_5711_ = lean_ctor_get(v_r_5706_, 24);
lean_inc(v_II_5711_);
lean_dec_ref(v_r_5706_);
v___x_5712_ = lean_unsigned_to_nat(2u);
v___x_5713_ = lean_nat_add(v_II_5711_, v___x_5712_);
lean_inc_n(v___x_5713_, 3);
v___x_5714_ = l_Array_range(v___x_5713_);
v_sz_5715_ = lean_array_size(v___x_5714_);
v___x_5716_ = ((size_t)0ULL);
v_nl_5717_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_CertSJ3Y_negcS_spec__0(v_s_5709_, v_c_5710_, v_sz_5715_, v___x_5716_, v___x_5714_);
v___x_5718_ = lean_unsigned_to_nat(0u);
v___x_5719_ = lean_unsigned_to_nat(1u);
v___x_5720_ = lean_box(0);
v___x_5721_ = l_List_range_x27TR_go(v___x_5719_, v___x_5713_, v___x_5713_, v___x_5720_);
v___x_5722_ = l_List_foldl___at___00G2Num_CertSJ3Y_negcS_spec__2(v_t_5708_, v_II_5711_, v_nl_5717_, v_s5_5707_, v_s_5709_, v_c_5710_, v___x_5713_, v___x_5718_, v___x_5721_);
lean_dec(v___x_5721_);
lean_dec_ref(v_nl_5717_);
lean_dec(v_II_5711_);
return v___x_5722_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_negcS___boxed(lean_object* v_r_5723_, lean_object* v_s5_5724_, lean_object* v_t_5725_, lean_object* v_s_5726_){
_start:
{
lean_object* v_res_5727_; 
v_res_5727_ = l_G2Num_CertSJ3Y_negcS(v_r_5723_, v_s5_5724_, v_t_5725_, v_s_5726_);
lean_dec_ref(v_s_5726_);
lean_dec_ref(v_t_5725_);
return v_res_5727_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_parS(lean_object* v_r_5728_, lean_object* v_a_5729_){
_start:
{
lean_object* v_st_5730_; lean_object* v_c_5731_; lean_object* v_vln_5732_; lean_object* v_flip_5733_; lean_object* v___x_5734_; lean_object* v___x_5735_; lean_object* v___x_5736_; lean_object* v___x_5737_; lean_object* v___x_5738_; lean_object* v___x_5739_; 
v_st_5730_ = lean_ctor_get(v_r_5728_, 2);
lean_inc_ref(v_st_5730_);
v_c_5731_ = lean_ctor_get(v_r_5728_, 4);
lean_inc_ref(v_c_5731_);
lean_dec_ref(v_r_5728_);
v_vln_5732_ = lean_ctor_get(v_a_5729_, 2);
v_flip_5733_ = lean_ctor_get(v_st_5730_, 3);
lean_inc_ref(v_flip_5733_);
lean_dec_ref(v_st_5730_);
v___x_5734_ = l_G2Num_PilotS3c_instInhabitedVT_default;
v___x_5735_ = lean_unsigned_to_nat(2u);
v___x_5736_ = lean_array_get_borrowed(v___x_5734_, v_vln_5732_, v___x_5735_);
lean_inc_n(v___x_5736_, 2);
v___x_5737_ = l_G2Num_PilotS3c_VT_perm(v___x_5736_, v_flip_5733_);
v___x_5738_ = l_G2Num_PilotS3c_vdot(v_c_5731_, v___x_5736_, v___x_5737_);
v___x_5739_ = l_G2Num_PilotS3c_TM_upper(v_c_5731_, v___x_5738_);
lean_dec_ref(v_c_5731_);
return v___x_5739_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_parS___boxed(lean_object* v_r_5740_, lean_object* v_a_5741_){
_start:
{
lean_object* v_res_5742_; 
v_res_5742_ = l_G2Num_CertSJ3Y_parS(v_r_5740_, v_a_5741_);
lean_dec_ref(v_a_5741_);
return v_res_5742_;
}
}
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_parityOkS(lean_object* v_r_5743_, lean_object* v_a_5744_){
_start:
{
lean_object* v_theta_5745_; lean_object* v___x_5746_; lean_object* v___x_5747_; lean_object* v___x_5748_; lean_object* v___x_5749_; lean_object* v___x_5750_; lean_object* v___x_5751_; lean_object* v___x_5752_; lean_object* v___x_5753_; lean_object* v___x_5754_; lean_object* v___x_5755_; lean_object* v___x_5756_; lean_object* v___x_5757_; lean_object* v___x_5758_; uint8_t v___x_5759_; 
v_theta_5745_ = lean_ctor_get(v_a_5744_, 4);
v___x_5746_ = l_Int_instInhabited;
v___x_5747_ = l_G2Num_CertSJ3Y_parS(v_r_5743_, v_a_5744_);
v___x_5748_ = l_G2Num_PilotS3c_SQ;
v___x_5749_ = lean_unsigned_to_nat(2u);
v___x_5750_ = lean_obj_once(&l_G2Num_CertSJ3Y_schurS___closed__0, &l_G2Num_CertSJ3Y_schurS___closed__0_once, _init_l_G2Num_CertSJ3Y_schurS___closed__0);
v___x_5751_ = l_G2Num_CertSJ3Y_sq2C;
v___x_5752_ = lean_array_get_borrowed(v___x_5746_, v_theta_5745_, v___x_5749_);
v___x_5753_ = lean_int_mul(v___x_5751_, v___x_5752_);
v___x_5754_ = lean_int_neg(v___x_5753_);
lean_dec(v___x_5753_);
v___x_5755_ = lean_int_ediv(v___x_5754_, v___x_5748_);
lean_dec(v___x_5754_);
v___x_5756_ = lean_int_neg(v___x_5755_);
lean_dec(v___x_5755_);
v___x_5757_ = lean_int_mul(v___x_5750_, v___x_5756_);
lean_dec(v___x_5756_);
v___x_5758_ = lean_int_sub(v___x_5748_, v___x_5757_);
lean_dec(v___x_5757_);
v___x_5759_ = lean_int_dec_lt(v___x_5747_, v___x_5758_);
lean_dec(v___x_5758_);
lean_dec(v___x_5747_);
return v___x_5759_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_parityOkS___boxed(lean_object* v_r_5760_, lean_object* v_a_5761_){
_start:
{
uint8_t v_res_5762_; lean_object* v_r_5763_; 
v_res_5762_ = l_G2Num_CertSJ3Y_parityOkS(v_r_5760_, v_a_5761_);
lean_dec_ref(v_a_5761_);
v_r_5763_ = lean_box(v_res_5762_);
return v_r_5763_;
}
}
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_verdictOf(lean_object* v_iv_5764_){
_start:
{
lean_object* v_r_5765_; uint8_t v___x_5766_; 
lean_inc_ref(v_iv_5764_);
v_r_5765_ = l_G2Num_CertSJ3Y_setupS(v_iv_5764_);
v___x_5766_ = l_G2Num_CertSJ3Y_setupOkR(v_iv_5764_, v_r_5765_);
lean_dec_ref(v_iv_5764_);
if (v___x_5766_ == 0)
{
lean_dec_ref(v_r_5765_);
return v___x_5766_;
}
else
{
lean_object* v_f_5767_; uint8_t v___x_5768_; 
lean_inc_ref_n(v_r_5765_, 2);
v_f_5767_ = l_G2Num_CertSJ3Y_frameS(v_r_5765_);
v___x_5768_ = l_G2Num_CertSJ3Y_frameOkR(v_r_5765_, v_f_5767_);
if (v___x_5768_ == 0)
{
lean_dec_ref(v_f_5767_);
lean_dec_ref(v_r_5765_);
return v___x_5768_;
}
else
{
lean_object* v_p_5769_; uint8_t v_ok_5770_; 
lean_inc_ref(v_r_5765_);
v_p_5769_ = l_G2Num_CertSJ3Y_pointS(v_r_5765_, v_f_5767_);
v_ok_5770_ = lean_ctor_get_uint8(v_p_5769_, sizeof(void*)*10);
if (v_ok_5770_ == 0)
{
lean_dec_ref(v_p_5769_);
lean_dec_ref(v_f_5767_);
lean_dec_ref(v_r_5765_);
return v_ok_5770_;
}
else
{
lean_object* v_lam5_5771_; lean_object* v_g_5772_; uint8_t v___x_5773_; 
v_lam5_5771_ = lean_ctor_get(v_p_5769_, 1);
lean_inc(v_lam5_5771_);
lean_dec_ref(v_p_5769_);
lean_inc_ref(v_f_5767_);
v_g_5772_ = l_G2Num_CertSJ3Y_gapsS(v_r_5765_, v_f_5767_, v_lam5_5771_);
v___x_5773_ = l_G2Num_CertSJ3Y_gapsOkR(v_g_5772_);
if (v___x_5773_ == 0)
{
lean_dec_ref(v_g_5772_);
lean_dec(v_lam5_5771_);
lean_dec_ref(v_f_5767_);
lean_dec_ref(v_r_5765_);
return v___x_5773_;
}
else
{
lean_object* v_tc_5774_; uint8_t v_ok_5775_; 
lean_inc_ref(v_r_5765_);
v_tc_5774_ = l_G2Num_CertSJ3Y_truncS(v_r_5765_);
v_ok_5775_ = lean_ctor_get_uint8(v_tc_5774_, sizeof(void*)*10);
if (v_ok_5775_ == 0)
{
lean_dec_ref(v_tc_5774_);
lean_dec_ref(v_g_5772_);
lean_dec(v_lam5_5771_);
lean_dec_ref(v_f_5767_);
lean_dec_ref(v_r_5765_);
return v_ok_5775_;
}
else
{
lean_object* v_s5_5776_; lean_object* v___y_5778_; lean_object* v___y_5779_; lean_object* v___y_5780_; lean_object* v___y_5781_; lean_object* v___y_5782_; lean_object* v___y_5792_; lean_object* v___y_5793_; lean_object* v___y_5794_; lean_object* v___y_5795_; uint8_t v___y_5796_; uint8_t v___y_5833_; uint8_t v___x_5846_; 
lean_inc_ref(v_f_5767_);
lean_inc_ref(v_r_5765_);
v_s5_5776_ = l_G2Num_CertSJ3Y_schurS(v_r_5765_, v_f_5767_, v_lam5_5771_, v_g_5772_, v_tc_5774_);
v___x_5846_ = l_G2Num_CertSJ3Y_schurOk1R(v_lam5_5771_, v_s5_5776_);
lean_dec(v_lam5_5771_);
if (v___x_5846_ == 0)
{
v___y_5833_ = v___x_5846_;
goto v___jp_5832_;
}
else
{
uint8_t v___x_5847_; 
v___x_5847_ = l_G2Num_CertSJ3Y_schurOk2R(v_s5_5776_);
v___y_5833_ = v___x_5847_;
goto v___jp_5832_;
}
v___jp_5777_:
{
lean_object* v___x_5783_; uint8_t v___x_5784_; 
lean_inc_ref(v_r_5765_);
v___x_5783_ = l_G2Num_CertSJ3Y_negcS(v_r_5765_, v_s5_5776_, v___y_5782_, v___y_5778_);
lean_dec_ref(v___y_5778_);
lean_dec_ref(v___y_5782_);
v___x_5784_ = lean_nat_dec_eq(v___x_5783_, v___y_5780_);
lean_dec(v___x_5783_);
if (v___x_5784_ == 0)
{
lean_dec(v___y_5781_);
lean_dec_ref(v___y_5779_);
lean_dec_ref(v_r_5765_);
return v___x_5784_;
}
else
{
lean_object* v_00x22__4_5785_; lean_object* v___x_5786_; uint8_t v___x_5787_; 
v_00x22__4_5785_ = lean_ctor_get(v___y_5779_, 13);
v___x_5786_ = l_G2Num_PilotS3c_SQ;
v___x_5787_ = lean_int_dec_lt(v_00x22__4_5785_, v___x_5786_);
if (v___x_5787_ == 0)
{
lean_dec(v___y_5781_);
lean_dec_ref(v___y_5779_);
lean_dec_ref(v_r_5765_);
return v___x_5787_;
}
else
{
lean_object* v___x_5788_; uint8_t v___x_5789_; 
v___x_5788_ = lean_unsigned_to_nat(1u);
v___x_5789_ = lean_nat_dec_le(v___y_5781_, v___x_5788_);
lean_dec(v___y_5781_);
if (v___x_5789_ == 0)
{
lean_dec_ref(v___y_5779_);
lean_dec_ref(v_r_5765_);
return v___x_5789_;
}
else
{
uint8_t v___x_5790_; 
v___x_5790_ = l_G2Num_CertSJ3Y_parityOkS(v_r_5765_, v___y_5779_);
lean_dec_ref(v___y_5779_);
return v___x_5790_;
}
}
}
}
v___jp_5791_:
{
if (v___y_5796_ == 0)
{
lean_dec_ref(v___y_5795_);
lean_dec_ref(v___y_5794_);
lean_dec_ref(v___y_5793_);
lean_dec_ref(v___y_5792_);
lean_dec_ref(v_s5_5776_);
lean_dec_ref(v_r_5765_);
return v___y_5796_;
}
else
{
lean_object* v___x_5797_; 
lean_inc_ref(v___y_5795_);
v___x_5797_ = l_G2Num_CertSJ3Y_deepFoldS(v_s5_5776_, v___y_5793_, v___y_5794_, v___y_5795_);
if (lean_obj_tag(v___x_5797_) == 0)
{
uint8_t v___x_5798_; 
lean_dec_ref(v___y_5795_);
lean_dec_ref(v___y_5794_);
lean_dec_ref(v___y_5793_);
lean_dec_ref(v___y_5792_);
lean_dec_ref(v_s5_5776_);
lean_dec_ref(v_r_5765_);
v___x_5798_ = 0;
return v___x_5798_;
}
else
{
lean_object* v_val_5799_; lean_object* v_snd_5800_; lean_object* v_fst_5801_; lean_object* v_fst_5802_; lean_object* v_snd_5803_; lean_object* v___x_5804_; lean_object* v___x_5805_; uint8_t v___x_5806_; 
v_val_5799_ = lean_ctor_get(v___x_5797_, 0);
lean_inc(v_val_5799_);
lean_dec_ref_known(v___x_5797_, 1);
v_snd_5800_ = lean_ctor_get(v_val_5799_, 1);
lean_inc(v_snd_5800_);
v_fst_5801_ = lean_ctor_get(v_val_5799_, 0);
lean_inc(v_fst_5801_);
lean_dec(v_val_5799_);
v_fst_5802_ = lean_ctor_get(v_snd_5800_, 0);
lean_inc(v_fst_5802_);
v_snd_5803_ = lean_ctor_get(v_snd_5800_, 1);
lean_inc(v_snd_5803_);
lean_dec(v_snd_5800_);
v___x_5804_ = lean_unsigned_to_nat(0u);
v___x_5805_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_CertSJ3Y_setupOkR_spec__0___closed__0);
v___x_5806_ = lean_int_dec_lt(v___x_5805_, v_fst_5802_);
if (v___x_5806_ == 0)
{
lean_dec(v_snd_5803_);
lean_dec(v_fst_5802_);
lean_dec(v_fst_5801_);
lean_dec_ref(v___y_5795_);
lean_dec_ref(v___y_5794_);
lean_dec_ref(v___y_5793_);
lean_dec_ref(v___y_5792_);
lean_dec_ref(v_s5_5776_);
lean_dec_ref(v_r_5765_);
return v___x_5806_;
}
else
{
uint8_t v___x_5807_; 
v___x_5807_ = lean_int_dec_lt(v___x_5805_, v_snd_5803_);
if (v___x_5807_ == 0)
{
lean_dec(v_snd_5803_);
lean_dec(v_fst_5802_);
lean_dec(v_fst_5801_);
lean_dec_ref(v___y_5795_);
lean_dec_ref(v___y_5794_);
lean_dec_ref(v___y_5793_);
lean_dec_ref(v___y_5792_);
lean_dec_ref(v_s5_5776_);
lean_dec_ref(v_r_5765_);
return v___x_5807_;
}
else
{
lean_object* v_c_5808_; lean_object* v_dataF_5809_; lean_object* v___x_5810_; lean_object* v_snd_5811_; lean_object* v_snd_5812_; lean_object* v_snd_5813_; lean_object* v_fst_5814_; lean_object* v_fst_5815_; lean_object* v_fst_5816_; lean_object* v_fst_5817_; lean_object* v_snd_5818_; lean_object* v___x_5819_; 
v_c_5808_ = lean_ctor_get(v_r_5765_, 4);
lean_inc_ref(v_c_5808_);
lean_inc(v_snd_5803_);
lean_inc(v_fst_5802_);
lean_inc_ref_n(v___y_5794_, 2);
v_dataF_5809_ = l_G2Num_CertSJ3Y_dataFS(v_r_5765_, v_s5_5776_, v___y_5793_, v___y_5794_, v___y_5795_, v_fst_5801_, v_fst_5802_, v_snd_5803_);
lean_dec(v_fst_5801_);
v___x_5810_ = l_G2Num_CertSJ3Y_pairLoopS(v_c_5808_, v___y_5793_, v_dataF_5809_);
v_snd_5811_ = lean_ctor_get(v___x_5810_, 1);
lean_inc(v_snd_5811_);
v_snd_5812_ = lean_ctor_get(v_snd_5811_, 1);
lean_inc(v_snd_5812_);
v_snd_5813_ = lean_ctor_get(v_snd_5812_, 1);
lean_inc(v_snd_5813_);
v_fst_5814_ = lean_ctor_get(v___x_5810_, 0);
lean_inc(v_fst_5814_);
lean_dec_ref(v___x_5810_);
v_fst_5815_ = lean_ctor_get(v_snd_5811_, 0);
lean_inc(v_fst_5815_);
lean_dec(v_snd_5811_);
v_fst_5816_ = lean_ctor_get(v_snd_5812_, 0);
lean_inc(v_fst_5816_);
lean_dec(v_snd_5812_);
v_fst_5817_ = lean_ctor_get(v_snd_5813_, 0);
lean_inc(v_fst_5817_);
v_snd_5818_ = lean_ctor_get(v_snd_5813_, 1);
lean_inc(v_snd_5818_);
lean_dec(v_snd_5813_);
lean_inc_ref(v_r_5765_);
v___x_5819_ = l_G2Num_CertSJ3Y_c6S(v_r_5765_, v_s5_5776_, v___y_5793_, v___y_5794_, v_dataF_5809_, v_fst_5802_, v_snd_5803_, v_snd_5818_);
if (lean_obj_tag(v___x_5819_) == 0)
{
uint8_t v___x_5820_; 
lean_dec(v_fst_5817_);
lean_dec(v_fst_5816_);
lean_dec(v_fst_5815_);
lean_dec(v_fst_5814_);
lean_dec_ref(v_dataF_5809_);
lean_dec_ref(v___y_5794_);
lean_dec_ref(v___y_5793_);
lean_dec_ref(v___y_5792_);
lean_dec_ref(v_s5_5776_);
lean_dec_ref(v_r_5765_);
v___x_5820_ = 0;
return v___x_5820_;
}
else
{
uint8_t v_orderOk_5821_; 
v_orderOk_5821_ = lean_ctor_get_uint8(v_s5_5776_, sizeof(void*)*13);
if (v_orderOk_5821_ == 0)
{
lean_dec_ref_known(v___x_5819_, 1);
lean_dec(v_fst_5817_);
lean_dec(v_fst_5816_);
lean_dec(v_fst_5815_);
lean_dec(v_fst_5814_);
lean_dec_ref(v_dataF_5809_);
lean_dec_ref(v___y_5794_);
lean_dec_ref(v___y_5793_);
lean_dec_ref(v___y_5792_);
lean_dec_ref(v_s5_5776_);
lean_dec_ref(v_r_5765_);
return v_orderOk_5821_;
}
else
{
lean_object* v_val_5822_; lean_object* v_convLo_5823_; uint8_t v___x_5824_; 
v_val_5822_ = lean_ctor_get(v___x_5819_, 0);
lean_inc(v_val_5822_);
lean_dec_ref_known(v___x_5819_, 1);
v_convLo_5823_ = lean_ctor_get(v_s5_5776_, 10);
lean_inc(v_convLo_5823_);
v___x_5824_ = lean_int_dec_lt(v___x_5805_, v_convLo_5823_);
lean_dec(v_convLo_5823_);
if (v___x_5824_ == 0)
{
lean_dec(v_val_5822_);
lean_dec(v_fst_5817_);
lean_dec(v_fst_5816_);
lean_dec(v_fst_5815_);
lean_dec(v_fst_5814_);
lean_dec_ref(v_dataF_5809_);
lean_dec_ref(v___y_5794_);
lean_dec_ref(v___y_5793_);
lean_dec_ref(v___y_5792_);
lean_dec_ref(v_s5_5776_);
lean_dec_ref(v_r_5765_);
return v___x_5824_;
}
else
{
uint8_t v___x_5825_; 
v___x_5825_ = l_G2Num_CertSJ3Y_signsOkS(v_r_5765_, v_dataF_5809_);
lean_dec_ref(v_dataF_5809_);
if (v___x_5825_ == 0)
{
lean_dec(v_val_5822_);
lean_dec(v_fst_5817_);
lean_dec(v_fst_5816_);
lean_dec(v_fst_5815_);
lean_dec(v_fst_5814_);
lean_dec_ref(v___y_5794_);
lean_dec_ref(v___y_5793_);
lean_dec_ref(v___y_5792_);
lean_dec_ref(v_s5_5776_);
lean_dec_ref(v_r_5765_);
return v___x_5825_;
}
else
{
uint8_t v___x_5826_; 
v___x_5826_ = lean_int_dec_lt(v___x_5805_, v_fst_5815_);
lean_dec(v_fst_5815_);
if (v___x_5826_ == 0)
{
lean_dec(v_val_5822_);
lean_dec(v_fst_5817_);
lean_dec(v_fst_5816_);
lean_dec(v_fst_5814_);
lean_dec_ref(v___y_5794_);
lean_dec_ref(v___y_5793_);
lean_dec_ref(v___y_5792_);
lean_dec_ref(v_s5_5776_);
lean_dec_ref(v_r_5765_);
return v___x_5826_;
}
else
{
uint8_t v___x_5827_; 
v___x_5827_ = lean_int_dec_lt(v___x_5805_, v_fst_5814_);
lean_dec(v_fst_5814_);
if (v___x_5827_ == 0)
{
lean_dec(v_val_5822_);
lean_dec(v_fst_5817_);
lean_dec(v_fst_5816_);
lean_dec_ref(v___y_5794_);
lean_dec_ref(v___y_5793_);
lean_dec_ref(v___y_5792_);
lean_dec_ref(v_s5_5776_);
lean_dec_ref(v_r_5765_);
return v___x_5827_;
}
else
{
uint8_t v___x_5828_; 
v___x_5828_ = lean_int_dec_lt(v___x_5805_, v_fst_5816_);
lean_dec(v_fst_5816_);
if (v___x_5828_ == 0)
{
lean_dec(v_val_5822_);
lean_dec(v_fst_5817_);
lean_dec_ref(v___y_5794_);
lean_dec_ref(v___y_5793_);
lean_dec_ref(v___y_5792_);
lean_dec_ref(v_s5_5776_);
lean_dec_ref(v_r_5765_);
return v___x_5828_;
}
else
{
uint8_t v___x_5829_; 
v___x_5829_ = lean_nat_dec_eq(v_fst_5817_, v___x_5804_);
if (v___x_5829_ == 0)
{
uint8_t v___x_5830_; 
v___x_5830_ = lean_unbox(v_val_5822_);
if (v___x_5830_ == 0)
{
uint8_t v___x_5831_; 
lean_dec(v_fst_5817_);
lean_dec_ref(v___y_5794_);
lean_dec_ref(v___y_5793_);
lean_dec_ref(v___y_5792_);
lean_dec_ref(v_s5_5776_);
lean_dec_ref(v_r_5765_);
v___x_5831_ = lean_unbox(v_val_5822_);
lean_dec(v_val_5822_);
return v___x_5831_;
}
else
{
lean_dec(v_val_5822_);
v___y_5778_ = v___y_5792_;
v___y_5779_ = v___y_5793_;
v___y_5780_ = v___x_5804_;
v___y_5781_ = v_fst_5817_;
v___y_5782_ = v___y_5794_;
goto v___jp_5777_;
}
}
else
{
lean_dec(v_val_5822_);
v___y_5778_ = v___y_5792_;
v___y_5779_ = v___y_5793_;
v___y_5780_ = v___x_5804_;
v___y_5781_ = v_fst_5817_;
v___y_5782_ = v___y_5794_;
goto v___jp_5777_;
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
v___jp_5832_:
{
if (v___y_5833_ == 0)
{
lean_dec_ref(v_s5_5776_);
lean_dec_ref(v_tc_5774_);
lean_dec_ref(v_g_5772_);
lean_dec_ref(v_f_5767_);
lean_dec_ref(v_r_5765_);
return v___y_5833_;
}
else
{
lean_object* v_a_5834_; uint8_t v___x_5835_; 
lean_inc_ref(v_s5_5776_);
lean_inc_ref(v_f_5767_);
lean_inc_ref(v_r_5765_);
v_a_5834_ = l_G2Num_CertSJ3Y_anglesS(v_r_5765_, v_f_5767_, v_g_5772_, v_s5_5776_);
lean_dec_ref(v_g_5772_);
v___x_5835_ = l_G2Num_CertSJ3Y_angleOkR(v_a_5834_);
if (v___x_5835_ == 0)
{
lean_dec_ref(v_a_5834_);
lean_dec_ref(v_s5_5776_);
lean_dec_ref(v_tc_5774_);
lean_dec_ref(v_f_5767_);
lean_dec_ref(v_r_5765_);
return v___x_5835_;
}
else
{
lean_object* v_b_5836_; lean_object* v___x_5837_; 
lean_inc_ref_n(v_r_5765_, 2);
v_b_5836_ = l_G2Num_CertSJ3Y_boundS(v_r_5765_);
lean_inc_ref(v_b_5836_);
v___x_5837_ = l_G2Num_CertSJ3Y_iterS(v_r_5765_, v_a_5834_, v_b_5836_);
if (lean_obj_tag(v___x_5837_) == 0)
{
uint8_t v___x_5838_; 
lean_dec_ref(v_b_5836_);
lean_dec_ref(v_a_5834_);
lean_dec_ref(v_s5_5776_);
lean_dec_ref(v_tc_5774_);
lean_dec_ref(v_f_5767_);
lean_dec_ref(v_r_5765_);
v___x_5838_ = 0;
return v___x_5838_;
}
else
{
lean_object* v_val_5839_; lean_object* v___x_5840_; 
v_val_5839_ = lean_ctor_get(v___x_5837_, 0);
lean_inc_n(v_val_5839_, 2);
lean_dec_ref_known(v___x_5837_, 1);
lean_inc_ref(v_r_5765_);
v___x_5840_ = l_G2Num_CertSJ3Y_data0S(v_r_5765_, v_f_5767_, v_a_5834_, v_b_5836_, v_val_5839_);
lean_dec_ref(v_f_5767_);
if (lean_obj_tag(v___x_5840_) == 0)
{
uint8_t v___x_5841_; 
lean_dec(v_val_5839_);
lean_dec_ref(v_b_5836_);
lean_dec_ref(v_a_5834_);
lean_dec_ref(v_s5_5776_);
lean_dec_ref(v_tc_5774_);
lean_dec_ref(v_r_5765_);
v___x_5841_ = 0;
return v___x_5841_;
}
else
{
lean_object* v_val_5842_; lean_object* v_t_5843_; uint8_t v___x_5844_; 
v_val_5842_ = lean_ctor_get(v___x_5840_, 0);
lean_inc(v_val_5842_);
lean_dec_ref_known(v___x_5840_, 1);
lean_inc_ref(v_s5_5776_);
lean_inc_ref(v_r_5765_);
v_t_5843_ = l_G2Num_CertSJ3Y_classTruncS(v_r_5765_, v_tc_5774_, v_s5_5776_, v_a_5834_, v_b_5836_, v_val_5839_, v_val_5842_);
v___x_5844_ = l_G2Num_CertSJ3Y_truncClassOkR(v_a_5834_, v_t_5843_);
if (v___x_5844_ == 0)
{
v___y_5792_ = v_val_5839_;
v___y_5793_ = v_a_5834_;
v___y_5794_ = v_t_5843_;
v___y_5795_ = v_val_5842_;
v___y_5796_ = v___x_5844_;
goto v___jp_5791_;
}
else
{
uint8_t v___x_5845_; 
v___x_5845_ = l_G2Num_CertSJ3Y_vertNormOkR(v_t_5843_);
v___y_5792_ = v_val_5839_;
v___y_5793_ = v_a_5834_;
v___y_5794_ = v_t_5843_;
v___y_5795_ = v_val_5842_;
v___y_5796_ = v___x_5845_;
goto v___jp_5791_;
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
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_verdictOf___boxed(lean_object* v_iv_5848_){
_start:
{
uint8_t v_res_5849_; lean_object* v_r_5850_; 
v_res_5849_ = l_G2Num_CertSJ3Y_verdictOf(v_iv_5848_);
v_r_5850_ = lean_box(v_res_5849_);
return v_r_5850_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_G2Num_PilotSmallJ3c(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_G2SJ_Stage3y(uint8_t builtin) {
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
res = initialize_G2Num_PilotSmallJ3c(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_G2Num_CertSJ3Y_sq2C = _init_l_G2Num_CertSJ3Y_sq2C();
lean_mark_persistent(l_G2Num_CertSJ3Y_sq2C);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
