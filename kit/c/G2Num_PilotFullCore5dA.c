// Lean compiler output
// Module: G2Num.PilotFullCore5dA
// Imports: public import Init public meta import Init public import G2Num.PilotFullCore5c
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_G2Num_PilotF5c_instInhabitedVT_default;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_vdot(lean_object*, lean_object*, lean_object*);
extern lean_object* l_G2Num_PilotF5c_instInhabitedTM_default;
lean_object* l_G2Num_PilotF5c_TM_invsqrt(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_vtmv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_TM_inv(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_TM_mul(lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_TM_midTM(lean_object*);
lean_object* l_G2Num_PilotF5c_vsmul(lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_VT_sub(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_normUpQ(lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
extern lean_object* l_G2Num_PilotF5c_SQ;
lean_object* lean_int_ediv(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
extern lean_object* l_Int_instInhabited;
lean_object* l_G2Num_PilotF5c_TM_lower(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_SI_sqrt(lean_object*);
extern lean_object* l_G2Num_PilotF5c_instInhabitedSI_default;
lean_object* l_G2Num_PilotF5c_SI_div(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_TM_sub(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_TM_upper(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_G2Num_StripS_buildStruct(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_statesOf(lean_object*);
lean_object* l_G2Num_PilotF5c_structOf(lean_object*);
lean_object* l_G2Num_StripS3_buildStruct3(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_statesOf3(lean_object*);
lean_object* l_G2Num_PilotF5c_structOf3(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
extern lean_object* l_G2Num_PilotF5c_SI_one;
lean_object* lean_int_sub(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_List_range_x27TR_go(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_G2Num_PilotF5c_SI_BIG;
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_SI_mul(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_TM_addball(lean_object*, lean_object*);
lean_object* l_Array_range(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t l_G2Num_PilotF5c_TM_rangePos(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_unpackI(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_Cfg_AE(lean_object*);
lean_object* l_G2Num_PilotF5c_besselTab(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_SI_ofInt(lean_object*);
lean_object* l_G2Num_PilotF5c_TM_ofSI(lean_object*);
lean_object* l_G2Num_PilotF5c_Cfg_LV(lean_object*);
lean_object* l_G2Num_PilotF5c_mkCtx(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5c_checkInterval_spec__1(lean_object*, size_t, size_t, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_Cfg_AEX(lean_object*);
lean_object* l_G2Num_PilotF5c_buildPT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_G2Num_PilotF5c_buildBL(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_G2Num_PilotF5c_IVec_zero(lean_object*);
lean_object* l_G2Num_PilotF5c_vrange(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_IVec_absMax(lean_object*);
lean_object* l_G2Num_PilotF5c_beta(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_G2Num_PilotF5c_TM_mid(lean_object*);
extern lean_object* l_G2Num_PilotF5c_SQP;
lean_object* l_G2Num_PilotF5c_TM_add(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_TM_smulN(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_lam5Frob(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_truncConsts(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_SI_mag(lean_object*);
lean_object* l_G2Num_PilotF5c_expPt(lean_object*);
lean_object* l_G2Num_PilotF5c_mkCT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_J0Q5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_hQ5(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_pairsSI5_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_pairsSI5_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_pairsSI5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_pairsSI5___boxed(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_B0of5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_B0of5___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_BIof5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_BIof5___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__0;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_ksOf5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_ksOf5___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_tcOf5(lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0;
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__0(uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_setupOk5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_setupOk5___boxed(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_splitOf(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1___closed__0;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__2___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_G2Num_PilotF5d_r0Of___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_PilotF5d_r0Of___closed__0;
static lean_once_cell_t l_G2Num_PilotF5d_r0Of___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l_G2Num_PilotF5d_r0Of___closed__1;
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_r0Of(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_rkOf(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_rkOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_r1Of(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frSvF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frSvF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frNumF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frNumF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frDenF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frDenF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frRhoF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frRhoF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frRkF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frRkF___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_PilotF5d_frameOk5_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_PilotF5d_frameOk5_spec__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_G2Num_PilotF5d_frameOk5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_PilotF5d_frameOk5___closed__0;
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_frameOk5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frameOk5___boxed(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_sepf5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_sepf5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_gapBody_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_gapBody_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_gapBody(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_gapBody___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__4___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_r2Of(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_denloF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_denloF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_sqdF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_sqdF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_rrF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_rrF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_gapF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_gapF___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_PilotF5d_disjoint5_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_PilotF5d_disjoint5_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_PilotF5d_disjoint5_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_PilotF5d_disjoint5_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_disjoint5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_disjoint5___boxed(lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_PilotF5d_gapsOk5_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_PilotF5d_gapsOk5_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_PilotF5d_gapsOk5_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_PilotF5d_gapsOk5_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_gapsOk5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_gapsOk5___boxed(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_lamTBody(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_lamTBody___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r3Of_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r3Of_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_r3Of(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_lamTF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_lamTF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_rloF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_rloF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_lloF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_lloF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_lhiF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_lhiF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_convLo5(lean_object*);
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_truncOk5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_truncOk5___boxed(lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_PilotF5d_schurOk15_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_PilotF5d_schurOk15_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_schurOk15(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_schurOk15___boxed(lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_PilotF5d_schurOk25_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_PilotF5d_schurOk25_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_schurOk25(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_schurOk25___boxed(lean_object*);
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_orderOk5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_orderOk5___boxed(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thDKBody(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thDKBody___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_schurBody(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_schurBody___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thTrBody(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thTrBody___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__7(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__8(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__0;
static lean_once_cell_t l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__1;
static lean_once_cell_t l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__2;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__6(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_G2Num_PilotF5d_r4Of___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_PilotF5d_r4Of___closed__0;
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_r4Of(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_nrm2F(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_nrm2F___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_vlnF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_vlnF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_bvF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_bvF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thDKF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thDKF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_schurF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_schurF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thTrF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thTrF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thetaF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thetaF___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_angleOk5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_angleOk5___boxed(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_s1ef5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_s1ef5___boxed(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thBDK5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thBDK5___boxed(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_schurB5(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_bB5_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_bB5_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_bB5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thBtr5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_r215(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_r51__45(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_r51__35(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_00x22__45(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_00x22__35(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_J0Q5(lean_object* v_iv_1_){
_start:
{
lean_object* v_j0Num_2_; lean_object* v_j0Exp_3_; lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; 
v_j0Num_2_ = lean_ctor_get(v_iv_1_, 3);
lean_inc(v_j0Num_2_);
v_j0Exp_3_ = lean_ctor_get(v_iv_1_, 4);
lean_inc(v_j0Exp_3_);
lean_dec_ref(v_iv_1_);
v___x_4_ = lean_nat_to_int(v_j0Num_2_);
v___x_5_ = lean_unsigned_to_nat(2u);
v___x_6_ = lean_unsigned_to_nat(512u);
v___x_7_ = lean_nat_sub(v___x_6_, v_j0Exp_3_);
lean_dec(v_j0Exp_3_);
v___x_8_ = lean_nat_pow(v___x_5_, v___x_7_);
lean_dec(v___x_7_);
v___x_9_ = lean_nat_to_int(v___x_8_);
v___x_10_ = lean_int_mul(v___x_4_, v___x_9_);
lean_dec(v___x_9_);
lean_dec(v___x_4_);
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_hQ5(lean_object* v_iv_11_){
_start:
{
lean_object* v_hNum_12_; lean_object* v_hExp_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; 
v_hNum_12_ = lean_ctor_get(v_iv_11_, 5);
lean_inc(v_hNum_12_);
v_hExp_13_ = lean_ctor_get(v_iv_11_, 6);
lean_inc(v_hExp_13_);
lean_dec_ref(v_iv_11_);
v___x_14_ = lean_nat_to_int(v_hNum_12_);
v___x_15_ = lean_unsigned_to_nat(2u);
v___x_16_ = lean_unsigned_to_nat(512u);
v___x_17_ = lean_nat_sub(v___x_16_, v_hExp_13_);
lean_dec(v_hExp_13_);
v___x_18_ = lean_nat_pow(v___x_15_, v___x_17_);
lean_dec(v___x_17_);
v___x_19_ = lean_nat_to_int(v___x_18_);
v___x_20_ = lean_int_mul(v___x_14_, v___x_19_);
lean_dec(v___x_19_);
lean_dec(v___x_14_);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_pairsSI5_spec__0(lean_object* v_a_21_, size_t v_sz_22_, size_t v_i_23_, lean_object* v_bs_24_){
_start:
{
uint8_t v___x_25_; 
v___x_25_ = lean_usize_dec_lt(v_i_23_, v_sz_22_);
if (v___x_25_ == 0)
{
return v_bs_24_;
}
else
{
lean_object* v___x_26_; lean_object* v_v_27_; lean_object* v___x_28_; lean_object* v_bs_x27_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; size_t v___x_37_; size_t v___x_38_; lean_object* v___x_39_; 
v___x_26_ = l_Int_instInhabited;
v_v_27_ = lean_array_uget(v_bs_24_, v_i_23_);
v___x_28_ = lean_unsigned_to_nat(0u);
v_bs_x27_29_ = lean_array_uset(v_bs_24_, v_i_23_, v___x_28_);
v___x_30_ = lean_unsigned_to_nat(2u);
v___x_31_ = lean_nat_mul(v___x_30_, v_v_27_);
lean_dec(v_v_27_);
v___x_32_ = lean_array_get_borrowed(v___x_26_, v_a_21_, v___x_31_);
v___x_33_ = lean_unsigned_to_nat(1u);
v___x_34_ = lean_nat_add(v___x_31_, v___x_33_);
lean_dec(v___x_31_);
v___x_35_ = lean_array_get_borrowed(v___x_26_, v_a_21_, v___x_34_);
lean_dec(v___x_34_);
lean_inc(v___x_35_);
lean_inc(v___x_32_);
v___x_36_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_36_, 0, v___x_32_);
lean_ctor_set(v___x_36_, 1, v___x_35_);
v___x_37_ = ((size_t)1ULL);
v___x_38_ = lean_usize_add(v_i_23_, v___x_37_);
v___x_39_ = lean_array_uset(v_bs_x27_29_, v_i_23_, v___x_36_);
v_i_23_ = v___x_38_;
v_bs_24_ = v___x_39_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_pairsSI5_spec__0___boxed(lean_object* v_a_41_, lean_object* v_sz_42_, lean_object* v_i_43_, lean_object* v_bs_44_){
_start:
{
size_t v_sz_boxed_45_; size_t v_i_boxed_46_; lean_object* v_res_47_; 
v_sz_boxed_45_ = lean_unbox_usize(v_sz_42_);
lean_dec(v_sz_42_);
v_i_boxed_46_ = lean_unbox_usize(v_i_43_);
lean_dec(v_i_43_);
v_res_47_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_pairsSI5_spec__0(v_a_41_, v_sz_boxed_45_, v_i_boxed_46_, v_bs_44_);
lean_dec_ref(v_a_41_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_pairsSI5(lean_object* v_d_48_){
_start:
{
lean_object* v_a_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; size_t v_sz_54_; size_t v___x_55_; lean_object* v___x_56_; 
v_a_49_ = l_G2Num_PilotF5c_unpackI(v_d_48_);
v___x_50_ = lean_array_get_size(v_a_49_);
v___x_51_ = lean_unsigned_to_nat(1u);
v___x_52_ = lean_nat_shiftr(v___x_50_, v___x_51_);
v___x_53_ = l_Array_range(v___x_52_);
v_sz_54_ = lean_array_size(v___x_53_);
v___x_55_ = ((size_t)0ULL);
v___x_56_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_pairsSI5_spec__0(v_a_49_, v_sz_54_, v___x_55_, v___x_53_);
lean_dec_ref(v_a_49_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_pairsSI5___boxed(lean_object* v_d_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_G2Num_PilotF5d_pairsSI5(v_d_57_);
lean_dec_ref(v_d_57_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_B0of5(lean_object* v_iv_59_, lean_object* v_cf_60_){
_start:
{
lean_object* v_model_61_; lean_object* v_iMid_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; 
v_model_61_ = lean_ctor_get(v_iv_59_, 1);
lean_inc(v_model_61_);
v_iMid_62_ = lean_ctor_get(v_iv_59_, 14);
lean_inc_ref(v_iMid_62_);
v___x_63_ = l_G2Num_PilotF5d_J0Q5(v_iv_59_);
v___x_64_ = l_G2Num_PilotF5d_pairsSI5(v_iMid_62_);
lean_dec_ref(v_iMid_62_);
v___x_65_ = l_G2Num_PilotF5c_Cfg_LV(v_cf_60_);
lean_inc(v___x_63_);
v___x_66_ = l_G2Num_PilotF5c_besselTab(v_model_61_, v___x_63_, v___x_63_, v___x_64_, v___x_64_, v___x_65_);
lean_dec(v___x_65_);
lean_dec_ref(v___x_64_);
lean_dec(v_model_61_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_B0of5___boxed(lean_object* v_iv_67_, lean_object* v_cf_68_){
_start:
{
lean_object* v_res_69_; 
v_res_69_ = l_G2Num_PilotF5d_B0of5(v_iv_67_, v_cf_68_);
lean_dec_ref(v_cf_68_);
return v_res_69_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_BIof5(lean_object* v_iv_70_, lean_object* v_cf_71_){
_start:
{
lean_object* v_model_72_; lean_object* v_iLo_73_; lean_object* v_iHi_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v_model_72_ = lean_ctor_get(v_iv_70_, 1);
lean_inc(v_model_72_);
v_iLo_73_ = lean_ctor_get(v_iv_70_, 12);
lean_inc_ref(v_iLo_73_);
v_iHi_74_ = lean_ctor_get(v_iv_70_, 13);
lean_inc_ref(v_iHi_74_);
lean_inc_ref(v_iv_70_);
v___x_75_ = l_G2Num_PilotF5d_J0Q5(v_iv_70_);
v___x_76_ = l_G2Num_PilotF5d_hQ5(v_iv_70_);
v___x_77_ = lean_int_sub(v___x_75_, v___x_76_);
v___x_78_ = lean_int_add(v___x_75_, v___x_76_);
lean_dec(v___x_76_);
lean_dec(v___x_75_);
v___x_79_ = l_G2Num_PilotF5d_pairsSI5(v_iLo_73_);
lean_dec_ref(v_iLo_73_);
v___x_80_ = l_G2Num_PilotF5d_pairsSI5(v_iHi_74_);
lean_dec_ref(v_iHi_74_);
v___x_81_ = l_G2Num_PilotF5c_Cfg_AE(v_cf_71_);
v___x_82_ = l_G2Num_PilotF5c_besselTab(v_model_72_, v___x_77_, v___x_78_, v___x_79_, v___x_80_, v___x_81_);
lean_dec(v___x_81_);
lean_dec_ref(v___x_80_);
lean_dec_ref(v___x_79_);
lean_dec(v_model_72_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_BIof5___boxed(lean_object* v_iv_83_, lean_object* v_cf_84_){
_start:
{
lean_object* v_res_85_; 
v_res_85_ = l_G2Num_PilotF5d_BIof5(v_iv_83_, v_cf_84_);
lean_dec_ref(v_cf_84_);
return v_res_85_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_86_ = lean_unsigned_to_nat(2u);
v___x_87_ = lean_nat_to_int(v___x_86_);
return v___x_87_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_88_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__0);
v___x_89_ = l_G2Num_PilotF5c_SI_ofInt(v___x_88_);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0(lean_object* v_iv_90_, size_t v_sz_91_, size_t v_i_92_, lean_object* v_bs_93_){
_start:
{
uint8_t v___x_94_; 
v___x_94_ = lean_usize_dec_lt(v_i_92_, v_sz_91_);
if (v___x_94_ == 0)
{
lean_dec_ref(v_iv_90_);
return v_bs_93_;
}
else
{
lean_object* v_model_95_; lean_object* v_iHi_96_; lean_object* v_v_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v_bs_x27_100_; lean_object* v___y_102_; lean_object* v___x_107_; uint8_t v___x_108_; 
v_model_95_ = lean_ctor_get(v_iv_90_, 1);
v_iHi_96_ = lean_ctor_get(v_iv_90_, 13);
v_v_97_ = lean_array_uget(v_bs_93_, v_i_92_);
v___x_98_ = l_G2Num_PilotF5c_instInhabitedSI_default;
v___x_99_ = lean_unsigned_to_nat(0u);
v_bs_x27_100_ = lean_array_uset(v_bs_93_, v_i_92_, v___x_99_);
v___x_107_ = lean_unsigned_to_nat(3u);
v___x_108_ = lean_nat_dec_eq(v_model_95_, v___x_107_);
if (v___x_108_ == 0)
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_109_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__1);
v___x_110_ = l_G2Num_PilotF5d_pairsSI5(v_iHi_96_);
v___x_111_ = lean_unsigned_to_nat(1u);
v___x_112_ = lean_nat_add(v_v_97_, v___x_111_);
lean_dec(v_v_97_);
v___x_113_ = lean_array_get(v___x_98_, v___x_110_, v___x_112_);
lean_dec(v___x_112_);
lean_dec_ref(v___x_110_);
v___x_114_ = l_G2Num_PilotF5c_SI_mul(v___x_109_, v___x_113_);
lean_inc_ref_n(v_iv_90_, 2);
v___x_115_ = l_G2Num_PilotF5d_J0Q5(v_iv_90_);
v___x_116_ = l_G2Num_PilotF5d_hQ5(v_iv_90_);
v___x_117_ = lean_int_add(v___x_115_, v___x_116_);
lean_dec(v___x_116_);
lean_dec(v___x_115_);
lean_inc(v___x_117_);
v___x_118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_118_, 0, v___x_117_);
lean_ctor_set(v___x_118_, 1, v___x_117_);
v___x_119_ = l_G2Num_PilotF5c_SI_div(v___x_114_, v___x_118_);
v___y_102_ = v___x_119_;
goto v___jp_101_;
}
else
{
lean_object* v___x_120_; lean_object* v___x_121_; 
v___x_120_ = l_G2Num_PilotF5d_pairsSI5(v_iHi_96_);
v___x_121_ = lean_array_get(v___x_98_, v___x_120_, v_v_97_);
lean_dec(v_v_97_);
lean_dec_ref(v___x_120_);
v___y_102_ = v___x_121_;
goto v___jp_101_;
}
v___jp_101_:
{
size_t v___x_103_; size_t v___x_104_; lean_object* v___x_105_; 
v___x_103_ = ((size_t)1ULL);
v___x_104_ = lean_usize_add(v_i_92_, v___x_103_);
v___x_105_ = lean_array_uset(v_bs_x27_100_, v_i_92_, v___y_102_);
v_i_92_ = v___x_104_;
v_bs_93_ = v___x_105_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___boxed(lean_object* v_iv_122_, lean_object* v_sz_123_, lean_object* v_i_124_, lean_object* v_bs_125_){
_start:
{
size_t v_sz_boxed_126_; size_t v_i_boxed_127_; lean_object* v_res_128_; 
v_sz_boxed_126_ = lean_unbox_usize(v_sz_123_);
lean_dec(v_sz_123_);
v_i_boxed_127_ = lean_unbox_usize(v_i_124_);
lean_dec(v_i_124_);
v_res_128_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0(v_iv_122_, v_sz_boxed_126_, v_i_boxed_127_, v_bs_125_);
return v_res_128_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0(lean_object* v_iv_129_, size_t v_sz_130_, size_t v_i_131_, lean_object* v_bs_132_){
_start:
{
uint8_t v___x_133_; 
v___x_133_ = lean_usize_dec_lt(v_i_131_, v_sz_130_);
if (v___x_133_ == 0)
{
lean_dec_ref(v_iv_129_);
return v_bs_132_;
}
else
{
lean_object* v_model_134_; lean_object* v_iHi_135_; lean_object* v_v_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v_bs_x27_139_; lean_object* v___y_141_; lean_object* v___x_146_; uint8_t v___x_147_; 
v_model_134_ = lean_ctor_get(v_iv_129_, 1);
v_iHi_135_ = lean_ctor_get(v_iv_129_, 13);
v_v_136_ = lean_array_uget(v_bs_132_, v_i_131_);
v___x_137_ = l_G2Num_PilotF5c_instInhabitedSI_default;
v___x_138_ = lean_unsigned_to_nat(0u);
v_bs_x27_139_ = lean_array_uset(v_bs_132_, v_i_131_, v___x_138_);
v___x_146_ = lean_unsigned_to_nat(3u);
v___x_147_ = lean_nat_dec_eq(v_model_134_, v___x_146_);
if (v___x_147_ == 0)
{
lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_148_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__1);
v___x_149_ = l_G2Num_PilotF5d_pairsSI5(v_iHi_135_);
v___x_150_ = lean_unsigned_to_nat(1u);
v___x_151_ = lean_nat_add(v_v_136_, v___x_150_);
lean_dec(v_v_136_);
v___x_152_ = lean_array_get(v___x_137_, v___x_149_, v___x_151_);
lean_dec(v___x_151_);
lean_dec_ref(v___x_149_);
v___x_153_ = l_G2Num_PilotF5c_SI_mul(v___x_148_, v___x_152_);
lean_inc_ref_n(v_iv_129_, 2);
v___x_154_ = l_G2Num_PilotF5d_J0Q5(v_iv_129_);
v___x_155_ = l_G2Num_PilotF5d_hQ5(v_iv_129_);
v___x_156_ = lean_int_add(v___x_154_, v___x_155_);
lean_dec(v___x_155_);
lean_dec(v___x_154_);
lean_inc(v___x_156_);
v___x_157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_157_, 0, v___x_156_);
lean_ctor_set(v___x_157_, 1, v___x_156_);
v___x_158_ = l_G2Num_PilotF5c_SI_div(v___x_153_, v___x_157_);
v___y_141_ = v___x_158_;
goto v___jp_140_;
}
else
{
lean_object* v___x_159_; lean_object* v___x_160_; 
v___x_159_ = l_G2Num_PilotF5d_pairsSI5(v_iHi_135_);
v___x_160_ = lean_array_get(v___x_137_, v___x_159_, v_v_136_);
lean_dec(v_v_136_);
lean_dec_ref(v___x_159_);
v___y_141_ = v___x_160_;
goto v___jp_140_;
}
v___jp_140_:
{
size_t v___x_142_; size_t v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_142_ = ((size_t)1ULL);
v___x_143_ = lean_usize_add(v_i_131_, v___x_142_);
v___x_144_ = lean_array_uset(v_bs_x27_139_, v_i_131_, v___y_141_);
v___x_145_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0(v_iv_129_, v_sz_130_, v___x_143_, v___x_144_);
return v___x_145_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0___boxed(lean_object* v_iv_161_, lean_object* v_sz_162_, lean_object* v_i_163_, lean_object* v_bs_164_){
_start:
{
size_t v_sz_boxed_165_; size_t v_i_boxed_166_; lean_object* v_res_167_; 
v_sz_boxed_165_ = lean_unbox_usize(v_sz_162_);
lean_dec(v_sz_162_);
v_i_boxed_166_ = lean_unbox_usize(v_i_163_);
lean_dec(v_i_163_);
v_res_167_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0(v_iv_161_, v_sz_boxed_165_, v_i_boxed_166_, v_bs_164_);
return v_res_167_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_ksOf5(lean_object* v_iv_168_, lean_object* v_cf_169_){
_start:
{
lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; size_t v_sz_174_; size_t v___x_175_; lean_object* v___x_176_; 
v___x_170_ = l_G2Num_PilotF5c_Cfg_AEX(v_cf_169_);
v___x_171_ = lean_unsigned_to_nat(1u);
v___x_172_ = lean_nat_add(v___x_170_, v___x_171_);
lean_dec(v___x_170_);
v___x_173_ = l_Array_range(v___x_172_);
v_sz_174_ = lean_array_size(v___x_173_);
v___x_175_ = ((size_t)0ULL);
v___x_176_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0(v_iv_168_, v_sz_174_, v___x_175_, v___x_173_);
return v___x_176_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_ksOf5___boxed(lean_object* v_iv_177_, lean_object* v_cf_178_){
_start:
{
lean_object* v_res_179_; 
v_res_179_ = l_G2Num_PilotF5d_ksOf5(v_iv_177_, v_cf_178_);
lean_dec_ref(v_cf_178_);
return v_res_179_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_tcOf5(lean_object* v_iv_180_, lean_object* v_cf_181_){
_start:
{
lean_object* v_model_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; 
v_model_182_ = lean_ctor_get(v_iv_180_, 1);
lean_inc(v_model_182_);
lean_inc_ref_n(v_iv_180_, 3);
v___x_183_ = l_G2Num_PilotF5d_ksOf5(v_iv_180_, v_cf_181_);
v___x_184_ = l_G2Num_PilotF5d_BIof5(v_iv_180_, v_cf_181_);
v___x_185_ = l_G2Num_PilotF5d_J0Q5(v_iv_180_);
v___x_186_ = l_G2Num_PilotF5d_hQ5(v_iv_180_);
v___x_187_ = lean_int_add(v___x_185_, v___x_186_);
lean_inc(v___x_187_);
v___x_188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_188_, 0, v___x_187_);
lean_ctor_set(v___x_188_, 1, v___x_187_);
v___x_189_ = lean_int_sub(v___x_185_, v___x_186_);
lean_dec(v___x_186_);
lean_dec(v___x_185_);
lean_inc(v___x_189_);
v___x_190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_190_, 0, v___x_189_);
lean_ctor_set(v___x_190_, 1, v___x_189_);
v___x_191_ = l_G2Num_PilotF5c_truncConsts(v_model_182_, v_cf_181_, v___x_183_, v___x_184_, v___x_188_, v___x_190_);
lean_dec_ref(v___x_184_);
lean_dec(v_model_182_);
return v___x_191_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0(void){
_start:
{
lean_object* v___x_192_; lean_object* v___x_193_; 
v___x_192_ = lean_unsigned_to_nat(0u);
v___x_193_ = lean_nat_to_int(v___x_192_);
return v___x_193_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1(lean_object* v_as_194_, size_t v_i_195_, size_t v_stop_196_){
_start:
{
uint8_t v___x_197_; 
v___x_197_ = lean_usize_dec_eq(v_i_195_, v_stop_196_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; lean_object* v_lo_199_; lean_object* v___x_200_; uint8_t v___x_201_; 
v___x_198_ = lean_array_uget_borrowed(v_as_194_, v_i_195_);
v_lo_199_ = lean_ctor_get(v___x_198_, 0);
v___x_200_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0);
v___x_201_ = lean_int_dec_lt(v___x_200_, v_lo_199_);
if (v___x_201_ == 0)
{
uint8_t v___x_202_; 
v___x_202_ = 1;
return v___x_202_;
}
else
{
size_t v___x_203_; size_t v___x_204_; 
v___x_203_ = ((size_t)1ULL);
v___x_204_ = lean_usize_add(v_i_195_, v___x_203_);
v_i_195_ = v___x_204_;
goto _start;
}
}
else
{
uint8_t v___x_206_; 
v___x_206_ = 0;
return v___x_206_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___boxed(lean_object* v_as_207_, lean_object* v_i_208_, lean_object* v_stop_209_){
_start:
{
size_t v_i_boxed_210_; size_t v_stop_boxed_211_; uint8_t v_res_212_; lean_object* v_r_213_; 
v_i_boxed_210_ = lean_unbox_usize(v_i_208_);
lean_dec(v_i_208_);
v_stop_boxed_211_ = lean_unbox_usize(v_stop_209_);
lean_dec(v_stop_209_);
v_res_212_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1(v_as_207_, v_i_boxed_210_, v_stop_boxed_211_);
lean_dec_ref(v_as_207_);
v_r_213_ = lean_box(v_res_212_);
return v_r_213_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__0(uint8_t v___y_214_, lean_object* v_as_215_, size_t v_i_216_, size_t v_stop_217_){
_start:
{
uint8_t v___x_222_; 
v___x_222_ = lean_usize_dec_eq(v_i_216_, v_stop_217_);
if (v___x_222_ == 0)
{
lean_object* v___x_223_; lean_object* v_lo_224_; lean_object* v___x_225_; uint8_t v___x_226_; 
v___x_223_ = lean_array_uget_borrowed(v_as_215_, v_i_216_);
v_lo_224_ = lean_ctor_get(v___x_223_, 0);
v___x_225_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0);
v___x_226_ = lean_int_dec_lt(v___x_225_, v_lo_224_);
if (v___x_226_ == 0)
{
if (v___y_214_ == 0)
{
goto v___jp_218_;
}
else
{
return v___y_214_;
}
}
else
{
goto v___jp_218_;
}
}
else
{
uint8_t v___x_227_; 
v___x_227_ = 0;
return v___x_227_;
}
v___jp_218_:
{
size_t v___x_219_; size_t v___x_220_; 
v___x_219_ = ((size_t)1ULL);
v___x_220_ = lean_usize_add(v_i_216_, v___x_219_);
v_i_216_ = v___x_220_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__0___boxed(lean_object* v___y_228_, lean_object* v_as_229_, lean_object* v_i_230_, lean_object* v_stop_231_){
_start:
{
uint8_t v___y_1040__boxed_232_; size_t v_i_boxed_233_; size_t v_stop_boxed_234_; uint8_t v_res_235_; lean_object* v_r_236_; 
v___y_1040__boxed_232_ = lean_unbox(v___y_228_);
v_i_boxed_233_ = lean_unbox_usize(v_i_230_);
lean_dec(v_i_230_);
v_stop_boxed_234_ = lean_unbox_usize(v_stop_231_);
lean_dec(v_stop_231_);
v_res_235_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__0(v___y_1040__boxed_232_, v_as_229_, v_i_boxed_233_, v_stop_boxed_234_);
lean_dec_ref(v_as_229_);
v_r_236_ = lean_box(v_res_235_);
return v_r_236_;
}
}
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_setupOk5(lean_object* v_iv_237_){
_start:
{
lean_object* v_model_244_; lean_object* v_iLo_245_; lean_object* v_iHi_246_; lean_object* v_iMid_247_; uint8_t v___y_249_; uint8_t v___y_259_; lean_object* v___x_278_; uint8_t v___x_279_; 
v_model_244_ = lean_ctor_get(v_iv_237_, 1);
v_iLo_245_ = lean_ctor_get(v_iv_237_, 12);
v_iHi_246_ = lean_ctor_get(v_iv_237_, 13);
v_iMid_247_ = lean_ctor_get(v_iv_237_, 14);
v___x_278_ = lean_unsigned_to_nat(3u);
v___x_279_ = lean_nat_dec_eq(v_model_244_, v___x_278_);
if (v___x_279_ == 0)
{
lean_object* v___x_280_; uint8_t v___x_281_; 
v___x_280_ = lean_unsigned_to_nat(4u);
v___x_281_ = lean_nat_dec_eq(v_model_244_, v___x_280_);
if (v___x_281_ == 0)
{
lean_dec_ref(v_iv_237_);
return v___x_281_;
}
else
{
goto v___jp_268_;
}
}
else
{
goto v___jp_268_;
}
v___jp_238_:
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; uint8_t v___x_243_; 
v___x_239_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0);
lean_inc_ref(v_iv_237_);
v___x_240_ = l_G2Num_PilotF5d_J0Q5(v_iv_237_);
v___x_241_ = l_G2Num_PilotF5d_hQ5(v_iv_237_);
v___x_242_ = lean_int_sub(v___x_240_, v___x_241_);
lean_dec(v___x_241_);
lean_dec(v___x_240_);
v___x_243_ = lean_int_dec_lt(v___x_239_, v___x_242_);
lean_dec(v___x_242_);
return v___x_243_;
}
v___jp_248_:
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; uint8_t v___x_253_; 
v___x_250_ = l_G2Num_PilotF5d_pairsSI5(v_iMid_247_);
v___x_251_ = lean_unsigned_to_nat(0u);
v___x_252_ = lean_array_get_size(v___x_250_);
v___x_253_ = lean_nat_dec_lt(v___x_251_, v___x_252_);
if (v___x_253_ == 0)
{
lean_dec_ref(v___x_250_);
goto v___jp_238_;
}
else
{
if (v___x_253_ == 0)
{
lean_dec_ref(v___x_250_);
goto v___jp_238_;
}
else
{
size_t v___x_254_; size_t v___x_255_; uint8_t v___x_256_; 
v___x_254_ = ((size_t)0ULL);
v___x_255_ = lean_usize_of_nat(v___x_252_);
v___x_256_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__0(v___y_249_, v___x_250_, v___x_254_, v___x_255_);
lean_dec_ref(v___x_250_);
if (v___x_256_ == 0)
{
goto v___jp_238_;
}
else
{
uint8_t v___x_257_; 
lean_dec_ref(v_iv_237_);
v___x_257_ = 0;
return v___x_257_;
}
}
}
}
v___jp_258_:
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; uint8_t v___x_263_; 
v___x_260_ = l_G2Num_PilotF5d_pairsSI5(v_iHi_246_);
v___x_261_ = lean_unsigned_to_nat(0u);
v___x_262_ = lean_array_get_size(v___x_260_);
v___x_263_ = lean_nat_dec_lt(v___x_261_, v___x_262_);
if (v___x_263_ == 0)
{
lean_dec_ref(v___x_260_);
v___y_249_ = v___y_259_;
goto v___jp_248_;
}
else
{
if (v___x_263_ == 0)
{
lean_dec_ref(v___x_260_);
v___y_249_ = v___y_259_;
goto v___jp_248_;
}
else
{
size_t v___x_264_; size_t v___x_265_; uint8_t v___x_266_; 
v___x_264_ = ((size_t)0ULL);
v___x_265_ = lean_usize_of_nat(v___x_262_);
v___x_266_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__0(v___y_259_, v___x_260_, v___x_264_, v___x_265_);
lean_dec_ref(v___x_260_);
if (v___x_266_ == 0)
{
v___y_249_ = v___x_263_;
goto v___jp_248_;
}
else
{
uint8_t v___x_267_; 
lean_dec_ref(v_iv_237_);
v___x_267_ = 0;
return v___x_267_;
}
}
}
}
v___jp_268_:
{
lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; uint8_t v___x_272_; 
v___x_269_ = l_G2Num_PilotF5d_pairsSI5(v_iLo_245_);
v___x_270_ = lean_unsigned_to_nat(0u);
v___x_271_ = lean_array_get_size(v___x_269_);
v___x_272_ = lean_nat_dec_lt(v___x_270_, v___x_271_);
if (v___x_272_ == 0)
{
uint8_t v___x_273_; 
lean_dec_ref(v___x_269_);
v___x_273_ = 1;
v___y_259_ = v___x_273_;
goto v___jp_258_;
}
else
{
if (v___x_272_ == 0)
{
lean_dec_ref(v___x_269_);
v___y_259_ = v___x_272_;
goto v___jp_258_;
}
else
{
size_t v___x_274_; size_t v___x_275_; uint8_t v___x_276_; 
v___x_274_ = ((size_t)0ULL);
v___x_275_ = lean_usize_of_nat(v___x_271_);
v___x_276_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1(v___x_269_, v___x_274_, v___x_275_);
lean_dec_ref(v___x_269_);
if (v___x_276_ == 0)
{
v___y_259_ = v___x_272_;
goto v___jp_258_;
}
else
{
uint8_t v___x_277_; 
lean_dec_ref(v_iv_237_);
v___x_277_ = 0;
return v___x_277_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_setupOk5___boxed(lean_object* v_iv_282_){
_start:
{
uint8_t v_res_283_; lean_object* v_r_284_; 
v_res_283_ = l_G2Num_PilotF5d_setupOk5(v_iv_282_);
v_r_284_ = lean_box(v_res_283_);
return v_r_284_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_splitOf(lean_object* v_iv_285_){
_start:
{
lean_object* v_model_286_; lean_object* v_L_287_; lean_object* v___x_288_; uint8_t v___x_289_; 
v_model_286_ = lean_ctor_get(v_iv_285_, 1);
lean_inc(v_model_286_);
v_L_287_ = lean_ctor_get(v_iv_285_, 2);
lean_inc(v_L_287_);
lean_dec_ref(v_iv_285_);
v___x_288_ = lean_unsigned_to_nat(3u);
v___x_289_ = lean_nat_dec_eq(v_model_286_, v___x_288_);
lean_dec(v_model_286_);
if (v___x_289_ == 0)
{
lean_object* v___x_290_; lean_object* v_SL_291_; lean_object* v_nS_292_; lean_object* v_nH_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_290_ = lean_unsigned_to_nat(40u);
lean_inc(v_L_287_);
v_SL_291_ = l_G2Num_StripS_buildStruct(v_L_287_, v___x_290_);
v_nS_292_ = lean_ctor_get(v_SL_291_, 1);
lean_inc(v_nS_292_);
v_nH_293_ = lean_ctor_get(v_SL_291_, 2);
lean_inc(v_nH_293_);
v___x_294_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_294_, 0, v_L_287_);
lean_ctor_set(v___x_294_, 1, v_nS_292_);
lean_ctor_set(v___x_294_, 2, v_nH_293_);
v___x_295_ = l_G2Num_PilotF5c_statesOf(v_SL_291_);
v___x_296_ = l_G2Num_PilotF5c_structOf(v_SL_291_);
v___x_297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_297_, 0, v___x_295_);
lean_ctor_set(v___x_297_, 1, v___x_296_);
v___x_298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_298_, 0, v___x_294_);
lean_ctor_set(v___x_298_, 1, v___x_297_);
return v___x_298_;
}
else
{
lean_object* v___x_299_; lean_object* v_SL_300_; lean_object* v_nS_301_; lean_object* v_nH_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; 
v___x_299_ = lean_unsigned_to_nat(40u);
lean_inc(v_L_287_);
v_SL_300_ = l_G2Num_StripS3_buildStruct3(v_L_287_, v___x_299_);
v_nS_301_ = lean_ctor_get(v_SL_300_, 1);
lean_inc(v_nS_301_);
v_nH_302_ = lean_ctor_get(v_SL_300_, 2);
lean_inc(v_nH_302_);
v___x_303_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_303_, 0, v_L_287_);
lean_ctor_set(v___x_303_, 1, v_nS_301_);
lean_ctor_set(v___x_303_, 2, v_nH_302_);
v___x_304_ = l_G2Num_PilotF5c_statesOf3(v_SL_300_);
v___x_305_ = l_G2Num_PilotF5c_structOf3(v_SL_300_);
v___x_306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_306_, 0, v___x_304_);
lean_ctor_set(v___x_306_, 1, v___x_305_);
v___x_307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_307_, 0, v___x_303_);
lean_ctor_set(v___x_307_, 1, v___x_306_);
return v___x_307_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__0(lean_object* v_x_308_, lean_object* v_cf_309_, lean_object* v_fr_310_, size_t v_sz_311_, size_t v_i_312_, lean_object* v_bs_313_){
_start:
{
uint8_t v___x_314_; 
v___x_314_ = lean_usize_dec_lt(v_i_312_, v_sz_311_);
if (v___x_314_ == 0)
{
return v_bs_313_;
}
else
{
lean_object* v_nS_315_; lean_object* v_v_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v_bs_x27_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; size_t v___x_327_; size_t v___x_328_; lean_object* v___x_329_; 
v_nS_315_ = lean_ctor_get(v_cf_309_, 1);
v_v_316_ = lean_array_uget(v_bs_313_, v_i_312_);
v___x_317_ = lean_unsigned_to_nat(3u);
v___x_318_ = lean_unsigned_to_nat(0u);
v_bs_x27_319_ = lean_array_uset(v_bs_313_, v_i_312_, v___x_318_);
v___x_320_ = lean_nat_mul(v___x_317_, v_x_308_);
v___x_321_ = lean_nat_add(v___x_320_, v_v_316_);
lean_dec(v_v_316_);
lean_dec(v___x_320_);
v___x_322_ = lean_nat_mul(v___x_321_, v_nS_315_);
v___x_323_ = lean_unsigned_to_nat(1u);
v___x_324_ = lean_nat_add(v___x_321_, v___x_323_);
lean_dec(v___x_321_);
v___x_325_ = lean_nat_mul(v___x_324_, v_nS_315_);
lean_dec(v___x_324_);
v___x_326_ = l_Array_extract___redArg(v_fr_310_, v___x_322_, v___x_325_);
v___x_327_ = ((size_t)1ULL);
v___x_328_ = lean_usize_add(v_i_312_, v___x_327_);
v___x_329_ = lean_array_uset(v_bs_x27_319_, v_i_312_, v___x_326_);
v_i_312_ = v___x_328_;
v_bs_313_ = v___x_329_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__0___boxed(lean_object* v_x_331_, lean_object* v_cf_332_, lean_object* v_fr_333_, lean_object* v_sz_334_, lean_object* v_i_335_, lean_object* v_bs_336_){
_start:
{
size_t v_sz_boxed_337_; size_t v_i_boxed_338_; lean_object* v_res_339_; 
v_sz_boxed_337_ = lean_unbox_usize(v_sz_334_);
lean_dec(v_sz_334_);
v_i_boxed_338_ = lean_unbox_usize(v_i_335_);
lean_dec(v_i_335_);
v_res_339_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__0(v_x_331_, v_cf_332_, v_fr_333_, v_sz_boxed_337_, v_i_boxed_338_, v_bs_336_);
lean_dec_ref(v_fr_333_);
lean_dec_ref(v_cf_332_);
lean_dec(v_x_331_);
return v_res_339_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1___closed__0(void){
_start:
{
lean_object* v___x_340_; lean_object* v___x_341_; 
v___x_340_ = lean_unsigned_to_nat(3u);
v___x_341_ = l_Array_range(v___x_340_);
return v___x_341_;
}
}
static size_t _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1___closed__1(void){
_start:
{
lean_object* v___x_342_; size_t v_sz_343_; 
v___x_342_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1___closed__0);
v_sz_343_ = lean_array_size(v___x_342_);
return v_sz_343_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1(lean_object* v_cf_344_, lean_object* v_fr_345_, size_t v_sz_346_, size_t v_i_347_, lean_object* v_bs_348_){
_start:
{
uint8_t v___x_349_; 
v___x_349_ = lean_usize_dec_lt(v_i_347_, v_sz_346_);
if (v___x_349_ == 0)
{
return v_bs_348_;
}
else
{
lean_object* v_v_350_; lean_object* v___x_351_; lean_object* v_bs_x27_352_; lean_object* v___x_353_; size_t v_sz_354_; size_t v___x_355_; lean_object* v___x_356_; size_t v___x_357_; size_t v___x_358_; lean_object* v___x_359_; 
v_v_350_ = lean_array_uget(v_bs_348_, v_i_347_);
v___x_351_ = lean_unsigned_to_nat(0u);
v_bs_x27_352_ = lean_array_uset(v_bs_348_, v_i_347_, v___x_351_);
v___x_353_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1___closed__0);
v_sz_354_ = lean_usize_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1___closed__1);
v___x_355_ = ((size_t)0ULL);
v___x_356_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__0(v_v_350_, v_cf_344_, v_fr_345_, v_sz_354_, v___x_355_, v___x_353_);
lean_dec(v_v_350_);
v___x_357_ = ((size_t)1ULL);
v___x_358_ = lean_usize_add(v_i_347_, v___x_357_);
v___x_359_ = lean_array_uset(v_bs_x27_352_, v_i_347_, v___x_356_);
v_i_347_ = v___x_358_;
v_bs_348_ = v___x_359_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1___boxed(lean_object* v_cf_361_, lean_object* v_fr_362_, lean_object* v_sz_363_, lean_object* v_i_364_, lean_object* v_bs_365_){
_start:
{
size_t v_sz_boxed_366_; size_t v_i_boxed_367_; lean_object* v_res_368_; 
v_sz_boxed_366_ = lean_unbox_usize(v_sz_363_);
lean_dec(v_sz_363_);
v_i_boxed_367_ = lean_unbox_usize(v_i_364_);
lean_dec(v_i_364_);
v_res_368_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1(v_cf_361_, v_fr_362_, v_sz_boxed_366_, v_i_boxed_367_, v_bs_365_);
lean_dec_ref(v_fr_362_);
lean_dec_ref(v_cf_361_);
return v_res_368_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__2___closed__0(void){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = l_Array_instInhabited___redArg();
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__2(lean_object* v_cf_370_, size_t v_sz_371_, size_t v_i_372_, lean_object* v_bs_373_){
_start:
{
uint8_t v___x_374_; 
v___x_374_ = lean_usize_dec_lt(v_i_372_, v_sz_371_);
if (v___x_374_ == 0)
{
lean_dec_ref(v_cf_370_);
return v_bs_373_;
}
else
{
lean_object* v___x_375_; lean_object* v_v_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v_nS_386_; lean_object* v_bs_x27_387_; lean_object* v___x_388_; lean_object* v___x_389_; size_t v___x_390_; size_t v___x_391_; lean_object* v___x_392_; 
v___x_375_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__2___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__2___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__2___closed__0);
v_v_376_ = lean_array_uget_borrowed(v_bs_373_, v_i_372_);
v___x_377_ = lean_unsigned_to_nat(0u);
v___x_378_ = lean_array_get_borrowed(v___x_375_, v_v_376_, v___x_377_);
lean_inc_n(v___x_378_, 2);
v___x_379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_379_, 0, v___x_378_);
lean_ctor_set(v___x_379_, 1, v___x_378_);
v___x_380_ = lean_unsigned_to_nat(1u);
v___x_381_ = lean_array_get_borrowed(v___x_375_, v_v_376_, v___x_380_);
lean_inc_n(v___x_381_, 2);
v___x_382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_382_, 0, v___x_381_);
lean_ctor_set(v___x_382_, 1, v___x_381_);
v___x_383_ = lean_unsigned_to_nat(2u);
v___x_384_ = lean_array_get_borrowed(v___x_375_, v_v_376_, v___x_383_);
lean_inc_n(v___x_384_, 2);
v___x_385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_385_, 0, v___x_384_);
lean_ctor_set(v___x_385_, 1, v___x_384_);
v_nS_386_ = lean_ctor_get(v_cf_370_, 1);
v_bs_x27_387_ = lean_array_uset(v_bs_373_, v_i_372_, v___x_377_);
lean_inc(v_nS_386_);
v___x_388_ = l_G2Num_PilotF5c_IVec_zero(v_nS_386_);
v___x_389_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_389_, 0, v___x_379_);
lean_ctor_set(v___x_389_, 1, v___x_382_);
lean_ctor_set(v___x_389_, 2, v___x_385_);
lean_ctor_set(v___x_389_, 3, v___x_388_);
v___x_390_ = ((size_t)1ULL);
v___x_391_ = lean_usize_add(v_i_372_, v___x_390_);
v___x_392_ = lean_array_uset(v_bs_x27_387_, v_i_372_, v___x_389_);
v_i_372_ = v___x_391_;
v_bs_373_ = v___x_392_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__2___boxed(lean_object* v_cf_394_, lean_object* v_sz_395_, lean_object* v_i_396_, lean_object* v_bs_397_){
_start:
{
size_t v_sz_boxed_398_; size_t v_i_boxed_399_; lean_object* v_res_400_; 
v_sz_boxed_398_ = lean_unbox_usize(v_sz_395_);
lean_dec(v_sz_395_);
v_i_boxed_399_ = lean_unbox_usize(v_i_396_);
lean_dec(v_i_396_);
v_res_400_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__2(v_cf_394_, v_sz_boxed_398_, v_i_boxed_399_, v_bs_397_);
return v_res_400_;
}
}
static lean_object* _init_l_G2Num_PilotF5d_r0Of___closed__0(void){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_401_ = lean_unsigned_to_nat(4u);
v___x_402_ = l_Array_range(v___x_401_);
return v___x_402_;
}
}
static size_t _init_l_G2Num_PilotF5d_r0Of___closed__1(void){
_start:
{
lean_object* v___x_403_; size_t v_sz_404_; 
v___x_403_ = lean_obj_once(&l_G2Num_PilotF5d_r0Of___closed__0, &l_G2Num_PilotF5d_r0Of___closed__0_once, _init_l_G2Num_PilotF5d_r0Of___closed__0);
v_sz_404_ = lean_array_size(v___x_403_);
return v_sz_404_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_r0Of(lean_object* v_iv_405_, lean_object* v_cf_406_, lean_object* v_st_407_, lean_object* v_S_408_){
_start:
{
lean_object* v_model_409_; lean_object* v_kapQ_410_; lean_object* v_cwQ_411_; lean_object* v_kbQ_412_; lean_object* v_frames_413_; lean_object* v___x_414_; lean_object* v_kap_415_; lean_object* v_cw_416_; lean_object* v_kb_417_; lean_object* v_B0_418_; lean_object* v_k_419_; lean_object* v_W_420_; lean_object* v_r_421_; lean_object* v_r1_422_; lean_object* v_r2_423_; lean_object* v_r3_424_; lean_object* v_c_425_; lean_object* v___x_426_; uint8_t v_swp_427_; size_t v_sz_428_; size_t v___x_429_; lean_object* v___x_430_; lean_object* v_B0s_431_; lean_object* v_BI_432_; lean_object* v_fr_433_; lean_object* v___x_434_; size_t v_sz_435_; lean_object* v_V_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; size_t v_sz_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v_model_409_ = lean_ctor_get(v_iv_405_, 1);
v_kapQ_410_ = lean_ctor_get(v_iv_405_, 7);
v_cwQ_411_ = lean_ctor_get(v_iv_405_, 9);
v_kbQ_412_ = lean_ctor_get(v_iv_405_, 10);
v_frames_413_ = lean_ctor_get(v_iv_405_, 15);
lean_inc_ref_n(v_iv_405_, 5);
v___x_414_ = l_G2Num_PilotF5d_hQ5(v_iv_405_);
lean_inc_n(v_kapQ_410_, 2);
v_kap_415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_kap_415_, 0, v_kapQ_410_);
lean_ctor_set(v_kap_415_, 1, v_kapQ_410_);
lean_inc_n(v_cwQ_411_, 2);
v_cw_416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_cw_416_, 0, v_cwQ_411_);
lean_ctor_set(v_cw_416_, 1, v_cwQ_411_);
lean_inc_n(v_kbQ_412_, 2);
v_kb_417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_kb_417_, 0, v_kbQ_412_);
lean_ctor_set(v_kb_417_, 1, v_kbQ_412_);
v_B0_418_ = l_G2Num_PilotF5d_B0of5(v_iv_405_, v_cf_406_);
v_k_419_ = lean_ctor_get(v_B0_418_, 0);
lean_inc_ref(v_k_419_);
v_W_420_ = lean_ctor_get(v_B0_418_, 1);
lean_inc_ref(v_W_420_);
v_r_421_ = lean_ctor_get(v_B0_418_, 2);
lean_inc_ref(v_r_421_);
v_r1_422_ = lean_ctor_get(v_B0_418_, 3);
lean_inc_ref(v_r1_422_);
v_r2_423_ = lean_ctor_get(v_B0_418_, 4);
lean_inc_ref(v_r2_423_);
v_r3_424_ = lean_ctor_get(v_B0_418_, 5);
lean_inc_ref(v_r3_424_);
lean_inc(v___x_414_);
v_c_425_ = l_G2Num_PilotF5c_mkCtx(v___x_414_);
v___x_426_ = lean_unsigned_to_nat(3u);
v_swp_427_ = lean_nat_dec_eq(v_model_409_, v___x_426_);
v_sz_428_ = lean_array_size(v_W_420_);
v___x_429_ = ((size_t)0ULL);
lean_inc_ref(v_cw_416_);
v___x_430_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5c_checkInterval_spec__1(v_cw_416_, v_sz_428_, v___x_429_, v_W_420_);
v_B0s_431_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_B0s_431_, 0, v_k_419_);
lean_ctor_set(v_B0s_431_, 1, v___x_430_);
lean_ctor_set(v_B0s_431_, 2, v_r_421_);
lean_ctor_set(v_B0s_431_, 3, v_r1_422_);
lean_ctor_set(v_B0s_431_, 4, v_r2_423_);
lean_ctor_set(v_B0s_431_, 5, v_r3_424_);
v_BI_432_ = l_G2Num_PilotF5d_BIof5(v_iv_405_, v_cf_406_);
v_fr_433_ = l_G2Num_PilotF5c_unpackI(v_frames_413_);
v___x_434_ = lean_obj_once(&l_G2Num_PilotF5d_r0Of___closed__0, &l_G2Num_PilotF5d_r0Of___closed__0_once, _init_l_G2Num_PilotF5d_r0Of___closed__0);
v_sz_435_ = lean_usize_once(&l_G2Num_PilotF5d_r0Of___closed__1, &l_G2Num_PilotF5d_r0Of___closed__1_once, _init_l_G2Num_PilotF5d_r0Of___closed__1);
v_V_436_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__1(v_cf_406_, v_fr_433_, v_sz_435_, v___x_429_, v___x_434_);
lean_dec_ref(v_fr_433_);
v___x_437_ = l_G2Num_PilotF5d_J0Q5(v_iv_405_);
v___x_438_ = lean_int_add(v___x_437_, v___x_414_);
lean_inc(v___x_438_);
v___x_439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_439_, 0, v___x_438_);
lean_ctor_set(v___x_439_, 1, v___x_438_);
v___x_440_ = lean_int_sub(v___x_437_, v___x_414_);
lean_dec(v___x_414_);
lean_dec(v___x_437_);
lean_inc(v___x_440_);
v___x_441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_441_, 0, v___x_440_);
lean_ctor_set(v___x_441_, 1, v___x_440_);
v___x_442_ = l_G2Num_PilotF5d_ksOf5(v_iv_405_, v_cf_406_);
v___x_443_ = l_G2Num_PilotF5c_SI_one;
lean_inc_ref_n(v_kap_415_, 2);
v___x_444_ = l_G2Num_PilotF5c_buildPT(v_cf_406_, v_S_408_, v_st_407_, v_B0s_431_, v_kap_415_, v___x_443_, v_swp_427_);
v___x_445_ = l_G2Num_PilotF5c_buildBL(v_cf_406_, v_S_408_, v_st_407_, v_c_425_, v_B0s_431_, v_BI_432_, v_kap_415_, v___x_443_, v_swp_427_);
v_sz_446_ = lean_array_size(v_V_436_);
lean_inc_ref(v_V_436_);
lean_inc_ref(v_cf_406_);
v___x_447_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r0Of_spec__2(v_cf_406_, v_sz_446_, v___x_429_, v_V_436_);
v___x_448_ = lean_alloc_ctor(0, 18, 1);
lean_ctor_set(v___x_448_, 0, v_iv_405_);
lean_ctor_set(v___x_448_, 1, v_c_425_);
lean_ctor_set(v___x_448_, 2, v_cf_406_);
lean_ctor_set(v___x_448_, 3, v_st_407_);
lean_ctor_set(v___x_448_, 4, v_S_408_);
lean_ctor_set(v___x_448_, 5, v_kap_415_);
lean_ctor_set(v___x_448_, 6, v_cw_416_);
lean_ctor_set(v___x_448_, 7, v_kb_417_);
lean_ctor_set(v___x_448_, 8, v_B0_418_);
lean_ctor_set(v___x_448_, 9, v_B0s_431_);
lean_ctor_set(v___x_448_, 10, v_BI_432_);
lean_ctor_set(v___x_448_, 11, v___x_439_);
lean_ctor_set(v___x_448_, 12, v___x_441_);
lean_ctor_set(v___x_448_, 13, v___x_442_);
lean_ctor_set(v___x_448_, 14, v___x_444_);
lean_ctor_set(v___x_448_, 15, v___x_445_);
lean_ctor_set(v___x_448_, 16, v_V_436_);
lean_ctor_set(v___x_448_, 17, v___x_447_);
lean_ctor_set_uint8(v___x_448_, sizeof(void*)*18, v_swp_427_);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_rkOf(lean_object* v_c_449_, lean_object* v_Sv_450_, lean_object* v_rho_451_, lean_object* v_v_452_){
_start:
{
lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v_r_455_; lean_object* v_c0_456_; lean_object* v_c1_457_; lean_object* v_c2_458_; lean_object* v_R_459_; lean_object* v_h_460_; lean_object* v_H2_461_; lean_object* v_H3_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; 
v___x_453_ = l_G2Num_PilotF5c_TM_midTM(v_rho_451_);
lean_inc_ref(v_c_449_);
v___x_454_ = l_G2Num_PilotF5c_vsmul(v_c_449_, v___x_453_, v_v_452_);
v_r_455_ = l_G2Num_PilotF5c_VT_sub(v_Sv_450_, v___x_454_);
v_c0_456_ = lean_ctor_get(v_r_455_, 0);
lean_inc_ref(v_c0_456_);
v_c1_457_ = lean_ctor_get(v_r_455_, 1);
lean_inc_ref(v_c1_457_);
v_c2_458_ = lean_ctor_get(v_r_455_, 2);
lean_inc_ref(v_c2_458_);
v_R_459_ = lean_ctor_get(v_r_455_, 3);
lean_inc_ref(v_R_459_);
lean_dec_ref(v_r_455_);
v_h_460_ = lean_ctor_get(v_c_449_, 0);
lean_inc(v_h_460_);
v_H2_461_ = lean_ctor_get(v_c_449_, 1);
lean_inc(v_H2_461_);
v_H3_462_ = lean_ctor_get(v_c_449_, 2);
lean_inc(v_H3_462_);
lean_dec_ref(v_c_449_);
v___x_463_ = l_G2Num_PilotF5c_normUpQ(v_c0_456_);
lean_dec_ref(v_c0_456_);
v___x_464_ = l_G2Num_PilotF5c_normUpQ(v_c1_457_);
lean_dec_ref(v_c1_457_);
v___x_465_ = lean_int_mul(v_h_460_, v___x_464_);
lean_dec(v___x_464_);
lean_dec(v_h_460_);
v___x_466_ = lean_int_neg(v___x_465_);
lean_dec(v___x_465_);
v___x_467_ = l_G2Num_PilotF5c_SQ;
v___x_468_ = lean_int_ediv(v___x_466_, v___x_467_);
lean_dec(v___x_466_);
v___x_469_ = lean_int_neg(v___x_468_);
lean_dec(v___x_468_);
v___x_470_ = lean_int_add(v___x_463_, v___x_469_);
lean_dec(v___x_469_);
lean_dec(v___x_463_);
v___x_471_ = l_G2Num_PilotF5c_normUpQ(v_c2_458_);
lean_dec_ref(v_c2_458_);
v___x_472_ = lean_int_mul(v_H2_461_, v___x_471_);
lean_dec(v___x_471_);
lean_dec(v_H2_461_);
v___x_473_ = lean_int_neg(v___x_472_);
lean_dec(v___x_472_);
v___x_474_ = lean_int_ediv(v___x_473_, v___x_467_);
lean_dec(v___x_473_);
v___x_475_ = lean_int_neg(v___x_474_);
lean_dec(v___x_474_);
v___x_476_ = lean_int_add(v___x_470_, v___x_475_);
lean_dec(v___x_475_);
lean_dec(v___x_470_);
v___x_477_ = l_G2Num_PilotF5c_normUpQ(v_R_459_);
lean_dec_ref(v_R_459_);
v___x_478_ = lean_int_mul(v_H3_462_, v___x_477_);
lean_dec(v___x_477_);
lean_dec(v_H3_462_);
v___x_479_ = lean_int_neg(v___x_478_);
lean_dec(v___x_478_);
v___x_480_ = lean_int_ediv(v___x_479_, v___x_467_);
lean_dec(v___x_479_);
v___x_481_ = lean_int_neg(v___x_480_);
lean_dec(v___x_480_);
v___x_482_ = lean_int_add(v___x_476_, v___x_481_);
lean_dec(v___x_481_);
lean_dec(v___x_476_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_rkOf___boxed(lean_object* v_c_483_, lean_object* v_Sv_484_, lean_object* v_rho_485_, lean_object* v_v_486_){
_start:
{
lean_object* v_res_487_; 
v_res_487_ = l_G2Num_PilotF5d_rkOf(v_c_483_, v_Sv_484_, v_rho_485_, v_v_486_);
lean_dec_ref(v_Sv_484_);
return v_res_487_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__1(lean_object* v_e_488_, lean_object* v_sv_489_, lean_object* v_c_490_, size_t v_sz_491_, size_t v_i_492_, lean_object* v_bs_493_){
_start:
{
uint8_t v___x_494_; 
v___x_494_ = lean_usize_dec_lt(v_i_492_, v_sz_491_);
if (v___x_494_ == 0)
{
return v_bs_493_;
}
else
{
lean_object* v_VF_495_; lean_object* v_v_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v_bs_x27_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; size_t v___x_503_; size_t v___x_504_; lean_object* v___x_505_; 
v_VF_495_ = lean_ctor_get(v_e_488_, 17);
v_v_496_ = lean_array_uget(v_bs_493_, v_i_492_);
v___x_497_ = l_G2Num_PilotF5c_instInhabitedVT_default;
v___x_498_ = lean_unsigned_to_nat(0u);
v_bs_x27_499_ = lean_array_uset(v_bs_493_, v_i_492_, v___x_498_);
v___x_500_ = lean_array_get_borrowed(v___x_497_, v_VF_495_, v_v_496_);
v___x_501_ = lean_array_get_borrowed(v___x_497_, v_sv_489_, v_v_496_);
lean_dec(v_v_496_);
lean_inc(v___x_501_);
lean_inc(v___x_500_);
v___x_502_ = l_G2Num_PilotF5c_vdot(v_c_490_, v___x_500_, v___x_501_);
v___x_503_ = ((size_t)1ULL);
v___x_504_ = lean_usize_add(v_i_492_, v___x_503_);
v___x_505_ = lean_array_uset(v_bs_x27_499_, v_i_492_, v___x_502_);
v_i_492_ = v___x_504_;
v_bs_493_ = v___x_505_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__1___boxed(lean_object* v_e_507_, lean_object* v_sv_508_, lean_object* v_c_509_, lean_object* v_sz_510_, lean_object* v_i_511_, lean_object* v_bs_512_){
_start:
{
size_t v_sz_boxed_513_; size_t v_i_boxed_514_; lean_object* v_res_515_; 
v_sz_boxed_513_ = lean_unbox_usize(v_sz_510_);
lean_dec(v_sz_510_);
v_i_boxed_514_ = lean_unbox_usize(v_i_511_);
lean_dec(v_i_511_);
v_res_515_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__1(v_e_507_, v_sv_508_, v_c_509_, v_sz_boxed_513_, v_i_boxed_514_, v_bs_512_);
lean_dec_ref(v_c_509_);
lean_dec_ref(v_sv_508_);
lean_dec_ref(v_e_507_);
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__0(lean_object* v_e_521_, lean_object* v_c_522_, size_t v_sz_523_, size_t v_i_524_, lean_object* v_bs_525_){
_start:
{
uint8_t v___x_526_; 
v___x_526_ = lean_usize_dec_lt(v_i_524_, v_sz_523_);
if (v___x_526_ == 0)
{
return v_bs_525_;
}
else
{
lean_object* v_PT_527_; lean_object* v_BL_528_; lean_object* v_VF_529_; lean_object* v_v_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v_fst_535_; lean_object* v___x_536_; lean_object* v_bs_x27_537_; lean_object* v___x_538_; size_t v___x_539_; size_t v___x_540_; lean_object* v___x_541_; 
v_PT_527_ = lean_ctor_get(v_e_521_, 14);
v_BL_528_ = lean_ctor_get(v_e_521_, 15);
v_VF_529_ = lean_ctor_get(v_e_521_, 17);
v_v_530_ = lean_array_uget_borrowed(v_bs_525_, v_i_524_);
v___x_531_ = l_G2Num_PilotF5c_instInhabitedVT_default;
v___x_532_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__0___closed__0));
v___x_533_ = lean_array_get_borrowed(v___x_531_, v_VF_529_, v_v_530_);
lean_inc(v___x_533_);
v___x_534_ = l_G2Num_PilotF5c_vtmv(v_c_522_, v_PT_527_, v_BL_528_, v___x_532_, v___x_533_);
v_fst_535_ = lean_ctor_get(v___x_534_, 0);
lean_inc(v_fst_535_);
lean_dec_ref(v___x_534_);
v___x_536_ = lean_unsigned_to_nat(0u);
v_bs_x27_537_ = lean_array_uset(v_bs_525_, v_i_524_, v___x_536_);
v___x_538_ = lean_array_get(v___x_531_, v_fst_535_, v___x_536_);
lean_dec(v_fst_535_);
v___x_539_ = ((size_t)1ULL);
v___x_540_ = lean_usize_add(v_i_524_, v___x_539_);
v___x_541_ = lean_array_uset(v_bs_x27_537_, v_i_524_, v___x_538_);
v_i_524_ = v___x_540_;
v_bs_525_ = v___x_541_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__0___boxed(lean_object* v_e_543_, lean_object* v_c_544_, lean_object* v_sz_545_, lean_object* v_i_546_, lean_object* v_bs_547_){
_start:
{
size_t v_sz_boxed_548_; size_t v_i_boxed_549_; lean_object* v_res_550_; 
v_sz_boxed_548_ = lean_unbox_usize(v_sz_545_);
lean_dec(v_sz_545_);
v_i_boxed_549_ = lean_unbox_usize(v_i_546_);
lean_dec(v_i_546_);
v_res_550_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__0(v_e_543_, v_c_544_, v_sz_boxed_548_, v_i_boxed_549_, v_bs_547_);
lean_dec_ref(v_c_544_);
lean_dec_ref(v_e_543_);
return v_res_550_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__4(lean_object* v_sv_551_, lean_object* v_rh_552_, lean_object* v_e_553_, lean_object* v_c_554_, size_t v_sz_555_, size_t v_i_556_, lean_object* v_bs_557_){
_start:
{
uint8_t v___x_558_; 
v___x_558_ = lean_usize_dec_lt(v_i_556_, v_sz_555_);
if (v___x_558_ == 0)
{
lean_dec_ref(v_c_554_);
return v_bs_557_;
}
else
{
lean_object* v_VF_559_; lean_object* v_v_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v_bs_x27_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; size_t v___x_569_; size_t v___x_570_; lean_object* v___x_571_; 
v_VF_559_ = lean_ctor_get(v_e_553_, 17);
v_v_560_ = lean_array_uget(v_bs_557_, v_i_556_);
v___x_561_ = l_G2Num_PilotF5c_instInhabitedVT_default;
v___x_562_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v___x_563_ = lean_unsigned_to_nat(0u);
v_bs_x27_564_ = lean_array_uset(v_bs_557_, v_i_556_, v___x_563_);
v___x_565_ = lean_array_get_borrowed(v___x_561_, v_sv_551_, v_v_560_);
v___x_566_ = lean_array_get_borrowed(v___x_562_, v_rh_552_, v_v_560_);
v___x_567_ = lean_array_get_borrowed(v___x_561_, v_VF_559_, v_v_560_);
lean_dec(v_v_560_);
lean_inc(v___x_567_);
lean_inc(v___x_566_);
lean_inc_ref(v_c_554_);
v___x_568_ = l_G2Num_PilotF5d_rkOf(v_c_554_, v___x_565_, v___x_566_, v___x_567_);
v___x_569_ = ((size_t)1ULL);
v___x_570_ = lean_usize_add(v_i_556_, v___x_569_);
v___x_571_ = lean_array_uset(v_bs_x27_564_, v_i_556_, v___x_568_);
v_i_556_ = v___x_570_;
v_bs_557_ = v___x_571_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__4___boxed(lean_object* v_sv_573_, lean_object* v_rh_574_, lean_object* v_e_575_, lean_object* v_c_576_, lean_object* v_sz_577_, lean_object* v_i_578_, lean_object* v_bs_579_){
_start:
{
size_t v_sz_boxed_580_; size_t v_i_boxed_581_; lean_object* v_res_582_; 
v_sz_boxed_580_ = lean_unbox_usize(v_sz_577_);
lean_dec(v_sz_577_);
v_i_boxed_581_ = lean_unbox_usize(v_i_578_);
lean_dec(v_i_578_);
v_res_582_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__4(v_sv_573_, v_rh_574_, v_e_575_, v_c_576_, v_sz_boxed_580_, v_i_boxed_581_, v_bs_579_);
lean_dec_ref(v_e_575_);
lean_dec_ref(v_rh_574_);
lean_dec_ref(v_sv_573_);
return v_res_582_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__2(lean_object* v_e_583_, lean_object* v_c_584_, size_t v_sz_585_, size_t v_i_586_, lean_object* v_bs_587_){
_start:
{
uint8_t v___x_588_; 
v___x_588_ = lean_usize_dec_lt(v_i_586_, v_sz_585_);
if (v___x_588_ == 0)
{
return v_bs_587_;
}
else
{
lean_object* v_VF_589_; lean_object* v_v_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v_bs_x27_593_; lean_object* v___x_594_; lean_object* v___x_595_; size_t v___x_596_; size_t v___x_597_; lean_object* v___x_598_; 
v_VF_589_ = lean_ctor_get(v_e_583_, 17);
v_v_590_ = lean_array_uget(v_bs_587_, v_i_586_);
v___x_591_ = l_G2Num_PilotF5c_instInhabitedVT_default;
v___x_592_ = lean_unsigned_to_nat(0u);
v_bs_x27_593_ = lean_array_uset(v_bs_587_, v_i_586_, v___x_592_);
v___x_594_ = lean_array_get_borrowed(v___x_591_, v_VF_589_, v_v_590_);
lean_dec(v_v_590_);
lean_inc_n(v___x_594_, 2);
v___x_595_ = l_G2Num_PilotF5c_vdot(v_c_584_, v___x_594_, v___x_594_);
v___x_596_ = ((size_t)1ULL);
v___x_597_ = lean_usize_add(v_i_586_, v___x_596_);
v___x_598_ = lean_array_uset(v_bs_x27_593_, v_i_586_, v___x_595_);
v_i_586_ = v___x_597_;
v_bs_587_ = v___x_598_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__2___boxed(lean_object* v_e_600_, lean_object* v_c_601_, lean_object* v_sz_602_, lean_object* v_i_603_, lean_object* v_bs_604_){
_start:
{
size_t v_sz_boxed_605_; size_t v_i_boxed_606_; lean_object* v_res_607_; 
v_sz_boxed_605_ = lean_unbox_usize(v_sz_602_);
lean_dec(v_sz_602_);
v_i_boxed_606_ = lean_unbox_usize(v_i_603_);
lean_dec(v_i_603_);
v_res_607_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__2(v_e_600_, v_c_601_, v_sz_boxed_605_, v_i_boxed_606_, v_bs_604_);
lean_dec_ref(v_c_601_);
lean_dec_ref(v_e_600_);
return v_res_607_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__3(lean_object* v_nu_608_, lean_object* v_de_609_, lean_object* v_c_610_, size_t v_sz_611_, size_t v_i_612_, lean_object* v_bs_613_){
_start:
{
uint8_t v___x_614_; 
v___x_614_ = lean_usize_dec_lt(v_i_612_, v_sz_611_);
if (v___x_614_ == 0)
{
lean_dec_ref(v_c_610_);
return v_bs_613_;
}
else
{
lean_object* v___x_615_; lean_object* v_v_616_; lean_object* v___x_617_; lean_object* v_bs_x27_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; size_t v___x_623_; size_t v___x_624_; lean_object* v___x_625_; 
v___x_615_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v_v_616_ = lean_array_uget(v_bs_613_, v_i_612_);
v___x_617_ = lean_unsigned_to_nat(0u);
v_bs_x27_618_ = lean_array_uset(v_bs_613_, v_i_612_, v___x_617_);
v___x_619_ = lean_array_get_borrowed(v___x_615_, v_nu_608_, v_v_616_);
v___x_620_ = lean_array_get_borrowed(v___x_615_, v_de_609_, v_v_616_);
lean_dec(v_v_616_);
lean_inc(v___x_620_);
lean_inc_ref_n(v_c_610_, 2);
v___x_621_ = l_G2Num_PilotF5c_TM_inv(v_c_610_, v___x_620_);
lean_inc(v___x_619_);
v___x_622_ = l_G2Num_PilotF5c_TM_mul(v_c_610_, v___x_619_, v___x_621_);
v___x_623_ = ((size_t)1ULL);
v___x_624_ = lean_usize_add(v_i_612_, v___x_623_);
v___x_625_ = lean_array_uset(v_bs_x27_618_, v_i_612_, v___x_622_);
v_i_612_ = v___x_624_;
v_bs_613_ = v___x_625_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__3___boxed(lean_object* v_nu_627_, lean_object* v_de_628_, lean_object* v_c_629_, lean_object* v_sz_630_, lean_object* v_i_631_, lean_object* v_bs_632_){
_start:
{
size_t v_sz_boxed_633_; size_t v_i_boxed_634_; lean_object* v_res_635_; 
v_sz_boxed_633_ = lean_unbox_usize(v_sz_630_);
lean_dec(v_sz_630_);
v_i_boxed_634_ = lean_unbox_usize(v_i_631_);
lean_dec(v_i_631_);
v_res_635_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__3(v_nu_627_, v_de_628_, v_c_629_, v_sz_boxed_633_, v_i_boxed_634_, v_bs_632_);
lean_dec_ref(v_de_628_);
lean_dec_ref(v_nu_627_);
return v_res_635_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_r1Of(lean_object* v_e_636_){
_start:
{
lean_object* v_c_637_; lean_object* v___x_638_; size_t v_sz_639_; size_t v___x_640_; lean_object* v_sv_641_; lean_object* v_nu_642_; lean_object* v_de_643_; lean_object* v_rh_644_; lean_object* v___x_645_; lean_object* v___x_646_; 
v_c_637_ = lean_ctor_get(v_e_636_, 1);
v___x_638_ = lean_obj_once(&l_G2Num_PilotF5d_r0Of___closed__0, &l_G2Num_PilotF5d_r0Of___closed__0_once, _init_l_G2Num_PilotF5d_r0Of___closed__0);
v_sz_639_ = lean_usize_once(&l_G2Num_PilotF5d_r0Of___closed__1, &l_G2Num_PilotF5d_r0Of___closed__1_once, _init_l_G2Num_PilotF5d_r0Of___closed__1);
v___x_640_ = ((size_t)0ULL);
v_sv_641_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__0(v_e_636_, v_c_637_, v_sz_639_, v___x_640_, v___x_638_);
v_nu_642_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__1(v_e_636_, v_sv_641_, v_c_637_, v_sz_639_, v___x_640_, v___x_638_);
v_de_643_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__2(v_e_636_, v_c_637_, v_sz_639_, v___x_640_, v___x_638_);
lean_inc_ref_n(v_c_637_, 2);
v_rh_644_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__3(v_nu_642_, v_de_643_, v_c_637_, v_sz_639_, v___x_640_, v___x_638_);
v___x_645_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__4(v_sv_641_, v_rh_644_, v_e_636_, v_c_637_, v_sz_639_, v___x_640_, v___x_638_);
v___x_646_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_646_, 0, v_e_636_);
lean_ctor_set(v___x_646_, 1, v_sv_641_);
lean_ctor_set(v___x_646_, 2, v_nu_642_);
lean_ctor_set(v___x_646_, 3, v_de_643_);
lean_ctor_set(v___x_646_, 4, v_rh_644_);
lean_ctor_set(v___x_646_, 5, v___x_645_);
return v___x_646_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frSvF(lean_object* v_e_647_, lean_object* v_k_648_){
_start:
{
lean_object* v___x_649_; lean_object* v___x_650_; uint8_t v___x_651_; 
v___x_649_ = l_G2Num_PilotF5c_instInhabitedVT_default;
v___x_650_ = lean_unsigned_to_nat(4u);
v___x_651_ = lean_nat_dec_lt(v_k_648_, v___x_650_);
if (v___x_651_ == 0)
{
lean_object* v_p_652_; lean_object* v_c_653_; lean_object* v_PT_654_; lean_object* v_BL_655_; lean_object* v_VF_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v_fst_662_; lean_object* v___x_663_; lean_object* v___x_664_; 
v_p_652_ = lean_ctor_get(v_e_647_, 0);
v_c_653_ = lean_ctor_get(v_p_652_, 1);
v_PT_654_ = lean_ctor_get(v_p_652_, 14);
v_BL_655_ = lean_ctor_get(v_p_652_, 15);
v_VF_656_ = lean_ctor_get(v_p_652_, 17);
v___x_657_ = lean_unsigned_to_nat(1u);
v___x_658_ = lean_mk_empty_array_with_capacity(v___x_657_);
lean_dec_ref(v___x_658_);
v___x_659_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r1Of_spec__0___closed__0));
v___x_660_ = lean_array_get_borrowed(v___x_649_, v_VF_656_, v_k_648_);
lean_inc(v___x_660_);
v___x_661_ = l_G2Num_PilotF5c_vtmv(v_c_653_, v_PT_654_, v_BL_655_, v___x_659_, v___x_660_);
v_fst_662_ = lean_ctor_get(v___x_661_, 0);
lean_inc(v_fst_662_);
lean_dec_ref(v___x_661_);
v___x_663_ = lean_unsigned_to_nat(0u);
v___x_664_ = lean_array_get(v___x_649_, v_fst_662_, v___x_663_);
lean_dec(v_fst_662_);
return v___x_664_;
}
else
{
lean_object* v_frSvA_665_; lean_object* v___x_666_; 
v_frSvA_665_ = lean_ctor_get(v_e_647_, 1);
v___x_666_ = lean_array_get_borrowed(v___x_649_, v_frSvA_665_, v_k_648_);
lean_inc(v___x_666_);
return v___x_666_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frSvF___boxed(lean_object* v_e_667_, lean_object* v_k_668_){
_start:
{
lean_object* v_res_669_; 
v_res_669_ = l_G2Num_PilotF5d_frSvF(v_e_667_, v_k_668_);
lean_dec(v_k_668_);
lean_dec_ref(v_e_667_);
return v_res_669_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frNumF(lean_object* v_e_670_, lean_object* v_k_671_){
_start:
{
lean_object* v___x_672_; uint8_t v___x_673_; 
v___x_672_ = lean_unsigned_to_nat(4u);
v___x_673_ = lean_nat_dec_lt(v_k_671_, v___x_672_);
if (v___x_673_ == 0)
{
lean_object* v_p_674_; lean_object* v_c_675_; lean_object* v_VF_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; 
v_p_674_ = lean_ctor_get(v_e_670_, 0);
v_c_675_ = lean_ctor_get(v_p_674_, 1);
v_VF_676_ = lean_ctor_get(v_p_674_, 17);
v___x_677_ = l_G2Num_PilotF5c_instInhabitedVT_default;
v___x_678_ = lean_array_get_borrowed(v___x_677_, v_VF_676_, v_k_671_);
v___x_679_ = l_G2Num_PilotF5d_frSvF(v_e_670_, v_k_671_);
lean_inc(v___x_678_);
v___x_680_ = l_G2Num_PilotF5c_vdot(v_c_675_, v___x_678_, v___x_679_);
return v___x_680_;
}
else
{
lean_object* v_frNumA_681_; lean_object* v___x_682_; lean_object* v___x_683_; 
v_frNumA_681_ = lean_ctor_get(v_e_670_, 2);
v___x_682_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v___x_683_ = lean_array_get_borrowed(v___x_682_, v_frNumA_681_, v_k_671_);
lean_inc(v___x_683_);
return v___x_683_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frNumF___boxed(lean_object* v_e_684_, lean_object* v_k_685_){
_start:
{
lean_object* v_res_686_; 
v_res_686_ = l_G2Num_PilotF5d_frNumF(v_e_684_, v_k_685_);
lean_dec(v_k_685_);
lean_dec_ref(v_e_684_);
return v_res_686_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frDenF(lean_object* v_e_687_, lean_object* v_k_688_){
_start:
{
lean_object* v___x_689_; uint8_t v___x_690_; 
v___x_689_ = lean_unsigned_to_nat(4u);
v___x_690_ = lean_nat_dec_lt(v_k_688_, v___x_689_);
if (v___x_690_ == 0)
{
lean_object* v_p_691_; lean_object* v_c_692_; lean_object* v_VF_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; 
v_p_691_ = lean_ctor_get(v_e_687_, 0);
v_c_692_ = lean_ctor_get(v_p_691_, 1);
v_VF_693_ = lean_ctor_get(v_p_691_, 17);
v___x_694_ = l_G2Num_PilotF5c_instInhabitedVT_default;
v___x_695_ = lean_array_get_borrowed(v___x_694_, v_VF_693_, v_k_688_);
lean_inc_n(v___x_695_, 2);
v___x_696_ = l_G2Num_PilotF5c_vdot(v_c_692_, v___x_695_, v___x_695_);
return v___x_696_;
}
else
{
lean_object* v_frDenA_697_; lean_object* v___x_698_; lean_object* v___x_699_; 
v_frDenA_697_ = lean_ctor_get(v_e_687_, 3);
v___x_698_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v___x_699_ = lean_array_get_borrowed(v___x_698_, v_frDenA_697_, v_k_688_);
lean_inc(v___x_699_);
return v___x_699_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frDenF___boxed(lean_object* v_e_700_, lean_object* v_k_701_){
_start:
{
lean_object* v_res_702_; 
v_res_702_ = l_G2Num_PilotF5d_frDenF(v_e_700_, v_k_701_);
lean_dec(v_k_701_);
lean_dec_ref(v_e_700_);
return v_res_702_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frRhoF(lean_object* v_e_703_, lean_object* v_k_704_){
_start:
{
lean_object* v___x_705_; uint8_t v___x_706_; 
v___x_705_ = lean_unsigned_to_nat(4u);
v___x_706_ = lean_nat_dec_lt(v_k_704_, v___x_705_);
if (v___x_706_ == 0)
{
lean_object* v_p_707_; lean_object* v_c_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; 
v_p_707_ = lean_ctor_get(v_e_703_, 0);
v_c_708_ = lean_ctor_get(v_p_707_, 1);
lean_inc_ref_n(v_c_708_, 2);
v___x_709_ = l_G2Num_PilotF5d_frNumF(v_e_703_, v_k_704_);
v___x_710_ = l_G2Num_PilotF5d_frDenF(v_e_703_, v_k_704_);
lean_dec_ref(v_e_703_);
v___x_711_ = l_G2Num_PilotF5c_TM_inv(v_c_708_, v___x_710_);
v___x_712_ = l_G2Num_PilotF5c_TM_mul(v_c_708_, v___x_709_, v___x_711_);
return v___x_712_;
}
else
{
lean_object* v_frRhoA_713_; lean_object* v___x_714_; lean_object* v___x_715_; 
v_frRhoA_713_ = lean_ctor_get(v_e_703_, 4);
lean_inc_ref(v_frRhoA_713_);
lean_dec_ref(v_e_703_);
v___x_714_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v___x_715_ = lean_array_get(v___x_714_, v_frRhoA_713_, v_k_704_);
lean_dec_ref(v_frRhoA_713_);
return v___x_715_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frRhoF___boxed(lean_object* v_e_716_, lean_object* v_k_717_){
_start:
{
lean_object* v_res_718_; 
v_res_718_ = l_G2Num_PilotF5d_frRhoF(v_e_716_, v_k_717_);
lean_dec(v_k_717_);
return v_res_718_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frRkF(lean_object* v_e_719_, lean_object* v_k_720_){
_start:
{
lean_object* v___x_721_; uint8_t v___x_722_; 
v___x_721_ = lean_unsigned_to_nat(4u);
v___x_722_ = lean_nat_dec_lt(v_k_720_, v___x_721_);
if (v___x_722_ == 0)
{
lean_object* v_p_723_; lean_object* v_c_724_; lean_object* v_VF_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; 
v_p_723_ = lean_ctor_get(v_e_719_, 0);
v_c_724_ = lean_ctor_get(v_p_723_, 1);
lean_inc_ref(v_c_724_);
v_VF_725_ = lean_ctor_get(v_p_723_, 17);
lean_inc_ref(v_VF_725_);
v___x_726_ = l_G2Num_PilotF5c_instInhabitedVT_default;
v___x_727_ = l_G2Num_PilotF5d_frSvF(v_e_719_, v_k_720_);
v___x_728_ = l_G2Num_PilotF5d_frRhoF(v_e_719_, v_k_720_);
v___x_729_ = lean_array_get(v___x_726_, v_VF_725_, v_k_720_);
lean_dec_ref(v_VF_725_);
v___x_730_ = l_G2Num_PilotF5d_rkOf(v_c_724_, v___x_727_, v___x_728_, v___x_729_);
lean_dec_ref(v___x_727_);
return v___x_730_;
}
else
{
lean_object* v_frRkA_731_; lean_object* v___x_732_; lean_object* v___x_733_; 
v_frRkA_731_ = lean_ctor_get(v_e_719_, 5);
lean_inc_ref(v_frRkA_731_);
lean_dec_ref(v_e_719_);
v___x_732_ = l_Int_instInhabited;
v___x_733_ = lean_array_get(v___x_732_, v_frRkA_731_, v_k_720_);
lean_dec_ref(v_frRkA_731_);
return v___x_733_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frRkF___boxed(lean_object* v_e_734_, lean_object* v_k_735_){
_start:
{
lean_object* v_res_736_; 
v_res_736_ = l_G2Num_PilotF5d_frRkF(v_e_734_, v_k_735_);
lean_dec(v_k_735_);
return v_res_736_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_PilotF5d_frameOk5_spec__0(lean_object* v_e_737_, lean_object* v_x_738_){
_start:
{
if (lean_obj_tag(v_x_738_) == 0)
{
uint8_t v___x_739_; 
lean_dec_ref(v_e_737_);
v___x_739_ = 1;
return v___x_739_;
}
else
{
lean_object* v_p_740_; lean_object* v_head_741_; lean_object* v_tail_742_; lean_object* v_c_743_; lean_object* v___x_744_; uint8_t v___x_745_; 
v_p_740_ = lean_ctor_get(v_e_737_, 0);
v_head_741_ = lean_ctor_get(v_x_738_, 0);
v_tail_742_ = lean_ctor_get(v_x_738_, 1);
v_c_743_ = lean_ctor_get(v_p_740_, 1);
v___x_744_ = l_G2Num_PilotF5d_frDenF(v_e_737_, v_head_741_);
lean_inc_ref(v_c_743_);
v___x_745_ = l_G2Num_PilotF5c_TM_rangePos(v_c_743_, v___x_744_);
lean_dec_ref(v___x_744_);
if (v___x_745_ == 0)
{
lean_dec_ref(v_e_737_);
return v___x_745_;
}
else
{
v_x_738_ = v_tail_742_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_PilotF5d_frameOk5_spec__0___boxed(lean_object* v_e_747_, lean_object* v_x_748_){
_start:
{
uint8_t v_res_749_; lean_object* v_r_750_; 
v_res_749_ = l_List_all___at___00G2Num_PilotF5d_frameOk5_spec__0(v_e_747_, v_x_748_);
lean_dec(v_x_748_);
v_r_750_ = lean_box(v_res_749_);
return v_r_750_;
}
}
static lean_object* _init_l_G2Num_PilotF5d_frameOk5___closed__0(void){
_start:
{
lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; 
v___x_751_ = lean_box(0);
v___x_752_ = lean_unsigned_to_nat(4u);
v___x_753_ = lean_unsigned_to_nat(1u);
v___x_754_ = l_List_range_x27TR_go(v___x_753_, v___x_752_, v___x_752_, v___x_751_);
return v___x_754_;
}
}
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_frameOk5(lean_object* v_e_755_){
_start:
{
lean_object* v___x_756_; uint8_t v___x_757_; 
v___x_756_ = lean_obj_once(&l_G2Num_PilotF5d_frameOk5___closed__0, &l_G2Num_PilotF5d_frameOk5___closed__0_once, _init_l_G2Num_PilotF5d_frameOk5___closed__0);
v___x_757_ = l_List_all___at___00G2Num_PilotF5d_frameOk5_spec__0(v_e_755_, v___x_756_);
return v___x_757_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_frameOk5___boxed(lean_object* v_e_758_){
_start:
{
uint8_t v_res_759_; lean_object* v_r_760_; 
v_res_759_ = l_G2Num_PilotF5d_frameOk5(v_e_758_);
v_r_760_ = lean_box(v_res_759_);
return v_r_760_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_sepf5(lean_object* v_c_761_, lean_object* v_a_762_, lean_object* v_b_763_){
_start:
{
lean_object* v_d_764_; lean_object* v_lo_765_; lean_object* v_hi_766_; lean_object* v___x_773_; uint8_t v___x_777_; 
v_d_764_ = l_G2Num_PilotF5c_TM_sub(v_a_762_, v_b_763_);
lean_inc_ref(v_d_764_);
v_lo_765_ = l_G2Num_PilotF5c_TM_lower(v_c_761_, v_d_764_);
v_hi_766_ = l_G2Num_PilotF5c_TM_upper(v_c_761_, v_d_764_);
v___x_773_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0);
v___x_777_ = lean_int_dec_lt(v___x_773_, v_lo_765_);
if (v___x_777_ == 0)
{
goto v___jp_774_;
}
else
{
uint8_t v___x_778_; 
v___x_778_ = lean_int_dec_lt(v___x_773_, v_hi_766_);
if (v___x_778_ == 0)
{
goto v___jp_774_;
}
else
{
goto v___jp_767_;
}
}
v___jp_767_:
{
lean_object* v___x_768_; lean_object* v___x_769_; uint8_t v___x_770_; 
v___x_768_ = lean_nat_abs(v_lo_765_);
lean_dec(v_lo_765_);
v___x_769_ = lean_nat_abs(v_hi_766_);
lean_dec(v_hi_766_);
v___x_770_ = lean_nat_dec_le(v___x_768_, v___x_769_);
if (v___x_770_ == 0)
{
lean_object* v___x_771_; 
lean_dec(v___x_768_);
v___x_771_ = lean_nat_to_int(v___x_769_);
return v___x_771_;
}
else
{
lean_object* v___x_772_; 
lean_dec(v___x_769_);
v___x_772_ = lean_nat_to_int(v___x_768_);
return v___x_772_;
}
}
v___jp_774_:
{
uint8_t v___x_775_; 
v___x_775_ = lean_int_dec_lt(v_lo_765_, v___x_773_);
if (v___x_775_ == 0)
{
lean_dec(v_hi_766_);
lean_dec(v_lo_765_);
return v___x_773_;
}
else
{
uint8_t v___x_776_; 
v___x_776_ = lean_int_dec_lt(v_hi_766_, v___x_773_);
if (v___x_776_ == 0)
{
lean_dec(v_hi_766_);
lean_dec(v_lo_765_);
return v___x_773_;
}
else
{
goto v___jp_767_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_sepf5___boxed(lean_object* v_c_779_, lean_object* v_a_780_, lean_object* v_b_781_){
_start:
{
lean_object* v_res_782_; 
v_res_782_ = l_G2Num_PilotF5d_sepf5(v_c_779_, v_a_780_, v_b_781_);
lean_dec_ref(v_c_779_);
return v_res_782_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_gapBody_spec__0(lean_object* v_k_783_, lean_object* v_e_784_, lean_object* v_rr_785_, lean_object* v_x_786_, lean_object* v_x_787_){
_start:
{
if (lean_obj_tag(v_x_787_) == 0)
{
lean_dec_ref(v_rr_785_);
lean_dec_ref(v_e_784_);
return v_x_786_;
}
else
{
lean_object* v_head_788_; lean_object* v_tail_789_; uint8_t v___x_790_; 
v_head_788_ = lean_ctor_get(v_x_787_, 0);
lean_inc(v_head_788_);
v_tail_789_ = lean_ctor_get(v_x_787_, 1);
lean_inc(v_tail_789_);
lean_dec_ref_known(v_x_787_, 2);
v___x_790_ = lean_nat_dec_eq(v_head_788_, v_k_783_);
if (v___x_790_ == 0)
{
lean_object* v_p_791_; lean_object* v_c_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; uint8_t v___x_798_; 
v_p_791_ = lean_ctor_get(v_e_784_, 0);
v_c_792_ = lean_ctor_get(v_p_791_, 1);
lean_inc_ref_n(v_e_784_, 2);
v___x_793_ = l_G2Num_PilotF5d_frRhoF(v_e_784_, v_k_783_);
v___x_794_ = l_G2Num_PilotF5d_frRhoF(v_e_784_, v_head_788_);
v___x_795_ = l_G2Num_PilotF5d_sepf5(v_c_792_, v___x_793_, v___x_794_);
lean_inc_ref(v_rr_785_);
v___x_796_ = lean_apply_1(v_rr_785_, v_head_788_);
v___x_797_ = lean_int_sub(v___x_795_, v___x_796_);
lean_dec(v___x_796_);
lean_dec(v___x_795_);
v___x_798_ = lean_int_dec_le(v_x_786_, v___x_797_);
if (v___x_798_ == 0)
{
lean_dec(v_x_786_);
v_x_786_ = v___x_797_;
v_x_787_ = v_tail_789_;
goto _start;
}
else
{
lean_dec(v___x_797_);
v_x_787_ = v_tail_789_;
goto _start;
}
}
else
{
lean_dec(v_head_788_);
v_x_787_ = v_tail_789_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_gapBody_spec__0___boxed(lean_object* v_k_802_, lean_object* v_e_803_, lean_object* v_rr_804_, lean_object* v_x_805_, lean_object* v_x_806_){
_start:
{
lean_object* v_res_807_; 
v_res_807_ = l_List_foldl___at___00G2Num_PilotF5d_gapBody_spec__0(v_k_802_, v_e_803_, v_rr_804_, v_x_805_, v_x_806_);
lean_dec(v_k_802_);
return v_res_807_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_gapBody(lean_object* v_e_808_, lean_object* v_rr_809_, lean_object* v_lam5_810_, lean_object* v_k_811_){
_start:
{
lean_object* v___x_812_; lean_object* v_p_813_; lean_object* v_c_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; uint8_t v___x_822_; 
v___x_812_ = lean_obj_once(&l_G2Num_PilotF5d_frameOk5___closed__0, &l_G2Num_PilotF5d_frameOk5___closed__0_once, _init_l_G2Num_PilotF5d_frameOk5___closed__0);
v_p_813_ = lean_ctor_get(v_e_808_, 0);
v_c_814_ = lean_ctor_get(v_p_813_, 1);
v___x_815_ = l_G2Num_PilotF5c_SI_BIG;
lean_inc_ref_n(v_e_808_, 2);
v___x_816_ = l_List_foldl___at___00G2Num_PilotF5d_gapBody_spec__0(v_k_811_, v_e_808_, v_rr_809_, v___x_815_, v___x_812_);
v___x_817_ = l_G2Num_PilotF5d_frRhoF(v_e_808_, v_k_811_);
v___x_818_ = l_G2Num_PilotF5c_TM_lower(v_c_814_, v___x_817_);
v___x_819_ = l_G2Num_PilotF5d_frRkF(v_e_808_, v_k_811_);
v___x_820_ = lean_int_sub(v___x_818_, v___x_819_);
lean_dec(v___x_819_);
lean_dec(v___x_818_);
v___x_821_ = lean_int_sub(v___x_820_, v_lam5_810_);
lean_dec(v___x_820_);
v___x_822_ = lean_int_dec_le(v___x_816_, v___x_821_);
if (v___x_822_ == 0)
{
lean_dec(v___x_816_);
return v___x_821_;
}
else
{
lean_dec(v___x_821_);
return v___x_816_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_gapBody___boxed(lean_object* v_e_823_, lean_object* v_rr_824_, lean_object* v_lam5_825_, lean_object* v_k_826_){
_start:
{
lean_object* v_res_827_; 
v_res_827_ = l_G2Num_PilotF5d_gapBody(v_e_823_, v_rr_824_, v_lam5_825_, v_k_826_);
lean_dec(v_k_826_);
lean_dec(v_lam5_825_);
return v_res_827_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__1(lean_object* v_e_828_, lean_object* v_c_829_, size_t v_sz_830_, size_t v_i_831_, lean_object* v_bs_832_){
_start:
{
uint8_t v___x_833_; 
v___x_833_ = lean_usize_dec_lt(v_i_831_, v_sz_830_);
if (v___x_833_ == 0)
{
return v_bs_832_;
}
else
{
lean_object* v_v_834_; lean_object* v___x_835_; lean_object* v_bs_x27_836_; lean_object* v___x_837_; lean_object* v___x_838_; size_t v___x_839_; size_t v___x_840_; lean_object* v___x_841_; 
v_v_834_ = lean_array_uget(v_bs_832_, v_i_831_);
v___x_835_ = lean_unsigned_to_nat(0u);
v_bs_x27_836_ = lean_array_uset(v_bs_832_, v_i_831_, v___x_835_);
v___x_837_ = l_G2Num_PilotF5d_frDenF(v_e_828_, v_v_834_);
lean_dec(v_v_834_);
v___x_838_ = l_G2Num_PilotF5c_TM_lower(v_c_829_, v___x_837_);
v___x_839_ = ((size_t)1ULL);
v___x_840_ = lean_usize_add(v_i_831_, v___x_839_);
v___x_841_ = lean_array_uset(v_bs_x27_836_, v_i_831_, v___x_838_);
v_i_831_ = v___x_840_;
v_bs_832_ = v___x_841_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__1___boxed(lean_object* v_e_843_, lean_object* v_c_844_, lean_object* v_sz_845_, lean_object* v_i_846_, lean_object* v_bs_847_){
_start:
{
size_t v_sz_boxed_848_; size_t v_i_boxed_849_; lean_object* v_res_850_; 
v_sz_boxed_848_ = lean_unbox_usize(v_sz_845_);
lean_dec(v_sz_845_);
v_i_boxed_849_ = lean_unbox_usize(v_i_846_);
lean_dec(v_i_846_);
v_res_850_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__1(v_e_843_, v_c_844_, v_sz_boxed_848_, v_i_boxed_849_, v_bs_847_);
lean_dec_ref(v_c_844_);
lean_dec_ref(v_e_843_);
return v_res_850_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__0(lean_object* v_e_851_, lean_object* v_c_852_, size_t v_sz_853_, size_t v_i_854_, lean_object* v_bs_855_){
_start:
{
uint8_t v___x_856_; 
v___x_856_ = lean_usize_dec_lt(v_i_854_, v_sz_853_);
if (v___x_856_ == 0)
{
lean_dec_ref(v_c_852_);
lean_dec_ref(v_e_851_);
return v_bs_855_;
}
else
{
lean_object* v_v_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v_ck_861_; lean_object* v_a0_862_; lean_object* v_a1_863_; lean_object* v_a2_864_; lean_object* v___x_865_; lean_object* v_bs_x27_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; size_t v___x_879_; size_t v___x_880_; lean_object* v___x_881_; 
v_v_857_ = lean_array_uget_borrowed(v_bs_855_, v_i_854_);
lean_inc_ref(v_e_851_);
v___x_858_ = l_G2Num_PilotF5d_frRhoF(v_e_851_, v_v_857_);
v___x_859_ = l_G2Num_PilotF5d_frDenF(v_e_851_, v_v_857_);
lean_inc_ref_n(v_c_852_, 2);
v___x_860_ = l_G2Num_PilotF5c_TM_inv(v_c_852_, v___x_859_);
v_ck_861_ = l_G2Num_PilotF5c_TM_mul(v_c_852_, v___x_858_, v___x_860_);
v_a0_862_ = lean_ctor_get(v_ck_861_, 0);
lean_inc_ref(v_a0_862_);
v_a1_863_ = lean_ctor_get(v_ck_861_, 1);
lean_inc_ref(v_a1_863_);
v_a2_864_ = lean_ctor_get(v_ck_861_, 2);
lean_inc_ref(v_a2_864_);
lean_dec_ref(v_ck_861_);
v___x_865_ = lean_unsigned_to_nat(0u);
v_bs_x27_866_ = lean_array_uset(v_bs_855_, v_i_854_, v___x_865_);
v___x_867_ = l_G2Num_PilotF5c_TM_mid(v_a0_862_);
lean_dec_ref(v_a0_862_);
v___x_868_ = l_G2Num_PilotF5c_SQP;
v___x_869_ = lean_int_ediv(v___x_867_, v___x_868_);
lean_dec(v___x_867_);
v___x_870_ = l_G2Num_PilotF5c_TM_mid(v_a1_863_);
lean_dec_ref(v_a1_863_);
v___x_871_ = lean_int_ediv(v___x_870_, v___x_868_);
lean_dec(v___x_870_);
v___x_872_ = l_G2Num_PilotF5c_TM_mid(v_a2_864_);
lean_dec_ref(v_a2_864_);
v___x_873_ = lean_int_ediv(v___x_872_, v___x_868_);
lean_dec(v___x_872_);
v___x_874_ = lean_unsigned_to_nat(3u);
v___x_875_ = lean_mk_empty_array_with_capacity(v___x_874_);
v___x_876_ = lean_array_push(v___x_875_, v___x_869_);
v___x_877_ = lean_array_push(v___x_876_, v___x_871_);
v___x_878_ = lean_array_push(v___x_877_, v___x_873_);
v___x_879_ = ((size_t)1ULL);
v___x_880_ = lean_usize_add(v_i_854_, v___x_879_);
v___x_881_ = lean_array_uset(v_bs_x27_866_, v_i_854_, v___x_878_);
v_i_854_ = v___x_880_;
v_bs_855_ = v___x_881_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__0___boxed(lean_object* v_e_883_, lean_object* v_c_884_, lean_object* v_sz_885_, lean_object* v_i_886_, lean_object* v_bs_887_){
_start:
{
size_t v_sz_boxed_888_; size_t v_i_boxed_889_; lean_object* v_res_890_; 
v_sz_boxed_888_ = lean_unbox_usize(v_sz_885_);
lean_dec(v_sz_885_);
v_i_boxed_889_ = lean_unbox_usize(v_i_886_);
lean_dec(v_i_886_);
v_res_890_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__0(v_e_883_, v_c_884_, v_sz_boxed_888_, v_i_boxed_889_, v_bs_887_);
return v_res_890_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__3(lean_object* v_e_891_, lean_object* v_sq_892_, size_t v_sz_893_, size_t v_i_894_, lean_object* v_bs_895_){
_start:
{
uint8_t v___x_896_; 
v___x_896_ = lean_usize_dec_lt(v_i_894_, v_sz_893_);
if (v___x_896_ == 0)
{
lean_dec_ref(v_e_891_);
return v_bs_895_;
}
else
{
lean_object* v___x_897_; lean_object* v_v_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v_hi_903_; lean_object* v___x_904_; lean_object* v_bs_x27_905_; size_t v___x_906_; size_t v___x_907_; lean_object* v___x_908_; 
v___x_897_ = l_G2Num_PilotF5c_instInhabitedSI_default;
v_v_898_ = lean_array_uget_borrowed(v_bs_895_, v_i_894_);
lean_inc_ref(v_e_891_);
v___x_899_ = l_G2Num_PilotF5d_frRkF(v_e_891_, v_v_898_);
lean_inc(v___x_899_);
v___x_900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_900_, 0, v___x_899_);
lean_ctor_set(v___x_900_, 1, v___x_899_);
v___x_901_ = lean_array_get_borrowed(v___x_897_, v_sq_892_, v_v_898_);
lean_inc(v___x_901_);
v___x_902_ = l_G2Num_PilotF5c_SI_div(v___x_900_, v___x_901_);
v_hi_903_ = lean_ctor_get(v___x_902_, 1);
lean_inc(v_hi_903_);
lean_dec_ref(v___x_902_);
v___x_904_ = lean_unsigned_to_nat(0u);
v_bs_x27_905_ = lean_array_uset(v_bs_895_, v_i_894_, v___x_904_);
v___x_906_ = ((size_t)1ULL);
v___x_907_ = lean_usize_add(v_i_894_, v___x_906_);
v___x_908_ = lean_array_uset(v_bs_x27_905_, v_i_894_, v_hi_903_);
v_i_894_ = v___x_907_;
v_bs_895_ = v___x_908_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__3___boxed(lean_object* v_e_910_, lean_object* v_sq_911_, lean_object* v_sz_912_, lean_object* v_i_913_, lean_object* v_bs_914_){
_start:
{
size_t v_sz_boxed_915_; size_t v_i_boxed_916_; lean_object* v_res_917_; 
v_sz_boxed_915_ = lean_unbox_usize(v_sz_912_);
lean_dec(v_sz_912_);
v_i_boxed_916_ = lean_unbox_usize(v_i_913_);
lean_dec(v_i_913_);
v_res_917_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__3(v_e_910_, v_sq_911_, v_sz_boxed_915_, v_i_boxed_916_, v_bs_914_);
lean_dec_ref(v_sq_911_);
return v_res_917_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__4___lam__0(lean_object* v___x_918_, lean_object* v_e_919_, lean_object* v_c_920_, lean_object* v___x_921_, lean_object* v_rr_922_, lean_object* v_k_923_){
_start:
{
uint8_t v___x_924_; 
v___x_924_ = lean_nat_dec_lt(v_k_923_, v___x_918_);
if (v___x_924_ == 0)
{
lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v_hi_932_; 
lean_inc_ref(v_e_919_);
v___x_925_ = l_G2Num_PilotF5d_frRkF(v_e_919_, v_k_923_);
lean_inc(v___x_925_);
v___x_926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_926_, 0, v___x_925_);
lean_ctor_set(v___x_926_, 1, v___x_925_);
v___x_927_ = l_G2Num_PilotF5d_frDenF(v_e_919_, v_k_923_);
lean_dec_ref(v_e_919_);
v___x_928_ = l_G2Num_PilotF5c_TM_lower(v_c_920_, v___x_927_);
lean_inc(v___x_928_);
v___x_929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_929_, 0, v___x_928_);
lean_ctor_set(v___x_929_, 1, v___x_928_);
v___x_930_ = l_G2Num_PilotF5c_SI_sqrt(v___x_929_);
lean_dec_ref_known(v___x_929_, 2);
v___x_931_ = l_G2Num_PilotF5c_SI_div(v___x_926_, v___x_930_);
v_hi_932_ = lean_ctor_get(v___x_931_, 1);
lean_inc(v_hi_932_);
lean_dec_ref(v___x_931_);
return v_hi_932_;
}
else
{
lean_object* v___x_933_; 
lean_dec_ref(v_e_919_);
v___x_933_ = lean_array_get_borrowed(v___x_921_, v_rr_922_, v_k_923_);
lean_inc(v___x_933_);
return v___x_933_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__4___lam__0___boxed(lean_object* v___x_934_, lean_object* v_e_935_, lean_object* v_c_936_, lean_object* v___x_937_, lean_object* v_rr_938_, lean_object* v_k_939_){
_start:
{
lean_object* v_res_940_; 
v_res_940_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__4___lam__0(v___x_934_, v_e_935_, v_c_936_, v___x_937_, v_rr_938_, v_k_939_);
lean_dec(v_k_939_);
lean_dec_ref(v_rr_938_);
lean_dec(v___x_937_);
lean_dec_ref(v_c_936_);
lean_dec(v___x_934_);
return v_res_940_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__4(lean_object* v_e_941_, lean_object* v_c_942_, lean_object* v_rr_943_, lean_object* v_lam5_944_, size_t v_sz_945_, size_t v_i_946_, lean_object* v_bs_947_){
_start:
{
uint8_t v___x_948_; 
v___x_948_ = lean_usize_dec_lt(v_i_946_, v_sz_945_);
if (v___x_948_ == 0)
{
lean_dec_ref(v_rr_943_);
lean_dec_ref(v_c_942_);
lean_dec_ref(v_e_941_);
return v_bs_947_;
}
else
{
lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v_rrL_951_; lean_object* v_v_952_; lean_object* v___x_953_; lean_object* v_bs_x27_954_; lean_object* v___x_955_; size_t v___x_956_; size_t v___x_957_; lean_object* v___x_958_; 
v___x_949_ = lean_unsigned_to_nat(4u);
v___x_950_ = l_Int_instInhabited;
lean_inc_ref(v_rr_943_);
lean_inc_ref(v_c_942_);
lean_inc_ref_n(v_e_941_, 2);
v_rrL_951_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__4___lam__0___boxed), 6, 5);
lean_closure_set(v_rrL_951_, 0, v___x_949_);
lean_closure_set(v_rrL_951_, 1, v_e_941_);
lean_closure_set(v_rrL_951_, 2, v_c_942_);
lean_closure_set(v_rrL_951_, 3, v___x_950_);
lean_closure_set(v_rrL_951_, 4, v_rr_943_);
v_v_952_ = lean_array_uget(v_bs_947_, v_i_946_);
v___x_953_ = lean_unsigned_to_nat(0u);
v_bs_x27_954_ = lean_array_uset(v_bs_947_, v_i_946_, v___x_953_);
v___x_955_ = l_G2Num_PilotF5d_gapBody(v_e_941_, v_rrL_951_, v_lam5_944_, v_v_952_);
lean_dec(v_v_952_);
v___x_956_ = ((size_t)1ULL);
v___x_957_ = lean_usize_add(v_i_946_, v___x_956_);
v___x_958_ = lean_array_uset(v_bs_x27_954_, v_i_946_, v___x_955_);
v_i_946_ = v___x_957_;
v_bs_947_ = v___x_958_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__4___boxed(lean_object* v_e_960_, lean_object* v_c_961_, lean_object* v_rr_962_, lean_object* v_lam5_963_, lean_object* v_sz_964_, lean_object* v_i_965_, lean_object* v_bs_966_){
_start:
{
size_t v_sz_boxed_967_; size_t v_i_boxed_968_; lean_object* v_res_969_; 
v_sz_boxed_967_ = lean_unbox_usize(v_sz_964_);
lean_dec(v_sz_964_);
v_i_boxed_968_ = lean_unbox_usize(v_i_965_);
lean_dec(v_i_965_);
v_res_969_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__4(v_e_960_, v_c_961_, v_rr_962_, v_lam5_963_, v_sz_boxed_967_, v_i_boxed_968_, v_bs_966_);
lean_dec(v_lam5_963_);
return v_res_969_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__2(lean_object* v_dl_970_, size_t v_sz_971_, size_t v_i_972_, lean_object* v_bs_973_){
_start:
{
uint8_t v___x_974_; 
v___x_974_ = lean_usize_dec_lt(v_i_972_, v_sz_971_);
if (v___x_974_ == 0)
{
return v_bs_973_;
}
else
{
lean_object* v___x_975_; lean_object* v_v_976_; lean_object* v___x_977_; lean_object* v_bs_x27_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; size_t v___x_982_; size_t v___x_983_; lean_object* v___x_984_; 
v___x_975_ = l_Int_instInhabited;
v_v_976_ = lean_array_uget(v_bs_973_, v_i_972_);
v___x_977_ = lean_unsigned_to_nat(0u);
v_bs_x27_978_ = lean_array_uset(v_bs_973_, v_i_972_, v___x_977_);
v___x_979_ = lean_array_get_borrowed(v___x_975_, v_dl_970_, v_v_976_);
lean_dec(v_v_976_);
lean_inc_n(v___x_979_, 2);
v___x_980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_980_, 0, v___x_979_);
lean_ctor_set(v___x_980_, 1, v___x_979_);
v___x_981_ = l_G2Num_PilotF5c_SI_sqrt(v___x_980_);
lean_dec_ref_known(v___x_980_, 2);
v___x_982_ = ((size_t)1ULL);
v___x_983_ = lean_usize_add(v_i_972_, v___x_982_);
v___x_984_ = lean_array_uset(v_bs_x27_978_, v_i_972_, v___x_981_);
v_i_972_ = v___x_983_;
v_bs_973_ = v___x_984_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__2___boxed(lean_object* v_dl_986_, lean_object* v_sz_987_, lean_object* v_i_988_, lean_object* v_bs_989_){
_start:
{
size_t v_sz_boxed_990_; size_t v_i_boxed_991_; lean_object* v_res_992_; 
v_sz_boxed_990_ = lean_unbox_usize(v_sz_987_);
lean_dec(v_sz_987_);
v_i_boxed_991_ = lean_unbox_usize(v_i_988_);
lean_dec(v_i_988_);
v_res_992_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__2(v_dl_986_, v_sz_boxed_990_, v_i_boxed_991_, v_bs_989_);
lean_dec_ref(v_dl_986_);
return v_res_992_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_r2Of(lean_object* v_e_993_){
_start:
{
lean_object* v_p_994_; lean_object* v_c_995_; lean_object* v_cf_996_; lean_object* v_PT_997_; lean_object* v_BL_998_; lean_object* v_V_999_; lean_object* v___x_1000_; size_t v_sz_1001_; size_t v___x_1002_; lean_object* v_Cf_1003_; lean_object* v___x_1004_; lean_object* v_fst_1005_; lean_object* v_dl_1006_; lean_object* v_sq_1007_; lean_object* v_rr_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; 
v_p_994_ = lean_ctor_get(v_e_993_, 0);
v_c_995_ = lean_ctor_get(v_p_994_, 1);
v_cf_996_ = lean_ctor_get(v_p_994_, 2);
v_PT_997_ = lean_ctor_get(v_p_994_, 14);
v_BL_998_ = lean_ctor_get(v_p_994_, 15);
v_V_999_ = lean_ctor_get(v_p_994_, 16);
v___x_1000_ = lean_obj_once(&l_G2Num_PilotF5d_r0Of___closed__0, &l_G2Num_PilotF5d_r0Of___closed__0_once, _init_l_G2Num_PilotF5d_r0Of___closed__0);
v_sz_1001_ = lean_usize_once(&l_G2Num_PilotF5d_r0Of___closed__1, &l_G2Num_PilotF5d_r0Of___closed__1_once, _init_l_G2Num_PilotF5d_r0Of___closed__1);
v___x_1002_ = ((size_t)0ULL);
lean_inc_ref_n(v_c_995_, 2);
lean_inc_ref_n(v_e_993_, 3);
v_Cf_1003_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__0(v_e_993_, v_c_995_, v_sz_1001_, v___x_1002_, v___x_1000_);
lean_inc_ref(v_V_999_);
lean_inc_ref(v_cf_996_);
v___x_1004_ = l_G2Num_PilotF5c_lam5Frob(v_cf_996_, v_c_995_, v_PT_997_, v_BL_998_, v_V_999_, v_Cf_1003_);
lean_dec_ref(v_Cf_1003_);
v_fst_1005_ = lean_ctor_get(v___x_1004_, 0);
lean_inc(v_fst_1005_);
lean_dec_ref(v___x_1004_);
v_dl_1006_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__1(v_e_993_, v_c_995_, v_sz_1001_, v___x_1002_, v___x_1000_);
v_sq_1007_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__2(v_dl_1006_, v_sz_1001_, v___x_1002_, v___x_1000_);
v_rr_1008_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__3(v_e_993_, v_sq_1007_, v_sz_1001_, v___x_1002_, v___x_1000_);
lean_inc_ref(v_rr_1008_);
v___x_1009_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r2Of_spec__4(v_e_993_, v_c_995_, v_rr_1008_, v_fst_1005_, v_sz_1001_, v___x_1002_, v___x_1000_);
v___x_1010_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1010_, 0, v_e_993_);
lean_ctor_set(v___x_1010_, 1, v_fst_1005_);
lean_ctor_set(v___x_1010_, 2, v_dl_1006_);
lean_ctor_set(v___x_1010_, 3, v_sq_1007_);
lean_ctor_set(v___x_1010_, 4, v_rr_1008_);
lean_ctor_set(v___x_1010_, 5, v___x_1009_);
return v___x_1010_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_denloF(lean_object* v_e_1011_, lean_object* v_k_1012_){
_start:
{
lean_object* v___x_1013_; uint8_t v___x_1014_; 
v___x_1013_ = lean_unsigned_to_nat(4u);
v___x_1014_ = lean_nat_dec_lt(v_k_1012_, v___x_1013_);
if (v___x_1014_ == 0)
{
lean_object* v_p_1015_; lean_object* v_p_1016_; lean_object* v_c_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; 
v_p_1015_ = lean_ctor_get(v_e_1011_, 0);
v_p_1016_ = lean_ctor_get(v_p_1015_, 0);
v_c_1017_ = lean_ctor_get(v_p_1016_, 1);
v___x_1018_ = l_G2Num_PilotF5d_frDenF(v_p_1015_, v_k_1012_);
v___x_1019_ = l_G2Num_PilotF5c_TM_lower(v_c_1017_, v___x_1018_);
return v___x_1019_;
}
else
{
lean_object* v_denloA_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; 
v_denloA_1020_ = lean_ctor_get(v_e_1011_, 2);
v___x_1021_ = l_Int_instInhabited;
v___x_1022_ = lean_array_get_borrowed(v___x_1021_, v_denloA_1020_, v_k_1012_);
lean_inc(v___x_1022_);
return v___x_1022_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_denloF___boxed(lean_object* v_e_1023_, lean_object* v_k_1024_){
_start:
{
lean_object* v_res_1025_; 
v_res_1025_ = l_G2Num_PilotF5d_denloF(v_e_1023_, v_k_1024_);
lean_dec(v_k_1024_);
lean_dec_ref(v_e_1023_);
return v_res_1025_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_sqdF(lean_object* v_e_1026_, lean_object* v_k_1027_){
_start:
{
lean_object* v___x_1028_; uint8_t v___x_1029_; 
v___x_1028_ = lean_unsigned_to_nat(4u);
v___x_1029_ = lean_nat_dec_lt(v_k_1027_, v___x_1028_);
if (v___x_1029_ == 0)
{
lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; 
v___x_1030_ = l_G2Num_PilotF5d_denloF(v_e_1026_, v_k_1027_);
lean_inc(v___x_1030_);
v___x_1031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1031_, 0, v___x_1030_);
lean_ctor_set(v___x_1031_, 1, v___x_1030_);
v___x_1032_ = l_G2Num_PilotF5c_SI_sqrt(v___x_1031_);
lean_dec_ref_known(v___x_1031_, 2);
return v___x_1032_;
}
else
{
lean_object* v_sqdA_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; 
v_sqdA_1033_ = lean_ctor_get(v_e_1026_, 3);
v___x_1034_ = l_G2Num_PilotF5c_instInhabitedSI_default;
v___x_1035_ = lean_array_get_borrowed(v___x_1034_, v_sqdA_1033_, v_k_1027_);
lean_inc(v___x_1035_);
return v___x_1035_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_sqdF___boxed(lean_object* v_e_1036_, lean_object* v_k_1037_){
_start:
{
lean_object* v_res_1038_; 
v_res_1038_ = l_G2Num_PilotF5d_sqdF(v_e_1036_, v_k_1037_);
lean_dec(v_k_1037_);
lean_dec_ref(v_e_1036_);
return v_res_1038_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_rrF(lean_object* v_e_1039_, lean_object* v_k_1040_){
_start:
{
lean_object* v___x_1041_; uint8_t v___x_1042_; 
v___x_1041_ = lean_unsigned_to_nat(4u);
v___x_1042_ = lean_nat_dec_lt(v_k_1040_, v___x_1041_);
if (v___x_1042_ == 0)
{
lean_object* v_p_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v_hi_1048_; 
v_p_1043_ = lean_ctor_get(v_e_1039_, 0);
lean_inc_ref(v_p_1043_);
v___x_1044_ = l_G2Num_PilotF5d_frRkF(v_p_1043_, v_k_1040_);
lean_inc(v___x_1044_);
v___x_1045_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1045_, 0, v___x_1044_);
lean_ctor_set(v___x_1045_, 1, v___x_1044_);
v___x_1046_ = l_G2Num_PilotF5d_sqdF(v_e_1039_, v_k_1040_);
lean_dec_ref(v_e_1039_);
v___x_1047_ = l_G2Num_PilotF5c_SI_div(v___x_1045_, v___x_1046_);
v_hi_1048_ = lean_ctor_get(v___x_1047_, 1);
lean_inc(v_hi_1048_);
lean_dec_ref(v___x_1047_);
return v_hi_1048_;
}
else
{
lean_object* v_rrA_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; 
v_rrA_1049_ = lean_ctor_get(v_e_1039_, 4);
lean_inc_ref(v_rrA_1049_);
lean_dec_ref(v_e_1039_);
v___x_1050_ = l_Int_instInhabited;
v___x_1051_ = lean_array_get(v___x_1050_, v_rrA_1049_, v_k_1040_);
lean_dec_ref(v_rrA_1049_);
return v___x_1051_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_rrF___boxed(lean_object* v_e_1052_, lean_object* v_k_1053_){
_start:
{
lean_object* v_res_1054_; 
v_res_1054_ = l_G2Num_PilotF5d_rrF(v_e_1052_, v_k_1053_);
lean_dec(v_k_1053_);
return v_res_1054_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_gapF(lean_object* v_e_1055_, lean_object* v_k_1056_){
_start:
{
lean_object* v___x_1057_; uint8_t v___x_1058_; 
v___x_1057_ = lean_unsigned_to_nat(4u);
v___x_1058_ = lean_nat_dec_lt(v_k_1056_, v___x_1057_);
if (v___x_1058_ == 0)
{
lean_object* v_p_1059_; lean_object* v_lam5_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; 
v_p_1059_ = lean_ctor_get(v_e_1055_, 0);
lean_inc_ref(v_p_1059_);
v_lam5_1060_ = lean_ctor_get(v_e_1055_, 1);
lean_inc(v_lam5_1060_);
v___x_1061_ = lean_alloc_closure((void*)(l_G2Num_PilotF5d_rrF___boxed), 2, 1);
lean_closure_set(v___x_1061_, 0, v_e_1055_);
v___x_1062_ = l_G2Num_PilotF5d_gapBody(v_p_1059_, v___x_1061_, v_lam5_1060_, v_k_1056_);
lean_dec(v_lam5_1060_);
return v___x_1062_;
}
else
{
lean_object* v_gapA_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; 
v_gapA_1063_ = lean_ctor_get(v_e_1055_, 5);
lean_inc_ref(v_gapA_1063_);
lean_dec_ref(v_e_1055_);
v___x_1064_ = l_Int_instInhabited;
v___x_1065_ = lean_array_get(v___x_1064_, v_gapA_1063_, v_k_1056_);
lean_dec_ref(v_gapA_1063_);
return v___x_1065_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_gapF___boxed(lean_object* v_e_1066_, lean_object* v_k_1067_){
_start:
{
lean_object* v_res_1068_; 
v_res_1068_ = l_G2Num_PilotF5d_gapF(v_e_1066_, v_k_1067_);
lean_dec(v_k_1067_);
return v_res_1068_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_PilotF5d_disjoint5_spec__0(lean_object* v_e_1069_, lean_object* v_k_1070_, lean_object* v_x_1071_){
_start:
{
if (lean_obj_tag(v_x_1071_) == 0)
{
uint8_t v___x_1072_; 
lean_dec_ref(v_e_1069_);
v___x_1072_ = 1;
return v___x_1072_;
}
else
{
lean_object* v_p_1073_; lean_object* v_p_1074_; lean_object* v_head_1075_; lean_object* v_tail_1076_; lean_object* v_c_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; uint8_t v___x_1084_; 
v_p_1073_ = lean_ctor_get(v_e_1069_, 0);
v_p_1074_ = lean_ctor_get(v_p_1073_, 0);
v_head_1075_ = lean_ctor_get(v_x_1071_, 0);
v_tail_1076_ = lean_ctor_get(v_x_1071_, 1);
v_c_1077_ = lean_ctor_get(v_p_1074_, 1);
lean_inc_ref_n(v_e_1069_, 2);
v___x_1078_ = l_G2Num_PilotF5d_rrF(v_e_1069_, v_k_1070_);
v___x_1079_ = l_G2Num_PilotF5d_rrF(v_e_1069_, v_head_1075_);
v___x_1080_ = lean_int_add(v___x_1078_, v___x_1079_);
lean_dec(v___x_1079_);
lean_dec(v___x_1078_);
lean_inc_ref_n(v_p_1073_, 2);
v___x_1081_ = l_G2Num_PilotF5d_frRhoF(v_p_1073_, v_k_1070_);
v___x_1082_ = l_G2Num_PilotF5d_frRhoF(v_p_1073_, v_head_1075_);
v___x_1083_ = l_G2Num_PilotF5d_sepf5(v_c_1077_, v___x_1081_, v___x_1082_);
v___x_1084_ = lean_int_dec_lt(v___x_1080_, v___x_1083_);
lean_dec(v___x_1083_);
lean_dec(v___x_1080_);
if (v___x_1084_ == 0)
{
lean_dec_ref(v_e_1069_);
return v___x_1084_;
}
else
{
v_x_1071_ = v_tail_1076_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_PilotF5d_disjoint5_spec__0___boxed(lean_object* v_e_1086_, lean_object* v_k_1087_, lean_object* v_x_1088_){
_start:
{
uint8_t v_res_1089_; lean_object* v_r_1090_; 
v_res_1089_ = l_List_all___at___00G2Num_PilotF5d_disjoint5_spec__0(v_e_1086_, v_k_1087_, v_x_1088_);
lean_dec(v_x_1088_);
lean_dec(v_k_1087_);
v_r_1090_ = lean_box(v_res_1089_);
return v_r_1090_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_PilotF5d_disjoint5_spec__1(lean_object* v_e_1091_, lean_object* v_x_1092_){
_start:
{
if (lean_obj_tag(v_x_1092_) == 0)
{
uint8_t v___x_1093_; 
lean_dec_ref(v_e_1091_);
v___x_1093_ = 1;
return v___x_1093_;
}
else
{
lean_object* v_head_1094_; lean_object* v_tail_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; uint8_t v___x_1103_; 
v_head_1094_ = lean_ctor_get(v_x_1092_, 0);
v_tail_1095_ = lean_ctor_get(v_x_1092_, 1);
v___x_1096_ = lean_unsigned_to_nat(1u);
v___x_1097_ = lean_nat_add(v_head_1094_, v___x_1096_);
v___x_1098_ = lean_unsigned_to_nat(3u);
v___x_1099_ = lean_nat_sub(v___x_1098_, v_head_1094_);
v___x_1100_ = lean_nat_add(v___x_1097_, v___x_1099_);
lean_dec(v___x_1097_);
v___x_1101_ = lean_box(0);
v___x_1102_ = l_List_range_x27TR_go(v___x_1096_, v___x_1099_, v___x_1100_, v___x_1101_);
lean_inc_ref(v_e_1091_);
v___x_1103_ = l_List_all___at___00G2Num_PilotF5d_disjoint5_spec__0(v_e_1091_, v_head_1094_, v___x_1102_);
lean_dec(v___x_1102_);
if (v___x_1103_ == 0)
{
lean_dec_ref(v_e_1091_);
return v___x_1103_;
}
else
{
v_x_1092_ = v_tail_1095_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_PilotF5d_disjoint5_spec__1___boxed(lean_object* v_e_1105_, lean_object* v_x_1106_){
_start:
{
uint8_t v_res_1107_; lean_object* v_r_1108_; 
v_res_1107_ = l_List_all___at___00G2Num_PilotF5d_disjoint5_spec__1(v_e_1105_, v_x_1106_);
lean_dec(v_x_1106_);
v_r_1108_ = lean_box(v_res_1107_);
return v_r_1108_;
}
}
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_disjoint5(lean_object* v_e_1109_){
_start:
{
lean_object* v___x_1110_; uint8_t v___x_1111_; 
v___x_1110_ = lean_obj_once(&l_G2Num_PilotF5d_frameOk5___closed__0, &l_G2Num_PilotF5d_frameOk5___closed__0_once, _init_l_G2Num_PilotF5d_frameOk5___closed__0);
v___x_1111_ = l_List_all___at___00G2Num_PilotF5d_disjoint5_spec__1(v_e_1109_, v___x_1110_);
return v___x_1111_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_disjoint5___boxed(lean_object* v_e_1112_){
_start:
{
uint8_t v_res_1113_; lean_object* v_r_1114_; 
v_res_1113_ = l_G2Num_PilotF5d_disjoint5(v_e_1112_);
v_r_1114_ = lean_box(v_res_1113_);
return v_r_1114_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_PilotF5d_gapsOk5_spec__1(lean_object* v_e_1115_, lean_object* v_x_1116_){
_start:
{
if (lean_obj_tag(v_x_1116_) == 0)
{
uint8_t v___x_1117_; 
lean_dec_ref(v_e_1115_);
v___x_1117_ = 1;
return v___x_1117_;
}
else
{
lean_object* v_head_1118_; lean_object* v_tail_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; uint8_t v___x_1122_; 
v_head_1118_ = lean_ctor_get(v_x_1116_, 0);
v_tail_1119_ = lean_ctor_get(v_x_1116_, 1);
v___x_1120_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0);
lean_inc_ref(v_e_1115_);
v___x_1121_ = l_G2Num_PilotF5d_gapF(v_e_1115_, v_head_1118_);
v___x_1122_ = lean_int_dec_lt(v___x_1120_, v___x_1121_);
lean_dec(v___x_1121_);
if (v___x_1122_ == 0)
{
lean_dec_ref(v_e_1115_);
return v___x_1122_;
}
else
{
v_x_1116_ = v_tail_1119_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_PilotF5d_gapsOk5_spec__1___boxed(lean_object* v_e_1124_, lean_object* v_x_1125_){
_start:
{
uint8_t v_res_1126_; lean_object* v_r_1127_; 
v_res_1126_ = l_List_all___at___00G2Num_PilotF5d_gapsOk5_spec__1(v_e_1124_, v_x_1125_);
lean_dec(v_x_1125_);
v_r_1127_ = lean_box(v_res_1126_);
return v_r_1127_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_PilotF5d_gapsOk5_spec__0(lean_object* v_e_1128_, lean_object* v_x_1129_){
_start:
{
if (lean_obj_tag(v_x_1129_) == 0)
{
uint8_t v___x_1130_; 
v___x_1130_ = 1;
return v___x_1130_;
}
else
{
lean_object* v_head_1131_; lean_object* v_tail_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; uint8_t v___x_1135_; 
v_head_1131_ = lean_ctor_get(v_x_1129_, 0);
v_tail_1132_ = lean_ctor_get(v_x_1129_, 1);
v___x_1133_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0);
v___x_1134_ = l_G2Num_PilotF5d_denloF(v_e_1128_, v_head_1131_);
v___x_1135_ = lean_int_dec_lt(v___x_1133_, v___x_1134_);
lean_dec(v___x_1134_);
if (v___x_1135_ == 0)
{
return v___x_1135_;
}
else
{
v_x_1129_ = v_tail_1132_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_PilotF5d_gapsOk5_spec__0___boxed(lean_object* v_e_1137_, lean_object* v_x_1138_){
_start:
{
uint8_t v_res_1139_; lean_object* v_r_1140_; 
v_res_1139_ = l_List_all___at___00G2Num_PilotF5d_gapsOk5_spec__0(v_e_1137_, v_x_1138_);
lean_dec(v_x_1138_);
lean_dec_ref(v_e_1137_);
v_r_1140_ = lean_box(v_res_1139_);
return v_r_1140_;
}
}
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_gapsOk5(lean_object* v_e_1141_){
_start:
{
uint8_t v___y_1143_; lean_object* v___x_1145_; uint8_t v___x_1146_; 
v___x_1145_ = lean_obj_once(&l_G2Num_PilotF5d_frameOk5___closed__0, &l_G2Num_PilotF5d_frameOk5___closed__0_once, _init_l_G2Num_PilotF5d_frameOk5___closed__0);
v___x_1146_ = l_List_all___at___00G2Num_PilotF5d_gapsOk5_spec__0(v_e_1141_, v___x_1145_);
if (v___x_1146_ == 0)
{
v___y_1143_ = v___x_1146_;
goto v___jp_1142_;
}
else
{
uint8_t v___x_1147_; 
lean_inc_ref(v_e_1141_);
v___x_1147_ = l_List_all___at___00G2Num_PilotF5d_gapsOk5_spec__1(v_e_1141_, v___x_1145_);
v___y_1143_ = v___x_1147_;
goto v___jp_1142_;
}
v___jp_1142_:
{
if (v___y_1143_ == 0)
{
lean_dec_ref(v_e_1141_);
return v___y_1143_;
}
else
{
uint8_t v___x_1144_; 
v___x_1144_ = l_G2Num_PilotF5d_disjoint5(v_e_1141_);
return v___x_1144_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_gapsOk5___boxed(lean_object* v_e_1148_){
_start:
{
uint8_t v_res_1149_; lean_object* v_r_1150_; 
v_res_1149_ = l_G2Num_PilotF5d_gapsOk5(v_e_1148_);
v_r_1150_ = lean_box(v_res_1149_);
return v_r_1150_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_lamTBody(lean_object* v_e_1151_, lean_object* v_taus_1152_, lean_object* v_cQ2_1153_, lean_object* v_k_1154_){
_start:
{
lean_object* v_p_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v_p_1162_; lean_object* v_c_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v_kt_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v_hi_1171_; lean_object* v_tr_1172_; lean_object* v_hi_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; 
v_p_1155_ = lean_ctor_get(v_e_1151_, 0);
lean_inc_ref_n(v_p_1155_, 2);
v___x_1156_ = l_G2Num_PilotF5d_frRkF(v_p_1155_, v_k_1154_);
lean_inc(v___x_1156_);
v___x_1157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1156_);
lean_ctor_set(v___x_1157_, 1, v___x_1156_);
lean_inc_ref(v_e_1151_);
v___x_1158_ = l_G2Num_PilotF5d_gapF(v_e_1151_, v_k_1154_);
lean_inc(v___x_1158_);
v___x_1159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1159_, 0, v___x_1158_);
lean_ctor_set(v___x_1159_, 1, v___x_1158_);
v___x_1160_ = l_G2Num_PilotF5d_denloF(v_e_1151_, v_k_1154_);
lean_dec_ref(v_e_1151_);
lean_inc(v___x_1160_);
v___x_1161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1161_, 0, v___x_1160_);
lean_ctor_set(v___x_1161_, 1, v___x_1160_);
v_p_1162_ = lean_ctor_get(v_p_1155_, 0);
v_c_1163_ = lean_ctor_get(v_p_1162_, 1);
lean_inc_ref(v_c_1163_);
lean_inc_ref(v___x_1157_);
v___x_1164_ = l_G2Num_PilotF5c_SI_mul(v___x_1157_, v___x_1157_);
lean_dec_ref_known(v___x_1157_, 2);
v___x_1165_ = l_G2Num_PilotF5c_SI_div(v___x_1164_, v___x_1159_);
v_kt_1166_ = l_G2Num_PilotF5c_SI_div(v___x_1165_, v___x_1161_);
v___x_1167_ = l_G2Num_PilotF5d_frRhoF(v_p_1155_, v_k_1154_);
lean_inc_ref(v___x_1167_);
v___x_1168_ = l_G2Num_PilotF5c_TM_lower(v_c_1163_, v___x_1167_);
lean_dec_ref(v_c_1163_);
v___x_1169_ = lean_int_sub(v___x_1168_, v_taus_1152_);
lean_dec(v___x_1168_);
lean_inc(v___x_1169_);
v___x_1170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1170_, 0, v___x_1169_);
lean_ctor_set(v___x_1170_, 1, v___x_1169_);
v_hi_1171_ = lean_ctor_get(v_kt_1166_, 1);
lean_inc(v_hi_1171_);
lean_dec_ref(v_kt_1166_);
v_tr_1172_ = l_G2Num_PilotF5c_SI_div(v_cQ2_1153_, v___x_1170_);
v_hi_1173_ = lean_ctor_get(v_tr_1172_, 1);
lean_inc(v_hi_1173_);
lean_dec_ref(v_tr_1172_);
v___x_1174_ = lean_int_add(v_hi_1171_, v_hi_1173_);
lean_dec(v_hi_1173_);
lean_dec(v_hi_1171_);
v___x_1175_ = l_G2Num_PilotF5c_TM_addball(v___x_1167_, v___x_1174_);
lean_dec(v___x_1174_);
return v___x_1175_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_lamTBody___boxed(lean_object* v_e_1176_, lean_object* v_taus_1177_, lean_object* v_cQ2_1178_, lean_object* v_k_1179_){
_start:
{
lean_object* v_res_1180_; 
v_res_1180_ = l_G2Num_PilotF5d_lamTBody(v_e_1176_, v_taus_1177_, v_cQ2_1178_, v_k_1179_);
lean_dec(v_k_1179_);
lean_dec(v_taus_1177_);
return v_res_1180_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r3Of_spec__0(lean_object* v_e_1181_, lean_object* v_taus_1182_, lean_object* v_cQ2_1183_, size_t v_sz_1184_, size_t v_i_1185_, lean_object* v_bs_1186_){
_start:
{
uint8_t v___x_1187_; 
v___x_1187_ = lean_usize_dec_lt(v_i_1185_, v_sz_1184_);
if (v___x_1187_ == 0)
{
lean_dec_ref(v_cQ2_1183_);
lean_dec_ref(v_e_1181_);
return v_bs_1186_;
}
else
{
lean_object* v_v_1188_; lean_object* v___x_1189_; lean_object* v_bs_x27_1190_; lean_object* v___x_1191_; size_t v___x_1192_; size_t v___x_1193_; lean_object* v___x_1194_; 
v_v_1188_ = lean_array_uget(v_bs_1186_, v_i_1185_);
v___x_1189_ = lean_unsigned_to_nat(0u);
v_bs_x27_1190_ = lean_array_uset(v_bs_1186_, v_i_1185_, v___x_1189_);
lean_inc_ref(v_cQ2_1183_);
lean_inc_ref(v_e_1181_);
v___x_1191_ = l_G2Num_PilotF5d_lamTBody(v_e_1181_, v_taus_1182_, v_cQ2_1183_, v_v_1188_);
lean_dec(v_v_1188_);
v___x_1192_ = ((size_t)1ULL);
v___x_1193_ = lean_usize_add(v_i_1185_, v___x_1192_);
v___x_1194_ = lean_array_uset(v_bs_x27_1190_, v_i_1185_, v___x_1191_);
v_i_1185_ = v___x_1193_;
v_bs_1186_ = v___x_1194_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r3Of_spec__0___boxed(lean_object* v_e_1196_, lean_object* v_taus_1197_, lean_object* v_cQ2_1198_, lean_object* v_sz_1199_, lean_object* v_i_1200_, lean_object* v_bs_1201_){
_start:
{
size_t v_sz_boxed_1202_; size_t v_i_boxed_1203_; lean_object* v_res_1204_; 
v_sz_boxed_1202_ = lean_unbox_usize(v_sz_1199_);
lean_dec(v_sz_1199_);
v_i_boxed_1203_ = lean_unbox_usize(v_i_1200_);
lean_dec(v_i_1200_);
v_res_1204_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r3Of_spec__0(v_e_1196_, v_taus_1197_, v_cQ2_1198_, v_sz_boxed_1202_, v_i_boxed_1203_, v_bs_1201_);
lean_dec(v_taus_1197_);
return v_res_1204_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_r3Of(lean_object* v_e_1205_){
_start:
{
lean_object* v_p_1206_; lean_object* v_p_1207_; lean_object* v_iv_1208_; lean_object* v_lam5_1209_; lean_object* v_c_1210_; lean_object* v_cf_1211_; lean_object* v_st_1212_; lean_object* v_kap_1213_; lean_object* v_cw_1214_; lean_object* v_Ja_1215_; lean_object* v_ks_1216_; lean_object* v_model_1217_; lean_object* v_grid_1218_; lean_object* v_tc_1219_; lean_object* v_tauInf_1220_; lean_object* v_cQ_1221_; lean_object* v_kapt_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v_hi_1231_; lean_object* v___x_1233_; uint8_t v_isShared_1234_; uint8_t v_isSharedCheck_1311_; 
v_p_1206_ = lean_ctor_get(v_e_1205_, 0);
v_p_1207_ = lean_ctor_get(v_p_1206_, 0);
v_iv_1208_ = lean_ctor_get(v_p_1207_, 0);
v_lam5_1209_ = lean_ctor_get(v_e_1205_, 1);
v_c_1210_ = lean_ctor_get(v_p_1207_, 1);
v_cf_1211_ = lean_ctor_get(v_p_1207_, 2);
v_st_1212_ = lean_ctor_get(v_p_1207_, 3);
v_kap_1213_ = lean_ctor_get(v_p_1207_, 5);
v_cw_1214_ = lean_ctor_get(v_p_1207_, 6);
v_Ja_1215_ = lean_ctor_get(v_p_1207_, 11);
v_ks_1216_ = lean_ctor_get(v_p_1207_, 13);
v_model_1217_ = lean_ctor_get(v_iv_1208_, 1);
v_grid_1218_ = lean_ctor_get(v_iv_1208_, 11);
lean_inc_ref(v_cf_1211_);
lean_inc_ref_n(v_iv_1208_, 2);
v_tc_1219_ = l_G2Num_PilotF5d_tcOf5(v_iv_1208_, v_cf_1211_);
v_tauInf_1220_ = lean_ctor_get(v_tc_1219_, 0);
lean_inc(v_tauInf_1220_);
v_cQ_1221_ = lean_ctor_get(v_tc_1219_, 1);
lean_inc(v_cQ_1221_);
v_kapt_1222_ = lean_ctor_get(v_tc_1219_, 2);
lean_inc_ref(v_kapt_1222_);
v___x_1223_ = l_G2Num_PilotF5c_SI_mag(v_kap_1213_);
v___x_1224_ = l_G2Num_PilotF5d_hQ5(v_iv_1208_);
v___x_1225_ = lean_int_mul(v___x_1223_, v___x_1224_);
lean_dec(v___x_1224_);
lean_dec(v___x_1223_);
v___x_1226_ = lean_int_neg(v___x_1225_);
lean_dec(v___x_1225_);
v___x_1227_ = l_G2Num_PilotF5c_SQ;
v___x_1228_ = lean_int_ediv(v___x_1226_, v___x_1227_);
lean_dec(v___x_1226_);
v___x_1229_ = lean_int_neg(v___x_1228_);
lean_dec(v___x_1228_);
v___x_1230_ = l_G2Num_PilotF5c_expPt(v___x_1229_);
lean_dec(v___x_1229_);
v_hi_1231_ = lean_ctor_get(v___x_1230_, 1);
v_isSharedCheck_1311_ = !lean_is_exclusive(v___x_1230_);
if (v_isSharedCheck_1311_ == 0)
{
lean_object* v_unused_1312_; 
v_unused_1312_ = lean_ctor_get(v___x_1230_, 0);
lean_dec(v_unused_1312_);
v___x_1233_ = v___x_1230_;
v_isShared_1234_ = v_isSharedCheck_1311_;
goto v_resetjp_1232_;
}
else
{
lean_inc(v_hi_1231_);
lean_dec(v___x_1230_);
v___x_1233_ = lean_box(0);
v_isShared_1234_ = v_isSharedCheck_1311_;
goto v_resetjp_1232_;
}
v_resetjp_1232_:
{
lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1240_; 
lean_inc_ref_n(v_cw_1214_, 4);
v___x_1235_ = l_G2Num_PilotF5c_SI_mul(v_cw_1214_, v_cw_1214_);
v___x_1236_ = l_G2Num_PilotF5c_SI_mul(v___x_1235_, v_cw_1214_);
lean_dec_ref(v___x_1235_);
v___x_1237_ = l_G2Num_PilotF5c_SI_mul(v___x_1236_, v_cw_1214_);
lean_dec_ref(v___x_1236_);
v___x_1238_ = l_G2Num_PilotF5c_SI_mul(v___x_1237_, v_cw_1214_);
lean_dec_ref(v___x_1237_);
lean_inc(v_hi_1231_);
if (v_isShared_1234_ == 0)
{
lean_ctor_set(v___x_1233_, 0, v_hi_1231_);
v___x_1240_ = v___x_1233_;
goto v_reusejp_1239_;
}
else
{
lean_object* v_reuseFailAlloc_1310_; 
v_reuseFailAlloc_1310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1310_, 0, v_hi_1231_);
lean_ctor_set(v_reuseFailAlloc_1310_, 1, v_hi_1231_);
v___x_1240_ = v_reuseFailAlloc_1310_;
goto v_reusejp_1239_;
}
v_reusejp_1239_:
{
lean_object* v___x_1241_; lean_object* v_hi_1242_; lean_object* v___x_1244_; uint8_t v_isShared_1245_; uint8_t v_isSharedCheck_1308_; 
v___x_1241_ = l_G2Num_PilotF5c_SI_mul(v___x_1238_, v___x_1240_);
lean_dec_ref(v___x_1238_);
v_hi_1242_ = lean_ctor_get(v___x_1241_, 1);
v_isSharedCheck_1308_ = !lean_is_exclusive(v___x_1241_);
if (v_isSharedCheck_1308_ == 0)
{
lean_object* v_unused_1309_; 
v_unused_1309_ = lean_ctor_get(v___x_1241_, 0);
lean_dec(v_unused_1309_);
v___x_1244_ = v___x_1241_;
v_isShared_1245_ = v_isSharedCheck_1308_;
goto v_resetjp_1243_;
}
else
{
lean_inc(v_hi_1242_);
lean_dec(v___x_1241_);
v___x_1244_ = lean_box(0);
v_isShared_1245_ = v_isSharedCheck_1308_;
goto v_resetjp_1243_;
}
v_resetjp_1243_:
{
lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1250_; 
v___x_1246_ = lean_unsigned_to_nat(0u);
lean_inc_ref_n(v_p_1206_, 2);
v___x_1247_ = l_G2Num_PilotF5d_frRhoF(v_p_1206_, v___x_1246_);
v___x_1248_ = l_G2Num_PilotF5d_frRkF(v_p_1206_, v___x_1246_);
lean_inc(v___x_1248_);
if (v_isShared_1245_ == 0)
{
lean_ctor_set(v___x_1244_, 1, v___x_1248_);
lean_ctor_set(v___x_1244_, 0, v___x_1248_);
v___x_1250_ = v___x_1244_;
goto v_reusejp_1249_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v___x_1248_);
lean_ctor_set(v_reuseFailAlloc_1307_, 1, v___x_1248_);
v___x_1250_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1249_;
}
v_reusejp_1249_:
{
lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v_hi_1258_; lean_object* v___x_1260_; uint8_t v_isShared_1261_; uint8_t v_isSharedCheck_1305_; 
lean_inc_ref(v___x_1250_);
v___x_1251_ = l_G2Num_PilotF5c_SI_mul(v___x_1250_, v___x_1250_);
lean_dec_ref(v___x_1250_);
lean_inc_ref(v_e_1205_);
v___x_1252_ = l_G2Num_PilotF5d_gapF(v_e_1205_, v___x_1246_);
lean_inc(v___x_1252_);
v___x_1253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1253_, 0, v___x_1252_);
lean_ctor_set(v___x_1253_, 1, v___x_1252_);
v___x_1254_ = l_G2Num_PilotF5c_SI_div(v___x_1251_, v___x_1253_);
v___x_1255_ = l_G2Num_PilotF5d_denloF(v_e_1205_, v___x_1246_);
lean_inc(v___x_1255_);
v___x_1256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1256_, 0, v___x_1255_);
lean_ctor_set(v___x_1256_, 1, v___x_1255_);
v___x_1257_ = l_G2Num_PilotF5c_SI_div(v___x_1254_, v___x_1256_);
v_hi_1258_ = lean_ctor_get(v___x_1257_, 1);
v_isSharedCheck_1305_ = !lean_is_exclusive(v___x_1257_);
if (v_isSharedCheck_1305_ == 0)
{
lean_object* v_unused_1306_; 
v_unused_1306_ = lean_ctor_get(v___x_1257_, 0);
lean_dec(v_unused_1306_);
v___x_1260_ = v___x_1257_;
v_isShared_1261_ = v_isSharedCheck_1305_;
goto v_resetjp_1259_;
}
else
{
lean_inc(v_hi_1258_);
lean_dec(v___x_1257_);
v___x_1260_ = lean_box(0);
v_isShared_1261_ = v_isSharedCheck_1305_;
goto v_resetjp_1259_;
}
v_resetjp_1259_:
{
lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v_taus_1265_; lean_object* v___x_1266_; lean_object* v_lam1Sup_1267_; lean_object* v___x_1269_; 
v___x_1262_ = lean_int_mul(v_tauInf_1220_, v_hi_1242_);
lean_dec(v_tauInf_1220_);
v___x_1263_ = lean_int_neg(v___x_1262_);
lean_dec(v___x_1262_);
v___x_1264_ = lean_int_ediv(v___x_1263_, v___x_1227_);
lean_dec(v___x_1263_);
v_taus_1265_ = lean_int_neg(v___x_1264_);
lean_dec(v___x_1264_);
v___x_1266_ = l_G2Num_PilotF5c_TM_upper(v_c_1210_, v___x_1247_);
v_lam1Sup_1267_ = lean_int_add(v___x_1266_, v_hi_1258_);
lean_dec(v_hi_1258_);
lean_dec(v___x_1266_);
lean_inc_n(v_lam1Sup_1267_, 2);
if (v_isShared_1261_ == 0)
{
lean_ctor_set(v___x_1260_, 1, v_lam1Sup_1267_);
lean_ctor_set(v___x_1260_, 0, v_lam1Sup_1267_);
v___x_1269_ = v___x_1260_;
goto v_reusejp_1268_;
}
else
{
lean_object* v_reuseFailAlloc_1304_; 
v_reuseFailAlloc_1304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1304_, 0, v_lam1Sup_1267_);
lean_ctor_set(v_reuseFailAlloc_1304_, 1, v_lam1Sup_1267_);
v___x_1269_ = v_reuseFailAlloc_1304_;
goto v_reusejp_1268_;
}
v_reusejp_1268_:
{
lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v_hi_1273_; lean_object* v___x_1275_; uint8_t v_isShared_1276_; uint8_t v_isSharedCheck_1302_; 
lean_inc_n(v_taus_1265_, 2);
v___x_1270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1270_, 0, v_taus_1265_);
lean_ctor_set(v___x_1270_, 1, v_taus_1265_);
v___x_1271_ = l_G2Num_PilotF5c_SI_mul(v___x_1269_, v___x_1270_);
lean_dec_ref(v___x_1269_);
v___x_1272_ = l_G2Num_PilotF5c_SI_sqrt(v___x_1271_);
lean_dec_ref(v___x_1271_);
v_hi_1273_ = lean_ctor_get(v___x_1272_, 1);
v_isSharedCheck_1302_ = !lean_is_exclusive(v___x_1272_);
if (v_isSharedCheck_1302_ == 0)
{
lean_object* v_unused_1303_; 
v_unused_1303_ = lean_ctor_get(v___x_1272_, 0);
lean_dec(v_unused_1303_);
v___x_1275_ = v___x_1272_;
v_isShared_1276_ = v_isSharedCheck_1302_;
goto v_resetjp_1274_;
}
else
{
lean_inc(v_hi_1273_);
lean_dec(v___x_1272_);
v___x_1275_ = lean_box(0);
v_isShared_1276_ = v_isSharedCheck_1302_;
goto v_resetjp_1274_;
}
v_resetjp_1274_:
{
lean_object* v___x_1277_; lean_object* v_ct_1278_; lean_object* v___y_1280_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; uint8_t v___x_1301_; 
v___x_1277_ = l_G2Num_PilotF5c_unpackI(v_grid_1218_);
lean_inc_ref(v_Ja_1215_);
lean_inc_ref(v_cf_1211_);
v_ct_1278_ = l_G2Num_PilotF5c_mkCT(v_model_1217_, v_cf_1211_, v_ks_1216_, v_kapt_1222_, v_Ja_1215_, v___x_1277_, v_st_1212_);
lean_dec_ref(v___x_1277_);
lean_dec_ref(v_kapt_1222_);
v___x_1297_ = lean_int_mul(v_cQ_1221_, v_hi_1242_);
lean_dec(v_cQ_1221_);
v___x_1298_ = lean_int_neg(v___x_1297_);
lean_dec(v___x_1297_);
v___x_1299_ = lean_int_ediv(v___x_1298_, v___x_1227_);
lean_dec(v___x_1298_);
v___x_1300_ = lean_int_neg(v___x_1299_);
lean_dec(v___x_1299_);
v___x_1301_ = lean_int_dec_le(v___x_1300_, v_hi_1273_);
if (v___x_1301_ == 0)
{
lean_dec(v___x_1300_);
v___y_1280_ = v_hi_1273_;
goto v___jp_1279_;
}
else
{
lean_dec(v_hi_1273_);
v___y_1280_ = v___x_1300_;
goto v___jp_1279_;
}
v___jp_1279_:
{
lean_object* v___x_1282_; 
lean_inc_n(v___y_1280_, 2);
if (v_isShared_1276_ == 0)
{
lean_ctor_set(v___x_1275_, 1, v___y_1280_);
lean_ctor_set(v___x_1275_, 0, v___y_1280_);
v___x_1282_ = v___x_1275_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1296_; 
v_reuseFailAlloc_1296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1296_, 0, v___y_1280_);
lean_ctor_set(v_reuseFailAlloc_1296_, 1, v___y_1280_);
v___x_1282_ = v_reuseFailAlloc_1296_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
lean_object* v_cQ2_1283_; lean_object* v___x_1284_; size_t v_sz_1285_; size_t v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v_hi_1291_; lean_object* v___x_1292_; uint8_t v___x_1293_; 
lean_inc_ref(v___x_1282_);
v_cQ2_1283_ = l_G2Num_PilotF5c_SI_mul(v___x_1282_, v___x_1282_);
lean_dec_ref(v___x_1282_);
v___x_1284_ = lean_obj_once(&l_G2Num_PilotF5d_r0Of___closed__0, &l_G2Num_PilotF5d_r0Of___closed__0_once, _init_l_G2Num_PilotF5d_r0Of___closed__0);
v_sz_1285_ = lean_usize_once(&l_G2Num_PilotF5d_r0Of___closed__1, &l_G2Num_PilotF5d_r0Of___closed__1_once, _init_l_G2Num_PilotF5d_r0Of___closed__1);
v___x_1286_ = ((size_t)0ULL);
lean_inc_ref_n(v_cQ2_1283_, 2);
lean_inc_ref(v_e_1205_);
v___x_1287_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r3Of_spec__0(v_e_1205_, v_taus_1265_, v_cQ2_1283_, v_sz_1285_, v___x_1286_, v___x_1284_);
v___x_1288_ = lean_int_sub(v_lam5_1209_, v_taus_1265_);
lean_inc(v___x_1288_);
v___x_1289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1289_, 0, v___x_1288_);
lean_ctor_set(v___x_1289_, 1, v___x_1288_);
v___x_1290_ = l_G2Num_PilotF5c_SI_div(v_cQ2_1283_, v___x_1289_);
v_hi_1291_ = lean_ctor_get(v___x_1290_, 1);
lean_inc(v_hi_1291_);
lean_dec_ref(v___x_1290_);
v___x_1292_ = lean_int_add(v_lam5_1209_, v_hi_1291_);
lean_dec(v_hi_1291_);
v___x_1293_ = lean_int_dec_le(v___x_1292_, v_taus_1265_);
if (v___x_1293_ == 0)
{
lean_object* v___x_1294_; 
v___x_1294_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1294_, 0, v_e_1205_);
lean_ctor_set(v___x_1294_, 1, v_tc_1219_);
lean_ctor_set(v___x_1294_, 2, v_ct_1278_);
lean_ctor_set(v___x_1294_, 3, v_hi_1242_);
lean_ctor_set(v___x_1294_, 4, v_taus_1265_);
lean_ctor_set(v___x_1294_, 5, v_lam1Sup_1267_);
lean_ctor_set(v___x_1294_, 6, v___y_1280_);
lean_ctor_set(v___x_1294_, 7, v_cQ2_1283_);
lean_ctor_set(v___x_1294_, 8, v___x_1287_);
lean_ctor_set(v___x_1294_, 9, v___x_1292_);
return v___x_1294_;
}
else
{
lean_object* v___x_1295_; 
lean_dec(v___x_1292_);
lean_inc(v_taus_1265_);
v___x_1295_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1295_, 0, v_e_1205_);
lean_ctor_set(v___x_1295_, 1, v_tc_1219_);
lean_ctor_set(v___x_1295_, 2, v_ct_1278_);
lean_ctor_set(v___x_1295_, 3, v_hi_1242_);
lean_ctor_set(v___x_1295_, 4, v_taus_1265_);
lean_ctor_set(v___x_1295_, 5, v_lam1Sup_1267_);
lean_ctor_set(v___x_1295_, 6, v___y_1280_);
lean_ctor_set(v___x_1295_, 7, v_cQ2_1283_);
lean_ctor_set(v___x_1295_, 8, v___x_1287_);
lean_ctor_set(v___x_1295_, 9, v_taus_1265_);
return v___x_1295_;
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_lamTF(lean_object* v_e_1313_, lean_object* v_k_1314_){
_start:
{
lean_object* v___x_1315_; uint8_t v___x_1316_; 
v___x_1315_ = lean_unsigned_to_nat(4u);
v___x_1316_ = lean_nat_dec_lt(v_k_1314_, v___x_1315_);
if (v___x_1316_ == 0)
{
lean_object* v_p_1317_; lean_object* v_taus_1318_; lean_object* v_cQ2_1319_; lean_object* v___x_1320_; 
v_p_1317_ = lean_ctor_get(v_e_1313_, 0);
lean_inc_ref(v_p_1317_);
v_taus_1318_ = lean_ctor_get(v_e_1313_, 4);
lean_inc(v_taus_1318_);
v_cQ2_1319_ = lean_ctor_get(v_e_1313_, 7);
lean_inc_ref(v_cQ2_1319_);
lean_dec_ref(v_e_1313_);
v___x_1320_ = l_G2Num_PilotF5d_lamTBody(v_p_1317_, v_taus_1318_, v_cQ2_1319_, v_k_1314_);
lean_dec(v_taus_1318_);
return v___x_1320_;
}
else
{
lean_object* v_lamTA_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; 
v_lamTA_1321_ = lean_ctor_get(v_e_1313_, 8);
lean_inc_ref(v_lamTA_1321_);
lean_dec_ref(v_e_1313_);
v___x_1322_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v___x_1323_ = lean_array_get(v___x_1322_, v_lamTA_1321_, v_k_1314_);
lean_dec_ref(v_lamTA_1321_);
return v___x_1323_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_lamTF___boxed(lean_object* v_e_1324_, lean_object* v_k_1325_){
_start:
{
lean_object* v_res_1326_; 
v_res_1326_ = l_G2Num_PilotF5d_lamTF(v_e_1324_, v_k_1325_);
lean_dec(v_k_1325_);
return v_res_1326_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_rloF(lean_object* v_e_1327_, lean_object* v_k_1328_){
_start:
{
lean_object* v_p_1329_; lean_object* v_p_1330_; lean_object* v_p_1331_; lean_object* v_c_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; 
v_p_1329_ = lean_ctor_get(v_e_1327_, 0);
lean_inc_ref(v_p_1329_);
lean_dec_ref(v_e_1327_);
v_p_1330_ = lean_ctor_get(v_p_1329_, 0);
lean_inc_ref(v_p_1330_);
lean_dec_ref(v_p_1329_);
v_p_1331_ = lean_ctor_get(v_p_1330_, 0);
v_c_1332_ = lean_ctor_get(v_p_1331_, 1);
lean_inc_ref(v_c_1332_);
v___x_1333_ = l_G2Num_PilotF5d_frRhoF(v_p_1330_, v_k_1328_);
v___x_1334_ = l_G2Num_PilotF5c_TM_lower(v_c_1332_, v___x_1333_);
lean_dec_ref(v_c_1332_);
return v___x_1334_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_rloF___boxed(lean_object* v_e_1335_, lean_object* v_k_1336_){
_start:
{
lean_object* v_res_1337_; 
v_res_1337_ = l_G2Num_PilotF5d_rloF(v_e_1335_, v_k_1336_);
lean_dec(v_k_1336_);
return v_res_1337_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_lloF(lean_object* v_e_1338_, lean_object* v_k_1339_){
_start:
{
lean_object* v_p_1340_; lean_object* v_p_1341_; lean_object* v_p_1342_; lean_object* v_c_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; 
v_p_1340_ = lean_ctor_get(v_e_1338_, 0);
v_p_1341_ = lean_ctor_get(v_p_1340_, 0);
v_p_1342_ = lean_ctor_get(v_p_1341_, 0);
v_c_1343_ = lean_ctor_get(v_p_1342_, 1);
lean_inc_ref(v_c_1343_);
v___x_1344_ = l_G2Num_PilotF5d_lamTF(v_e_1338_, v_k_1339_);
v___x_1345_ = l_G2Num_PilotF5c_TM_lower(v_c_1343_, v___x_1344_);
lean_dec_ref(v_c_1343_);
return v___x_1345_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_lloF___boxed(lean_object* v_e_1346_, lean_object* v_k_1347_){
_start:
{
lean_object* v_res_1348_; 
v_res_1348_ = l_G2Num_PilotF5d_lloF(v_e_1346_, v_k_1347_);
lean_dec(v_k_1347_);
return v_res_1348_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_lhiF(lean_object* v_e_1349_, lean_object* v_k_1350_){
_start:
{
lean_object* v_p_1351_; lean_object* v_p_1352_; lean_object* v_p_1353_; lean_object* v_c_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; 
v_p_1351_ = lean_ctor_get(v_e_1349_, 0);
v_p_1352_ = lean_ctor_get(v_p_1351_, 0);
v_p_1353_ = lean_ctor_get(v_p_1352_, 0);
v_c_1354_ = lean_ctor_get(v_p_1353_, 1);
lean_inc_ref(v_c_1354_);
v___x_1355_ = l_G2Num_PilotF5d_lamTF(v_e_1349_, v_k_1350_);
v___x_1356_ = l_G2Num_PilotF5c_TM_upper(v_c_1354_, v___x_1355_);
lean_dec_ref(v_c_1354_);
return v___x_1356_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_lhiF___boxed(lean_object* v_e_1357_, lean_object* v_k_1358_){
_start:
{
lean_object* v_res_1359_; 
v_res_1359_ = l_G2Num_PilotF5d_lhiF(v_e_1357_, v_k_1358_);
lean_dec(v_k_1358_);
return v_res_1359_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_convLo5(lean_object* v_e_1360_){
_start:
{
lean_object* v_p_1361_; lean_object* v_p_1362_; lean_object* v_p_1363_; lean_object* v_c_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; 
v_p_1361_ = lean_ctor_get(v_e_1360_, 0);
v_p_1362_ = lean_ctor_get(v_p_1361_, 0);
v_p_1363_ = lean_ctor_get(v_p_1362_, 0);
v_c_1364_ = lean_ctor_get(v_p_1363_, 1);
lean_inc_ref(v_c_1364_);
v___x_1365_ = lean_unsigned_to_nat(1u);
lean_inc_ref_n(v_e_1360_, 2);
v___x_1366_ = l_G2Num_PilotF5d_lamTF(v_e_1360_, v___x_1365_);
v___x_1367_ = lean_unsigned_to_nat(3u);
v___x_1368_ = l_G2Num_PilotF5d_lamTF(v_e_1360_, v___x_1367_);
v___x_1369_ = l_G2Num_PilotF5c_TM_add(v___x_1366_, v___x_1368_);
v___x_1370_ = lean_unsigned_to_nat(2u);
v___x_1371_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__0);
v___x_1372_ = l_G2Num_PilotF5d_lamTF(v_e_1360_, v___x_1370_);
v___x_1373_ = l_G2Num_PilotF5c_TM_smulN(v___x_1371_, v___x_1372_);
v___x_1374_ = l_G2Num_PilotF5c_TM_sub(v___x_1369_, v___x_1373_);
v___x_1375_ = l_G2Num_PilotF5c_TM_lower(v_c_1364_, v___x_1374_);
lean_dec_ref(v_c_1364_);
return v___x_1375_;
}
}
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_truncOk5(lean_object* v_e_1376_){
_start:
{
lean_object* v_tc_1377_; uint8_t v_ok_1378_; 
v_tc_1377_ = lean_ctor_get(v_e_1376_, 1);
v_ok_1378_ = lean_ctor_get_uint8(v_tc_1377_, sizeof(void*)*8);
if (v_ok_1378_ == 0)
{
return v_ok_1378_;
}
else
{
lean_object* v_ct_1379_; uint8_t v_ok_1380_; 
v_ct_1379_ = lean_ctor_get(v_e_1376_, 2);
v_ok_1380_ = lean_ctor_get_uint8(v_ct_1379_, sizeof(void*)*3);
return v_ok_1380_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_truncOk5___boxed(lean_object* v_e_1381_){
_start:
{
uint8_t v_res_1382_; lean_object* v_r_1383_; 
v_res_1382_ = l_G2Num_PilotF5d_truncOk5(v_e_1381_);
lean_dec_ref(v_e_1381_);
v_r_1383_ = lean_box(v_res_1382_);
return v_r_1383_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_PilotF5d_schurOk15_spec__0(lean_object* v_e_1384_, lean_object* v_x_1385_){
_start:
{
if (lean_obj_tag(v_x_1385_) == 0)
{
uint8_t v___x_1386_; 
lean_dec_ref(v_e_1384_);
v___x_1386_ = 1;
return v___x_1386_;
}
else
{
lean_object* v_head_1387_; lean_object* v_tail_1388_; lean_object* v_taus_1389_; lean_object* v___x_1390_; uint8_t v___x_1391_; 
v_head_1387_ = lean_ctor_get(v_x_1385_, 0);
v_tail_1388_ = lean_ctor_get(v_x_1385_, 1);
v_taus_1389_ = lean_ctor_get(v_e_1384_, 4);
lean_inc_ref(v_e_1384_);
v___x_1390_ = l_G2Num_PilotF5d_rloF(v_e_1384_, v_head_1387_);
v___x_1391_ = lean_int_dec_lt(v_taus_1389_, v___x_1390_);
lean_dec(v___x_1390_);
if (v___x_1391_ == 0)
{
lean_dec_ref(v_e_1384_);
return v___x_1391_;
}
else
{
v_x_1385_ = v_tail_1388_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_PilotF5d_schurOk15_spec__0___boxed(lean_object* v_e_1393_, lean_object* v_x_1394_){
_start:
{
uint8_t v_res_1395_; lean_object* v_r_1396_; 
v_res_1395_ = l_List_all___at___00G2Num_PilotF5d_schurOk15_spec__0(v_e_1393_, v_x_1394_);
lean_dec(v_x_1394_);
v_r_1396_ = lean_box(v_res_1395_);
return v_r_1396_;
}
}
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_schurOk15(lean_object* v_e_1397_){
_start:
{
uint8_t v___y_1399_; lean_object* v___x_1403_; uint8_t v___x_1404_; 
v___x_1403_ = lean_obj_once(&l_G2Num_PilotF5d_frameOk5___closed__0, &l_G2Num_PilotF5d_frameOk5___closed__0_once, _init_l_G2Num_PilotF5d_frameOk5___closed__0);
lean_inc_ref(v_e_1397_);
v___x_1404_ = l_List_all___at___00G2Num_PilotF5d_schurOk15_spec__0(v_e_1397_, v___x_1403_);
if (v___x_1404_ == 0)
{
v___y_1399_ = v___x_1404_;
goto v___jp_1398_;
}
else
{
lean_object* v_p_1405_; lean_object* v_taus_1406_; lean_object* v_lam5_1407_; uint8_t v___x_1408_; 
v_p_1405_ = lean_ctor_get(v_e_1397_, 0);
v_taus_1406_ = lean_ctor_get(v_e_1397_, 4);
v_lam5_1407_ = lean_ctor_get(v_p_1405_, 1);
v___x_1408_ = lean_int_dec_lt(v_taus_1406_, v_lam5_1407_);
v___y_1399_ = v___x_1408_;
goto v___jp_1398_;
}
v___jp_1398_:
{
if (v___y_1399_ == 0)
{
lean_dec_ref(v_e_1397_);
return v___y_1399_;
}
else
{
lean_object* v_taus_1400_; lean_object* v___x_1401_; uint8_t v___x_1402_; 
v_taus_1400_ = lean_ctor_get(v_e_1397_, 4);
lean_inc(v_taus_1400_);
lean_dec_ref(v_e_1397_);
v___x_1401_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0);
v___x_1402_ = lean_int_dec_le(v___x_1401_, v_taus_1400_);
lean_dec(v_taus_1400_);
return v___x_1402_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_schurOk15___boxed(lean_object* v_e_1409_){
_start:
{
uint8_t v_res_1410_; lean_object* v_r_1411_; 
v_res_1410_ = l_G2Num_PilotF5d_schurOk15(v_e_1409_);
v_r_1411_ = lean_box(v_res_1410_);
return v_r_1411_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_PilotF5d_schurOk25_spec__0(lean_object* v_e_1412_, lean_object* v_x_1413_){
_start:
{
if (lean_obj_tag(v_x_1413_) == 0)
{
uint8_t v___x_1414_; 
lean_dec_ref(v_e_1412_);
v___x_1414_ = 1;
return v___x_1414_;
}
else
{
lean_object* v_head_1415_; lean_object* v_tail_1416_; lean_object* v_taus_1417_; lean_object* v___x_1418_; uint8_t v___x_1419_; 
v_head_1415_ = lean_ctor_get(v_x_1413_, 0);
v_tail_1416_ = lean_ctor_get(v_x_1413_, 1);
v_taus_1417_ = lean_ctor_get(v_e_1412_, 4);
lean_inc_ref(v_e_1412_);
v___x_1418_ = l_G2Num_PilotF5d_lloF(v_e_1412_, v_head_1415_);
v___x_1419_ = lean_int_dec_lt(v_taus_1417_, v___x_1418_);
lean_dec(v___x_1418_);
if (v___x_1419_ == 0)
{
lean_dec_ref(v_e_1412_);
return v___x_1419_;
}
else
{
v_x_1413_ = v_tail_1416_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_PilotF5d_schurOk25_spec__0___boxed(lean_object* v_e_1421_, lean_object* v_x_1422_){
_start:
{
uint8_t v_res_1423_; lean_object* v_r_1424_; 
v_res_1423_ = l_List_all___at___00G2Num_PilotF5d_schurOk25_spec__0(v_e_1421_, v_x_1422_);
lean_dec(v_x_1422_);
v_r_1424_ = lean_box(v_res_1423_);
return v_r_1424_;
}
}
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_schurOk25(lean_object* v_e_1425_){
_start:
{
lean_object* v___x_1426_; uint8_t v___x_1427_; 
v___x_1426_ = lean_obj_once(&l_G2Num_PilotF5d_frameOk5___closed__0, &l_G2Num_PilotF5d_frameOk5___closed__0_once, _init_l_G2Num_PilotF5d_frameOk5___closed__0);
v___x_1427_ = l_List_all___at___00G2Num_PilotF5d_schurOk25_spec__0(v_e_1425_, v___x_1426_);
return v___x_1427_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_schurOk25___boxed(lean_object* v_e_1428_){
_start:
{
uint8_t v_res_1429_; lean_object* v_r_1430_; 
v_res_1429_ = l_G2Num_PilotF5d_schurOk25(v_e_1428_);
v_r_1430_ = lean_box(v_res_1429_);
return v_r_1430_;
}
}
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_orderOk5(lean_object* v_e_1431_){
_start:
{
lean_object* v_p_1432_; lean_object* v_p_1433_; lean_object* v_p_1434_; lean_object* v_lam5full_1435_; lean_object* v_c_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; uint8_t v___x_1444_; 
v_p_1432_ = lean_ctor_get(v_e_1431_, 0);
v_p_1433_ = lean_ctor_get(v_p_1432_, 0);
v_p_1434_ = lean_ctor_get(v_p_1433_, 0);
v_lam5full_1435_ = lean_ctor_get(v_e_1431_, 9);
lean_inc(v_lam5full_1435_);
v_c_1436_ = lean_ctor_get(v_p_1434_, 1);
v___x_1437_ = lean_unsigned_to_nat(0u);
v___x_1438_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0);
lean_inc_ref_n(v_e_1431_, 2);
v___x_1439_ = l_G2Num_PilotF5d_lamTF(v_e_1431_, v___x_1437_);
v___x_1440_ = lean_unsigned_to_nat(1u);
v___x_1441_ = l_G2Num_PilotF5d_lamTF(v_e_1431_, v___x_1440_);
lean_inc_ref(v___x_1441_);
v___x_1442_ = l_G2Num_PilotF5c_TM_sub(v___x_1439_, v___x_1441_);
v___x_1443_ = l_G2Num_PilotF5c_TM_lower(v_c_1436_, v___x_1442_);
v___x_1444_ = lean_int_dec_lt(v___x_1438_, v___x_1443_);
lean_dec(v___x_1443_);
if (v___x_1444_ == 0)
{
lean_dec_ref(v___x_1441_);
lean_dec(v_lam5full_1435_);
lean_dec_ref(v_e_1431_);
return v___x_1444_;
}
else
{
lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; uint8_t v___x_1449_; 
v___x_1445_ = lean_unsigned_to_nat(2u);
lean_inc_ref(v_e_1431_);
v___x_1446_ = l_G2Num_PilotF5d_lamTF(v_e_1431_, v___x_1445_);
lean_inc_ref(v___x_1446_);
v___x_1447_ = l_G2Num_PilotF5c_TM_sub(v___x_1441_, v___x_1446_);
v___x_1448_ = l_G2Num_PilotF5c_TM_lower(v_c_1436_, v___x_1447_);
v___x_1449_ = lean_int_dec_lt(v___x_1438_, v___x_1448_);
lean_dec(v___x_1448_);
if (v___x_1449_ == 0)
{
lean_dec_ref(v___x_1446_);
lean_dec(v_lam5full_1435_);
lean_dec_ref(v_e_1431_);
return v___x_1449_;
}
else
{
lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; uint8_t v___x_1454_; 
v___x_1450_ = lean_unsigned_to_nat(3u);
lean_inc_ref(v_e_1431_);
v___x_1451_ = l_G2Num_PilotF5d_lamTF(v_e_1431_, v___x_1450_);
v___x_1452_ = l_G2Num_PilotF5c_TM_sub(v___x_1446_, v___x_1451_);
v___x_1453_ = l_G2Num_PilotF5c_TM_lower(v_c_1436_, v___x_1452_);
v___x_1454_ = lean_int_dec_lt(v___x_1438_, v___x_1453_);
lean_dec(v___x_1453_);
if (v___x_1454_ == 0)
{
lean_dec(v_lam5full_1435_);
lean_dec_ref(v_e_1431_);
return v___x_1454_;
}
else
{
lean_object* v___x_1455_; uint8_t v___x_1456_; 
v___x_1455_ = l_G2Num_PilotF5d_lloF(v_e_1431_, v___x_1450_);
v___x_1456_ = lean_int_dec_lt(v_lam5full_1435_, v___x_1455_);
lean_dec(v___x_1455_);
lean_dec(v_lam5full_1435_);
return v___x_1456_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_orderOk5___boxed(lean_object* v_e_1457_){
_start:
{
uint8_t v_res_1458_; lean_object* v_r_1459_; 
v_res_1458_ = l_G2Num_PilotF5d_orderOk5(v_e_1457_);
v_r_1459_ = lean_box(v_res_1458_);
return v_r_1459_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thDKBody(lean_object* v_e_1460_, lean_object* v_k_1461_){
_start:
{
lean_object* v_p_1462_; lean_object* v_p_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v_hi_1471_; 
v_p_1462_ = lean_ctor_get(v_e_1460_, 0);
lean_inc_ref_n(v_p_1462_, 2);
lean_dec_ref(v_e_1460_);
v_p_1463_ = lean_ctor_get(v_p_1462_, 0);
lean_inc_ref(v_p_1463_);
v___x_1464_ = l_G2Num_PilotF5d_frRkF(v_p_1463_, v_k_1461_);
lean_inc(v___x_1464_);
v___x_1465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1465_, 0, v___x_1464_);
lean_ctor_set(v___x_1465_, 1, v___x_1464_);
v___x_1466_ = l_G2Num_PilotF5d_gapF(v_p_1462_, v_k_1461_);
lean_inc(v___x_1466_);
v___x_1467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1466_);
lean_ctor_set(v___x_1467_, 1, v___x_1466_);
v___x_1468_ = l_G2Num_PilotF5c_SI_div(v___x_1465_, v___x_1467_);
v___x_1469_ = l_G2Num_PilotF5d_sqdF(v_p_1462_, v_k_1461_);
lean_dec_ref(v_p_1462_);
v___x_1470_ = l_G2Num_PilotF5c_SI_div(v___x_1468_, v___x_1469_);
v_hi_1471_ = lean_ctor_get(v___x_1470_, 1);
lean_inc(v_hi_1471_);
lean_dec_ref(v___x_1470_);
return v_hi_1471_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thDKBody___boxed(lean_object* v_e_1472_, lean_object* v_k_1473_){
_start:
{
lean_object* v_res_1474_; 
v_res_1474_ = l_G2Num_PilotF5d_thDKBody(v_e_1472_, v_k_1473_);
lean_dec(v_k_1473_);
return v_res_1474_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_schurBody(lean_object* v_e_1475_, lean_object* v_k_1476_){
_start:
{
lean_object* v_p_1477_; lean_object* v_taus_1478_; lean_object* v_cQ2_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v_hi_1487_; 
v_p_1477_ = lean_ctor_get(v_e_1475_, 0);
lean_inc_ref(v_p_1477_);
v_taus_1478_ = lean_ctor_get(v_e_1475_, 4);
lean_inc(v_taus_1478_);
v_cQ2_1479_ = lean_ctor_get(v_e_1475_, 7);
lean_inc_ref(v_cQ2_1479_);
v___x_1480_ = l_G2Num_PilotF5d_lloF(v_e_1475_, v_k_1476_);
v___x_1481_ = lean_int_sub(v___x_1480_, v_taus_1478_);
lean_dec(v_taus_1478_);
lean_dec(v___x_1480_);
lean_inc(v___x_1481_);
v___x_1482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1482_, 0, v___x_1481_);
lean_ctor_set(v___x_1482_, 1, v___x_1481_);
v___x_1483_ = l_G2Num_PilotF5c_SI_div(v_cQ2_1479_, v___x_1482_);
v___x_1484_ = l_G2Num_PilotF5d_gapF(v_p_1477_, v_k_1476_);
lean_inc(v___x_1484_);
v___x_1485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1484_);
lean_ctor_set(v___x_1485_, 1, v___x_1484_);
v___x_1486_ = l_G2Num_PilotF5c_SI_div(v___x_1483_, v___x_1485_);
v_hi_1487_ = lean_ctor_get(v___x_1486_, 1);
lean_inc(v_hi_1487_);
lean_dec_ref(v___x_1486_);
return v_hi_1487_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_schurBody___boxed(lean_object* v_e_1488_, lean_object* v_k_1489_){
_start:
{
lean_object* v_res_1490_; 
v_res_1490_ = l_G2Num_PilotF5d_schurBody(v_e_1488_, v_k_1489_);
lean_dec(v_k_1489_);
return v_res_1490_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thTrBody(lean_object* v_e_1491_, lean_object* v_bv_1492_, lean_object* v_k_1493_){
_start:
{
lean_object* v_taus_1494_; lean_object* v_cQs_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v_lo_1502_; lean_object* v_hi_1503_; lean_object* v___x_1505_; uint8_t v_isShared_1506_; uint8_t v_isSharedCheck_1518_; 
v_taus_1494_ = lean_ctor_get(v_e_1491_, 4);
lean_inc(v_taus_1494_);
v_cQs_1495_ = lean_ctor_get(v_e_1491_, 6);
lean_inc_n(v_cQs_1495_, 2);
v___x_1496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1496_, 0, v_cQs_1495_);
lean_ctor_set(v___x_1496_, 1, v_cQs_1495_);
lean_inc_ref_n(v_e_1491_, 2);
v___x_1497_ = l_G2Num_PilotF5d_thDKBody(v_e_1491_, v_k_1493_);
v___x_1498_ = l_G2Num_PilotF5d_schurBody(v_e_1491_, v_k_1493_);
v___x_1499_ = lean_int_add(v___x_1497_, v___x_1498_);
lean_dec(v___x_1497_);
lean_inc(v___x_1499_);
v___x_1500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1500_, 0, v___x_1499_);
lean_ctor_set(v___x_1500_, 1, v___x_1499_);
v___x_1501_ = l_G2Num_PilotF5c_SI_mul(v___x_1496_, v___x_1500_);
lean_dec_ref_known(v___x_1496_, 2);
v_lo_1502_ = lean_ctor_get(v___x_1501_, 0);
v_hi_1503_ = lean_ctor_get(v___x_1501_, 1);
v_isSharedCheck_1518_ = !lean_is_exclusive(v___x_1501_);
if (v_isSharedCheck_1518_ == 0)
{
v___x_1505_ = v___x_1501_;
v_isShared_1506_ = v_isSharedCheck_1518_;
goto v_resetjp_1504_;
}
else
{
lean_inc(v_hi_1503_);
lean_inc(v_lo_1502_);
lean_dec(v___x_1501_);
v___x_1505_ = lean_box(0);
v_isShared_1506_ = v_isSharedCheck_1518_;
goto v_resetjp_1504_;
}
v_resetjp_1504_:
{
lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1510_; 
v___x_1507_ = lean_int_add(v_bv_1492_, v_lo_1502_);
lean_dec(v_lo_1502_);
v___x_1508_ = lean_int_add(v_bv_1492_, v_hi_1503_);
lean_dec(v_hi_1503_);
if (v_isShared_1506_ == 0)
{
lean_ctor_set(v___x_1505_, 1, v___x_1508_);
lean_ctor_set(v___x_1505_, 0, v___x_1507_);
v___x_1510_ = v___x_1505_;
goto v_reusejp_1509_;
}
else
{
lean_object* v_reuseFailAlloc_1517_; 
v_reuseFailAlloc_1517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1517_, 0, v___x_1507_);
lean_ctor_set(v_reuseFailAlloc_1517_, 1, v___x_1508_);
v___x_1510_ = v_reuseFailAlloc_1517_;
goto v_reusejp_1509_;
}
v_reusejp_1509_:
{
lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v_hi_1515_; lean_object* v___x_1516_; 
v___x_1511_ = l_G2Num_PilotF5d_lloF(v_e_1491_, v_k_1493_);
v___x_1512_ = lean_int_sub(v___x_1511_, v_taus_1494_);
lean_dec(v_taus_1494_);
lean_dec(v___x_1511_);
lean_inc(v___x_1512_);
v___x_1513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1513_, 0, v___x_1512_);
lean_ctor_set(v___x_1513_, 1, v___x_1512_);
v___x_1514_ = l_G2Num_PilotF5c_SI_div(v___x_1510_, v___x_1513_);
v_hi_1515_ = lean_ctor_get(v___x_1514_, 1);
lean_inc(v_hi_1515_);
lean_dec_ref(v___x_1514_);
v___x_1516_ = lean_int_add(v_hi_1515_, v___x_1498_);
lean_dec(v___x_1498_);
lean_dec(v_hi_1515_);
return v___x_1516_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thTrBody___boxed(lean_object* v_e_1519_, lean_object* v_bv_1520_, lean_object* v_k_1521_){
_start:
{
lean_object* v_res_1522_; 
v_res_1522_ = l_G2Num_PilotF5d_thTrBody(v_e_1519_, v_bv_1520_, v_k_1521_);
lean_dec(v_k_1521_);
lean_dec(v_bv_1520_);
return v_res_1522_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__5(lean_object* v___x_1523_, lean_object* v_x_1524_, lean_object* v_x_1525_){
_start:
{
if (lean_obj_tag(v_x_1525_) == 0)
{
lean_dec_ref(v___x_1523_);
return v_x_1524_;
}
else
{
lean_object* v_head_1526_; lean_object* v_tail_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; 
v_head_1526_ = lean_ctor_get(v_x_1525_, 0);
v_tail_1527_ = lean_ctor_get(v_x_1525_, 1);
v___x_1528_ = lean_unsigned_to_nat(1u);
v___x_1529_ = lean_nat_add(v_head_1526_, v___x_1528_);
lean_inc_ref(v___x_1523_);
v___x_1530_ = l_G2Num_PilotF5d_rrF(v___x_1523_, v___x_1529_);
lean_dec(v___x_1529_);
v___x_1531_ = lean_int_mul(v___x_1530_, v___x_1530_);
lean_dec(v___x_1530_);
v___x_1532_ = lean_int_neg(v___x_1531_);
lean_dec(v___x_1531_);
v___x_1533_ = l_G2Num_PilotF5c_SQ;
v___x_1534_ = lean_int_ediv(v___x_1532_, v___x_1533_);
lean_dec(v___x_1532_);
v___x_1535_ = lean_int_neg(v___x_1534_);
lean_dec(v___x_1534_);
v___x_1536_ = lean_int_add(v_x_1524_, v___x_1535_);
lean_dec(v___x_1535_);
lean_dec(v_x_1524_);
v_x_1524_ = v___x_1536_;
v_x_1525_ = v_tail_1527_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__5___boxed(lean_object* v___x_1538_, lean_object* v_x_1539_, lean_object* v_x_1540_){
_start:
{
lean_object* v_res_1541_; 
v_res_1541_ = l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__5(v___x_1538_, v_x_1539_, v_x_1540_);
lean_dec(v_x_1540_);
return v_res_1541_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__7(lean_object* v_e_1542_, size_t v_sz_1543_, size_t v_i_1544_, lean_object* v_bs_1545_){
_start:
{
uint8_t v___x_1546_; 
v___x_1546_ = lean_usize_dec_lt(v_i_1544_, v_sz_1543_);
if (v___x_1546_ == 0)
{
lean_dec_ref(v_e_1542_);
return v_bs_1545_;
}
else
{
lean_object* v_v_1547_; lean_object* v___x_1548_; lean_object* v_bs_x27_1549_; lean_object* v___x_1550_; size_t v___x_1551_; size_t v___x_1552_; lean_object* v___x_1553_; 
v_v_1547_ = lean_array_uget(v_bs_1545_, v_i_1544_);
v___x_1548_ = lean_unsigned_to_nat(0u);
v_bs_x27_1549_ = lean_array_uset(v_bs_1545_, v_i_1544_, v___x_1548_);
lean_inc_ref(v_e_1542_);
v___x_1550_ = l_G2Num_PilotF5d_schurBody(v_e_1542_, v_v_1547_);
lean_dec(v_v_1547_);
v___x_1551_ = ((size_t)1ULL);
v___x_1552_ = lean_usize_add(v_i_1544_, v___x_1551_);
v___x_1553_ = lean_array_uset(v_bs_x27_1549_, v_i_1544_, v___x_1550_);
v_i_1544_ = v___x_1552_;
v_bs_1545_ = v___x_1553_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__7___boxed(lean_object* v_e_1555_, lean_object* v_sz_1556_, lean_object* v_i_1557_, lean_object* v_bs_1558_){
_start:
{
size_t v_sz_boxed_1559_; size_t v_i_boxed_1560_; lean_object* v_res_1561_; 
v_sz_boxed_1559_ = lean_unbox_usize(v_sz_1556_);
lean_dec(v_sz_1556_);
v_i_boxed_1560_ = lean_unbox_usize(v_i_1557_);
lean_dec(v_i_1557_);
v_res_1561_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__7(v_e_1555_, v_sz_boxed_1559_, v_i_boxed_1560_, v_bs_1558_);
return v_res_1561_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__8(lean_object* v_bv_1562_, lean_object* v_e_1563_, size_t v_sz_1564_, size_t v_i_1565_, lean_object* v_bs_1566_){
_start:
{
uint8_t v___x_1567_; 
v___x_1567_ = lean_usize_dec_lt(v_i_1565_, v_sz_1564_);
if (v___x_1567_ == 0)
{
lean_dec_ref(v_e_1563_);
return v_bs_1566_;
}
else
{
lean_object* v___x_1568_; lean_object* v_v_1569_; lean_object* v___x_1570_; lean_object* v_bs_x27_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; size_t v___x_1574_; size_t v___x_1575_; lean_object* v___x_1576_; 
v___x_1568_ = l_Int_instInhabited;
v_v_1569_ = lean_array_uget(v_bs_1566_, v_i_1565_);
v___x_1570_ = lean_unsigned_to_nat(0u);
v_bs_x27_1571_ = lean_array_uset(v_bs_1566_, v_i_1565_, v___x_1570_);
v___x_1572_ = lean_array_get_borrowed(v___x_1568_, v_bv_1562_, v_v_1569_);
lean_inc_ref(v_e_1563_);
v___x_1573_ = l_G2Num_PilotF5d_thTrBody(v_e_1563_, v___x_1572_, v_v_1569_);
lean_dec(v_v_1569_);
v___x_1574_ = ((size_t)1ULL);
v___x_1575_ = lean_usize_add(v_i_1565_, v___x_1574_);
v___x_1576_ = lean_array_uset(v_bs_x27_1571_, v_i_1565_, v___x_1573_);
v_i_1565_ = v___x_1575_;
v_bs_1566_ = v___x_1576_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__8___boxed(lean_object* v_bv_1578_, lean_object* v_e_1579_, lean_object* v_sz_1580_, lean_object* v_i_1581_, lean_object* v_bs_1582_){
_start:
{
size_t v_sz_boxed_1583_; size_t v_i_boxed_1584_; lean_object* v_res_1585_; 
v_sz_boxed_1583_ = lean_unbox_usize(v_sz_1580_);
lean_dec(v_sz_1580_);
v_i_boxed_1584_ = lean_unbox_usize(v_i_1581_);
lean_dec(v_i_1581_);
v_res_1585_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__8(v_bv_1578_, v_e_1579_, v_sz_boxed_1583_, v_i_boxed_1584_, v_bs_1582_);
lean_dec_ref(v_bv_1578_);
return v_res_1585_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1___lam__0(lean_object* v___x_1586_, lean_object* v___x_1587_, lean_object* v_c_1588_, lean_object* v___x_1589_, lean_object* v_nrm2_1590_, lean_object* v_k_1591_){
_start:
{
uint8_t v___x_1592_; 
v___x_1592_ = lean_nat_dec_lt(v_k_1591_, v___x_1586_);
if (v___x_1592_ == 0)
{
lean_object* v___x_1593_; lean_object* v___x_1594_; 
v___x_1593_ = l_G2Num_PilotF5d_frDenF(v___x_1587_, v_k_1591_);
v___x_1594_ = l_G2Num_PilotF5c_TM_invsqrt(v_c_1588_, v___x_1593_);
return v___x_1594_;
}
else
{
lean_object* v___x_1595_; 
lean_dec_ref(v_c_1588_);
v___x_1595_ = lean_array_get_borrowed(v___x_1589_, v_nrm2_1590_, v_k_1591_);
lean_inc(v___x_1595_);
return v___x_1595_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1___lam__0___boxed(lean_object* v___x_1596_, lean_object* v___x_1597_, lean_object* v_c_1598_, lean_object* v___x_1599_, lean_object* v_nrm2_1600_, lean_object* v_k_1601_){
_start:
{
lean_object* v_res_1602_; 
v_res_1602_ = l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1___lam__0(v___x_1596_, v___x_1597_, v_c_1598_, v___x_1599_, v_nrm2_1600_, v_k_1601_);
lean_dec(v_k_1601_);
lean_dec_ref(v_nrm2_1600_);
lean_dec_ref(v___x_1599_);
lean_dec_ref(v___x_1597_);
lean_dec(v___x_1596_);
return v_res_1602_;
}
}
static lean_object* _init_l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1603_; lean_object* v___x_1604_; 
v___x_1603_ = lean_unsigned_to_nat(1u);
v___x_1604_ = lean_nat_to_int(v___x_1603_);
return v___x_1604_;
}
}
static lean_object* _init_l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__1(void){
_start:
{
lean_object* v___x_1605_; lean_object* v___x_1606_; 
v___x_1605_ = lean_obj_once(&l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__0, &l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__0_once, _init_l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__0);
v___x_1606_ = l_G2Num_PilotF5c_SI_ofInt(v___x_1605_);
return v___x_1606_;
}
}
static lean_object* _init_l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__2(void){
_start:
{
lean_object* v___x_1607_; lean_object* v___x_1608_; 
v___x_1607_ = lean_obj_once(&l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__1, &l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__1_once, _init_l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__1);
v___x_1608_ = l_G2Num_PilotF5c_TM_ofSI(v___x_1607_);
return v___x_1608_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1(lean_object* v_c_1609_, lean_object* v_e0_1610_, lean_object* v_k_1611_, lean_object* v___x_1612_, lean_object* v_nrm2_1613_, lean_object* v_x_1614_, lean_object* v_x_1615_){
_start:
{
if (lean_obj_tag(v_x_1615_) == 0)
{
lean_dec_ref(v_c_1609_);
return v_x_1614_;
}
else
{
lean_object* v_head_1616_; lean_object* v_tail_1617_; lean_object* v___y_1619_; lean_object* v___y_1629_; lean_object* v_VF_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v_g0_1645_; uint8_t v___x_1646_; 
v_head_1616_ = lean_ctor_get(v_x_1615_, 0);
v_tail_1617_ = lean_ctor_get(v_x_1615_, 1);
v_VF_1635_ = lean_ctor_get(v_e0_1610_, 17);
v___x_1636_ = l_G2Num_PilotF5c_instInhabitedVT_default;
v___x_1637_ = lean_unsigned_to_nat(4u);
v___x_1638_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v___x_1639_ = lean_array_get_borrowed(v___x_1636_, v_VF_1635_, v_k_1611_);
v___x_1640_ = lean_array_get_borrowed(v___x_1636_, v_VF_1635_, v_head_1616_);
lean_inc(v___x_1640_);
lean_inc(v___x_1639_);
v___x_1641_ = l_G2Num_PilotF5c_vdot(v_c_1609_, v___x_1639_, v___x_1640_);
lean_inc_ref_n(v_c_1609_, 4);
v___x_1642_ = l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1___lam__0(v___x_1637_, v___x_1612_, v_c_1609_, v___x_1638_, v_nrm2_1613_, v_k_1611_);
v___x_1643_ = l_G2Num_PilotF5c_TM_mul(v_c_1609_, v___x_1641_, v___x_1642_);
v___x_1644_ = l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1___lam__0(v___x_1637_, v___x_1612_, v_c_1609_, v___x_1638_, v_nrm2_1613_, v_head_1616_);
v_g0_1645_ = l_G2Num_PilotF5c_TM_mul(v_c_1609_, v___x_1643_, v___x_1644_);
v___x_1646_ = lean_nat_dec_eq(v_k_1611_, v_head_1616_);
if (v___x_1646_ == 0)
{
v___y_1629_ = v_g0_1645_;
goto v___jp_1628_;
}
else
{
lean_object* v___x_1647_; lean_object* v___x_1648_; 
v___x_1647_ = lean_obj_once(&l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__2, &l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__2_once, _init_l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__2);
v___x_1648_ = l_G2Num_PilotF5c_TM_sub(v_g0_1645_, v___x_1647_);
v___y_1629_ = v___x_1648_;
goto v___jp_1628_;
}
v___jp_1618_:
{
lean_object* v_mg_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; 
v_mg_1620_ = lean_nat_to_int(v___y_1619_);
v___x_1621_ = lean_int_mul(v_mg_1620_, v_mg_1620_);
lean_dec(v_mg_1620_);
v___x_1622_ = lean_int_neg(v___x_1621_);
lean_dec(v___x_1621_);
v___x_1623_ = l_G2Num_PilotF5c_SQ;
v___x_1624_ = lean_int_ediv(v___x_1622_, v___x_1623_);
lean_dec(v___x_1622_);
v___x_1625_ = lean_int_neg(v___x_1624_);
lean_dec(v___x_1624_);
v___x_1626_ = lean_int_add(v_x_1614_, v___x_1625_);
lean_dec(v___x_1625_);
lean_dec(v_x_1614_);
v_x_1614_ = v___x_1626_;
v_x_1615_ = v_tail_1617_;
goto _start;
}
v___jp_1628_:
{
lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; uint8_t v___x_1634_; 
lean_inc_ref(v___y_1629_);
v___x_1630_ = l_G2Num_PilotF5c_TM_lower(v_c_1609_, v___y_1629_);
v___x_1631_ = lean_nat_abs(v___x_1630_);
lean_dec(v___x_1630_);
v___x_1632_ = l_G2Num_PilotF5c_TM_upper(v_c_1609_, v___y_1629_);
v___x_1633_ = lean_nat_abs(v___x_1632_);
lean_dec(v___x_1632_);
v___x_1634_ = lean_nat_dec_le(v___x_1631_, v___x_1633_);
if (v___x_1634_ == 0)
{
lean_dec(v___x_1633_);
v___y_1619_ = v___x_1631_;
goto v___jp_1618_;
}
else
{
lean_dec(v___x_1631_);
v___y_1619_ = v___x_1633_;
goto v___jp_1618_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___boxed(lean_object* v_c_1649_, lean_object* v_e0_1650_, lean_object* v_k_1651_, lean_object* v___x_1652_, lean_object* v_nrm2_1653_, lean_object* v_x_1654_, lean_object* v_x_1655_){
_start:
{
lean_object* v_res_1656_; 
v_res_1656_ = l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1(v_c_1649_, v_e0_1650_, v_k_1651_, v___x_1652_, v_nrm2_1653_, v_x_1654_, v_x_1655_);
lean_dec(v_x_1655_);
lean_dec_ref(v_nrm2_1653_);
lean_dec_ref(v___x_1652_);
lean_dec(v_k_1651_);
lean_dec_ref(v_e0_1650_);
return v_res_1656_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1(lean_object* v_c_1657_, lean_object* v_e0_1658_, lean_object* v_k_1659_, lean_object* v___x_1660_, lean_object* v_nrm2_1661_, lean_object* v_x_1662_, lean_object* v_x_1663_){
_start:
{
if (lean_obj_tag(v_x_1663_) == 0)
{
lean_dec_ref(v_c_1657_);
lean_inc(v_x_1662_);
return v_x_1662_;
}
else
{
lean_object* v_head_1664_; lean_object* v_tail_1665_; lean_object* v___y_1667_; lean_object* v___y_1677_; lean_object* v_VF_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v_g0_1693_; uint8_t v___x_1694_; 
v_head_1664_ = lean_ctor_get(v_x_1663_, 0);
v_tail_1665_ = lean_ctor_get(v_x_1663_, 1);
v_VF_1683_ = lean_ctor_get(v_e0_1658_, 17);
v___x_1684_ = l_G2Num_PilotF5c_instInhabitedVT_default;
v___x_1685_ = lean_unsigned_to_nat(4u);
v___x_1686_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v___x_1687_ = lean_array_get_borrowed(v___x_1684_, v_VF_1683_, v_k_1659_);
v___x_1688_ = lean_array_get_borrowed(v___x_1684_, v_VF_1683_, v_head_1664_);
lean_inc(v___x_1688_);
lean_inc(v___x_1687_);
v___x_1689_ = l_G2Num_PilotF5c_vdot(v_c_1657_, v___x_1687_, v___x_1688_);
lean_inc_ref_n(v_c_1657_, 4);
v___x_1690_ = l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1___lam__0(v___x_1685_, v___x_1660_, v_c_1657_, v___x_1686_, v_nrm2_1661_, v_k_1659_);
v___x_1691_ = l_G2Num_PilotF5c_TM_mul(v_c_1657_, v___x_1689_, v___x_1690_);
v___x_1692_ = l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1___lam__0(v___x_1685_, v___x_1660_, v_c_1657_, v___x_1686_, v_nrm2_1661_, v_head_1664_);
v_g0_1693_ = l_G2Num_PilotF5c_TM_mul(v_c_1657_, v___x_1691_, v___x_1692_);
v___x_1694_ = lean_nat_dec_eq(v_k_1659_, v_head_1664_);
if (v___x_1694_ == 0)
{
v___y_1677_ = v_g0_1693_;
goto v___jp_1676_;
}
else
{
lean_object* v___x_1695_; lean_object* v___x_1696_; 
v___x_1695_ = lean_obj_once(&l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__2, &l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__2_once, _init_l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1___closed__2);
v___x_1696_ = l_G2Num_PilotF5c_TM_sub(v_g0_1693_, v___x_1695_);
v___y_1677_ = v___x_1696_;
goto v___jp_1676_;
}
v___jp_1666_:
{
lean_object* v_mg_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; 
v_mg_1668_ = lean_nat_to_int(v___y_1667_);
v___x_1669_ = lean_int_mul(v_mg_1668_, v_mg_1668_);
lean_dec(v_mg_1668_);
v___x_1670_ = lean_int_neg(v___x_1669_);
lean_dec(v___x_1669_);
v___x_1671_ = l_G2Num_PilotF5c_SQ;
v___x_1672_ = lean_int_ediv(v___x_1670_, v___x_1671_);
lean_dec(v___x_1670_);
v___x_1673_ = lean_int_neg(v___x_1672_);
lean_dec(v___x_1672_);
v___x_1674_ = lean_int_add(v_x_1662_, v___x_1673_);
lean_dec(v___x_1673_);
v___x_1675_ = l_List_foldl___at___00List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1_spec__1(v_c_1657_, v_e0_1658_, v_k_1659_, v___x_1660_, v_nrm2_1661_, v___x_1674_, v_tail_1665_);
return v___x_1675_;
}
v___jp_1676_:
{
lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; uint8_t v___x_1682_; 
lean_inc_ref(v___y_1677_);
v___x_1678_ = l_G2Num_PilotF5c_TM_lower(v_c_1657_, v___y_1677_);
v___x_1679_ = lean_nat_abs(v___x_1678_);
lean_dec(v___x_1678_);
v___x_1680_ = l_G2Num_PilotF5c_TM_upper(v_c_1657_, v___y_1677_);
v___x_1681_ = lean_nat_abs(v___x_1680_);
lean_dec(v___x_1680_);
v___x_1682_ = lean_nat_dec_le(v___x_1679_, v___x_1681_);
if (v___x_1682_ == 0)
{
lean_dec(v___x_1681_);
v___y_1667_ = v___x_1679_;
goto v___jp_1666_;
}
else
{
lean_dec(v___x_1679_);
v___y_1667_ = v___x_1681_;
goto v___jp_1666_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1___boxed(lean_object* v_c_1697_, lean_object* v_e0_1698_, lean_object* v_k_1699_, lean_object* v___x_1700_, lean_object* v_nrm2_1701_, lean_object* v_x_1702_, lean_object* v_x_1703_){
_start:
{
lean_object* v_res_1704_; 
v_res_1704_ = l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1(v_c_1697_, v_e0_1698_, v_k_1699_, v___x_1700_, v_nrm2_1701_, v_x_1702_, v_x_1703_);
lean_dec(v_x_1703_);
lean_dec(v_x_1702_);
lean_dec_ref(v_nrm2_1701_);
lean_dec_ref(v___x_1700_);
lean_dec(v_k_1699_);
lean_dec_ref(v_e0_1698_);
return v_res_1704_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__2(lean_object* v_c_1705_, lean_object* v_e0_1706_, lean_object* v___x_1707_, lean_object* v_nrm2_1708_, lean_object* v_x_1709_, lean_object* v_x_1710_){
_start:
{
if (lean_obj_tag(v_x_1710_) == 0)
{
lean_dec_ref(v_c_1705_);
return v_x_1709_;
}
else
{
lean_object* v_head_1711_; lean_object* v_tail_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; 
v_head_1711_ = lean_ctor_get(v_x_1710_, 0);
v_tail_1712_ = lean_ctor_get(v_x_1710_, 1);
v___x_1713_ = lean_obj_once(&l_G2Num_PilotF5d_frameOk5___closed__0, &l_G2Num_PilotF5d_frameOk5___closed__0_once, _init_l_G2Num_PilotF5d_frameOk5___closed__0);
lean_inc_ref(v_c_1705_);
v___x_1714_ = l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__1(v_c_1705_, v_e0_1706_, v_head_1711_, v___x_1707_, v_nrm2_1708_, v_x_1709_, v___x_1713_);
lean_dec(v_x_1709_);
v_x_1709_ = v___x_1714_;
v_x_1710_ = v_tail_1712_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__2___boxed(lean_object* v_c_1716_, lean_object* v_e0_1717_, lean_object* v___x_1718_, lean_object* v_nrm2_1719_, lean_object* v_x_1720_, lean_object* v_x_1721_){
_start:
{
lean_object* v_res_1722_; 
v_res_1722_ = l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__2(v_c_1716_, v_e0_1717_, v___x_1718_, v_nrm2_1719_, v_x_1720_, v_x_1721_);
lean_dec(v_x_1721_);
lean_dec_ref(v_nrm2_1719_);
lean_dec_ref(v___x_1718_);
lean_dec_ref(v_e0_1717_);
return v_res_1722_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__6(lean_object* v_e_1723_, size_t v_sz_1724_, size_t v_i_1725_, lean_object* v_bs_1726_){
_start:
{
uint8_t v___x_1727_; 
v___x_1727_ = lean_usize_dec_lt(v_i_1725_, v_sz_1724_);
if (v___x_1727_ == 0)
{
lean_dec_ref(v_e_1723_);
return v_bs_1726_;
}
else
{
lean_object* v_v_1728_; lean_object* v___x_1729_; lean_object* v_bs_x27_1730_; lean_object* v___x_1731_; size_t v___x_1732_; size_t v___x_1733_; lean_object* v___x_1734_; 
v_v_1728_ = lean_array_uget(v_bs_1726_, v_i_1725_);
v___x_1729_ = lean_unsigned_to_nat(0u);
v_bs_x27_1730_ = lean_array_uset(v_bs_1726_, v_i_1725_, v___x_1729_);
lean_inc_ref(v_e_1723_);
v___x_1731_ = l_G2Num_PilotF5d_thDKBody(v_e_1723_, v_v_1728_);
lean_dec(v_v_1728_);
v___x_1732_ = ((size_t)1ULL);
v___x_1733_ = lean_usize_add(v_i_1725_, v___x_1732_);
v___x_1734_ = lean_array_uset(v_bs_x27_1730_, v_i_1725_, v___x_1731_);
v_i_1725_ = v___x_1733_;
v_bs_1726_ = v___x_1734_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__6___boxed(lean_object* v_e_1736_, lean_object* v_sz_1737_, lean_object* v_i_1738_, lean_object* v_bs_1739_){
_start:
{
size_t v_sz_boxed_1740_; size_t v_i_boxed_1741_; lean_object* v_res_1742_; 
v_sz_boxed_1740_ = lean_unbox_usize(v_sz_1737_);
lean_dec(v_sz_1737_);
v_i_boxed_1741_ = lean_unbox_usize(v_i_1738_);
lean_dec(v_i_1738_);
v_res_1742_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__6(v_e_1736_, v_sz_boxed_1740_, v_i_boxed_1741_, v_bs_1739_);
return v_res_1742_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__4(lean_object* v_e_1743_, lean_object* v_vln_1744_, lean_object* v_c_1745_, size_t v_sz_1746_, size_t v_i_1747_, lean_object* v_bs_1748_){
_start:
{
uint8_t v___x_1749_; 
v___x_1749_ = lean_usize_dec_lt(v_i_1747_, v_sz_1746_);
if (v___x_1749_ == 0)
{
return v_bs_1748_;
}
else
{
lean_object* v_ct_1750_; lean_object* v_sc_1751_; lean_object* v_v_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v_bs_x27_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; size_t v___x_1765_; size_t v___x_1766_; lean_object* v___x_1767_; 
v_ct_1750_ = lean_ctor_get(v_e_1743_, 2);
v_sc_1751_ = lean_ctor_get(v_e_1743_, 3);
v_v_1752_ = lean_array_uget(v_bs_1748_, v_i_1747_);
v___x_1753_ = l_G2Num_PilotF5c_instInhabitedVT_default;
v___x_1754_ = lean_unsigned_to_nat(0u);
v_bs_x27_1755_ = lean_array_uset(v_bs_1748_, v_i_1747_, v___x_1754_);
v___x_1756_ = lean_array_get_borrowed(v___x_1753_, v_vln_1744_, v_v_1752_);
lean_dec(v_v_1752_);
lean_inc(v___x_1756_);
v___x_1757_ = l_G2Num_PilotF5c_vrange(v_c_1745_, v___x_1756_);
v___x_1758_ = l_G2Num_PilotF5c_IVec_absMax(v___x_1757_);
lean_dec_ref(v___x_1757_);
v___x_1759_ = l_G2Num_PilotF5c_beta(v_ct_1750_, v___x_1758_);
lean_dec_ref(v___x_1758_);
v___x_1760_ = lean_int_mul(v___x_1759_, v_sc_1751_);
lean_dec(v___x_1759_);
v___x_1761_ = lean_int_neg(v___x_1760_);
lean_dec(v___x_1760_);
v___x_1762_ = l_G2Num_PilotF5c_SQ;
v___x_1763_ = lean_int_ediv(v___x_1761_, v___x_1762_);
lean_dec(v___x_1761_);
v___x_1764_ = lean_int_neg(v___x_1763_);
lean_dec(v___x_1763_);
v___x_1765_ = ((size_t)1ULL);
v___x_1766_ = lean_usize_add(v_i_1747_, v___x_1765_);
v___x_1767_ = lean_array_uset(v_bs_x27_1755_, v_i_1747_, v___x_1764_);
v_i_1747_ = v___x_1766_;
v_bs_1748_ = v___x_1767_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__4___boxed(lean_object* v_e_1769_, lean_object* v_vln_1770_, lean_object* v_c_1771_, lean_object* v_sz_1772_, lean_object* v_i_1773_, lean_object* v_bs_1774_){
_start:
{
size_t v_sz_boxed_1775_; size_t v_i_boxed_1776_; lean_object* v_res_1777_; 
v_sz_boxed_1775_ = lean_unbox_usize(v_sz_1772_);
lean_dec(v_sz_1772_);
v_i_boxed_1776_ = lean_unbox_usize(v_i_1773_);
lean_dec(v_i_1773_);
v_res_1777_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__4(v_e_1769_, v_vln_1770_, v_c_1771_, v_sz_boxed_1775_, v_i_boxed_1776_, v_bs_1774_);
lean_dec_ref(v_c_1771_);
lean_dec_ref(v_vln_1770_);
lean_dec_ref(v_e_1769_);
return v_res_1777_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__3_spec__4(lean_object* v_e0_1778_, lean_object* v_c_1779_, lean_object* v___x_1780_, lean_object* v_nrm2_1781_, size_t v_sz_1782_, size_t v_i_1783_, lean_object* v_bs_1784_){
_start:
{
uint8_t v___x_1785_; 
v___x_1785_ = lean_usize_dec_lt(v_i_1783_, v_sz_1782_);
if (v___x_1785_ == 0)
{
lean_dec_ref(v_c_1779_);
return v_bs_1784_;
}
else
{
lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v_v_1788_; lean_object* v___x_1789_; lean_object* v_bs_x27_1790_; lean_object* v___y_1792_; uint8_t v___x_1800_; 
v___x_1786_ = l_G2Num_PilotF5c_instInhabitedVT_default;
v___x_1787_ = lean_unsigned_to_nat(4u);
v_v_1788_ = lean_array_uget(v_bs_1784_, v_i_1783_);
v___x_1789_ = lean_unsigned_to_nat(0u);
v_bs_x27_1790_ = lean_array_uset(v_bs_1784_, v_i_1783_, v___x_1789_);
v___x_1800_ = lean_nat_dec_lt(v_v_1788_, v___x_1787_);
if (v___x_1800_ == 0)
{
lean_object* v___x_1801_; lean_object* v___x_1802_; 
v___x_1801_ = l_G2Num_PilotF5d_frDenF(v___x_1780_, v_v_1788_);
lean_inc_ref(v_c_1779_);
v___x_1802_ = l_G2Num_PilotF5c_TM_invsqrt(v_c_1779_, v___x_1801_);
v___y_1792_ = v___x_1802_;
goto v___jp_1791_;
}
else
{
lean_object* v___x_1803_; lean_object* v___x_1804_; 
v___x_1803_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v___x_1804_ = lean_array_get_borrowed(v___x_1803_, v_nrm2_1781_, v_v_1788_);
lean_inc(v___x_1804_);
v___y_1792_ = v___x_1804_;
goto v___jp_1791_;
}
v___jp_1791_:
{
lean_object* v_VF_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; size_t v___x_1796_; size_t v___x_1797_; lean_object* v___x_1798_; 
v_VF_1793_ = lean_ctor_get(v_e0_1778_, 17);
v___x_1794_ = lean_array_get_borrowed(v___x_1786_, v_VF_1793_, v_v_1788_);
lean_dec(v_v_1788_);
lean_inc(v___x_1794_);
lean_inc_ref(v_c_1779_);
v___x_1795_ = l_G2Num_PilotF5c_vsmul(v_c_1779_, v___y_1792_, v___x_1794_);
v___x_1796_ = ((size_t)1ULL);
v___x_1797_ = lean_usize_add(v_i_1783_, v___x_1796_);
v___x_1798_ = lean_array_uset(v_bs_x27_1790_, v_i_1783_, v___x_1795_);
v_i_1783_ = v___x_1797_;
v_bs_1784_ = v___x_1798_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__3_spec__4___boxed(lean_object* v_e0_1805_, lean_object* v_c_1806_, lean_object* v___x_1807_, lean_object* v_nrm2_1808_, lean_object* v_sz_1809_, lean_object* v_i_1810_, lean_object* v_bs_1811_){
_start:
{
size_t v_sz_boxed_1812_; size_t v_i_boxed_1813_; lean_object* v_res_1814_; 
v_sz_boxed_1812_ = lean_unbox_usize(v_sz_1809_);
lean_dec(v_sz_1809_);
v_i_boxed_1813_ = lean_unbox_usize(v_i_1810_);
lean_dec(v_i_1810_);
v_res_1814_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__3_spec__4(v_e0_1805_, v_c_1806_, v___x_1807_, v_nrm2_1808_, v_sz_boxed_1812_, v_i_boxed_1813_, v_bs_1811_);
lean_dec_ref(v_nrm2_1808_);
lean_dec_ref(v___x_1807_);
lean_dec_ref(v_e0_1805_);
return v_res_1814_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__3(lean_object* v___x_1815_, lean_object* v_c_1816_, lean_object* v_nrm2_1817_, lean_object* v_e0_1818_, size_t v_sz_1819_, size_t v_i_1820_, lean_object* v_bs_1821_){
_start:
{
uint8_t v___x_1822_; 
v___x_1822_ = lean_usize_dec_lt(v_i_1820_, v_sz_1819_);
if (v___x_1822_ == 0)
{
lean_dec_ref(v_c_1816_);
return v_bs_1821_;
}
else
{
lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v_v_1825_; lean_object* v___x_1826_; lean_object* v_bs_x27_1827_; lean_object* v___y_1829_; uint8_t v___x_1837_; 
v___x_1823_ = lean_unsigned_to_nat(4u);
v___x_1824_ = l_G2Num_PilotF5c_instInhabitedVT_default;
v_v_1825_ = lean_array_uget(v_bs_1821_, v_i_1820_);
v___x_1826_ = lean_unsigned_to_nat(0u);
v_bs_x27_1827_ = lean_array_uset(v_bs_1821_, v_i_1820_, v___x_1826_);
v___x_1837_ = lean_nat_dec_lt(v_v_1825_, v___x_1823_);
if (v___x_1837_ == 0)
{
lean_object* v___x_1838_; lean_object* v___x_1839_; 
v___x_1838_ = l_G2Num_PilotF5d_frDenF(v___x_1815_, v_v_1825_);
lean_inc_ref(v_c_1816_);
v___x_1839_ = l_G2Num_PilotF5c_TM_invsqrt(v_c_1816_, v___x_1838_);
v___y_1829_ = v___x_1839_;
goto v___jp_1828_;
}
else
{
lean_object* v___x_1840_; lean_object* v___x_1841_; 
v___x_1840_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v___x_1841_ = lean_array_get_borrowed(v___x_1840_, v_nrm2_1817_, v_v_1825_);
lean_inc(v___x_1841_);
v___y_1829_ = v___x_1841_;
goto v___jp_1828_;
}
v___jp_1828_:
{
lean_object* v_VF_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; size_t v___x_1833_; size_t v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; 
v_VF_1830_ = lean_ctor_get(v_e0_1818_, 17);
v___x_1831_ = lean_array_get_borrowed(v___x_1824_, v_VF_1830_, v_v_1825_);
lean_dec(v_v_1825_);
lean_inc(v___x_1831_);
lean_inc_ref(v_c_1816_);
v___x_1832_ = l_G2Num_PilotF5c_vsmul(v_c_1816_, v___y_1829_, v___x_1831_);
v___x_1833_ = ((size_t)1ULL);
v___x_1834_ = lean_usize_add(v_i_1820_, v___x_1833_);
v___x_1835_ = lean_array_uset(v_bs_x27_1827_, v_i_1820_, v___x_1832_);
v___x_1836_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__3_spec__4(v_e0_1818_, v_c_1816_, v___x_1815_, v_nrm2_1817_, v_sz_1819_, v___x_1834_, v___x_1835_);
return v___x_1836_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__3___boxed(lean_object* v___x_1842_, lean_object* v_c_1843_, lean_object* v_nrm2_1844_, lean_object* v_e0_1845_, lean_object* v_sz_1846_, lean_object* v_i_1847_, lean_object* v_bs_1848_){
_start:
{
size_t v_sz_boxed_1849_; size_t v_i_boxed_1850_; lean_object* v_res_1851_; 
v_sz_boxed_1849_ = lean_unbox_usize(v_sz_1846_);
lean_dec(v_sz_1846_);
v_i_boxed_1850_ = lean_unbox_usize(v_i_1847_);
lean_dec(v_i_1847_);
v_res_1851_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__3(v___x_1842_, v_c_1843_, v_nrm2_1844_, v_e0_1845_, v_sz_boxed_1849_, v_i_boxed_1850_, v_bs_1848_);
lean_dec_ref(v_e0_1845_);
lean_dec_ref(v_nrm2_1844_);
lean_dec_ref(v___x_1842_);
return v_res_1851_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__0(lean_object* v___x_1852_, lean_object* v_c_1853_, size_t v_sz_1854_, size_t v_i_1855_, lean_object* v_bs_1856_){
_start:
{
uint8_t v___x_1857_; 
v___x_1857_ = lean_usize_dec_lt(v_i_1855_, v_sz_1854_);
if (v___x_1857_ == 0)
{
lean_dec_ref(v_c_1853_);
return v_bs_1856_;
}
else
{
lean_object* v_v_1858_; lean_object* v___x_1859_; lean_object* v_bs_x27_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; size_t v___x_1863_; size_t v___x_1864_; lean_object* v___x_1865_; 
v_v_1858_ = lean_array_uget(v_bs_1856_, v_i_1855_);
v___x_1859_ = lean_unsigned_to_nat(0u);
v_bs_x27_1860_ = lean_array_uset(v_bs_1856_, v_i_1855_, v___x_1859_);
v___x_1861_ = l_G2Num_PilotF5d_frDenF(v___x_1852_, v_v_1858_);
lean_dec(v_v_1858_);
lean_inc_ref(v_c_1853_);
v___x_1862_ = l_G2Num_PilotF5c_TM_invsqrt(v_c_1853_, v___x_1861_);
v___x_1863_ = ((size_t)1ULL);
v___x_1864_ = lean_usize_add(v_i_1855_, v___x_1863_);
v___x_1865_ = lean_array_uset(v_bs_x27_1860_, v_i_1855_, v___x_1862_);
v_i_1855_ = v___x_1864_;
v_bs_1856_ = v___x_1865_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__0___boxed(lean_object* v___x_1867_, lean_object* v_c_1868_, lean_object* v_sz_1869_, lean_object* v_i_1870_, lean_object* v_bs_1871_){
_start:
{
size_t v_sz_boxed_1872_; size_t v_i_boxed_1873_; lean_object* v_res_1874_; 
v_sz_boxed_1872_ = lean_unbox_usize(v_sz_1869_);
lean_dec(v_sz_1869_);
v_i_boxed_1873_ = lean_unbox_usize(v_i_1870_);
lean_dec(v_i_1870_);
v_res_1874_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__0(v___x_1867_, v_c_1868_, v_sz_boxed_1872_, v_i_boxed_1873_, v_bs_1871_);
lean_dec_ref(v___x_1867_);
return v_res_1874_;
}
}
static lean_object* _init_l_G2Num_PilotF5d_r4Of___closed__0(void){
_start:
{
lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; 
v___x_1875_ = lean_box(0);
v___x_1876_ = lean_unsigned_to_nat(3u);
v___x_1877_ = lean_unsigned_to_nat(1u);
v___x_1878_ = l_List_range_x27TR_go(v___x_1877_, v___x_1876_, v___x_1876_, v___x_1875_);
return v___x_1878_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_r4Of(lean_object* v_e_1879_){
_start:
{
lean_object* v_p_1880_; lean_object* v_p_1881_; lean_object* v_p_1882_; lean_object* v_lam5full_1883_; lean_object* v_c_1884_; lean_object* v___x_1885_; size_t v_sz_1886_; size_t v___x_1887_; lean_object* v_nrm2_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v_ef2_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v_rrS_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v_hi_1899_; lean_object* v___x_1901_; uint8_t v_isShared_1902_; uint8_t v_isSharedCheck_1926_; 
v_p_1880_ = lean_ctor_get(v_e_1879_, 0);
v_p_1881_ = lean_ctor_get(v_p_1880_, 0);
v_p_1882_ = lean_ctor_get(v_p_1881_, 0);
v_lam5full_1883_ = lean_ctor_get(v_e_1879_, 9);
v_c_1884_ = lean_ctor_get(v_p_1882_, 1);
v___x_1885_ = lean_obj_once(&l_G2Num_PilotF5d_r0Of___closed__0, &l_G2Num_PilotF5d_r0Of___closed__0_once, _init_l_G2Num_PilotF5d_r0Of___closed__0);
v_sz_1886_ = lean_usize_once(&l_G2Num_PilotF5d_r0Of___closed__1, &l_G2Num_PilotF5d_r0Of___closed__1_once, _init_l_G2Num_PilotF5d_r0Of___closed__1);
v___x_1887_ = ((size_t)0ULL);
lean_inc_ref_n(v_c_1884_, 2);
v_nrm2_1888_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__0(v_p_1881_, v_c_1884_, v_sz_1886_, v___x_1887_, v___x_1885_);
v___x_1889_ = lean_unsigned_to_nat(0u);
v___x_1890_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0);
v___x_1891_ = lean_unsigned_to_nat(1u);
v___x_1892_ = lean_obj_once(&l_G2Num_PilotF5d_frameOk5___closed__0, &l_G2Num_PilotF5d_frameOk5___closed__0_once, _init_l_G2Num_PilotF5d_frameOk5___closed__0);
v_ef2_1893_ = l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__2(v_c_1884_, v_p_1882_, v_p_1881_, v_nrm2_1888_, v___x_1890_, v___x_1892_);
v___x_1894_ = lean_unsigned_to_nat(3u);
v___x_1895_ = lean_obj_once(&l_G2Num_PilotF5d_r4Of___closed__0, &l_G2Num_PilotF5d_r4Of___closed__0_once, _init_l_G2Num_PilotF5d_r4Of___closed__0);
lean_inc_ref(v_p_1880_);
v_rrS_1896_ = l_List_foldl___at___00G2Num_PilotF5d_r4Of_spec__5(v_p_1880_, v___x_1890_, v___x_1895_);
lean_inc(v_rrS_1896_);
v___x_1897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1897_, 0, v_rrS_1896_);
lean_ctor_set(v___x_1897_, 1, v_rrS_1896_);
v___x_1898_ = l_G2Num_PilotF5c_SI_sqrt(v___x_1897_);
lean_dec_ref_known(v___x_1897_, 2);
v_hi_1899_ = lean_ctor_get(v___x_1898_, 1);
v_isSharedCheck_1926_ = !lean_is_exclusive(v___x_1898_);
if (v_isSharedCheck_1926_ == 0)
{
lean_object* v_unused_1927_; 
v_unused_1927_ = lean_ctor_get(v___x_1898_, 0);
lean_dec(v_unused_1927_);
v___x_1901_ = v___x_1898_;
v_isShared_1902_ = v_isSharedCheck_1926_;
goto v_resetjp_1900_;
}
else
{
lean_inc(v_hi_1899_);
lean_dec(v___x_1898_);
v___x_1901_ = lean_box(0);
v_isShared_1902_ = v_isSharedCheck_1926_;
goto v_resetjp_1900_;
}
v_resetjp_1900_:
{
lean_object* v___x_1904_; 
lean_inc(v_ef2_1893_);
if (v_isShared_1902_ == 0)
{
lean_ctor_set(v___x_1901_, 1, v_ef2_1893_);
lean_ctor_set(v___x_1901_, 0, v_ef2_1893_);
v___x_1904_ = v___x_1901_;
goto v_reusejp_1903_;
}
else
{
lean_object* v_reuseFailAlloc_1925_; 
v_reuseFailAlloc_1925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1925_, 0, v_ef2_1893_);
lean_ctor_set(v_reuseFailAlloc_1925_, 1, v_ef2_1893_);
v___x_1904_ = v_reuseFailAlloc_1925_;
goto v_reusejp_1903_;
}
v_reusejp_1903_:
{
lean_object* v___x_1905_; lean_object* v_hi_1906_; lean_object* v_vln_1907_; lean_object* v_bv_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___y_1913_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; uint8_t v___x_1924_; 
v___x_1905_ = l_G2Num_PilotF5c_SI_sqrt(v___x_1904_);
lean_dec_ref(v___x_1904_);
v_hi_1906_ = lean_ctor_get(v___x_1905_, 1);
lean_inc(v_hi_1906_);
lean_dec_ref(v___x_1905_);
lean_inc_ref(v_c_1884_);
v_vln_1907_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__3(v_p_1881_, v_c_1884_, v_nrm2_1888_, v_p_1882_, v_sz_1886_, v___x_1887_, v___x_1885_);
v_bv_1908_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__4(v_e_1879_, v_vln_1907_, v_c_1884_, v_sz_1886_, v___x_1887_, v___x_1885_);
lean_inc_ref_n(v_e_1879_, 6);
v___x_1909_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__6(v_e_1879_, v_sz_1886_, v___x_1887_, v___x_1885_);
v___x_1910_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__7(v_e_1879_, v_sz_1886_, v___x_1887_, v___x_1885_);
v___x_1911_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_r4Of_spec__8(v_bv_1908_, v_e_1879_, v_sz_1886_, v___x_1887_, v___x_1885_);
v___x_1918_ = l_G2Num_PilotF5d_lamTF(v_e_1879_, v___x_1889_);
v___x_1919_ = l_G2Num_PilotF5d_lamTF(v_e_1879_, v___x_1891_);
v___x_1920_ = l_G2Num_PilotF5c_TM_sub(v___x_1918_, v___x_1919_);
v___x_1921_ = l_G2Num_PilotF5c_TM_lower(v_c_1884_, v___x_1920_);
v___x_1922_ = l_G2Num_PilotF5d_lloF(v_e_1879_, v___x_1894_);
v___x_1923_ = lean_int_sub(v___x_1922_, v_lam5full_1883_);
lean_dec(v___x_1922_);
v___x_1924_ = lean_int_dec_le(v___x_1921_, v___x_1923_);
if (v___x_1924_ == 0)
{
lean_dec(v___x_1921_);
v___y_1913_ = v___x_1923_;
goto v___jp_1912_;
}
else
{
lean_dec(v___x_1923_);
v___y_1913_ = v___x_1921_;
goto v___jp_1912_;
}
v___jp_1912_:
{
lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; 
v___x_1914_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__0);
v___x_1915_ = lean_int_mul(v___x_1914_, v_hi_1899_);
v___x_1916_ = lean_int_sub(v___y_1913_, v___x_1915_);
lean_dec(v___x_1915_);
lean_dec(v___y_1913_);
v___x_1917_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1917_, 0, v_e_1879_);
lean_ctor_set(v___x_1917_, 1, v_nrm2_1888_);
lean_ctor_set(v___x_1917_, 2, v_hi_1906_);
lean_ctor_set(v___x_1917_, 3, v_vln_1907_);
lean_ctor_set(v___x_1917_, 4, v_bv_1908_);
lean_ctor_set(v___x_1917_, 5, v___x_1909_);
lean_ctor_set(v___x_1917_, 6, v___x_1910_);
lean_ctor_set(v___x_1917_, 7, v___x_1911_);
lean_ctor_set(v___x_1917_, 8, v_hi_1899_);
lean_ctor_set(v___x_1917_, 9, v___x_1916_);
return v___x_1917_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_nrm2F(lean_object* v_e_1928_, lean_object* v_k_1929_){
_start:
{
lean_object* v___x_1930_; uint8_t v___x_1931_; 
v___x_1930_ = lean_unsigned_to_nat(4u);
v___x_1931_ = lean_nat_dec_lt(v_k_1929_, v___x_1930_);
if (v___x_1931_ == 0)
{
lean_object* v_p_1932_; lean_object* v_p_1933_; lean_object* v_p_1934_; lean_object* v_p_1935_; lean_object* v_c_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; 
v_p_1932_ = lean_ctor_get(v_e_1928_, 0);
lean_inc_ref(v_p_1932_);
lean_dec_ref(v_e_1928_);
v_p_1933_ = lean_ctor_get(v_p_1932_, 0);
lean_inc_ref(v_p_1933_);
lean_dec_ref(v_p_1932_);
v_p_1934_ = lean_ctor_get(v_p_1933_, 0);
lean_inc_ref(v_p_1934_);
lean_dec_ref(v_p_1933_);
v_p_1935_ = lean_ctor_get(v_p_1934_, 0);
v_c_1936_ = lean_ctor_get(v_p_1935_, 1);
lean_inc_ref(v_c_1936_);
v___x_1937_ = l_G2Num_PilotF5d_frDenF(v_p_1934_, v_k_1929_);
lean_dec_ref(v_p_1934_);
v___x_1938_ = l_G2Num_PilotF5c_TM_invsqrt(v_c_1936_, v___x_1937_);
return v___x_1938_;
}
else
{
lean_object* v_nrm2A_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; 
v_nrm2A_1939_ = lean_ctor_get(v_e_1928_, 1);
lean_inc_ref(v_nrm2A_1939_);
lean_dec_ref(v_e_1928_);
v___x_1940_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v___x_1941_ = lean_array_get(v___x_1940_, v_nrm2A_1939_, v_k_1929_);
lean_dec_ref(v_nrm2A_1939_);
return v___x_1941_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_nrm2F___boxed(lean_object* v_e_1942_, lean_object* v_k_1943_){
_start:
{
lean_object* v_res_1944_; 
v_res_1944_ = l_G2Num_PilotF5d_nrm2F(v_e_1942_, v_k_1943_);
lean_dec(v_k_1943_);
return v_res_1944_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_vlnF(lean_object* v_e_1945_, lean_object* v_l_1946_){
_start:
{
lean_object* v___x_1947_; lean_object* v___x_1948_; uint8_t v___x_1949_; 
v___x_1947_ = l_G2Num_PilotF5c_instInhabitedVT_default;
v___x_1948_ = lean_unsigned_to_nat(4u);
v___x_1949_ = lean_nat_dec_lt(v_l_1946_, v___x_1948_);
if (v___x_1949_ == 0)
{
lean_object* v_p_1950_; lean_object* v_p_1951_; lean_object* v_p_1952_; lean_object* v_p_1953_; lean_object* v_c_1954_; lean_object* v_VF_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; 
v_p_1950_ = lean_ctor_get(v_e_1945_, 0);
v_p_1951_ = lean_ctor_get(v_p_1950_, 0);
v_p_1952_ = lean_ctor_get(v_p_1951_, 0);
v_p_1953_ = lean_ctor_get(v_p_1952_, 0);
v_c_1954_ = lean_ctor_get(v_p_1953_, 1);
lean_inc_ref(v_c_1954_);
v_VF_1955_ = lean_ctor_get(v_p_1953_, 17);
lean_inc_ref(v_VF_1955_);
v___x_1956_ = l_G2Num_PilotF5d_nrm2F(v_e_1945_, v_l_1946_);
v___x_1957_ = lean_array_get(v___x_1947_, v_VF_1955_, v_l_1946_);
lean_dec_ref(v_VF_1955_);
v___x_1958_ = l_G2Num_PilotF5c_vsmul(v_c_1954_, v___x_1956_, v___x_1957_);
return v___x_1958_;
}
else
{
lean_object* v_vlnA_1959_; lean_object* v___x_1960_; 
v_vlnA_1959_ = lean_ctor_get(v_e_1945_, 3);
lean_inc_ref(v_vlnA_1959_);
lean_dec_ref(v_e_1945_);
v___x_1960_ = lean_array_get(v___x_1947_, v_vlnA_1959_, v_l_1946_);
lean_dec_ref(v_vlnA_1959_);
return v___x_1960_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_vlnF___boxed(lean_object* v_e_1961_, lean_object* v_l_1962_){
_start:
{
lean_object* v_res_1963_; 
v_res_1963_ = l_G2Num_PilotF5d_vlnF(v_e_1961_, v_l_1962_);
lean_dec(v_l_1962_);
return v_res_1963_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_bvF(lean_object* v_e_1964_, lean_object* v_l_1965_){
_start:
{
lean_object* v___x_1966_; uint8_t v___x_1967_; 
v___x_1966_ = lean_unsigned_to_nat(4u);
v___x_1967_ = lean_nat_dec_lt(v_l_1965_, v___x_1966_);
if (v___x_1967_ == 0)
{
lean_object* v_p_1968_; lean_object* v_p_1969_; lean_object* v_p_1970_; lean_object* v_p_1971_; lean_object* v_ct_1972_; lean_object* v_sc_1973_; lean_object* v_c_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; 
v_p_1968_ = lean_ctor_get(v_e_1964_, 0);
v_p_1969_ = lean_ctor_get(v_p_1968_, 0);
v_p_1970_ = lean_ctor_get(v_p_1969_, 0);
v_p_1971_ = lean_ctor_get(v_p_1970_, 0);
v_ct_1972_ = lean_ctor_get(v_p_1968_, 2);
lean_inc_ref(v_ct_1972_);
v_sc_1973_ = lean_ctor_get(v_p_1968_, 3);
lean_inc(v_sc_1973_);
v_c_1974_ = lean_ctor_get(v_p_1971_, 1);
lean_inc_ref(v_c_1974_);
v___x_1975_ = l_G2Num_PilotF5d_vlnF(v_e_1964_, v_l_1965_);
v___x_1976_ = l_G2Num_PilotF5c_vrange(v_c_1974_, v___x_1975_);
lean_dec_ref(v_c_1974_);
v___x_1977_ = l_G2Num_PilotF5c_IVec_absMax(v___x_1976_);
lean_dec_ref(v___x_1976_);
v___x_1978_ = l_G2Num_PilotF5c_beta(v_ct_1972_, v___x_1977_);
lean_dec_ref(v___x_1977_);
lean_dec_ref(v_ct_1972_);
v___x_1979_ = lean_int_mul(v___x_1978_, v_sc_1973_);
lean_dec(v_sc_1973_);
lean_dec(v___x_1978_);
v___x_1980_ = lean_int_neg(v___x_1979_);
lean_dec(v___x_1979_);
v___x_1981_ = l_G2Num_PilotF5c_SQ;
v___x_1982_ = lean_int_ediv(v___x_1980_, v___x_1981_);
lean_dec(v___x_1980_);
v___x_1983_ = lean_int_neg(v___x_1982_);
lean_dec(v___x_1982_);
return v___x_1983_;
}
else
{
lean_object* v_bvA_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; 
v_bvA_1984_ = lean_ctor_get(v_e_1964_, 4);
lean_inc_ref(v_bvA_1984_);
lean_dec_ref(v_e_1964_);
v___x_1985_ = l_Int_instInhabited;
v___x_1986_ = lean_array_get(v___x_1985_, v_bvA_1984_, v_l_1965_);
lean_dec_ref(v_bvA_1984_);
return v___x_1986_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_bvF___boxed(lean_object* v_e_1987_, lean_object* v_l_1988_){
_start:
{
lean_object* v_res_1989_; 
v_res_1989_ = l_G2Num_PilotF5d_bvF(v_e_1987_, v_l_1988_);
lean_dec(v_l_1988_);
return v_res_1989_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thDKF(lean_object* v_e_1990_, lean_object* v_k_1991_){
_start:
{
lean_object* v___x_1992_; uint8_t v___x_1993_; 
v___x_1992_ = lean_unsigned_to_nat(4u);
v___x_1993_ = lean_nat_dec_lt(v_k_1991_, v___x_1992_);
if (v___x_1993_ == 0)
{
lean_object* v_p_1994_; lean_object* v___x_1995_; 
v_p_1994_ = lean_ctor_get(v_e_1990_, 0);
lean_inc_ref(v_p_1994_);
lean_dec_ref(v_e_1990_);
v___x_1995_ = l_G2Num_PilotF5d_thDKBody(v_p_1994_, v_k_1991_);
return v___x_1995_;
}
else
{
lean_object* v_thDKA_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; 
v_thDKA_1996_ = lean_ctor_get(v_e_1990_, 5);
lean_inc_ref(v_thDKA_1996_);
lean_dec_ref(v_e_1990_);
v___x_1997_ = l_Int_instInhabited;
v___x_1998_ = lean_array_get(v___x_1997_, v_thDKA_1996_, v_k_1991_);
lean_dec_ref(v_thDKA_1996_);
return v___x_1998_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thDKF___boxed(lean_object* v_e_1999_, lean_object* v_k_2000_){
_start:
{
lean_object* v_res_2001_; 
v_res_2001_ = l_G2Num_PilotF5d_thDKF(v_e_1999_, v_k_2000_);
lean_dec(v_k_2000_);
return v_res_2001_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_schurF(lean_object* v_e_2002_, lean_object* v_k_2003_){
_start:
{
lean_object* v___x_2004_; uint8_t v___x_2005_; 
v___x_2004_ = lean_unsigned_to_nat(4u);
v___x_2005_ = lean_nat_dec_lt(v_k_2003_, v___x_2004_);
if (v___x_2005_ == 0)
{
lean_object* v_p_2006_; lean_object* v___x_2007_; 
v_p_2006_ = lean_ctor_get(v_e_2002_, 0);
lean_inc_ref(v_p_2006_);
lean_dec_ref(v_e_2002_);
v___x_2007_ = l_G2Num_PilotF5d_schurBody(v_p_2006_, v_k_2003_);
return v___x_2007_;
}
else
{
lean_object* v_schurA_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; 
v_schurA_2008_ = lean_ctor_get(v_e_2002_, 6);
lean_inc_ref(v_schurA_2008_);
lean_dec_ref(v_e_2002_);
v___x_2009_ = l_Int_instInhabited;
v___x_2010_ = lean_array_get(v___x_2009_, v_schurA_2008_, v_k_2003_);
lean_dec_ref(v_schurA_2008_);
return v___x_2010_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_schurF___boxed(lean_object* v_e_2011_, lean_object* v_k_2012_){
_start:
{
lean_object* v_res_2013_; 
v_res_2013_ = l_G2Num_PilotF5d_schurF(v_e_2011_, v_k_2012_);
lean_dec(v_k_2012_);
return v_res_2013_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thTrF(lean_object* v_e_2014_, lean_object* v_k_2015_){
_start:
{
lean_object* v___x_2016_; uint8_t v___x_2017_; 
v___x_2016_ = lean_unsigned_to_nat(4u);
v___x_2017_ = lean_nat_dec_lt(v_k_2015_, v___x_2016_);
if (v___x_2017_ == 0)
{
lean_object* v_p_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; 
v_p_2018_ = lean_ctor_get(v_e_2014_, 0);
lean_inc_ref(v_p_2018_);
v___x_2019_ = l_G2Num_PilotF5d_bvF(v_e_2014_, v_k_2015_);
v___x_2020_ = l_G2Num_PilotF5d_thTrBody(v_p_2018_, v___x_2019_, v_k_2015_);
lean_dec(v___x_2019_);
return v___x_2020_;
}
else
{
lean_object* v_thTrA_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; 
v_thTrA_2021_ = lean_ctor_get(v_e_2014_, 7);
lean_inc_ref(v_thTrA_2021_);
lean_dec_ref(v_e_2014_);
v___x_2022_ = l_Int_instInhabited;
v___x_2023_ = lean_array_get(v___x_2022_, v_thTrA_2021_, v_k_2015_);
lean_dec_ref(v_thTrA_2021_);
return v___x_2023_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thTrF___boxed(lean_object* v_e_2024_, lean_object* v_k_2025_){
_start:
{
lean_object* v_res_2026_; 
v_res_2026_ = l_G2Num_PilotF5d_thTrF(v_e_2024_, v_k_2025_);
lean_dec(v_k_2025_);
return v_res_2026_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thetaF(lean_object* v_e_2027_, lean_object* v_k_2028_){
_start:
{
lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; 
lean_inc_ref(v_e_2027_);
v___x_2029_ = l_G2Num_PilotF5d_thDKF(v_e_2027_, v_k_2028_);
v___x_2030_ = l_G2Num_PilotF5d_thTrF(v_e_2027_, v_k_2028_);
v___x_2031_ = lean_int_add(v___x_2029_, v___x_2030_);
lean_dec(v___x_2030_);
lean_dec(v___x_2029_);
return v___x_2031_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thetaF___boxed(lean_object* v_e_2032_, lean_object* v_k_2033_){
_start:
{
lean_object* v_res_2034_; 
v_res_2034_ = l_G2Num_PilotF5d_thetaF(v_e_2032_, v_k_2033_);
lean_dec(v_k_2033_);
return v_res_2034_;
}
}
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_angleOk5(lean_object* v_e_2035_){
_start:
{
lean_object* v_ef_2036_; lean_object* v_deltaB_2037_; lean_object* v___x_2038_; uint8_t v___x_2039_; 
v_ef_2036_ = lean_ctor_get(v_e_2035_, 2);
v_deltaB_2037_ = lean_ctor_get(v_e_2035_, 9);
v___x_2038_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0);
v___x_2039_ = lean_int_dec_lt(v___x_2038_, v_deltaB_2037_);
if (v___x_2039_ == 0)
{
return v___x_2039_;
}
else
{
lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; uint8_t v___x_2043_; 
v___x_2040_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_ksOf5_spec__0_spec__0___closed__0);
v___x_2041_ = lean_int_mul(v___x_2040_, v_ef_2036_);
v___x_2042_ = l_G2Num_PilotF5c_SQ;
v___x_2043_ = lean_int_dec_lt(v___x_2041_, v___x_2042_);
lean_dec(v___x_2041_);
return v___x_2043_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_angleOk5___boxed(lean_object* v_e_2044_){
_start:
{
uint8_t v_res_2045_; lean_object* v_r_2046_; 
v_res_2045_ = l_G2Num_PilotF5d_angleOk5(v_e_2044_);
lean_dec_ref(v_e_2044_);
v_r_2046_ = lean_box(v_res_2045_);
return v_r_2046_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_s1ef5(lean_object* v_e_2047_){
_start:
{
lean_object* v_ef_2048_; lean_object* v___x_2049_; lean_object* v_lo_2050_; lean_object* v_hi_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; 
v_ef_2048_ = lean_ctor_get(v_e_2047_, 2);
v___x_2049_ = l_G2Num_PilotF5c_SI_one;
v_lo_2050_ = lean_ctor_get(v___x_2049_, 0);
v_hi_2051_ = lean_ctor_get(v___x_2049_, 1);
v___x_2052_ = lean_int_sub(v_lo_2050_, v_ef_2048_);
v___x_2053_ = lean_int_sub(v_hi_2051_, v_ef_2048_);
v___x_2054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2054_, 0, v___x_2052_);
lean_ctor_set(v___x_2054_, 1, v___x_2053_);
v___x_2055_ = l_G2Num_PilotF5c_SI_sqrt(v___x_2054_);
lean_dec_ref_known(v___x_2054_, 2);
return v___x_2055_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_s1ef5___boxed(lean_object* v_e_2056_){
_start:
{
lean_object* v_res_2057_; 
v_res_2057_ = l_G2Num_PilotF5d_s1ef5(v_e_2056_);
lean_dec_ref(v_e_2056_);
return v_res_2057_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thBDK5(lean_object* v_e_2058_){
_start:
{
lean_object* v_resB_2059_; lean_object* v_deltaB_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v_hi_2066_; 
v_resB_2059_ = lean_ctor_get(v_e_2058_, 8);
v_deltaB_2060_ = lean_ctor_get(v_e_2058_, 9);
lean_inc_n(v_resB_2059_, 2);
v___x_2061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2061_, 0, v_resB_2059_);
lean_ctor_set(v___x_2061_, 1, v_resB_2059_);
v___x_2062_ = l_G2Num_PilotF5d_s1ef5(v_e_2058_);
v___x_2063_ = l_G2Num_PilotF5c_SI_div(v___x_2061_, v___x_2062_);
lean_inc_n(v_deltaB_2060_, 2);
v___x_2064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2064_, 0, v_deltaB_2060_);
lean_ctor_set(v___x_2064_, 1, v_deltaB_2060_);
v___x_2065_ = l_G2Num_PilotF5c_SI_div(v___x_2063_, v___x_2064_);
v_hi_2066_ = lean_ctor_get(v___x_2065_, 1);
lean_inc(v_hi_2066_);
lean_dec_ref(v___x_2065_);
return v_hi_2066_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thBDK5___boxed(lean_object* v_e_2067_){
_start:
{
lean_object* v_res_2068_; 
v_res_2068_ = l_G2Num_PilotF5d_thBDK5(v_e_2067_);
lean_dec_ref(v_e_2067_);
return v_res_2068_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_schurB5(lean_object* v_e_2069_){
_start:
{
lean_object* v_p_2070_; lean_object* v_deltaB_2071_; lean_object* v_taus_2072_; lean_object* v_cQ2_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v_hi_2081_; 
v_p_2070_ = lean_ctor_get(v_e_2069_, 0);
lean_inc_ref(v_p_2070_);
v_deltaB_2071_ = lean_ctor_get(v_e_2069_, 9);
lean_inc_n(v_deltaB_2071_, 2);
lean_dec_ref(v_e_2069_);
v_taus_2072_ = lean_ctor_get(v_p_2070_, 4);
lean_inc(v_taus_2072_);
v_cQ2_2073_ = lean_ctor_get(v_p_2070_, 7);
lean_inc_ref(v_cQ2_2073_);
v___x_2074_ = lean_unsigned_to_nat(3u);
v___x_2075_ = l_G2Num_PilotF5d_lloF(v_p_2070_, v___x_2074_);
v___x_2076_ = lean_int_sub(v___x_2075_, v_taus_2072_);
lean_dec(v_taus_2072_);
lean_dec(v___x_2075_);
lean_inc(v___x_2076_);
v___x_2077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2077_, 0, v___x_2076_);
lean_ctor_set(v___x_2077_, 1, v___x_2076_);
v___x_2078_ = l_G2Num_PilotF5c_SI_div(v_cQ2_2073_, v___x_2077_);
v___x_2079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2079_, 0, v_deltaB_2071_);
lean_ctor_set(v___x_2079_, 1, v_deltaB_2071_);
v___x_2080_ = l_G2Num_PilotF5c_SI_div(v___x_2078_, v___x_2079_);
v_hi_2081_ = lean_ctor_get(v___x_2080_, 1);
lean_inc(v_hi_2081_);
lean_dec_ref(v___x_2080_);
return v_hi_2081_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_bB5_spec__0(lean_object* v_e_2082_, lean_object* v_x_2083_, lean_object* v_x_2084_){
_start:
{
if (lean_obj_tag(v_x_2084_) == 0)
{
lean_dec_ref(v_e_2082_);
return v_x_2083_;
}
else
{
lean_object* v_head_2085_; lean_object* v_tail_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; 
v_head_2085_ = lean_ctor_get(v_x_2084_, 0);
v_tail_2086_ = lean_ctor_get(v_x_2084_, 1);
v___x_2087_ = lean_unsigned_to_nat(1u);
v___x_2088_ = lean_nat_add(v_head_2085_, v___x_2087_);
lean_inc_ref(v_e_2082_);
v___x_2089_ = l_G2Num_PilotF5d_bvF(v_e_2082_, v___x_2088_);
lean_dec(v___x_2088_);
v___x_2090_ = lean_int_mul(v___x_2089_, v___x_2089_);
lean_dec(v___x_2089_);
v___x_2091_ = lean_int_neg(v___x_2090_);
lean_dec(v___x_2090_);
v___x_2092_ = l_G2Num_PilotF5c_SQ;
v___x_2093_ = lean_int_ediv(v___x_2091_, v___x_2092_);
lean_dec(v___x_2091_);
v___x_2094_ = lean_int_neg(v___x_2093_);
lean_dec(v___x_2093_);
v___x_2095_ = lean_int_add(v_x_2083_, v___x_2094_);
lean_dec(v___x_2094_);
lean_dec(v_x_2083_);
v_x_2083_ = v___x_2095_;
v_x_2084_ = v_tail_2086_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_bB5_spec__0___boxed(lean_object* v_e_2097_, lean_object* v_x_2098_, lean_object* v_x_2099_){
_start:
{
lean_object* v_res_2100_; 
v_res_2100_ = l_List_foldl___at___00G2Num_PilotF5d_bB5_spec__0(v_e_2097_, v_x_2098_, v_x_2099_);
lean_dec(v_x_2099_);
return v_res_2100_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_bB5(lean_object* v_e_2101_){
_start:
{
lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v_hi_2109_; 
v___x_2102_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_setupOk5_spec__1___closed__0);
v___x_2103_ = lean_obj_once(&l_G2Num_PilotF5d_r4Of___closed__0, &l_G2Num_PilotF5d_r4Of___closed__0_once, _init_l_G2Num_PilotF5d_r4Of___closed__0);
lean_inc_ref(v_e_2101_);
v___x_2104_ = l_List_foldl___at___00G2Num_PilotF5d_bB5_spec__0(v_e_2101_, v___x_2102_, v___x_2103_);
lean_inc(v___x_2104_);
v___x_2105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2105_, 0, v___x_2104_);
lean_ctor_set(v___x_2105_, 1, v___x_2104_);
v___x_2106_ = l_G2Num_PilotF5c_SI_sqrt(v___x_2105_);
lean_dec_ref_known(v___x_2105_, 2);
v___x_2107_ = l_G2Num_PilotF5d_s1ef5(v_e_2101_);
lean_dec_ref(v_e_2101_);
v___x_2108_ = l_G2Num_PilotF5c_SI_div(v___x_2106_, v___x_2107_);
v_hi_2109_ = lean_ctor_get(v___x_2108_, 1);
lean_inc(v_hi_2109_);
lean_dec_ref(v___x_2108_);
return v_hi_2109_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_thBtr5(lean_object* v_e_2110_){
_start:
{
lean_object* v_p_2111_; lean_object* v_taus_2112_; lean_object* v_cQs_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v_lo_2121_; lean_object* v_hi_2122_; lean_object* v___x_2124_; uint8_t v_isShared_2125_; uint8_t v_isSharedCheck_2138_; 
v_p_2111_ = lean_ctor_get(v_e_2110_, 0);
lean_inc_ref(v_p_2111_);
v_taus_2112_ = lean_ctor_get(v_p_2111_, 4);
lean_inc(v_taus_2112_);
v_cQs_2113_ = lean_ctor_get(v_p_2111_, 6);
lean_inc_ref(v_e_2110_);
v___x_2114_ = l_G2Num_PilotF5d_bB5(v_e_2110_);
lean_inc_n(v_cQs_2113_, 2);
v___x_2115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2115_, 0, v_cQs_2113_);
lean_ctor_set(v___x_2115_, 1, v_cQs_2113_);
v___x_2116_ = l_G2Num_PilotF5d_thBDK5(v_e_2110_);
v___x_2117_ = l_G2Num_PilotF5d_schurB5(v_e_2110_);
v___x_2118_ = lean_int_add(v___x_2116_, v___x_2117_);
lean_dec(v___x_2116_);
lean_inc(v___x_2118_);
v___x_2119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2119_, 0, v___x_2118_);
lean_ctor_set(v___x_2119_, 1, v___x_2118_);
v___x_2120_ = l_G2Num_PilotF5c_SI_mul(v___x_2115_, v___x_2119_);
lean_dec_ref_known(v___x_2115_, 2);
v_lo_2121_ = lean_ctor_get(v___x_2120_, 0);
v_hi_2122_ = lean_ctor_get(v___x_2120_, 1);
v_isSharedCheck_2138_ = !lean_is_exclusive(v___x_2120_);
if (v_isSharedCheck_2138_ == 0)
{
v___x_2124_ = v___x_2120_;
v_isShared_2125_ = v_isSharedCheck_2138_;
goto v_resetjp_2123_;
}
else
{
lean_inc(v_hi_2122_);
lean_inc(v_lo_2121_);
lean_dec(v___x_2120_);
v___x_2124_ = lean_box(0);
v_isShared_2125_ = v_isSharedCheck_2138_;
goto v_resetjp_2123_;
}
v_resetjp_2123_:
{
lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2129_; 
v___x_2126_ = lean_int_add(v___x_2114_, v_lo_2121_);
lean_dec(v_lo_2121_);
v___x_2127_ = lean_int_add(v___x_2114_, v_hi_2122_);
lean_dec(v_hi_2122_);
lean_dec(v___x_2114_);
if (v_isShared_2125_ == 0)
{
lean_ctor_set(v___x_2124_, 1, v___x_2127_);
lean_ctor_set(v___x_2124_, 0, v___x_2126_);
v___x_2129_ = v___x_2124_;
goto v_reusejp_2128_;
}
else
{
lean_object* v_reuseFailAlloc_2137_; 
v_reuseFailAlloc_2137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2137_, 0, v___x_2126_);
lean_ctor_set(v_reuseFailAlloc_2137_, 1, v___x_2127_);
v___x_2129_ = v_reuseFailAlloc_2137_;
goto v_reusejp_2128_;
}
v_reusejp_2128_:
{
lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v_hi_2135_; lean_object* v___x_2136_; 
v___x_2130_ = lean_unsigned_to_nat(3u);
v___x_2131_ = l_G2Num_PilotF5d_lloF(v_p_2111_, v___x_2130_);
v___x_2132_ = lean_int_sub(v___x_2131_, v_taus_2112_);
lean_dec(v_taus_2112_);
lean_dec(v___x_2131_);
lean_inc(v___x_2132_);
v___x_2133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2133_, 0, v___x_2132_);
lean_ctor_set(v___x_2133_, 1, v___x_2132_);
v___x_2134_ = l_G2Num_PilotF5c_SI_div(v___x_2129_, v___x_2133_);
v_hi_2135_ = lean_ctor_get(v___x_2134_, 1);
lean_inc(v_hi_2135_);
lean_dec_ref(v___x_2134_);
v___x_2136_ = lean_int_add(v_hi_2135_, v___x_2117_);
lean_dec(v___x_2117_);
lean_dec(v_hi_2135_);
return v___x_2136_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_r215(lean_object* v_e_2139_){
_start:
{
lean_object* v_p_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v_hi_2148_; 
v_p_2140_ = lean_ctor_get(v_e_2139_, 0);
lean_inc_ref_n(v_p_2140_, 2);
lean_dec_ref(v_e_2139_);
v___x_2141_ = lean_unsigned_to_nat(1u);
v___x_2142_ = l_G2Num_PilotF5d_lhiF(v_p_2140_, v___x_2141_);
lean_inc(v___x_2142_);
v___x_2143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2143_, 0, v___x_2142_);
lean_ctor_set(v___x_2143_, 1, v___x_2142_);
v___x_2144_ = lean_unsigned_to_nat(0u);
v___x_2145_ = l_G2Num_PilotF5d_lloF(v_p_2140_, v___x_2144_);
lean_inc(v___x_2145_);
v___x_2146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2146_, 0, v___x_2145_);
lean_ctor_set(v___x_2146_, 1, v___x_2145_);
v___x_2147_ = l_G2Num_PilotF5c_SI_div(v___x_2143_, v___x_2146_);
v_hi_2148_ = lean_ctor_get(v___x_2147_, 1);
lean_inc(v_hi_2148_);
lean_dec_ref(v___x_2147_);
return v_hi_2148_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_r51__45(lean_object* v_e_2149_){
_start:
{
lean_object* v_p_2150_; lean_object* v_lam5full_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v_hi_2157_; 
v_p_2150_ = lean_ctor_get(v_e_2149_, 0);
lean_inc_ref(v_p_2150_);
lean_dec_ref(v_e_2149_);
v_lam5full_2151_ = lean_ctor_get(v_p_2150_, 9);
lean_inc_n(v_lam5full_2151_, 2);
v___x_2152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2152_, 0, v_lam5full_2151_);
lean_ctor_set(v___x_2152_, 1, v_lam5full_2151_);
v___x_2153_ = lean_unsigned_to_nat(3u);
v___x_2154_ = l_G2Num_PilotF5d_lloF(v_p_2150_, v___x_2153_);
lean_inc(v___x_2154_);
v___x_2155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2155_, 0, v___x_2154_);
lean_ctor_set(v___x_2155_, 1, v___x_2154_);
v___x_2156_ = l_G2Num_PilotF5c_SI_div(v___x_2152_, v___x_2155_);
v_hi_2157_ = lean_ctor_get(v___x_2156_, 1);
lean_inc(v_hi_2157_);
lean_dec_ref(v___x_2156_);
return v_hi_2157_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_r51__35(lean_object* v_e_2158_){
_start:
{
lean_object* v_p_2159_; lean_object* v_lam5full_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v_hi_2166_; 
v_p_2159_ = lean_ctor_get(v_e_2158_, 0);
lean_inc_ref(v_p_2159_);
lean_dec_ref(v_e_2158_);
v_lam5full_2160_ = lean_ctor_get(v_p_2159_, 9);
lean_inc_n(v_lam5full_2160_, 2);
v___x_2161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2161_, 0, v_lam5full_2160_);
lean_ctor_set(v___x_2161_, 1, v_lam5full_2160_);
v___x_2162_ = lean_unsigned_to_nat(2u);
v___x_2163_ = l_G2Num_PilotF5d_lloF(v_p_2159_, v___x_2162_);
lean_inc(v___x_2163_);
v___x_2164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2164_, 0, v___x_2163_);
lean_ctor_set(v___x_2164_, 1, v___x_2163_);
v___x_2165_ = l_G2Num_PilotF5c_SI_div(v___x_2161_, v___x_2164_);
v_hi_2166_ = lean_ctor_get(v___x_2165_, 1);
lean_inc(v_hi_2166_);
lean_dec_ref(v___x_2165_);
return v_hi_2166_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_00x22__45(lean_object* v_e_2167_){
_start:
{
lean_object* v_p_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v_hi_2181_; 
v_p_2168_ = lean_ctor_get(v_e_2167_, 0);
lean_inc_ref_n(v_p_2168_, 3);
lean_dec_ref(v_e_2167_);
v___x_2169_ = lean_unsigned_to_nat(1u);
v___x_2170_ = l_G2Num_PilotF5d_lhiF(v_p_2168_, v___x_2169_);
lean_inc(v___x_2170_);
v___x_2171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2171_, 0, v___x_2170_);
lean_ctor_set(v___x_2171_, 1, v___x_2170_);
lean_inc_ref(v___x_2171_);
v___x_2172_ = l_G2Num_PilotF5c_SI_mul(v___x_2171_, v___x_2171_);
lean_dec_ref_known(v___x_2171_, 2);
v___x_2173_ = lean_unsigned_to_nat(0u);
v___x_2174_ = l_G2Num_PilotF5d_lloF(v_p_2168_, v___x_2173_);
lean_inc(v___x_2174_);
v___x_2175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2175_, 0, v___x_2174_);
lean_ctor_set(v___x_2175_, 1, v___x_2174_);
v___x_2176_ = l_G2Num_PilotF5c_SI_div(v___x_2172_, v___x_2175_);
v___x_2177_ = lean_unsigned_to_nat(3u);
v___x_2178_ = l_G2Num_PilotF5d_lloF(v_p_2168_, v___x_2177_);
lean_inc(v___x_2178_);
v___x_2179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2179_, 0, v___x_2178_);
lean_ctor_set(v___x_2179_, 1, v___x_2178_);
v___x_2180_ = l_G2Num_PilotF5c_SI_div(v___x_2176_, v___x_2179_);
v_hi_2181_ = lean_ctor_get(v___x_2180_, 1);
lean_inc(v_hi_2181_);
lean_dec_ref(v___x_2180_);
return v_hi_2181_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_00x22__35(lean_object* v_e_2182_){
_start:
{
lean_object* v_p_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v_hi_2196_; 
v_p_2183_ = lean_ctor_get(v_e_2182_, 0);
lean_inc_ref_n(v_p_2183_, 3);
lean_dec_ref(v_e_2182_);
v___x_2184_ = lean_unsigned_to_nat(1u);
v___x_2185_ = l_G2Num_PilotF5d_lhiF(v_p_2183_, v___x_2184_);
lean_inc(v___x_2185_);
v___x_2186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2186_, 0, v___x_2185_);
lean_ctor_set(v___x_2186_, 1, v___x_2185_);
lean_inc_ref(v___x_2186_);
v___x_2187_ = l_G2Num_PilotF5c_SI_mul(v___x_2186_, v___x_2186_);
lean_dec_ref_known(v___x_2186_, 2);
v___x_2188_ = lean_unsigned_to_nat(0u);
v___x_2189_ = l_G2Num_PilotF5d_lloF(v_p_2183_, v___x_2188_);
lean_inc(v___x_2189_);
v___x_2190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2190_, 0, v___x_2189_);
lean_ctor_set(v___x_2190_, 1, v___x_2189_);
v___x_2191_ = l_G2Num_PilotF5c_SI_div(v___x_2187_, v___x_2190_);
v___x_2192_ = lean_unsigned_to_nat(2u);
v___x_2193_ = l_G2Num_PilotF5d_lloF(v_p_2183_, v___x_2192_);
lean_inc(v___x_2193_);
v___x_2194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2194_, 0, v___x_2193_);
lean_ctor_set(v___x_2194_, 1, v___x_2193_);
v___x_2195_ = l_G2Num_PilotF5c_SI_div(v___x_2191_, v___x_2194_);
v_hi_2196_ = lean_ctor_get(v___x_2195_, 1);
lean_inc(v_hi_2196_);
lean_dec_ref(v___x_2195_);
return v_hi_2196_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_G2Num_PilotFullCore5c(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_G2Num_PilotFullCore5dA(uint8_t builtin) {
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
res = initialize_G2Num_PilotFullCore5c(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
