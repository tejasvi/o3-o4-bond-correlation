// Lean compiler output
// Module: G2Num.PilotFullCore5d
// Imports: public import Init public meta import Init public import G2Num.PilotFullCore5dB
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
lean_object* lean_nat_add(lean_object*, lean_object*);
extern lean_object* l_G2Num_PilotF5c_instInhabitedCData_default;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_vnorm(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_vdot(lean_object*, lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
extern lean_object* l_G2Num_PilotF5c_SQ;
lean_object* lean_int_ediv(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_TM_addball(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_TM_mul(lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_TM_sub(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_TM_lower(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_vtmv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_G2Num_PilotF5c_instInhabitedVT_default;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5d_qpoly5(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_TM_upper(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_vrange(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_IVec_absMax(lean_object*);
lean_object* l_G2Num_PilotF5c_beta(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_vsmul(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_range(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_List_range_x27TR_go(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Int_instInhabited;
lean_object* l_Array_instInhabited___redArg();
extern lean_object* l_G2Num_PilotF5c_instInhabitedTM_default;
lean_object* l_G2Num_PilotF5d_r51__35(lean_object*);
lean_object* l_G2Num_PilotF5d_00x22__35(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_sideOf(lean_object*);
lean_object* l_G2Num_PilotF5c_TM_add(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5d_r51__45(lean_object*);
lean_object* l_G2Num_PilotF5d_00x22__45(lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_SI_ofInt(lean_object*);
lean_object* l_G2Num_PilotF5c_TM_ofSI(lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00G2Num_PilotF5c_checkInterval_spec__54(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_G2Num_PilotF5c_TM_mid(lean_object*);
lean_object* l_G2Num_PilotF5c_TM_smulN(lean_object*, lean_object*);
extern lean_object* l_G2Num_PilotF5c_SI_BIG;
lean_object* l_G2Num_PilotF5d_vlnF(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_VT_perm(lean_object*, lean_object*);
extern lean_object* l_G2Num_PilotF5d_sq2C5;
lean_object* l_G2Num_PilotF5d_thetaF(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5d_yv5(lean_object*);
lean_object* l_G2Num_PilotF5d_dRy5(lean_object*, lean_object*, lean_object*);
extern lean_object* l_G2Num_PilotF5c_SI_one;
lean_object* l_G2Num_PilotF5c_SI_mul(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5c_SI_div(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5d_dvv5(lean_object*);
lean_object* lean_array_to_list(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
uint8_t l_G2Num_PilotF5d_setupOk5(lean_object*);
lean_object* l_G2Num_PilotF5d_splitOf(lean_object*);
lean_object* l_G2Num_PilotF5d_r0Of(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5d_r1Of(lean_object*);
uint8_t l_G2Num_PilotF5d_frameOk5(lean_object*);
lean_object* l_G2Num_PilotF5d_r2Of(lean_object*);
uint8_t l_G2Num_PilotF5d_gapsOk5(lean_object*);
lean_object* l_G2Num_PilotF5d_r3Of(lean_object*);
lean_object* l_G2Num_PilotF5d_deepFold5(lean_object*);
lean_object* l_G2Num_PilotF5d_dataF5(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_G2Num_PilotF5d_orderOk5(lean_object*);
lean_object* l_G2Num_PilotF5d_convLo5(lean_object*);
uint8_t l_G2Num_PilotF5d_schurOk25(lean_object*);
lean_object* l_G2Num_PilotF5d_r4Of(lean_object*);
uint8_t l_G2Num_PilotF5d_angleOk5(lean_object*);
lean_object* l_G2Num_PilotF5d_r5Of(lean_object*);
lean_object* l_G2Num_PilotF5d_it5(lean_object*);
lean_object* l_G2Num_PilotF5d_data05(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5d_r6Of(lean_object*, lean_object*, lean_object*);
uint8_t l_G2Num_PilotF5d_truncClassOk5(lean_object*);
uint8_t l_G2Num_PilotF5d_vertNormOk5(lean_object*);
uint8_t l_G2Num_PilotF5d_truncOk5(lean_object*);
uint8_t l_G2Num_PilotF5d_schurOk15(lean_object*);
static lean_once_cell_t l_G2Num_PilotF5d_sgnC5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_PilotF5d_sgnC5___closed__0;
static lean_once_cell_t l_G2Num_PilotF5d_sgnC5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_PilotF5d_sgnC5___closed__1;
static lean_once_cell_t l_G2Num_PilotF5d_sgnC5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_PilotF5d_sgnC5___closed__2;
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_sgnC5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_sgnC5___boxed(lean_object*);
static const lean_ctor_object l_G2Num_PilotF5d_findC5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_G2Num_PilotF5d_findC5___closed__0 = (const lean_object*)&l_G2Num_PilotF5d_findC5___closed__0_value;
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_findC5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_findC5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_s2__5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_s2__5___boxed(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_s4__5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_s4__5___boxed(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_s3__5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_s3__5___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok2__5_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok2__5_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_ok2__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_ok2__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok4__5_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok4__5_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_ok4__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_ok4__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok3__5_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok3__5_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_ok3__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_ok3__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_mLoop5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_mLoop5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_G2Num_PilotF5d_pair5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_PilotF5d_pair5___closed__0;
static lean_once_cell_t l_G2Num_PilotF5d_pair5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_PilotF5d_pair5___closed__1;
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_pair5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_pair5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_pairLoop5_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_pairLoop5_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_pairLoop5_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_pairLoop5_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_G2Num_PilotF5d_pairLoop5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_G2Num_PilotF5d_pairLoop5___closed__0 = (const lean_object*)&l_G2Num_PilotF5d_pairLoop5___closed__0_value;
static const lean_ctor_object l_G2Num_PilotF5d_pairLoop5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_G2Num_PilotF5d_pairLoop5___closed__0_value)}};
static const lean_object* l_G2Num_PilotF5d_pairLoop5___closed__1 = (const lean_object*)&l_G2Num_PilotF5d_pairLoop5___closed__1_value;
static lean_once_cell_t l_G2Num_PilotF5d_pairLoop5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_PilotF5d_pairLoop5___closed__2;
static lean_once_cell_t l_G2Num_PilotF5d_pairLoop5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_PilotF5d_pairLoop5___closed__3;
static lean_once_cell_t l_G2Num_PilotF5d_pairLoop5___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_PilotF5d_pairLoop5___closed__4;
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_pairLoop5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_pairLoop5___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_dev5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_dev5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_dev5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_dev5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_G2Num_PilotF5d_c6Step5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_G2Num_PilotF5d_c6Step5___closed__0 = (const lean_object*)&l_G2Num_PilotF5d_c6Step5___closed__0_value;
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_c6Step5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_c6Step5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_c65_spec__2(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_c65_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_c65(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_c65___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_negc5_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_negc5_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1___closed__0;
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__2___closed__0;
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_G2Num_PilotF5d_negc5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_PilotF5d_negc5___closed__0;
static lean_once_cell_t l_G2Num_PilotF5d_negc5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l_G2Num_PilotF5d_negc5___closed__1;
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_negc5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_par5(lean_object*);
static lean_once_cell_t l_G2Num_PilotF5d_parityOk5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_PilotF5d_parityOk5___closed__0;
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_parityOk5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_parityOk5___boxed(lean_object*);
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_verdict5(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_verdict5___boxed(lean_object*);
static lean_object* _init_l_G2Num_PilotF5d_sgnC5___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; 
v___x_1_ = lean_unsigned_to_nat(0u);
v___x_2_ = lean_nat_to_int(v___x_1_);
return v___x_2_;
}
}
static lean_object* _init_l_G2Num_PilotF5d_sgnC5___closed__1(void){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; 
v___x_3_ = lean_unsigned_to_nat(1u);
v___x_4_ = lean_nat_to_int(v___x_3_);
return v___x_4_;
}
}
static lean_object* _init_l_G2Num_PilotF5d_sgnC5___closed__2(void){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_5_ = lean_obj_once(&l_G2Num_PilotF5d_sgnC5___closed__1, &l_G2Num_PilotF5d_sgnC5___closed__1_once, _init_l_G2Num_PilotF5d_sgnC5___closed__1);
v___x_6_ = lean_int_neg(v___x_5_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_sgnC5(lean_object* v_x_7_){
_start:
{
lean_object* v___x_8_; uint8_t v___x_9_; 
v___x_8_ = lean_obj_once(&l_G2Num_PilotF5d_sgnC5___closed__0, &l_G2Num_PilotF5d_sgnC5___closed__0_once, _init_l_G2Num_PilotF5d_sgnC5___closed__0);
v___x_9_ = lean_int_dec_le(v___x_8_, v_x_7_);
if (v___x_9_ == 0)
{
lean_object* v___x_10_; 
v___x_10_ = lean_obj_once(&l_G2Num_PilotF5d_sgnC5___closed__2, &l_G2Num_PilotF5d_sgnC5___closed__2_once, _init_l_G2Num_PilotF5d_sgnC5___closed__2);
return v___x_10_;
}
else
{
lean_object* v___x_11_; 
v___x_11_ = lean_obj_once(&l_G2Num_PilotF5d_sgnC5___closed__1, &l_G2Num_PilotF5d_sgnC5___closed__1_once, _init_l_G2Num_PilotF5d_sgnC5___closed__1);
return v___x_11_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_sgnC5___boxed(lean_object* v_x_12_){
_start:
{
lean_object* v_res_13_; 
v_res_13_ = l_G2Num_PilotF5d_sgnC5(v_x_12_);
lean_dec(v_x_12_);
return v_res_13_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_findC5(lean_object* v_data_17_, lean_object* v_typ_18_, lean_object* v_pos_19_){
_start:
{
lean_object* v___x_20_; size_t v_sz_21_; size_t v___x_22_; lean_object* v___x_23_; lean_object* v_fst_24_; 
v___x_20_ = ((lean_object*)(l_G2Num_PilotF5d_findC5___closed__0));
v_sz_21_ = lean_array_size(v_data_17_);
v___x_22_ = ((size_t)0ULL);
v___x_23_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00G2Num_PilotF5c_checkInterval_spec__54(v_typ_18_, v_pos_19_, v_data_17_, v_sz_21_, v___x_22_, v___x_20_);
v_fst_24_ = lean_ctor_get(v___x_23_, 0);
lean_inc(v_fst_24_);
lean_dec_ref(v___x_23_);
if (lean_obj_tag(v_fst_24_) == 0)
{
lean_object* v___x_25_; 
v___x_25_ = l_G2Num_PilotF5c_instInhabitedCData_default;
return v___x_25_;
}
else
{
lean_object* v_val_26_; 
v_val_26_ = lean_ctor_get(v_fst_24_, 0);
lean_inc(v_val_26_);
lean_dec_ref_known(v_fst_24_, 1);
if (lean_obj_tag(v_val_26_) == 0)
{
lean_object* v___x_27_; 
v___x_27_ = l_G2Num_PilotF5c_instInhabitedCData_default;
return v___x_27_;
}
else
{
lean_object* v_val_28_; 
v_val_28_ = lean_ctor_get(v_val_26_, 0);
lean_inc(v_val_28_);
lean_dec_ref_known(v_val_26_, 1);
return v_val_28_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_findC5___boxed(lean_object* v_data_29_, lean_object* v_typ_30_, lean_object* v_pos_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = l_G2Num_PilotF5d_findC5(v_data_29_, v_typ_30_, v_pos_31_);
lean_dec(v_pos_31_);
lean_dec(v_typ_30_);
lean_dec_ref(v_data_29_);
return v_res_32_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_s2__5(lean_object* v_data_33_){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v_al_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v_a0_39_; lean_object* v___x_40_; lean_object* v___x_41_; 
v___x_34_ = lean_unsigned_to_nat(0u);
v___x_35_ = l_G2Num_PilotF5d_findC5(v_data_33_, v___x_34_, v___x_34_);
v_al_36_ = lean_ctor_get(v___x_35_, 2);
lean_inc_ref(v_al_36_);
lean_dec_ref(v___x_35_);
v___x_37_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v___x_38_ = lean_array_get(v___x_37_, v_al_36_, v___x_34_);
lean_dec_ref(v_al_36_);
v_a0_39_ = lean_ctor_get(v___x_38_, 0);
lean_inc_ref(v_a0_39_);
lean_dec(v___x_38_);
v___x_40_ = l_G2Num_PilotF5c_TM_mid(v_a0_39_);
lean_dec_ref(v_a0_39_);
v___x_41_ = l_G2Num_PilotF5d_sgnC5(v___x_40_);
lean_dec(v___x_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_s2__5___boxed(lean_object* v_data_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = l_G2Num_PilotF5d_s2__5(v_data_42_);
lean_dec_ref(v_data_42_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_s4__5(lean_object* v_data_44_){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v_al_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v_a0_51_; lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_45_ = lean_unsigned_to_nat(0u);
v___x_46_ = l_G2Num_PilotF5d_findC5(v_data_44_, v___x_45_, v___x_45_);
v_al_47_ = lean_ctor_get(v___x_46_, 2);
lean_inc_ref(v_al_47_);
lean_dec_ref(v___x_46_);
v___x_48_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v___x_49_ = lean_unsigned_to_nat(2u);
v___x_50_ = lean_array_get(v___x_48_, v_al_47_, v___x_49_);
lean_dec_ref(v_al_47_);
v_a0_51_ = lean_ctor_get(v___x_50_, 0);
lean_inc_ref(v_a0_51_);
lean_dec(v___x_50_);
v___x_52_ = l_G2Num_PilotF5c_TM_mid(v_a0_51_);
lean_dec_ref(v_a0_51_);
v___x_53_ = l_G2Num_PilotF5d_sgnC5(v___x_52_);
lean_dec(v___x_52_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_s4__5___boxed(lean_object* v_data_54_){
_start:
{
lean_object* v_res_55_; 
v_res_55_ = l_G2Num_PilotF5d_s4__5(v_data_54_);
lean_dec_ref(v_data_54_);
return v_res_55_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_s3__5(lean_object* v_data_56_){
_start:
{
lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v_al_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v_a0_64_; lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_57_ = lean_unsigned_to_nat(0u);
v___x_58_ = lean_unsigned_to_nat(7u);
v___x_59_ = l_G2Num_PilotF5d_findC5(v_data_56_, v___x_57_, v___x_58_);
v_al_60_ = lean_ctor_get(v___x_59_, 2);
lean_inc_ref(v_al_60_);
lean_dec_ref(v___x_59_);
v___x_61_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v___x_62_ = lean_unsigned_to_nat(1u);
v___x_63_ = lean_array_get(v___x_61_, v_al_60_, v___x_62_);
lean_dec_ref(v_al_60_);
v_a0_64_ = lean_ctor_get(v___x_63_, 0);
lean_inc_ref(v_a0_64_);
lean_dec(v___x_63_);
v___x_65_ = l_G2Num_PilotF5c_TM_mid(v_a0_64_);
lean_dec_ref(v_a0_64_);
v___x_66_ = l_G2Num_PilotF5d_sgnC5(v___x_65_);
lean_dec(v___x_65_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_s3__5___boxed(lean_object* v_data_67_){
_start:
{
lean_object* v_res_68_; 
v_res_68_ = l_G2Num_PilotF5d_s3__5(v_data_67_);
lean_dec_ref(v_data_67_);
return v_res_68_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok2__5_spec__0(lean_object* v_data_69_, lean_object* v_c_70_, lean_object* v_as_71_, size_t v_i_72_, size_t v_stop_73_){
_start:
{
uint8_t v___x_74_; 
v___x_74_ = lean_usize_dec_eq(v_i_72_, v_stop_73_);
if (v___x_74_ == 0)
{
lean_object* v___x_75_; lean_object* v_al_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; uint8_t v___x_84_; 
v___x_75_ = lean_array_uget_borrowed(v_as_71_, v_i_72_);
v_al_76_ = lean_ctor_get(v___x_75_, 2);
v___x_77_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v___x_78_ = lean_unsigned_to_nat(0u);
v___x_79_ = lean_obj_once(&l_G2Num_PilotF5d_sgnC5___closed__0, &l_G2Num_PilotF5d_sgnC5___closed__0_once, _init_l_G2Num_PilotF5d_sgnC5___closed__0);
v___x_80_ = l_G2Num_PilotF5d_s2__5(v_data_69_);
v___x_81_ = lean_array_get_borrowed(v___x_77_, v_al_76_, v___x_78_);
lean_inc(v___x_81_);
v___x_82_ = l_G2Num_PilotF5c_TM_smulN(v___x_80_, v___x_81_);
lean_dec(v___x_80_);
v___x_83_ = l_G2Num_PilotF5c_TM_lower(v_c_70_, v___x_82_);
v___x_84_ = lean_int_dec_lt(v___x_79_, v___x_83_);
lean_dec(v___x_83_);
if (v___x_84_ == 0)
{
uint8_t v___x_85_; 
v___x_85_ = 1;
return v___x_85_;
}
else
{
size_t v___x_86_; size_t v___x_87_; 
v___x_86_ = ((size_t)1ULL);
v___x_87_ = lean_usize_add(v_i_72_, v___x_86_);
v_i_72_ = v___x_87_;
goto _start;
}
}
else
{
uint8_t v___x_89_; 
v___x_89_ = 0;
return v___x_89_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok2__5_spec__0___boxed(lean_object* v_data_90_, lean_object* v_c_91_, lean_object* v_as_92_, lean_object* v_i_93_, lean_object* v_stop_94_){
_start:
{
size_t v_i_boxed_95_; size_t v_stop_boxed_96_; uint8_t v_res_97_; lean_object* v_r_98_; 
v_i_boxed_95_ = lean_unbox_usize(v_i_93_);
lean_dec(v_i_93_);
v_stop_boxed_96_ = lean_unbox_usize(v_stop_94_);
lean_dec(v_stop_94_);
v_res_97_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok2__5_spec__0(v_data_90_, v_c_91_, v_as_92_, v_i_boxed_95_, v_stop_boxed_96_);
lean_dec_ref(v_as_92_);
lean_dec_ref(v_c_91_);
lean_dec_ref(v_data_90_);
v_r_98_ = lean_box(v_res_97_);
return v_r_98_;
}
}
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_ok2__5(lean_object* v_c_99_, lean_object* v_data_100_){
_start:
{
lean_object* v___x_101_; lean_object* v___x_102_; uint8_t v___x_103_; 
v___x_101_ = lean_unsigned_to_nat(0u);
v___x_102_ = lean_array_get_size(v_data_100_);
v___x_103_ = lean_nat_dec_lt(v___x_101_, v___x_102_);
if (v___x_103_ == 0)
{
uint8_t v___x_104_; 
v___x_104_ = 1;
return v___x_104_;
}
else
{
if (v___x_103_ == 0)
{
return v___x_103_;
}
else
{
size_t v___x_105_; size_t v___x_106_; uint8_t v___x_107_; 
v___x_105_ = ((size_t)0ULL);
v___x_106_ = lean_usize_of_nat(v___x_102_);
v___x_107_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok2__5_spec__0(v_data_100_, v_c_99_, v_data_100_, v___x_105_, v___x_106_);
if (v___x_107_ == 0)
{
return v___x_103_;
}
else
{
uint8_t v___x_108_; 
v___x_108_ = 0;
return v___x_108_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_ok2__5___boxed(lean_object* v_c_109_, lean_object* v_data_110_){
_start:
{
uint8_t v_res_111_; lean_object* v_r_112_; 
v_res_111_ = l_G2Num_PilotF5d_ok2__5(v_c_109_, v_data_110_);
lean_dec_ref(v_data_110_);
lean_dec_ref(v_c_109_);
v_r_112_ = lean_box(v_res_111_);
return v_r_112_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok4__5_spec__0(lean_object* v_data_113_, lean_object* v_c_114_, lean_object* v_as_115_, size_t v_i_116_, size_t v_stop_117_){
_start:
{
uint8_t v___x_118_; 
v___x_118_ = lean_usize_dec_eq(v_i_116_, v_stop_117_);
if (v___x_118_ == 0)
{
lean_object* v___x_119_; lean_object* v_al_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; uint8_t v___x_128_; 
v___x_119_ = lean_array_uget_borrowed(v_as_115_, v_i_116_);
v_al_120_ = lean_ctor_get(v___x_119_, 2);
v___x_121_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v___x_122_ = lean_obj_once(&l_G2Num_PilotF5d_sgnC5___closed__0, &l_G2Num_PilotF5d_sgnC5___closed__0_once, _init_l_G2Num_PilotF5d_sgnC5___closed__0);
v___x_123_ = l_G2Num_PilotF5d_s4__5(v_data_113_);
v___x_124_ = lean_unsigned_to_nat(2u);
v___x_125_ = lean_array_get_borrowed(v___x_121_, v_al_120_, v___x_124_);
lean_inc(v___x_125_);
v___x_126_ = l_G2Num_PilotF5c_TM_smulN(v___x_123_, v___x_125_);
lean_dec(v___x_123_);
v___x_127_ = l_G2Num_PilotF5c_TM_lower(v_c_114_, v___x_126_);
v___x_128_ = lean_int_dec_lt(v___x_122_, v___x_127_);
lean_dec(v___x_127_);
if (v___x_128_ == 0)
{
uint8_t v___x_129_; 
v___x_129_ = 1;
return v___x_129_;
}
else
{
size_t v___x_130_; size_t v___x_131_; 
v___x_130_ = ((size_t)1ULL);
v___x_131_ = lean_usize_add(v_i_116_, v___x_130_);
v_i_116_ = v___x_131_;
goto _start;
}
}
else
{
uint8_t v___x_133_; 
v___x_133_ = 0;
return v___x_133_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok4__5_spec__0___boxed(lean_object* v_data_134_, lean_object* v_c_135_, lean_object* v_as_136_, lean_object* v_i_137_, lean_object* v_stop_138_){
_start:
{
size_t v_i_boxed_139_; size_t v_stop_boxed_140_; uint8_t v_res_141_; lean_object* v_r_142_; 
v_i_boxed_139_ = lean_unbox_usize(v_i_137_);
lean_dec(v_i_137_);
v_stop_boxed_140_ = lean_unbox_usize(v_stop_138_);
lean_dec(v_stop_138_);
v_res_141_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok4__5_spec__0(v_data_134_, v_c_135_, v_as_136_, v_i_boxed_139_, v_stop_boxed_140_);
lean_dec_ref(v_as_136_);
lean_dec_ref(v_c_135_);
lean_dec_ref(v_data_134_);
v_r_142_ = lean_box(v_res_141_);
return v_r_142_;
}
}
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_ok4__5(lean_object* v_c_143_, lean_object* v_data_144_){
_start:
{
lean_object* v___x_145_; lean_object* v___x_146_; uint8_t v___x_147_; 
v___x_145_ = lean_unsigned_to_nat(0u);
v___x_146_ = lean_array_get_size(v_data_144_);
v___x_147_ = lean_nat_dec_lt(v___x_145_, v___x_146_);
if (v___x_147_ == 0)
{
uint8_t v___x_148_; 
v___x_148_ = 1;
return v___x_148_;
}
else
{
if (v___x_147_ == 0)
{
return v___x_147_;
}
else
{
size_t v___x_149_; size_t v___x_150_; uint8_t v___x_151_; 
v___x_149_ = ((size_t)0ULL);
v___x_150_ = lean_usize_of_nat(v___x_146_);
v___x_151_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok4__5_spec__0(v_data_144_, v_c_143_, v_data_144_, v___x_149_, v___x_150_);
if (v___x_151_ == 0)
{
return v___x_147_;
}
else
{
uint8_t v___x_152_; 
v___x_152_ = 0;
return v___x_152_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_ok4__5___boxed(lean_object* v_c_153_, lean_object* v_data_154_){
_start:
{
uint8_t v_res_155_; lean_object* v_r_156_; 
v_res_155_ = l_G2Num_PilotF5d_ok4__5(v_c_153_, v_data_154_);
lean_dec_ref(v_data_154_);
lean_dec_ref(v_c_153_);
v_r_156_ = lean_box(v_res_155_);
return v_r_156_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok3__5_spec__0(lean_object* v_data_157_, lean_object* v_c_158_, lean_object* v_as_159_, size_t v_i_160_, size_t v_stop_161_){
_start:
{
uint8_t v___x_166_; 
v___x_166_ = lean_usize_dec_eq(v_i_160_, v_stop_161_);
if (v___x_166_ == 0)
{
lean_object* v___x_167_; lean_object* v_typ_168_; lean_object* v_al_169_; lean_object* v___x_170_; lean_object* v___x_171_; uint8_t v___x_172_; 
v___x_167_ = lean_array_uget_borrowed(v_as_159_, v_i_160_);
v_typ_168_ = lean_ctor_get(v___x_167_, 0);
v_al_169_ = lean_ctor_get(v___x_167_, 2);
v___x_170_ = l_G2Num_PilotF5c_sideOf(v_typ_168_);
v___x_171_ = lean_obj_once(&l_G2Num_PilotF5d_sgnC5___closed__0, &l_G2Num_PilotF5d_sgnC5___closed__0_once, _init_l_G2Num_PilotF5d_sgnC5___closed__0);
v___x_172_ = lean_int_dec_eq(v___x_170_, v___x_171_);
if (v___x_172_ == 0)
{
lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_173_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v___x_174_ = l_G2Num_PilotF5d_s3__5(v_data_157_);
v___x_175_ = lean_int_mul(v___x_174_, v___x_170_);
lean_dec(v___x_170_);
lean_dec(v___x_174_);
v___x_176_ = lean_unsigned_to_nat(1u);
v___x_177_ = lean_array_get_borrowed(v___x_173_, v_al_169_, v___x_176_);
lean_inc(v___x_177_);
v___x_178_ = l_G2Num_PilotF5c_TM_smulN(v___x_175_, v___x_177_);
lean_dec(v___x_175_);
v___x_179_ = l_G2Num_PilotF5c_TM_lower(v_c_158_, v___x_178_);
v___x_180_ = lean_int_dec_lt(v___x_171_, v___x_179_);
lean_dec(v___x_179_);
if (v___x_180_ == 0)
{
uint8_t v___x_181_; 
v___x_181_ = 1;
return v___x_181_;
}
else
{
goto v___jp_162_;
}
}
else
{
lean_dec(v___x_170_);
goto v___jp_162_;
}
}
else
{
uint8_t v___x_182_; 
v___x_182_ = 0;
return v___x_182_;
}
v___jp_162_:
{
size_t v___x_163_; size_t v___x_164_; 
v___x_163_ = ((size_t)1ULL);
v___x_164_ = lean_usize_add(v_i_160_, v___x_163_);
v_i_160_ = v___x_164_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok3__5_spec__0___boxed(lean_object* v_data_183_, lean_object* v_c_184_, lean_object* v_as_185_, lean_object* v_i_186_, lean_object* v_stop_187_){
_start:
{
size_t v_i_boxed_188_; size_t v_stop_boxed_189_; uint8_t v_res_190_; lean_object* v_r_191_; 
v_i_boxed_188_ = lean_unbox_usize(v_i_186_);
lean_dec(v_i_186_);
v_stop_boxed_189_ = lean_unbox_usize(v_stop_187_);
lean_dec(v_stop_187_);
v_res_190_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok3__5_spec__0(v_data_183_, v_c_184_, v_as_185_, v_i_boxed_188_, v_stop_boxed_189_);
lean_dec_ref(v_as_185_);
lean_dec_ref(v_c_184_);
lean_dec_ref(v_data_183_);
v_r_191_ = lean_box(v_res_190_);
return v_r_191_;
}
}
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_ok3__5(lean_object* v_c_192_, lean_object* v_data_193_){
_start:
{
lean_object* v___x_194_; lean_object* v___x_195_; uint8_t v___x_196_; 
v___x_194_ = lean_unsigned_to_nat(0u);
v___x_195_ = lean_array_get_size(v_data_193_);
v___x_196_ = lean_nat_dec_lt(v___x_194_, v___x_195_);
if (v___x_196_ == 0)
{
uint8_t v___x_197_; 
v___x_197_ = 1;
return v___x_197_;
}
else
{
if (v___x_196_ == 0)
{
return v___x_196_;
}
else
{
size_t v___x_198_; size_t v___x_199_; uint8_t v___x_200_; 
v___x_198_ = ((size_t)0ULL);
v___x_199_ = lean_usize_of_nat(v___x_195_);
v___x_200_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_ok3__5_spec__0(v_data_193_, v_c_192_, v_data_193_, v___x_198_, v___x_199_);
if (v___x_200_ == 0)
{
return v___x_196_;
}
else
{
uint8_t v___x_201_; 
v___x_201_ = 0;
return v___x_201_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_ok3__5___boxed(lean_object* v_c_202_, lean_object* v_data_203_){
_start:
{
uint8_t v_res_204_; lean_object* v_r_205_; 
v_res_204_ = l_G2Num_PilotF5d_ok3__5(v_c_202_, v_data_203_);
lean_dec_ref(v_data_203_);
lean_dec_ref(v_c_202_);
v_r_205_ = lean_box(v_res_204_);
return v_r_205_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_mLoop5(lean_object* v_base_206_, lean_object* v_q55_207_, lean_object* v_AA_208_, lean_object* v_ra_209_, lean_object* v_rb_210_, lean_object* v_x_211_, lean_object* v_x_212_, lean_object* v_x_213_, lean_object* v_x_214_){
_start:
{
lean_object* v_zero_215_; uint8_t v_isZero_216_; 
v_zero_215_ = lean_unsigned_to_nat(0u);
v_isZero_216_ = lean_nat_dec_eq(v_x_211_, v_zero_215_);
if (v_isZero_216_ == 1)
{
lean_dec(v_x_213_);
lean_dec(v_x_212_);
lean_dec(v_x_211_);
return v_x_214_;
}
else
{
lean_object* v_one_217_; lean_object* v_n_218_; lean_object* v___x_231_; uint8_t v___x_232_; 
v_one_217_ = lean_unsigned_to_nat(1u);
v_n_218_ = lean_nat_sub(v_x_211_, v_one_217_);
lean_dec(v_x_211_);
v___x_231_ = lean_obj_once(&l_G2Num_PilotF5d_sgnC5___closed__0, &l_G2Num_PilotF5d_sgnC5___closed__0_once, _init_l_G2Num_PilotF5d_sgnC5___closed__0);
v___x_232_ = lean_int_dec_le(v_base_206_, v___x_231_);
if (v___x_232_ == 0)
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; uint8_t v___x_243_; 
v___x_233_ = lean_int_mul(v_q55_207_, v_x_212_);
v___x_234_ = lean_int_neg(v___x_233_);
lean_dec(v___x_233_);
v___x_235_ = l_G2Num_PilotF5c_SQ;
v___x_236_ = lean_int_ediv(v___x_234_, v___x_235_);
lean_dec(v___x_234_);
v___x_237_ = lean_int_neg(v___x_236_);
lean_dec(v___x_236_);
v___x_238_ = lean_int_mul(v_AA_208_, v_x_213_);
v___x_239_ = lean_int_neg(v___x_238_);
lean_dec(v___x_238_);
v___x_240_ = lean_int_ediv(v___x_239_, v___x_235_);
lean_dec(v___x_239_);
v___x_241_ = lean_int_neg(v___x_240_);
lean_dec(v___x_240_);
v___x_242_ = lean_int_add(v___x_237_, v___x_241_);
lean_dec(v___x_241_);
lean_dec(v___x_237_);
v___x_243_ = lean_int_dec_le(v_base_206_, v___x_242_);
lean_dec(v___x_242_);
if (v___x_243_ == 0)
{
lean_dec(v_n_218_);
lean_dec(v_x_213_);
lean_dec(v_x_212_);
return v_x_214_;
}
else
{
goto v___jp_219_;
}
}
else
{
goto v___jp_219_;
}
v___jp_219_:
{
lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_220_ = lean_int_mul(v_x_212_, v_ra_209_);
lean_dec(v_x_212_);
v___x_221_ = lean_int_neg(v___x_220_);
lean_dec(v___x_220_);
v___x_222_ = l_G2Num_PilotF5c_SQ;
v___x_223_ = lean_int_ediv(v___x_221_, v___x_222_);
lean_dec(v___x_221_);
v___x_224_ = lean_int_neg(v___x_223_);
lean_dec(v___x_223_);
v___x_225_ = lean_int_mul(v_x_213_, v_rb_210_);
lean_dec(v_x_213_);
v___x_226_ = lean_int_neg(v___x_225_);
lean_dec(v___x_225_);
v___x_227_ = lean_int_ediv(v___x_226_, v___x_222_);
lean_dec(v___x_226_);
v___x_228_ = lean_int_neg(v___x_227_);
lean_dec(v___x_227_);
v___x_229_ = lean_nat_add(v_x_214_, v_one_217_);
lean_dec(v_x_214_);
v_x_211_ = v_n_218_;
v_x_212_ = v___x_224_;
v_x_213_ = v___x_228_;
v_x_214_ = v___x_229_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_mLoop5___boxed(lean_object* v_base_244_, lean_object* v_q55_245_, lean_object* v_AA_246_, lean_object* v_ra_247_, lean_object* v_rb_248_, lean_object* v_x_249_, lean_object* v_x_250_, lean_object* v_x_251_, lean_object* v_x_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = l_G2Num_PilotF5d_mLoop5(v_base_244_, v_q55_245_, v_AA_246_, v_ra_247_, v_rb_248_, v_x_249_, v_x_250_, v_x_251_, v_x_252_);
lean_dec(v_rb_248_);
lean_dec(v_ra_247_);
lean_dec(v_AA_246_);
lean_dec(v_q55_245_);
lean_dec(v_base_244_);
return v_res_253_;
}
}
static lean_object* _init_l_G2Num_PilotF5d_pair5___closed__0(void){
_start:
{
lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_254_ = lean_obj_once(&l_G2Num_PilotF5d_sgnC5___closed__0, &l_G2Num_PilotF5d_sgnC5___closed__0_once, _init_l_G2Num_PilotF5d_sgnC5___closed__0);
v___x_255_ = l_G2Num_PilotF5c_SI_ofInt(v___x_254_);
return v___x_255_;
}
}
static lean_object* _init_l_G2Num_PilotF5d_pair5___closed__1(void){
_start:
{
lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_256_ = lean_obj_once(&l_G2Num_PilotF5d_pair5___closed__0, &l_G2Num_PilotF5d_pair5___closed__0_once, _init_l_G2Num_PilotF5d_pair5___closed__0);
v___x_257_ = l_G2Num_PilotF5c_TM_ofSI(v___x_256_);
return v___x_257_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_pair5(lean_object* v_e_258_, lean_object* v_dX_259_, lean_object* v_dY_260_){
_start:
{
lean_object* v_p_261_; lean_object* v_c_262_; lean_object* v_thB_263_; lean_object* v_efB_264_; lean_object* v_typ_265_; lean_object* v_al_266_; lean_object* v_alf_267_; lean_object* v_nut_268_; lean_object* v_neps_269_; lean_object* v_q5_270_; lean_object* v_nutf_271_; lean_object* v_dB_272_; lean_object* v_typ_273_; lean_object* v_al_274_; lean_object* v_alf_275_; lean_object* v_nut_276_; lean_object* v_neps_277_; lean_object* v_q5_278_; lean_object* v_nutf_279_; lean_object* v_dB_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___y_284_; lean_object* v___y_285_; uint8_t v___y_286_; lean_object* v___y_287_; lean_object* v___y_288_; lean_object* v___y_289_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v_p2_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v_p4_301_; lean_object* v___x_302_; uint8_t v___y_304_; lean_object* v___y_305_; uint8_t v___y_375_; uint8_t v___x_381_; 
v_p_261_ = lean_ctor_get(v_e_258_, 0);
lean_inc_ref(v_p_261_);
v_c_262_ = lean_ctor_get(v_e_258_, 1);
lean_inc_ref_n(v_c_262_, 3);
v_thB_263_ = lean_ctor_get(v_e_258_, 11);
lean_inc(v_thB_263_);
v_efB_264_ = lean_ctor_get(v_e_258_, 12);
lean_inc(v_efB_264_);
lean_dec_ref(v_e_258_);
v_typ_265_ = lean_ctor_get(v_dX_259_, 0);
v_al_266_ = lean_ctor_get(v_dX_259_, 2);
v_alf_267_ = lean_ctor_get(v_dX_259_, 3);
v_nut_268_ = lean_ctor_get(v_dX_259_, 4);
v_neps_269_ = lean_ctor_get(v_dX_259_, 5);
v_q5_270_ = lean_ctor_get(v_dX_259_, 6);
v_nutf_271_ = lean_ctor_get(v_dX_259_, 7);
v_dB_272_ = lean_ctor_get(v_dX_259_, 9);
v_typ_273_ = lean_ctor_get(v_dY_260_, 0);
v_al_274_ = lean_ctor_get(v_dY_260_, 2);
v_alf_275_ = lean_ctor_get(v_dY_260_, 3);
v_nut_276_ = lean_ctor_get(v_dY_260_, 4);
v_neps_277_ = lean_ctor_get(v_dY_260_, 5);
v_q5_278_ = lean_ctor_get(v_dY_260_, 6);
v_nutf_279_ = lean_ctor_get(v_dY_260_, 7);
v_dB_280_ = lean_ctor_get(v_dY_260_, 9);
v___x_281_ = l_G2Num_PilotF5c_instInhabitedTM_default;
v___x_282_ = lean_unsigned_to_nat(0u);
v___x_295_ = lean_array_get_borrowed(v___x_281_, v_al_266_, v___x_282_);
v___x_296_ = lean_array_get_borrowed(v___x_281_, v_al_274_, v___x_282_);
lean_inc(v___x_296_);
lean_inc(v___x_295_);
v_p2_297_ = l_G2Num_PilotF5c_TM_mul(v_c_262_, v___x_295_, v___x_296_);
v___x_298_ = lean_unsigned_to_nat(2u);
v___x_299_ = lean_array_get_borrowed(v___x_281_, v_al_266_, v___x_298_);
v___x_300_ = lean_array_get_borrowed(v___x_281_, v_al_274_, v___x_298_);
lean_inc(v___x_300_);
lean_inc(v___x_299_);
v_p4_301_ = l_G2Num_PilotF5c_TM_mul(v_c_262_, v___x_299_, v___x_300_);
v___x_302_ = lean_unsigned_to_nat(1u);
v___x_381_ = lean_nat_dec_eq(v_typ_265_, v___x_302_);
if (v___x_381_ == 0)
{
uint8_t v___x_382_; 
v___x_382_ = lean_nat_dec_eq(v_typ_273_, v___x_302_);
v___y_375_ = v___x_382_;
goto v___jp_374_;
}
else
{
v___y_375_ = v___x_381_;
goto v___jp_374_;
}
v___jp_283_:
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; 
lean_inc_ref(v_p_261_);
v___x_290_ = l_G2Num_PilotF5d_r51__35(v_p_261_);
v___x_291_ = l_G2Num_PilotF5d_00x22__35(v_p_261_);
v___x_292_ = lean_unsigned_to_nat(61u);
lean_inc(v___y_284_);
v___x_293_ = l_G2Num_PilotF5d_mLoop5(v___y_289_, v___y_288_, v___y_285_, v___x_290_, v___x_291_, v___x_292_, v___y_284_, v___y_284_, v___x_282_);
lean_inc(v___y_289_);
v___x_294_ = lean_alloc_ctor(0, 8, 1);
lean_ctor_set(v___x_294_, 0, v___y_289_);
lean_ctor_set(v___x_294_, 1, v___y_289_);
lean_ctor_set(v___x_294_, 2, v___y_287_);
lean_ctor_set(v___x_294_, 3, v___y_288_);
lean_ctor_set(v___x_294_, 4, v___y_285_);
lean_ctor_set(v___x_294_, 5, v___x_290_);
lean_ctor_set(v___x_294_, 6, v___x_291_);
lean_ctor_set(v___x_294_, 7, v___x_293_);
lean_ctor_set_uint8(v___x_294_, sizeof(void*)*8, v___y_286_);
return v___x_294_;
}
v___jp_303_:
{
lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v_q55_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v_AA_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; uint8_t v___x_327_; 
v___x_306_ = lean_int_mul(v_q5_270_, v_q5_278_);
v___x_307_ = lean_int_neg(v___x_306_);
lean_dec(v___x_306_);
v___x_308_ = l_G2Num_PilotF5c_SQ;
v___x_309_ = lean_int_ediv(v___x_307_, v___x_308_);
lean_dec(v___x_307_);
v_q55_310_ = lean_int_neg(v___x_309_);
lean_dec(v___x_309_);
v___x_311_ = lean_int_mul(v_nut_268_, v_neps_269_);
v___x_312_ = lean_int_neg(v___x_311_);
lean_dec(v___x_311_);
v___x_313_ = lean_int_ediv(v___x_312_, v___x_308_);
lean_dec(v___x_312_);
v___x_314_ = lean_int_neg(v___x_313_);
lean_dec(v___x_313_);
v___x_315_ = lean_int_mul(v___x_314_, v_nut_276_);
lean_dec(v___x_314_);
v___x_316_ = lean_int_neg(v___x_315_);
lean_dec(v___x_315_);
v___x_317_ = lean_int_ediv(v___x_316_, v___x_308_);
lean_dec(v___x_316_);
v___x_318_ = lean_int_neg(v___x_317_);
lean_dec(v___x_317_);
v___x_319_ = lean_int_mul(v___x_318_, v_neps_277_);
lean_dec(v___x_318_);
v___x_320_ = lean_int_neg(v___x_319_);
lean_dec(v___x_319_);
v___x_321_ = lean_int_ediv(v___x_320_, v___x_308_);
lean_dec(v___x_320_);
v_AA_322_ = lean_int_neg(v___x_321_);
lean_dec(v___x_321_);
v___x_323_ = l_G2Num_PilotF5c_sideOf(v_typ_265_);
v___x_324_ = l_G2Num_PilotF5c_sideOf(v_typ_273_);
v___x_325_ = lean_int_mul(v___x_323_, v___x_324_);
lean_dec(v___x_324_);
lean_dec(v___x_323_);
v___x_326_ = lean_obj_once(&l_G2Num_PilotF5d_sgnC5___closed__0, &l_G2Num_PilotF5d_sgnC5___closed__0_once, _init_l_G2Num_PilotF5d_sgnC5___closed__0);
v___x_327_ = lean_int_dec_lt(v___x_325_, v___x_326_);
lean_dec(v___x_325_);
if (v___x_327_ == 0)
{
lean_object* v___x_328_; lean_object* v_base_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
lean_dec_ref(v___y_305_);
lean_dec(v_efB_264_);
lean_dec(v_thB_263_);
v___x_328_ = l_G2Num_PilotF5c_TM_add(v_p2_297_, v_p4_301_);
v_base_329_ = l_G2Num_PilotF5c_TM_lower(v_c_262_, v___x_328_);
lean_dec_ref(v_c_262_);
lean_inc_ref(v_p_261_);
v___x_330_ = l_G2Num_PilotF5d_r51__45(v_p_261_);
v___x_331_ = l_G2Num_PilotF5d_00x22__45(v_p_261_);
v___x_332_ = lean_unsigned_to_nat(61u);
v___x_333_ = l_G2Num_PilotF5d_mLoop5(v_base_329_, v_q55_310_, v_AA_322_, v___x_330_, v___x_331_, v___x_332_, v___x_308_, v___x_308_, v___x_282_);
v___x_334_ = lean_alloc_ctor(0, 8, 1);
lean_ctor_set(v___x_334_, 0, v_base_329_);
lean_ctor_set(v___x_334_, 1, v___x_326_);
lean_ctor_set(v___x_334_, 2, v___x_326_);
lean_ctor_set(v___x_334_, 3, v_q55_310_);
lean_ctor_set(v___x_334_, 4, v_AA_322_);
lean_ctor_set(v___x_334_, 5, v___x_330_);
lean_ctor_set(v___x_334_, 6, v___x_331_);
lean_ctor_set(v___x_334_, 7, v___x_333_);
lean_ctor_set_uint8(v___x_334_, sizeof(void*)*8, v___x_327_);
return v___x_334_;
}
else
{
lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v_F0a_337_; lean_object* v___x_338_; lean_object* v_pp_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v_FBs_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v_FB_372_; uint8_t v___x_373_; 
lean_inc_ref(v_p4_301_);
lean_inc_ref(v_p2_297_);
v___x_335_ = l_G2Num_PilotF5c_TM_add(v_p2_297_, v_p4_301_);
v___x_336_ = l_G2Num_PilotF5c_TM_add(v___x_335_, v___y_305_);
v_F0a_337_ = l_G2Num_PilotF5c_TM_lower(v_c_262_, v___x_336_);
v___x_338_ = l_G2Num_PilotF5c_TM_sub(v_p2_297_, v_p4_301_);
v_pp_339_ = l_G2Num_PilotF5c_TM_lower(v_c_262_, v___x_338_);
v___x_340_ = lean_array_get_borrowed(v___x_281_, v_alf_267_, v___x_282_);
v___x_341_ = lean_array_get_borrowed(v___x_281_, v_alf_275_, v___x_282_);
lean_inc(v___x_341_);
lean_inc(v___x_340_);
lean_inc_ref_n(v_c_262_, 3);
v___x_342_ = l_G2Num_PilotF5c_TM_mul(v_c_262_, v___x_340_, v___x_341_);
v___x_343_ = lean_array_get_borrowed(v___x_281_, v_alf_267_, v___x_302_);
v___x_344_ = lean_array_get_borrowed(v___x_281_, v_alf_275_, v___x_302_);
lean_inc(v___x_344_);
lean_inc(v___x_343_);
v___x_345_ = l_G2Num_PilotF5c_TM_mul(v_c_262_, v___x_343_, v___x_344_);
v___x_346_ = l_G2Num_PilotF5c_TM_add(v___x_342_, v___x_345_);
v___x_347_ = lean_array_get_borrowed(v___x_281_, v_alf_267_, v___x_298_);
v___x_348_ = lean_array_get_borrowed(v___x_281_, v_alf_275_, v___x_298_);
lean_inc(v___x_348_);
lean_inc(v___x_347_);
v___x_349_ = l_G2Num_PilotF5c_TM_mul(v_c_262_, v___x_347_, v___x_348_);
v_FBs_350_ = l_G2Num_PilotF5c_TM_add(v___x_346_, v___x_349_);
v___x_351_ = l_G2Num_PilotF5c_TM_lower(v_c_262_, v_FBs_350_);
lean_dec_ref(v_c_262_);
v___x_352_ = lean_int_add(v_efB_264_, v_thB_263_);
lean_dec(v_thB_263_);
lean_dec(v_efB_264_);
v___x_353_ = lean_int_mul(v___x_352_, v_nutf_271_);
lean_dec(v___x_352_);
v___x_354_ = lean_int_neg(v___x_353_);
lean_dec(v___x_353_);
v___x_355_ = lean_int_ediv(v___x_354_, v___x_308_);
lean_dec(v___x_354_);
v___x_356_ = lean_int_neg(v___x_355_);
lean_dec(v___x_355_);
v___x_357_ = lean_int_mul(v___x_356_, v_nutf_279_);
lean_dec(v___x_356_);
v___x_358_ = lean_int_neg(v___x_357_);
lean_dec(v___x_357_);
v___x_359_ = lean_int_ediv(v___x_358_, v___x_308_);
lean_dec(v___x_358_);
v___x_360_ = lean_int_neg(v___x_359_);
lean_dec(v___x_359_);
v___x_361_ = lean_int_add(v_nutf_279_, v_dB_280_);
v___x_362_ = lean_int_mul(v_dB_272_, v___x_361_);
lean_dec(v___x_361_);
v___x_363_ = lean_int_neg(v___x_362_);
lean_dec(v___x_362_);
v___x_364_ = lean_int_ediv(v___x_363_, v___x_308_);
lean_dec(v___x_363_);
v___x_365_ = lean_int_neg(v___x_364_);
lean_dec(v___x_364_);
v___x_366_ = lean_int_add(v___x_360_, v___x_365_);
lean_dec(v___x_365_);
lean_dec(v___x_360_);
v___x_367_ = lean_int_mul(v_dB_280_, v_nutf_271_);
v___x_368_ = lean_int_neg(v___x_367_);
lean_dec(v___x_367_);
v___x_369_ = lean_int_ediv(v___x_368_, v___x_308_);
lean_dec(v___x_368_);
v___x_370_ = lean_int_neg(v___x_369_);
lean_dec(v___x_369_);
v___x_371_ = lean_int_add(v___x_366_, v___x_370_);
lean_dec(v___x_370_);
lean_dec(v___x_366_);
v_FB_372_ = lean_int_sub(v___x_351_, v___x_371_);
lean_dec(v___x_371_);
lean_dec(v___x_351_);
v___x_373_ = lean_int_dec_le(v_F0a_337_, v_FB_372_);
if (v___x_373_ == 0)
{
lean_dec(v_FB_372_);
v___y_284_ = v___x_308_;
v___y_285_ = v_AA_322_;
v___y_286_ = v___y_304_;
v___y_287_ = v_pp_339_;
v___y_288_ = v_q55_310_;
v___y_289_ = v_F0a_337_;
goto v___jp_283_;
}
else
{
lean_dec(v_F0a_337_);
v___y_284_ = v___x_308_;
v___y_285_ = v_AA_322_;
v___y_286_ = v___y_304_;
v___y_287_ = v_pp_339_;
v___y_288_ = v_q55_310_;
v___y_289_ = v_FB_372_;
goto v___jp_283_;
}
}
}
v___jp_374_:
{
uint8_t v___x_376_; 
v___x_376_ = 1;
if (v___y_375_ == 0)
{
lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_377_ = lean_array_get_borrowed(v___x_281_, v_al_266_, v___x_302_);
v___x_378_ = lean_array_get_borrowed(v___x_281_, v_al_274_, v___x_302_);
lean_inc(v___x_378_);
lean_inc(v___x_377_);
lean_inc_ref(v_c_262_);
v___x_379_ = l_G2Num_PilotF5c_TM_mul(v_c_262_, v___x_377_, v___x_378_);
v___y_304_ = v___x_376_;
v___y_305_ = v___x_379_;
goto v___jp_303_;
}
else
{
lean_object* v___x_380_; 
v___x_380_ = lean_obj_once(&l_G2Num_PilotF5d_pair5___closed__1, &l_G2Num_PilotF5d_pair5___closed__1_once, _init_l_G2Num_PilotF5d_pair5___closed__1);
v___y_304_ = v___x_376_;
v___y_305_ = v___x_380_;
goto v___jp_303_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_pair5___boxed(lean_object* v_e_383_, lean_object* v_dX_384_, lean_object* v_dY_385_){
_start:
{
lean_object* v_res_386_; 
v_res_386_ = l_G2Num_PilotF5d_pair5(v_e_383_, v_dX_384_, v_dY_385_);
lean_dec_ref(v_dY_385_);
lean_dec_ref(v_dX_384_);
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_pairLoop5_spec__0(lean_object* v_data_387_, lean_object* v_iX_388_, lean_object* v_e_389_, lean_object* v_x_390_, lean_object* v_x_391_){
_start:
{
if (lean_obj_tag(v_x_391_) == 0)
{
lean_dec_ref(v_e_389_);
lean_dec(v_iX_388_);
return v_x_390_;
}
else
{
lean_object* v_head_392_; lean_object* v_tail_393_; lean_object* v___x_395_; uint8_t v_isShared_396_; uint8_t v_isSharedCheck_472_; 
v_head_392_ = lean_ctor_get(v_x_391_, 0);
v_tail_393_ = lean_ctor_get(v_x_391_, 1);
v_isSharedCheck_472_ = !lean_is_exclusive(v_x_391_);
if (v_isSharedCheck_472_ == 0)
{
v___x_395_ = v_x_391_;
v_isShared_396_ = v_isSharedCheck_472_;
goto v_resetjp_394_;
}
else
{
lean_inc(v_tail_393_);
lean_inc(v_head_392_);
lean_dec(v_x_391_);
v___x_395_ = lean_box(0);
v_isShared_396_ = v_isSharedCheck_472_;
goto v_resetjp_394_;
}
v_resetjp_394_:
{
lean_object* v___y_398_; lean_object* v___y_399_; lean_object* v___y_400_; lean_object* v___y_401_; lean_object* v___y_402_; lean_object* v_snd_410_; lean_object* v_snd_411_; lean_object* v_snd_412_; lean_object* v_fst_413_; lean_object* v_fst_414_; lean_object* v_fst_415_; lean_object* v___x_417_; uint8_t v_isShared_418_; uint8_t v_isSharedCheck_470_; 
v_snd_410_ = lean_ctor_get(v_x_390_, 1);
lean_inc(v_snd_410_);
v_snd_411_ = lean_ctor_get(v_snd_410_, 1);
lean_inc(v_snd_411_);
v_snd_412_ = lean_ctor_get(v_snd_411_, 1);
lean_inc(v_snd_412_);
v_fst_413_ = lean_ctor_get(v_x_390_, 0);
lean_inc(v_fst_413_);
lean_dec_ref(v_x_390_);
v_fst_414_ = lean_ctor_get(v_snd_410_, 0);
lean_inc(v_fst_414_);
lean_dec(v_snd_410_);
v_fst_415_ = lean_ctor_get(v_snd_411_, 0);
v_isSharedCheck_470_ = !lean_is_exclusive(v_snd_411_);
if (v_isSharedCheck_470_ == 0)
{
lean_object* v_unused_471_; 
v_unused_471_ = lean_ctor_get(v_snd_411_, 1);
lean_dec(v_unused_471_);
v___x_417_ = v_snd_411_;
v_isShared_418_ = v_isSharedCheck_470_;
goto v_resetjp_416_;
}
else
{
lean_inc(v_fst_415_);
lean_dec(v_snd_411_);
v___x_417_ = lean_box(0);
v_isShared_418_ = v_isSharedCheck_470_;
goto v_resetjp_416_;
}
v___jp_397_:
{
lean_object* v___x_404_; 
if (v_isShared_396_ == 0)
{
lean_ctor_set_tag(v___x_395_, 0);
lean_ctor_set(v___x_395_, 1, v___y_402_);
lean_ctor_set(v___x_395_, 0, v___y_398_);
v___x_404_ = v___x_395_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v___y_398_);
lean_ctor_set(v_reuseFailAlloc_409_, 1, v___y_402_);
v___x_404_ = v_reuseFailAlloc_409_;
goto v_reusejp_403_;
}
v_reusejp_403_:
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_405_, 0, v___y_400_);
lean_ctor_set(v___x_405_, 1, v___x_404_);
v___x_406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_406_, 0, v___y_399_);
lean_ctor_set(v___x_406_, 1, v___x_405_);
v___x_407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_407_, 0, v___y_401_);
lean_ctor_set(v___x_407_, 1, v___x_406_);
v_x_390_ = v___x_407_;
v_x_391_ = v_tail_393_;
goto _start;
}
}
v_resetjp_416_:
{
lean_object* v_fst_419_; lean_object* v_snd_420_; lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_469_; 
v_fst_419_ = lean_ctor_get(v_snd_412_, 0);
v_snd_420_ = lean_ctor_get(v_snd_412_, 1);
v_isSharedCheck_469_ = !lean_is_exclusive(v_snd_412_);
if (v_isSharedCheck_469_ == 0)
{
v___x_422_ = v_snd_412_;
v_isShared_423_ = v_isSharedCheck_469_;
goto v_resetjp_421_;
}
else
{
lean_inc(v_snd_420_);
lean_inc(v_fst_419_);
lean_dec(v_snd_412_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_469_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
lean_object* v___y_425_; lean_object* v___y_426_; lean_object* v___y_427_; lean_object* v___y_428_; lean_object* v___y_429_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v_pr_440_; uint8_t v_opp_441_; lean_object* v_base_442_; lean_object* v_F0_443_; lean_object* v_pp_444_; lean_object* v_m_445_; lean_object* v___y_447_; lean_object* v___y_448_; lean_object* v___y_449_; lean_object* v___y_450_; lean_object* v___y_457_; lean_object* v___y_458_; lean_object* v___y_459_; lean_object* v___y_462_; lean_object* v___y_463_; lean_object* v___y_466_; 
v___x_437_ = l_G2Num_PilotF5c_instInhabitedCData_default;
v___x_438_ = lean_array_get_borrowed(v___x_437_, v_data_387_, v_iX_388_);
v___x_439_ = lean_array_get_borrowed(v___x_437_, v_data_387_, v_head_392_);
lean_inc_ref(v_e_389_);
v_pr_440_ = l_G2Num_PilotF5d_pair5(v_e_389_, v___x_438_, v___x_439_);
v_opp_441_ = lean_ctor_get_uint8(v_pr_440_, sizeof(void*)*8);
v_base_442_ = lean_ctor_get(v_pr_440_, 0);
lean_inc(v_base_442_);
v_F0_443_ = lean_ctor_get(v_pr_440_, 1);
lean_inc(v_F0_443_);
v_pp_444_ = lean_ctor_get(v_pr_440_, 2);
lean_inc(v_pp_444_);
v_m_445_ = lean_ctor_get(v_pr_440_, 7);
lean_inc(v_m_445_);
lean_dec_ref(v_pr_440_);
if (v_opp_441_ == 0)
{
lean_dec(v_F0_443_);
v___y_466_ = v_fst_413_;
goto v___jp_465_;
}
else
{
uint8_t v___x_468_; 
v___x_468_ = lean_int_dec_le(v_fst_413_, v_F0_443_);
if (v___x_468_ == 0)
{
lean_dec(v_fst_413_);
v___y_466_ = v_F0_443_;
goto v___jp_465_;
}
else
{
lean_dec(v_F0_443_);
v___y_466_ = v_fst_413_;
goto v___jp_465_;
}
}
v___jp_424_:
{
lean_object* v___x_431_; 
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 1, v___y_429_);
lean_ctor_set(v___x_422_, 0, v_head_392_);
v___x_431_ = v___x_422_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_436_; 
v_reuseFailAlloc_436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_436_, 0, v_head_392_);
lean_ctor_set(v_reuseFailAlloc_436_, 1, v___y_429_);
v___x_431_ = v_reuseFailAlloc_436_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
lean_object* v___x_433_; 
lean_inc(v_iX_388_);
if (v_isShared_418_ == 0)
{
lean_ctor_set(v___x_417_, 1, v___x_431_);
lean_ctor_set(v___x_417_, 0, v_iX_388_);
v___x_433_ = v___x_417_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_435_; 
v_reuseFailAlloc_435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_435_, 0, v_iX_388_);
lean_ctor_set(v_reuseFailAlloc_435_, 1, v___x_431_);
v___x_433_ = v_reuseFailAlloc_435_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
lean_object* v___x_434_; 
v___x_434_ = lean_array_push(v_snd_420_, v___x_433_);
v___y_398_ = v___y_425_;
v___y_399_ = v___y_426_;
v___y_400_ = v___y_427_;
v___y_401_ = v___y_428_;
v___y_402_ = v___x_434_;
goto v___jp_397_;
}
}
}
v___jp_446_:
{
lean_object* v___x_451_; uint8_t v___x_452_; 
v___x_451_ = lean_unsigned_to_nat(0u);
v___x_452_ = lean_nat_dec_lt(v___x_451_, v_m_445_);
if (v___x_452_ == 0)
{
lean_dec(v_m_445_);
lean_dec(v_base_442_);
lean_del_object(v___x_422_);
lean_del_object(v___x_417_);
lean_dec(v_head_392_);
v___y_398_ = v___y_450_;
v___y_399_ = v___y_447_;
v___y_400_ = v___y_448_;
v___y_401_ = v___y_449_;
v___y_402_ = v_snd_420_;
goto v___jp_397_;
}
else
{
lean_object* v___x_453_; uint8_t v___x_454_; 
v___x_453_ = lean_obj_once(&l_G2Num_PilotF5d_sgnC5___closed__0, &l_G2Num_PilotF5d_sgnC5___closed__0_once, _init_l_G2Num_PilotF5d_sgnC5___closed__0);
v___x_454_ = lean_int_dec_lt(v___x_453_, v_base_442_);
lean_dec(v_base_442_);
if (v___x_454_ == 0)
{
lean_object* v___x_455_; 
lean_dec(v_m_445_);
v___x_455_ = lean_unsigned_to_nat(99u);
v___y_425_ = v___y_450_;
v___y_426_ = v___y_447_;
v___y_427_ = v___y_448_;
v___y_428_ = v___y_449_;
v___y_429_ = v___x_455_;
goto v___jp_424_;
}
else
{
v___y_425_ = v___y_450_;
v___y_426_ = v___y_447_;
v___y_427_ = v___y_448_;
v___y_428_ = v___y_449_;
v___y_429_ = v_m_445_;
goto v___jp_424_;
}
}
}
v___jp_456_:
{
uint8_t v___x_460_; 
v___x_460_ = lean_nat_dec_le(v_fst_419_, v_m_445_);
if (v___x_460_ == 0)
{
v___y_447_ = v___y_457_;
v___y_448_ = v___y_459_;
v___y_449_ = v___y_458_;
v___y_450_ = v_fst_419_;
goto v___jp_446_;
}
else
{
lean_dec(v_fst_419_);
lean_inc(v_m_445_);
v___y_447_ = v___y_457_;
v___y_448_ = v___y_459_;
v___y_449_ = v___y_458_;
v___y_450_ = v_m_445_;
goto v___jp_446_;
}
}
v___jp_461_:
{
if (v_opp_441_ == 0)
{
uint8_t v___x_464_; 
v___x_464_ = lean_int_dec_le(v_fst_415_, v_base_442_);
if (v___x_464_ == 0)
{
lean_dec(v_fst_415_);
lean_inc(v_base_442_);
v___y_457_ = v___y_463_;
v___y_458_ = v___y_462_;
v___y_459_ = v_base_442_;
goto v___jp_456_;
}
else
{
v___y_457_ = v___y_463_;
v___y_458_ = v___y_462_;
v___y_459_ = v_fst_415_;
goto v___jp_456_;
}
}
else
{
v___y_457_ = v___y_463_;
v___y_458_ = v___y_462_;
v___y_459_ = v_fst_415_;
goto v___jp_456_;
}
}
v___jp_465_:
{
if (v_opp_441_ == 0)
{
lean_dec(v_pp_444_);
v___y_462_ = v___y_466_;
v___y_463_ = v_fst_414_;
goto v___jp_461_;
}
else
{
uint8_t v___x_467_; 
v___x_467_ = lean_int_dec_le(v_fst_414_, v_pp_444_);
if (v___x_467_ == 0)
{
lean_dec(v_fst_414_);
v___y_462_ = v___y_466_;
v___y_463_ = v_pp_444_;
goto v___jp_461_;
}
else
{
lean_dec(v_pp_444_);
v___y_462_ = v___y_466_;
v___y_463_ = v_fst_414_;
goto v___jp_461_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_pairLoop5_spec__0___boxed(lean_object* v_data_473_, lean_object* v_iX_474_, lean_object* v_e_475_, lean_object* v_x_476_, lean_object* v_x_477_){
_start:
{
lean_object* v_res_478_; 
v_res_478_ = l_List_foldl___at___00G2Num_PilotF5d_pairLoop5_spec__0(v_data_473_, v_iX_474_, v_e_475_, v_x_476_, v_x_477_);
lean_dec_ref(v_data_473_);
return v_res_478_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_pairLoop5_spec__1(lean_object* v_data_479_, lean_object* v_e_480_, lean_object* v_x_481_, lean_object* v_x_482_){
_start:
{
if (lean_obj_tag(v_x_482_) == 0)
{
lean_dec_ref(v_e_480_);
return v_x_481_;
}
else
{
lean_object* v_head_483_; lean_object* v_tail_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; 
v_head_483_ = lean_ctor_get(v_x_482_, 0);
lean_inc(v_head_483_);
v_tail_484_ = lean_ctor_get(v_x_482_, 1);
lean_inc(v_tail_484_);
lean_dec_ref_known(v_x_482_, 2);
v___x_485_ = lean_array_get_size(v_data_479_);
v___x_486_ = lean_unsigned_to_nat(1u);
v___x_487_ = lean_box(0);
v___x_488_ = l_List_range_x27TR_go(v___x_486_, v___x_485_, v___x_485_, v___x_487_);
lean_inc_ref(v_e_480_);
v___x_489_ = l_List_foldl___at___00G2Num_PilotF5d_pairLoop5_spec__0(v_data_479_, v_head_483_, v_e_480_, v_x_481_, v___x_488_);
v_x_481_ = v___x_489_;
v_x_482_ = v_tail_484_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_pairLoop5_spec__1___boxed(lean_object* v_data_491_, lean_object* v_e_492_, lean_object* v_x_493_, lean_object* v_x_494_){
_start:
{
lean_object* v_res_495_; 
v_res_495_ = l_List_foldl___at___00G2Num_PilotF5d_pairLoop5_spec__1(v_data_491_, v_e_492_, v_x_493_, v_x_494_);
lean_dec_ref(v_data_491_);
return v_res_495_;
}
}
static lean_object* _init_l_G2Num_PilotF5d_pairLoop5___closed__2(void){
_start:
{
lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; 
v___x_501_ = ((lean_object*)(l_G2Num_PilotF5d_pairLoop5___closed__1));
v___x_502_ = l_G2Num_PilotF5c_SI_BIG;
v___x_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_503_, 0, v___x_502_);
lean_ctor_set(v___x_503_, 1, v___x_501_);
return v___x_503_;
}
}
static lean_object* _init_l_G2Num_PilotF5d_pairLoop5___closed__3(void){
_start:
{
lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_504_ = lean_obj_once(&l_G2Num_PilotF5d_pairLoop5___closed__2, &l_G2Num_PilotF5d_pairLoop5___closed__2_once, _init_l_G2Num_PilotF5d_pairLoop5___closed__2);
v___x_505_ = l_G2Num_PilotF5c_SI_BIG;
v___x_506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_506_, 0, v___x_505_);
lean_ctor_set(v___x_506_, 1, v___x_504_);
return v___x_506_;
}
}
static lean_object* _init_l_G2Num_PilotF5d_pairLoop5___closed__4(void){
_start:
{
lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_507_ = lean_obj_once(&l_G2Num_PilotF5d_pairLoop5___closed__3, &l_G2Num_PilotF5d_pairLoop5___closed__3_once, _init_l_G2Num_PilotF5d_pairLoop5___closed__3);
v___x_508_ = l_G2Num_PilotF5c_SI_BIG;
v___x_509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_509_, 0, v___x_508_);
lean_ctor_set(v___x_509_, 1, v___x_507_);
return v___x_509_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_pairLoop5(lean_object* v_e_510_, lean_object* v_data_511_){
_start:
{
lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_512_ = lean_obj_once(&l_G2Num_PilotF5d_pairLoop5___closed__4, &l_G2Num_PilotF5d_pairLoop5___closed__4_once, _init_l_G2Num_PilotF5d_pairLoop5___closed__4);
v___x_513_ = lean_array_get_size(v_data_511_);
v___x_514_ = lean_unsigned_to_nat(1u);
v___x_515_ = lean_box(0);
v___x_516_ = l_List_range_x27TR_go(v___x_514_, v___x_513_, v___x_513_, v___x_515_);
v___x_517_ = l_List_foldl___at___00G2Num_PilotF5d_pairLoop5_spec__1(v_data_511_, v_e_510_, v___x_512_, v___x_516_);
return v___x_517_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_pairLoop5___boxed(lean_object* v_e_518_, lean_object* v_data_519_){
_start:
{
lean_object* v_res_520_; 
v_res_520_ = l_G2Num_PilotF5d_pairLoop5(v_e_518_, v_data_519_);
lean_dec_ref(v_data_519_);
return v_res_520_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_dev5___redArg(lean_object* v_f_521_, lean_object* v_data_522_, lean_object* v_av_523_, lean_object* v_amv_524_, lean_object* v_i_525_){
_start:
{
lean_object* v_p_526_; lean_object* v_dy_527_; lean_object* v_RdY_528_; lean_object* v_ed_529_; lean_object* v_edv_530_; lean_object* v_c_531_; lean_object* v_lhi0_532_; lean_object* v___x_533_; lean_object* v_d_534_; lean_object* v_fst_536_; lean_object* v_snd_537_; lean_object* v_typ_550_; lean_object* v_pos_551_; lean_object* v___x_552_; uint8_t v___x_553_; lean_object* v___y_555_; 
v_p_526_ = lean_ctor_get(v_f_521_, 0);
v_dy_527_ = lean_ctor_get(v_f_521_, 8);
v_RdY_528_ = lean_ctor_get(v_f_521_, 9);
v_ed_529_ = lean_ctor_get(v_f_521_, 12);
v_edv_530_ = lean_ctor_get(v_f_521_, 13);
v_c_531_ = lean_ctor_get(v_p_526_, 1);
lean_inc_ref(v_c_531_);
v_lhi0_532_ = lean_ctor_get(v_p_526_, 21);
v___x_533_ = l_G2Num_PilotF5c_instInhabitedCData_default;
v_d_534_ = lean_array_get_borrowed(v___x_533_, v_data_522_, v_i_525_);
v_typ_550_ = lean_ctor_get(v_d_534_, 0);
v_pos_551_ = lean_ctor_get(v_d_534_, 1);
v___x_552_ = lean_unsigned_to_nat(3u);
v___x_553_ = lean_nat_dec_le(v___x_552_, v_typ_550_);
if (v___x_553_ == 0)
{
lean_object* v___x_599_; 
lean_inc(v_RdY_528_);
lean_inc(v_dy_527_);
v___x_599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_599_, 0, v_dy_527_);
lean_ctor_set(v___x_599_, 1, v_RdY_528_);
v___y_555_ = v___x_599_;
goto v___jp_554_;
}
else
{
lean_object* v___x_600_; 
v___x_600_ = l_G2Num_PilotF5d_dvv5(v_f_521_);
v___y_555_ = v___x_600_;
goto v___jp_554_;
}
v___jp_535_:
{
lean_object* v_L1_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; 
v_L1_538_ = lean_ctor_get(v_d_534_, 11);
lean_inc_ref(v_L1_538_);
v___x_539_ = l_G2Num_PilotF5c_vnorm(v_c_531_, v_L1_538_);
lean_dec_ref(v_c_531_);
v___x_540_ = lean_int_mul(v_fst_536_, v___x_539_);
lean_dec(v_fst_536_);
v___x_541_ = lean_int_neg(v___x_540_);
lean_dec(v___x_540_);
v___x_542_ = l_G2Num_PilotF5c_SQ;
v___x_543_ = lean_int_ediv(v___x_541_, v___x_542_);
lean_dec(v___x_541_);
v___x_544_ = lean_int_neg(v___x_543_);
lean_dec(v___x_543_);
v___x_545_ = lean_int_mul(v_snd_537_, v___x_539_);
lean_dec(v___x_539_);
lean_dec(v_snd_537_);
v___x_546_ = lean_int_neg(v___x_545_);
lean_dec(v___x_545_);
v___x_547_ = lean_int_ediv(v___x_546_, v___x_542_);
lean_dec(v___x_546_);
v___x_548_ = lean_int_neg(v___x_547_);
lean_dec(v___x_547_);
v___x_549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_549_, 0, v___x_544_);
lean_ctor_set(v___x_549_, 1, v___x_548_);
return v___x_549_;
}
v___jp_554_:
{
lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; uint8_t v___x_563_; 
lean_inc_n(v_lhi0_532_, 2);
v___x_556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_556_, 0, v_lhi0_532_);
lean_ctor_set(v___x_556_, 1, v_lhi0_532_);
lean_inc_ref(v_f_521_);
v___x_557_ = l_G2Num_PilotF5d_yv5(v_f_521_);
lean_inc(v___x_557_);
v___x_558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_558_, 0, v___x_557_);
lean_ctor_set(v___x_558_, 1, v___x_557_);
lean_inc_n(v_av_523_, 2);
v___x_559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_559_, 0, v_av_523_);
lean_ctor_set(v___x_559_, 1, v_av_523_);
lean_inc_n(v_amv_524_, 2);
v___x_560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_560_, 0, v_amv_524_);
lean_ctor_set(v___x_560_, 1, v_amv_524_);
lean_inc_n(v_edv_530_, 2);
v___x_561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_561_, 0, v_edv_530_);
lean_ctor_set(v___x_561_, 1, v_edv_530_);
v___x_562_ = lean_unsigned_to_nat(7u);
v___x_563_ = lean_nat_dec_eq(v_pos_551_, v___x_562_);
if (v___x_563_ == 0)
{
lean_object* v_fst_564_; lean_object* v_snd_565_; 
lean_dec_ref_known(v___x_561_, 2);
lean_dec_ref_known(v___x_560_, 2);
lean_dec_ref_known(v___x_559_, 2);
lean_dec_ref_known(v___x_558_, 2);
lean_dec_ref_known(v___x_556_, 2);
lean_dec(v_amv_524_);
lean_dec(v_av_523_);
lean_dec_ref(v_f_521_);
v_fst_564_ = lean_ctor_get(v___y_555_, 0);
lean_inc(v_fst_564_);
v_snd_565_ = lean_ctor_get(v___y_555_, 1);
lean_inc(v_snd_565_);
lean_dec_ref(v___y_555_);
v_fst_536_ = v_fst_564_;
v_snd_537_ = v_snd_565_;
goto v___jp_535_;
}
else
{
if (v___x_553_ == 0)
{
lean_object* v_fst_566_; lean_object* v_snd_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; 
lean_dec_ref_known(v___x_561_, 2);
lean_dec_ref_known(v___x_560_, 2);
lean_dec_ref_known(v___x_559_, 2);
lean_dec_ref_known(v___x_558_, 2);
lean_dec_ref_known(v___x_556_, 2);
v_fst_566_ = lean_ctor_get(v___y_555_, 0);
lean_inc(v_fst_566_);
v_snd_567_ = lean_ctor_get(v___y_555_, 1);
lean_inc(v_snd_567_);
lean_dec_ref(v___y_555_);
v___x_568_ = lean_int_add(v_fst_566_, v_ed_529_);
lean_dec(v_fst_566_);
v___x_569_ = l_G2Num_PilotF5d_dRy5(v_f_521_, v_av_523_, v_amv_524_);
v___x_570_ = lean_int_add(v_snd_567_, v___x_569_);
lean_dec(v___x_569_);
lean_dec(v_snd_567_);
v_fst_536_ = v___x_568_;
v_snd_537_ = v___x_570_;
goto v___jp_535_;
}
else
{
lean_object* v___x_571_; lean_object* v_lo_572_; lean_object* v_hi_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v_lo_576_; lean_object* v_hi_577_; lean_object* v___x_579_; uint8_t v_isShared_580_; uint8_t v_isSharedCheck_598_; 
lean_inc(v_lhi0_532_);
lean_dec(v_amv_524_);
lean_dec(v_av_523_);
lean_dec_ref(v_f_521_);
v___x_571_ = l_G2Num_PilotF5c_SI_one;
v_lo_572_ = lean_ctor_get(v___x_571_, 0);
v_hi_573_ = lean_ctor_get(v___x_571_, 1);
v___x_574_ = l_G2Num_PilotF5c_SI_mul(v___x_556_, v___x_558_);
lean_dec_ref_known(v___x_556_, 2);
v___x_575_ = l_G2Num_PilotF5c_SI_div(v___x_574_, v___x_559_);
v_lo_576_ = lean_ctor_get(v___x_575_, 0);
v_hi_577_ = lean_ctor_get(v___x_575_, 1);
v_isSharedCheck_598_ = !lean_is_exclusive(v___x_575_);
if (v_isSharedCheck_598_ == 0)
{
v___x_579_ = v___x_575_;
v_isShared_580_ = v_isSharedCheck_598_;
goto v_resetjp_578_;
}
else
{
lean_inc(v_hi_577_);
lean_inc(v_lo_576_);
lean_dec(v___x_575_);
v___x_579_ = lean_box(0);
v_isShared_580_ = v_isSharedCheck_598_;
goto v_resetjp_578_;
}
v_resetjp_578_:
{
lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_584_; 
v___x_581_ = lean_int_add(v_lo_572_, v_lo_576_);
lean_dec(v_lo_576_);
v___x_582_ = lean_int_add(v_hi_573_, v_hi_577_);
lean_dec(v_hi_577_);
if (v_isShared_580_ == 0)
{
lean_ctor_set(v___x_579_, 1, v___x_582_);
lean_ctor_set(v___x_579_, 0, v___x_581_);
v___x_584_ = v___x_579_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v___x_581_);
lean_ctor_set(v_reuseFailAlloc_597_, 1, v___x_582_);
v___x_584_ = v_reuseFailAlloc_597_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v_hi_587_; lean_object* v_fst_588_; lean_object* v_snd_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; 
v___x_585_ = l_G2Num_PilotF5c_SI_div(v___x_584_, v___x_560_);
v___x_586_ = l_G2Num_PilotF5c_SI_mul(v___x_585_, v___x_561_);
lean_dec_ref(v___x_585_);
v_hi_587_ = lean_ctor_get(v___x_586_, 1);
lean_inc(v_hi_587_);
lean_dec_ref(v___x_586_);
v_fst_588_ = lean_ctor_get(v___y_555_, 0);
lean_inc(v_fst_588_);
v_snd_589_ = lean_ctor_get(v___y_555_, 1);
lean_inc(v_snd_589_);
lean_dec_ref(v___y_555_);
v___x_590_ = lean_int_mul(v_lhi0_532_, v_hi_587_);
lean_dec(v_hi_587_);
lean_dec(v_lhi0_532_);
v___x_591_ = lean_int_neg(v___x_590_);
lean_dec(v___x_590_);
v___x_592_ = l_G2Num_PilotF5c_SQ;
v___x_593_ = lean_int_ediv(v___x_591_, v___x_592_);
lean_dec(v___x_591_);
v___x_594_ = lean_int_neg(v___x_593_);
lean_dec(v___x_593_);
v___x_595_ = lean_int_add(v_fst_588_, v___x_594_);
lean_dec(v_fst_588_);
v___x_596_ = lean_int_add(v_snd_589_, v___x_594_);
lean_dec(v___x_594_);
lean_dec(v_snd_589_);
v_fst_536_ = v___x_595_;
v_snd_537_ = v___x_596_;
goto v___jp_535_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_dev5___redArg___boxed(lean_object* v_f_601_, lean_object* v_data_602_, lean_object* v_av_603_, lean_object* v_amv_604_, lean_object* v_i_605_){
_start:
{
lean_object* v_res_606_; 
v_res_606_ = l_G2Num_PilotF5d_dev5___redArg(v_f_601_, v_data_602_, v_av_603_, v_amv_604_, v_i_605_);
lean_dec(v_i_605_);
lean_dec_ref(v_data_602_);
return v_res_606_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_dev5(lean_object* v_f_607_, lean_object* v_data_608_, lean_object* v_etav_609_, lean_object* v_av_610_, lean_object* v_amv_611_, lean_object* v_i_612_){
_start:
{
lean_object* v___x_613_; 
v___x_613_ = l_G2Num_PilotF5d_dev5___redArg(v_f_607_, v_data_608_, v_av_610_, v_amv_611_, v_i_612_);
return v___x_613_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_dev5___boxed(lean_object* v_f_614_, lean_object* v_data_615_, lean_object* v_etav_616_, lean_object* v_av_617_, lean_object* v_amv_618_, lean_object* v_i_619_){
_start:
{
lean_object* v_res_620_; 
v_res_620_ = l_G2Num_PilotF5d_dev5(v_f_614_, v_data_615_, v_etav_616_, v_av_617_, v_amv_618_, v_i_619_);
lean_dec(v_i_619_);
lean_dec(v_etav_616_);
lean_dec_ref(v_data_615_);
return v_res_620_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_c6Step5(lean_object* v_e_626_, lean_object* v_data_627_, lean_object* v_iX_628_, lean_object* v_iY_629_, lean_object* v_dX1_630_, lean_object* v_dXE_631_, lean_object* v_stt_632_, lean_object* v_mm_633_){
_start:
{
lean_object* v___y_635_; lean_object* v___y_636_; lean_object* v___y_637_; lean_object* v___y_638_; lean_object* v___y_639_; lean_object* v___y_640_; lean_object* v___y_641_; lean_object* v_snd_649_; lean_object* v_snd_650_; lean_object* v_snd_651_; lean_object* v_snd_652_; lean_object* v_snd_653_; lean_object* v_fst_654_; lean_object* v___x_656_; uint8_t v_isShared_657_; uint8_t v_isSharedCheck_879_; 
v_snd_649_ = lean_ctor_get(v_stt_632_, 1);
lean_inc(v_snd_649_);
v_snd_650_ = lean_ctor_get(v_snd_649_, 1);
lean_inc(v_snd_650_);
v_snd_651_ = lean_ctor_get(v_snd_650_, 1);
lean_inc(v_snd_651_);
v_snd_652_ = lean_ctor_get(v_snd_651_, 1);
lean_inc(v_snd_652_);
v_snd_653_ = lean_ctor_get(v_snd_652_, 1);
lean_inc(v_snd_653_);
v_fst_654_ = lean_ctor_get(v_stt_632_, 0);
v_isSharedCheck_879_ = !lean_is_exclusive(v_stt_632_);
if (v_isSharedCheck_879_ == 0)
{
lean_object* v_unused_880_; 
v_unused_880_ = lean_ctor_get(v_stt_632_, 1);
lean_dec(v_unused_880_);
v___x_656_ = v_stt_632_;
v_isShared_657_ = v_isSharedCheck_879_;
goto v_resetjp_655_;
}
else
{
lean_inc(v_fst_654_);
lean_dec(v_stt_632_);
v___x_656_ = lean_box(0);
v_isShared_657_ = v_isSharedCheck_879_;
goto v_resetjp_655_;
}
v___jp_634_:
{
lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; 
v___x_642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_642_, 0, v___y_637_);
lean_ctor_set(v___x_642_, 1, v___y_641_);
v___x_643_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_643_, 0, v___y_640_);
lean_ctor_set(v___x_643_, 1, v___x_642_);
v___x_644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_644_, 0, v___y_636_);
lean_ctor_set(v___x_644_, 1, v___x_643_);
v___x_645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_645_, 0, v___y_635_);
lean_ctor_set(v___x_645_, 1, v___x_644_);
v___x_646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_646_, 0, v___y_638_);
lean_ctor_set(v___x_646_, 1, v___x_645_);
v___x_647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_647_, 0, v___y_639_);
lean_ctor_set(v___x_647_, 1, v___x_646_);
v___x_648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_648_, 0, v___x_647_);
return v___x_648_;
}
v_resetjp_655_:
{
lean_object* v_fst_658_; lean_object* v___x_660_; uint8_t v_isShared_661_; uint8_t v_isSharedCheck_877_; 
v_fst_658_ = lean_ctor_get(v_snd_649_, 0);
v_isSharedCheck_877_ = !lean_is_exclusive(v_snd_649_);
if (v_isSharedCheck_877_ == 0)
{
lean_object* v_unused_878_; 
v_unused_878_ = lean_ctor_get(v_snd_649_, 1);
lean_dec(v_unused_878_);
v___x_660_ = v_snd_649_;
v_isShared_661_ = v_isSharedCheck_877_;
goto v_resetjp_659_;
}
else
{
lean_inc(v_fst_658_);
lean_dec(v_snd_649_);
v___x_660_ = lean_box(0);
v_isShared_661_ = v_isSharedCheck_877_;
goto v_resetjp_659_;
}
v_resetjp_659_:
{
lean_object* v_fst_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_875_; 
v_fst_662_ = lean_ctor_get(v_snd_650_, 0);
v_isSharedCheck_875_ = !lean_is_exclusive(v_snd_650_);
if (v_isSharedCheck_875_ == 0)
{
lean_object* v_unused_876_; 
v_unused_876_ = lean_ctor_get(v_snd_650_, 1);
lean_dec(v_unused_876_);
v___x_664_ = v_snd_650_;
v_isShared_665_ = v_isSharedCheck_875_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_fst_662_);
lean_dec(v_snd_650_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_875_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v_fst_666_; lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_873_; 
v_fst_666_ = lean_ctor_get(v_snd_651_, 0);
v_isSharedCheck_873_ = !lean_is_exclusive(v_snd_651_);
if (v_isSharedCheck_873_ == 0)
{
lean_object* v_unused_874_; 
v_unused_874_ = lean_ctor_get(v_snd_651_, 1);
lean_dec(v_unused_874_);
v___x_668_ = v_snd_651_;
v_isShared_669_ = v_isSharedCheck_873_;
goto v_resetjp_667_;
}
else
{
lean_inc(v_fst_666_);
lean_dec(v_snd_651_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_873_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v_fst_670_; lean_object* v___x_672_; uint8_t v_isShared_673_; uint8_t v_isSharedCheck_871_; 
v_fst_670_ = lean_ctor_get(v_snd_652_, 0);
v_isSharedCheck_871_ = !lean_is_exclusive(v_snd_652_);
if (v_isSharedCheck_871_ == 0)
{
lean_object* v_unused_872_; 
v_unused_872_ = lean_ctor_get(v_snd_652_, 1);
lean_dec(v_unused_872_);
v___x_672_ = v_snd_652_;
v_isShared_673_ = v_isSharedCheck_871_;
goto v_resetjp_671_;
}
else
{
lean_inc(v_fst_670_);
lean_dec(v_snd_652_);
v___x_672_ = lean_box(0);
v_isShared_673_ = v_isSharedCheck_871_;
goto v_resetjp_671_;
}
v_resetjp_671_:
{
lean_object* v_fst_674_; lean_object* v_snd_675_; lean_object* v___x_677_; uint8_t v_isShared_678_; uint8_t v_isSharedCheck_870_; 
v_fst_674_ = lean_ctor_get(v_snd_653_, 0);
v_snd_675_ = lean_ctor_get(v_snd_653_, 1);
v_isSharedCheck_870_ = !lean_is_exclusive(v_snd_653_);
if (v_isSharedCheck_870_ == 0)
{
v___x_677_ = v_snd_653_;
v_isShared_678_ = v_isSharedCheck_870_;
goto v_resetjp_676_;
}
else
{
lean_inc(v_snd_675_);
lean_inc(v_fst_674_);
lean_dec(v_snd_653_);
v___x_677_ = lean_box(0);
v_isShared_678_ = v_isSharedCheck_870_;
goto v_resetjp_676_;
}
v_resetjp_676_:
{
lean_object* v___y_680_; lean_object* v___y_681_; lean_object* v___y_682_; lean_object* v___y_683_; lean_object* v___y_684_; lean_object* v___y_685_; lean_object* v_c_688_; lean_object* v_PT_689_; lean_object* v_BL_690_; lean_object* v_phi0_691_; lean_object* v_lhi0_692_; lean_object* v_ct_693_; lean_object* v_sc_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___y_698_; lean_object* v___y_699_; lean_object* v___y_700_; lean_object* v___y_701_; lean_object* v___y_702_; lean_object* v___y_703_; uint8_t v___y_704_; lean_object* v_fst_782_; lean_object* v_fst_783_; lean_object* v_fst_784_; lean_object* v_fst_785_; lean_object* v_fst_786_; lean_object* v_snd_787_; uint8_t v___x_815_; 
v_c_688_ = lean_ctor_get(v_e_626_, 1);
lean_inc_ref(v_c_688_);
v_PT_689_ = lean_ctor_get(v_e_626_, 2);
lean_inc_ref(v_PT_689_);
v_BL_690_ = lean_ctor_get(v_e_626_, 3);
lean_inc_ref(v_BL_690_);
v_phi0_691_ = lean_ctor_get(v_e_626_, 9);
lean_inc_ref(v_phi0_691_);
v_lhi0_692_ = lean_ctor_get(v_e_626_, 21);
lean_inc(v_lhi0_692_);
v_ct_693_ = lean_ctor_get(v_e_626_, 22);
lean_inc_ref(v_ct_693_);
v_sc_694_ = lean_ctor_get(v_e_626_, 23);
lean_inc(v_sc_694_);
lean_dec_ref(v_e_626_);
v___x_695_ = l_G2Num_PilotF5c_instInhabitedCData_default;
v___x_696_ = lean_unsigned_to_nat(0u);
v___x_815_ = lean_nat_dec_lt(v___x_696_, v_mm_633_);
if (v___x_815_ == 0)
{
lean_dec(v_sc_694_);
lean_dec_ref(v_ct_693_);
lean_dec(v_lhi0_692_);
lean_dec_ref(v_phi0_691_);
lean_dec_ref(v_BL_690_);
lean_dec_ref(v_PT_689_);
v_fst_782_ = v_fst_654_;
v_fst_783_ = v_fst_658_;
v_fst_784_ = v_fst_662_;
v_fst_785_ = v_fst_666_;
v_fst_786_ = v_fst_670_;
v_snd_787_ = v_fst_674_;
goto v___jp_781_;
}
else
{
lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v_fst_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; 
lean_dec(v_fst_666_);
lean_dec(v_fst_662_);
v___x_816_ = ((lean_object*)(l_G2Num_PilotF5d_c6Step5___closed__0));
lean_inc(v_fst_654_);
v___x_817_ = l_G2Num_PilotF5c_vtmv(v_c_688_, v_PT_689_, v_BL_690_, v___x_816_, v_fst_654_);
v_fst_818_ = lean_ctor_get(v___x_817_, 0);
lean_inc(v_fst_818_);
lean_dec_ref(v___x_817_);
v___x_819_ = l_G2Num_PilotF5c_instInhabitedVT_default;
lean_inc(v_fst_658_);
v___x_820_ = l_G2Num_PilotF5c_vtmv(v_c_688_, v_PT_689_, v_BL_690_, v___x_816_, v_fst_658_);
lean_dec_ref(v_BL_690_);
lean_dec_ref(v_PT_689_);
v___x_821_ = lean_array_get(v___x_819_, v_fst_818_, v___x_696_);
lean_dec(v_fst_818_);
lean_inc(v___x_821_);
v___x_822_ = l_G2Num_PilotF5c_vdot(v_c_688_, v_phi0_691_, v___x_821_);
lean_inc_ref(v_c_688_);
v___x_823_ = l_G2Num_PilotF5d_qpoly5(v_c_688_, v___x_822_);
if (lean_obj_tag(v___x_823_) == 0)
{
lean_object* v___x_824_; 
lean_dec(v___x_821_);
lean_dec_ref(v___x_820_);
lean_dec(v_sc_694_);
lean_dec_ref(v_ct_693_);
lean_dec(v_lhi0_692_);
lean_dec_ref(v_c_688_);
lean_del_object(v___x_677_);
lean_dec(v_snd_675_);
lean_dec(v_fst_674_);
lean_del_object(v___x_672_);
lean_dec(v_fst_670_);
lean_del_object(v___x_668_);
lean_del_object(v___x_664_);
lean_del_object(v___x_660_);
lean_dec(v_fst_658_);
lean_del_object(v___x_656_);
lean_dec(v_fst_654_);
v___x_824_ = lean_box(0);
return v___x_824_;
}
else
{
lean_object* v_val_825_; lean_object* v_fst_826_; lean_object* v_qup_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v_g_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v_b1_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v_bE_846_; lean_object* v_r1_x27_847_; lean_object* v___x_848_; lean_object* v_rE_x27_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; 
v_val_825_ = lean_ctor_get(v___x_823_, 0);
lean_inc_n(v_val_825_, 3);
lean_dec_ref_known(v___x_823_, 1);
v_fst_826_ = lean_ctor_get(v___x_820_, 0);
lean_inc(v_fst_826_);
lean_dec_ref(v___x_820_);
v_qup_827_ = l_G2Num_PilotF5c_TM_upper(v_c_688_, v_val_825_);
v___x_828_ = lean_int_mul(v_lhi0_692_, v_qup_827_);
lean_dec(v_lhi0_692_);
v___x_829_ = lean_int_neg(v___x_828_);
lean_dec(v___x_828_);
v___x_830_ = l_G2Num_PilotF5c_SQ;
v___x_831_ = lean_int_ediv(v___x_829_, v___x_830_);
lean_dec(v___x_829_);
v_g_832_ = lean_int_neg(v___x_831_);
lean_dec(v___x_831_);
v___x_833_ = l_G2Num_PilotF5c_vrange(v_c_688_, v_fst_654_);
v___x_834_ = l_G2Num_PilotF5c_IVec_absMax(v___x_833_);
lean_dec_ref(v___x_833_);
v___x_835_ = l_G2Num_PilotF5c_beta(v_ct_693_, v___x_834_);
lean_dec_ref(v___x_834_);
v___x_836_ = lean_int_mul(v___x_835_, v_sc_694_);
lean_dec(v___x_835_);
v___x_837_ = lean_int_neg(v___x_836_);
lean_dec(v___x_836_);
v___x_838_ = lean_int_ediv(v___x_837_, v___x_830_);
lean_dec(v___x_837_);
v_b1_839_ = lean_int_neg(v___x_838_);
lean_dec(v___x_838_);
v___x_840_ = l_G2Num_PilotF5c_vrange(v_c_688_, v_fst_658_);
v___x_841_ = l_G2Num_PilotF5c_IVec_absMax(v___x_840_);
lean_dec_ref(v___x_840_);
v___x_842_ = l_G2Num_PilotF5c_beta(v_ct_693_, v___x_841_);
lean_dec_ref(v___x_841_);
lean_dec_ref(v_ct_693_);
v___x_843_ = lean_int_mul(v___x_842_, v_sc_694_);
lean_dec(v_sc_694_);
lean_dec(v___x_842_);
v___x_844_ = lean_int_neg(v___x_843_);
lean_dec(v___x_843_);
v___x_845_ = lean_int_ediv(v___x_844_, v___x_830_);
lean_dec(v___x_844_);
v_bE_846_ = lean_int_neg(v___x_845_);
lean_dec(v___x_845_);
lean_inc_ref_n(v_c_688_, 2);
v_r1_x27_847_ = l_G2Num_PilotF5c_vsmul(v_c_688_, v_val_825_, v___x_821_);
v___x_848_ = lean_array_get(v___x_819_, v_fst_826_, v___x_696_);
lean_dec(v_fst_826_);
v_rE_x27_849_ = l_G2Num_PilotF5c_vsmul(v_c_688_, v_val_825_, v___x_848_);
lean_inc_ref(v_r1_x27_847_);
v___x_850_ = l_G2Num_PilotF5c_vnorm(v_c_688_, v_r1_x27_847_);
lean_inc_ref(v_rE_x27_849_);
v___x_851_ = l_G2Num_PilotF5c_vnorm(v_c_688_, v_rE_x27_849_);
v___x_852_ = lean_int_mul(v_g_832_, v_fst_670_);
lean_dec(v_fst_670_);
v___x_853_ = lean_int_neg(v___x_852_);
lean_dec(v___x_852_);
v___x_854_ = lean_int_ediv(v___x_853_, v___x_830_);
lean_dec(v___x_853_);
v___x_855_ = lean_int_neg(v___x_854_);
lean_dec(v___x_854_);
v___x_856_ = lean_int_mul(v_qup_827_, v_b1_839_);
lean_dec(v_b1_839_);
v___x_857_ = lean_int_neg(v___x_856_);
lean_dec(v___x_856_);
v___x_858_ = lean_int_ediv(v___x_857_, v___x_830_);
lean_dec(v___x_857_);
v___x_859_ = lean_int_neg(v___x_858_);
lean_dec(v___x_858_);
v___x_860_ = lean_int_add(v___x_855_, v___x_859_);
lean_dec(v___x_859_);
lean_dec(v___x_855_);
v___x_861_ = lean_int_mul(v_g_832_, v_fst_674_);
lean_dec(v_fst_674_);
lean_dec(v_g_832_);
v___x_862_ = lean_int_neg(v___x_861_);
lean_dec(v___x_861_);
v___x_863_ = lean_int_ediv(v___x_862_, v___x_830_);
lean_dec(v___x_862_);
v___x_864_ = lean_int_neg(v___x_863_);
lean_dec(v___x_863_);
v___x_865_ = lean_int_mul(v_qup_827_, v_bE_846_);
lean_dec(v_bE_846_);
lean_dec(v_qup_827_);
v___x_866_ = lean_int_neg(v___x_865_);
lean_dec(v___x_865_);
v___x_867_ = lean_int_ediv(v___x_866_, v___x_830_);
lean_dec(v___x_866_);
v___x_868_ = lean_int_neg(v___x_867_);
lean_dec(v___x_867_);
v___x_869_ = lean_int_add(v___x_864_, v___x_868_);
lean_dec(v___x_868_);
lean_dec(v___x_864_);
v_fst_782_ = v_r1_x27_847_;
v_fst_783_ = v_rE_x27_849_;
v_fst_784_ = v___x_850_;
v_fst_785_ = v___x_851_;
v_fst_786_ = v___x_860_;
v_snd_787_ = v___x_869_;
goto v___jp_781_;
}
}
v___jp_679_:
{
lean_object* v___x_686_; lean_object* v___x_687_; 
v___x_686_ = lean_unsigned_to_nat(1u);
v___x_687_ = lean_nat_add(v_snd_675_, v___x_686_);
lean_dec(v_snd_675_);
v___y_635_ = v___y_681_;
v___y_636_ = v___y_680_;
v___y_637_ = v___y_682_;
v___y_638_ = v___y_683_;
v___y_639_ = v___y_684_;
v___y_640_ = v___y_685_;
v___y_641_ = v___x_687_;
goto v___jp_634_;
}
v___jp_697_:
{
lean_object* v___x_705_; lean_object* v_L1_706_; lean_object* v_LE_707_; lean_object* v_nl1X_708_; lean_object* v_nlEX_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v_A_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v_B_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v_Cc_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v_Dd_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v_mn_778_; lean_object* v___x_779_; uint8_t v___x_780_; 
v___x_705_ = lean_array_get_borrowed(v___x_695_, v_data_627_, v_iX_628_);
v_L1_706_ = lean_ctor_get(v___x_705_, 11);
v_LE_707_ = lean_ctor_get(v___x_705_, 12);
lean_inc_ref_n(v_L1_706_, 3);
v_nl1X_708_ = l_G2Num_PilotF5c_vnorm(v_c_688_, v_L1_706_);
lean_inc_ref_n(v_LE_707_, 3);
v_nlEX_709_ = l_G2Num_PilotF5c_vnorm(v_c_688_, v_LE_707_);
lean_inc_ref_n(v___y_701_, 2);
v___x_710_ = l_G2Num_PilotF5c_vdot(v_c_688_, v_LE_707_, v___y_701_);
v___x_711_ = lean_int_mul(v_dXE_631_, v___y_699_);
v___x_712_ = lean_int_neg(v___x_711_);
lean_dec(v___x_711_);
v___x_713_ = l_G2Num_PilotF5c_SQ;
v___x_714_ = lean_int_ediv(v___x_712_, v___x_713_);
lean_dec(v___x_712_);
v___x_715_ = lean_int_neg(v___x_714_);
lean_dec(v___x_714_);
v___x_716_ = lean_int_mul(v_nlEX_709_, v___y_700_);
v___x_717_ = lean_int_neg(v___x_716_);
lean_dec(v___x_716_);
v___x_718_ = lean_int_ediv(v___x_717_, v___x_713_);
lean_dec(v___x_717_);
v___x_719_ = lean_int_neg(v___x_718_);
lean_dec(v___x_718_);
v___x_720_ = lean_int_add(v___x_715_, v___x_719_);
lean_dec(v___x_719_);
lean_dec(v___x_715_);
v___x_721_ = lean_int_mul(v_dXE_631_, v___y_700_);
v___x_722_ = lean_int_neg(v___x_721_);
lean_dec(v___x_721_);
v___x_723_ = lean_int_ediv(v___x_722_, v___x_713_);
lean_dec(v___x_722_);
v___x_724_ = lean_int_neg(v___x_723_);
lean_dec(v___x_723_);
v___x_725_ = lean_int_add(v___x_720_, v___x_724_);
lean_dec(v___x_724_);
lean_dec(v___x_720_);
v_A_726_ = l_G2Num_PilotF5c_TM_addball(v___x_710_, v___x_725_);
lean_dec(v___x_725_);
lean_inc_ref_n(v___y_702_, 2);
v___x_727_ = l_G2Num_PilotF5c_vdot(v_c_688_, v_LE_707_, v___y_702_);
v___x_728_ = lean_int_mul(v_dXE_631_, v___y_698_);
v___x_729_ = lean_int_neg(v___x_728_);
lean_dec(v___x_728_);
v___x_730_ = lean_int_ediv(v___x_729_, v___x_713_);
lean_dec(v___x_729_);
v___x_731_ = lean_int_neg(v___x_730_);
lean_dec(v___x_730_);
v___x_732_ = lean_int_mul(v_nlEX_709_, v___y_703_);
lean_dec(v_nlEX_709_);
v___x_733_ = lean_int_neg(v___x_732_);
lean_dec(v___x_732_);
v___x_734_ = lean_int_ediv(v___x_733_, v___x_713_);
lean_dec(v___x_733_);
v___x_735_ = lean_int_neg(v___x_734_);
lean_dec(v___x_734_);
v___x_736_ = lean_int_add(v___x_731_, v___x_735_);
lean_dec(v___x_735_);
lean_dec(v___x_731_);
v___x_737_ = lean_int_mul(v_dXE_631_, v___y_703_);
v___x_738_ = lean_int_neg(v___x_737_);
lean_dec(v___x_737_);
v___x_739_ = lean_int_ediv(v___x_738_, v___x_713_);
lean_dec(v___x_738_);
v___x_740_ = lean_int_neg(v___x_739_);
lean_dec(v___x_739_);
v___x_741_ = lean_int_add(v___x_736_, v___x_740_);
lean_dec(v___x_740_);
lean_dec(v___x_736_);
v_B_742_ = l_G2Num_PilotF5c_TM_addball(v___x_727_, v___x_741_);
lean_dec(v___x_741_);
v___x_743_ = l_G2Num_PilotF5c_vdot(v_c_688_, v_L1_706_, v___y_701_);
v___x_744_ = lean_int_mul(v_dX1_630_, v___y_699_);
v___x_745_ = lean_int_neg(v___x_744_);
lean_dec(v___x_744_);
v___x_746_ = lean_int_ediv(v___x_745_, v___x_713_);
lean_dec(v___x_745_);
v___x_747_ = lean_int_neg(v___x_746_);
lean_dec(v___x_746_);
v___x_748_ = lean_int_mul(v_nl1X_708_, v___y_700_);
v___x_749_ = lean_int_neg(v___x_748_);
lean_dec(v___x_748_);
v___x_750_ = lean_int_ediv(v___x_749_, v___x_713_);
lean_dec(v___x_749_);
v___x_751_ = lean_int_neg(v___x_750_);
lean_dec(v___x_750_);
v___x_752_ = lean_int_add(v___x_747_, v___x_751_);
lean_dec(v___x_751_);
lean_dec(v___x_747_);
v___x_753_ = lean_int_mul(v_dX1_630_, v___y_700_);
v___x_754_ = lean_int_neg(v___x_753_);
lean_dec(v___x_753_);
v___x_755_ = lean_int_ediv(v___x_754_, v___x_713_);
lean_dec(v___x_754_);
v___x_756_ = lean_int_neg(v___x_755_);
lean_dec(v___x_755_);
v___x_757_ = lean_int_add(v___x_752_, v___x_756_);
lean_dec(v___x_756_);
lean_dec(v___x_752_);
v_Cc_758_ = l_G2Num_PilotF5c_TM_addball(v___x_743_, v___x_757_);
lean_dec(v___x_757_);
v___x_759_ = l_G2Num_PilotF5c_vdot(v_c_688_, v_L1_706_, v___y_702_);
v___x_760_ = lean_int_mul(v_dX1_630_, v___y_698_);
v___x_761_ = lean_int_neg(v___x_760_);
lean_dec(v___x_760_);
v___x_762_ = lean_int_ediv(v___x_761_, v___x_713_);
lean_dec(v___x_761_);
v___x_763_ = lean_int_neg(v___x_762_);
lean_dec(v___x_762_);
v___x_764_ = lean_int_mul(v_nl1X_708_, v___y_703_);
lean_dec(v_nl1X_708_);
v___x_765_ = lean_int_neg(v___x_764_);
lean_dec(v___x_764_);
v___x_766_ = lean_int_ediv(v___x_765_, v___x_713_);
lean_dec(v___x_765_);
v___x_767_ = lean_int_neg(v___x_766_);
lean_dec(v___x_766_);
v___x_768_ = lean_int_add(v___x_763_, v___x_767_);
lean_dec(v___x_767_);
lean_dec(v___x_763_);
v___x_769_ = lean_int_mul(v_dX1_630_, v___y_703_);
v___x_770_ = lean_int_neg(v___x_769_);
lean_dec(v___x_769_);
v___x_771_ = lean_int_ediv(v___x_770_, v___x_713_);
lean_dec(v___x_770_);
v___x_772_ = lean_int_neg(v___x_771_);
lean_dec(v___x_771_);
v___x_773_ = lean_int_add(v___x_768_, v___x_772_);
lean_dec(v___x_772_);
lean_dec(v___x_768_);
v_Dd_774_ = l_G2Num_PilotF5c_TM_addball(v___x_759_, v___x_773_);
lean_dec(v___x_773_);
lean_inc_ref_n(v_c_688_, 2);
v___x_775_ = l_G2Num_PilotF5c_TM_mul(v_c_688_, v_A_726_, v_Dd_774_);
v___x_776_ = l_G2Num_PilotF5c_TM_mul(v_c_688_, v_B_742_, v_Cc_758_);
v___x_777_ = l_G2Num_PilotF5c_TM_sub(v___x_775_, v___x_776_);
v_mn_778_ = l_G2Num_PilotF5c_TM_lower(v_c_688_, v___x_777_);
lean_dec_ref(v_c_688_);
v___x_779_ = lean_obj_once(&l_G2Num_PilotF5d_sgnC5___closed__0, &l_G2Num_PilotF5d_sgnC5___closed__0_once, _init_l_G2Num_PilotF5d_sgnC5___closed__0);
v___x_780_ = lean_int_dec_lt(v___x_779_, v_mn_778_);
lean_dec(v_mn_778_);
if (v___x_780_ == 0)
{
v___y_680_ = v___y_699_;
v___y_681_ = v___y_698_;
v___y_682_ = v___y_700_;
v___y_683_ = v___y_701_;
v___y_684_ = v___y_702_;
v___y_685_ = v___y_703_;
goto v___jp_679_;
}
else
{
if (v___y_704_ == 0)
{
v___y_635_ = v___y_698_;
v___y_636_ = v___y_699_;
v___y_637_ = v___y_700_;
v___y_638_ = v___y_701_;
v___y_639_ = v___y_702_;
v___y_640_ = v___y_703_;
v___y_641_ = v_snd_675_;
goto v___jp_634_;
}
else
{
v___y_680_ = v___y_699_;
v___y_681_ = v___y_698_;
v___y_682_ = v___y_700_;
v___y_683_ = v___y_701_;
v___y_684_ = v___y_702_;
v___y_685_ = v___y_703_;
goto v___jp_679_;
}
}
}
v___jp_781_:
{
uint8_t v___x_788_; 
v___x_788_ = lean_nat_dec_eq(v_mm_633_, v___x_696_);
if (v___x_788_ == 0)
{
lean_del_object(v___x_677_);
lean_del_object(v___x_672_);
lean_del_object(v___x_668_);
lean_del_object(v___x_664_);
lean_del_object(v___x_660_);
lean_del_object(v___x_656_);
v___y_698_ = v_fst_784_;
v___y_699_ = v_fst_785_;
v___y_700_ = v_snd_787_;
v___y_701_ = v_fst_783_;
v___y_702_ = v_fst_782_;
v___y_703_ = v_fst_786_;
v___y_704_ = v___x_788_;
goto v___jp_697_;
}
else
{
lean_object* v___x_789_; lean_object* v_typ_790_; lean_object* v___x_791_; lean_object* v_typ_792_; uint8_t v___x_793_; 
v___x_789_ = lean_array_get_borrowed(v___x_695_, v_data_627_, v_iX_628_);
v_typ_790_ = lean_ctor_get(v___x_789_, 0);
v___x_791_ = lean_array_get_borrowed(v___x_695_, v_data_627_, v_iY_629_);
v_typ_792_ = lean_ctor_get(v___x_791_, 0);
v___x_793_ = lean_nat_dec_eq(v_typ_790_, v_typ_792_);
if (v___x_793_ == 0)
{
lean_del_object(v___x_677_);
lean_del_object(v___x_672_);
lean_del_object(v___x_668_);
lean_del_object(v___x_664_);
lean_del_object(v___x_660_);
lean_del_object(v___x_656_);
v___y_698_ = v_fst_784_;
v___y_699_ = v_fst_785_;
v___y_700_ = v_snd_787_;
v___y_701_ = v_fst_783_;
v___y_702_ = v_fst_782_;
v___y_703_ = v_fst_786_;
v___y_704_ = v___x_793_;
goto v___jp_697_;
}
else
{
lean_object* v___x_794_; uint8_t v___x_795_; 
v___x_794_ = lean_unsigned_to_nat(2u);
v___x_795_ = lean_nat_dec_le(v_typ_790_, v___x_794_);
if (v___x_795_ == 0)
{
lean_del_object(v___x_677_);
lean_del_object(v___x_672_);
lean_del_object(v___x_668_);
lean_del_object(v___x_664_);
lean_del_object(v___x_660_);
lean_del_object(v___x_656_);
v___y_698_ = v_fst_784_;
v___y_699_ = v_fst_785_;
v___y_700_ = v_snd_787_;
v___y_701_ = v_fst_783_;
v___y_702_ = v_fst_782_;
v___y_703_ = v_fst_786_;
v___y_704_ = v___x_795_;
goto v___jp_697_;
}
else
{
lean_object* v___x_797_; 
lean_dec_ref(v_c_688_);
if (v_isShared_678_ == 0)
{
lean_ctor_set(v___x_677_, 0, v_snd_787_);
v___x_797_ = v___x_677_;
goto v_reusejp_796_;
}
else
{
lean_object* v_reuseFailAlloc_814_; 
v_reuseFailAlloc_814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_814_, 0, v_snd_787_);
lean_ctor_set(v_reuseFailAlloc_814_, 1, v_snd_675_);
v___x_797_ = v_reuseFailAlloc_814_;
goto v_reusejp_796_;
}
v_reusejp_796_:
{
lean_object* v___x_799_; 
if (v_isShared_673_ == 0)
{
lean_ctor_set(v___x_672_, 1, v___x_797_);
lean_ctor_set(v___x_672_, 0, v_fst_786_);
v___x_799_ = v___x_672_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_813_; 
v_reuseFailAlloc_813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_813_, 0, v_fst_786_);
lean_ctor_set(v_reuseFailAlloc_813_, 1, v___x_797_);
v___x_799_ = v_reuseFailAlloc_813_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
lean_object* v___x_801_; 
if (v_isShared_669_ == 0)
{
lean_ctor_set(v___x_668_, 1, v___x_799_);
lean_ctor_set(v___x_668_, 0, v_fst_785_);
v___x_801_ = v___x_668_;
goto v_reusejp_800_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v_fst_785_);
lean_ctor_set(v_reuseFailAlloc_812_, 1, v___x_799_);
v___x_801_ = v_reuseFailAlloc_812_;
goto v_reusejp_800_;
}
v_reusejp_800_:
{
lean_object* v___x_803_; 
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 1, v___x_801_);
lean_ctor_set(v___x_664_, 0, v_fst_784_);
v___x_803_ = v___x_664_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_811_; 
v_reuseFailAlloc_811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_811_, 0, v_fst_784_);
lean_ctor_set(v_reuseFailAlloc_811_, 1, v___x_801_);
v___x_803_ = v_reuseFailAlloc_811_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
lean_object* v___x_805_; 
if (v_isShared_661_ == 0)
{
lean_ctor_set(v___x_660_, 1, v___x_803_);
lean_ctor_set(v___x_660_, 0, v_fst_783_);
v___x_805_ = v___x_660_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_810_; 
v_reuseFailAlloc_810_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_810_, 0, v_fst_783_);
lean_ctor_set(v_reuseFailAlloc_810_, 1, v___x_803_);
v___x_805_ = v_reuseFailAlloc_810_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
lean_object* v___x_807_; 
if (v_isShared_657_ == 0)
{
lean_ctor_set(v___x_656_, 1, v___x_805_);
lean_ctor_set(v___x_656_, 0, v_fst_782_);
v___x_807_ = v___x_656_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_809_; 
v_reuseFailAlloc_809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_809_, 0, v_fst_782_);
lean_ctor_set(v_reuseFailAlloc_809_, 1, v___x_805_);
v___x_807_ = v_reuseFailAlloc_809_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
lean_object* v___x_808_; 
v___x_808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_808_, 0, v___x_807_);
return v___x_808_;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_c6Step5___boxed(lean_object* v_e_881_, lean_object* v_data_882_, lean_object* v_iX_883_, lean_object* v_iY_884_, lean_object* v_dX1_885_, lean_object* v_dXE_886_, lean_object* v_stt_887_, lean_object* v_mm_888_){
_start:
{
lean_object* v_res_889_; 
v_res_889_ = l_G2Num_PilotF5d_c6Step5(v_e_881_, v_data_882_, v_iX_883_, v_iY_884_, v_dX1_885_, v_dXE_886_, v_stt_887_, v_mm_888_);
lean_dec(v_mm_888_);
lean_dec(v_dXE_886_);
lean_dec(v_dX1_885_);
lean_dec(v_iY_884_);
lean_dec(v_iX_883_);
lean_dec_ref(v_data_882_);
return v_res_889_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_c65_spec__2(lean_object* v_as_890_, size_t v_i_891_, size_t v_stop_892_){
_start:
{
uint8_t v___x_893_; 
v___x_893_ = lean_usize_dec_eq(v_i_891_, v_stop_892_);
if (v___x_893_ == 0)
{
lean_object* v___x_894_; lean_object* v_snd_895_; lean_object* v_snd_896_; lean_object* v___x_897_; uint8_t v___x_898_; 
v___x_894_ = lean_array_uget_borrowed(v_as_890_, v_i_891_);
v_snd_895_ = lean_ctor_get(v___x_894_, 1);
v_snd_896_ = lean_ctor_get(v_snd_895_, 1);
v___x_897_ = lean_unsigned_to_nat(4u);
v___x_898_ = lean_nat_dec_lt(v___x_897_, v_snd_896_);
if (v___x_898_ == 0)
{
size_t v___x_899_; size_t v___x_900_; 
v___x_899_ = ((size_t)1ULL);
v___x_900_ = lean_usize_add(v_i_891_, v___x_899_);
v_i_891_ = v___x_900_;
goto _start;
}
else
{
return v___x_898_;
}
}
else
{
uint8_t v___x_902_; 
v___x_902_ = 0;
return v___x_902_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_c65_spec__2___boxed(lean_object* v_as_903_, lean_object* v_i_904_, lean_object* v_stop_905_){
_start:
{
size_t v_i_boxed_906_; size_t v_stop_boxed_907_; uint8_t v_res_908_; lean_object* v_r_909_; 
v_i_boxed_906_ = lean_unbox_usize(v_i_904_);
lean_dec(v_i_904_);
v_stop_boxed_907_ = lean_unbox_usize(v_stop_905_);
lean_dec(v_stop_905_);
v_res_908_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_c65_spec__2(v_as_903_, v_i_boxed_906_, v_stop_boxed_907_);
lean_dec_ref(v_as_903_);
v_r_909_ = lean_box(v_res_908_);
return v_r_909_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__0(lean_object* v___x_910_, lean_object* v_data_911_, lean_object* v_fst_912_, lean_object* v_fst_913_, lean_object* v_fst_914_, lean_object* v_snd_915_, lean_object* v_x_916_, lean_object* v_x_917_){
_start:
{
if (lean_obj_tag(v_x_917_) == 0)
{
lean_object* v___x_918_; 
lean_dec_ref(v___x_910_);
v___x_918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_918_, 0, v_x_916_);
return v___x_918_;
}
else
{
lean_object* v_head_919_; lean_object* v_tail_920_; lean_object* v___x_921_; 
v_head_919_ = lean_ctor_get(v_x_917_, 0);
v_tail_920_ = lean_ctor_get(v_x_917_, 1);
lean_inc_ref(v___x_910_);
v___x_921_ = l_G2Num_PilotF5d_c6Step5(v___x_910_, v_data_911_, v_fst_912_, v_fst_913_, v_fst_914_, v_snd_915_, v_x_916_, v_head_919_);
if (lean_obj_tag(v___x_921_) == 0)
{
lean_dec_ref(v___x_910_);
return v___x_921_;
}
else
{
lean_object* v_val_922_; 
v_val_922_ = lean_ctor_get(v___x_921_, 0);
lean_inc(v_val_922_);
lean_dec_ref_known(v___x_921_, 1);
v_x_916_ = v_val_922_;
v_x_917_ = v_tail_920_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__0___boxed(lean_object* v___x_924_, lean_object* v_data_925_, lean_object* v_fst_926_, lean_object* v_fst_927_, lean_object* v_fst_928_, lean_object* v_snd_929_, lean_object* v_x_930_, lean_object* v_x_931_){
_start:
{
lean_object* v_res_932_; 
v_res_932_ = l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__0(v___x_924_, v_data_925_, v_fst_926_, v_fst_927_, v_fst_928_, v_snd_929_, v_x_930_, v_x_931_);
lean_dec(v_x_931_);
lean_dec(v_snd_929_);
lean_dec(v_fst_928_);
lean_dec(v_fst_927_);
lean_dec(v_fst_926_);
lean_dec_ref(v_data_925_);
return v_res_932_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__1___redArg(lean_object* v_f_933_, lean_object* v_data_934_, lean_object* v_av_935_, lean_object* v_amv_936_, lean_object* v_x_937_, lean_object* v_x_938_){
_start:
{
if (lean_obj_tag(v_x_938_) == 0)
{
lean_object* v___x_939_; 
lean_dec(v_amv_936_);
lean_dec(v_av_935_);
lean_dec_ref(v_f_933_);
v___x_939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_939_, 0, v_x_937_);
return v___x_939_;
}
else
{
lean_object* v_head_940_; lean_object* v_snd_941_; lean_object* v_tail_942_; lean_object* v___x_944_; uint8_t v_isShared_945_; uint8_t v_isSharedCheck_1009_; 
v_head_940_ = lean_ctor_get(v_x_938_, 0);
lean_inc(v_head_940_);
v_snd_941_ = lean_ctor_get(v_head_940_, 1);
lean_inc(v_snd_941_);
v_tail_942_ = lean_ctor_get(v_x_938_, 1);
v_isSharedCheck_1009_ = !lean_is_exclusive(v_x_938_);
if (v_isSharedCheck_1009_ == 0)
{
lean_object* v_unused_1010_; 
v_unused_1010_ = lean_ctor_get(v_x_938_, 0);
lean_dec(v_unused_1010_);
v___x_944_ = v_x_938_;
v_isShared_945_ = v_isSharedCheck_1009_;
goto v_resetjp_943_;
}
else
{
lean_inc(v_tail_942_);
lean_dec(v_x_938_);
v___x_944_ = lean_box(0);
v_isShared_945_ = v_isSharedCheck_1009_;
goto v_resetjp_943_;
}
v_resetjp_943_:
{
lean_object* v_fst_946_; lean_object* v___x_948_; uint8_t v_isShared_949_; uint8_t v_isSharedCheck_1007_; 
v_fst_946_ = lean_ctor_get(v_head_940_, 0);
v_isSharedCheck_1007_ = !lean_is_exclusive(v_head_940_);
if (v_isSharedCheck_1007_ == 0)
{
lean_object* v_unused_1008_; 
v_unused_1008_ = lean_ctor_get(v_head_940_, 1);
lean_dec(v_unused_1008_);
v___x_948_ = v_head_940_;
v_isShared_949_ = v_isSharedCheck_1007_;
goto v_resetjp_947_;
}
else
{
lean_inc(v_fst_946_);
lean_dec(v_head_940_);
v___x_948_ = lean_box(0);
v_isShared_949_ = v_isSharedCheck_1007_;
goto v_resetjp_947_;
}
v_resetjp_947_:
{
lean_object* v_fst_950_; lean_object* v_snd_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_1006_; 
v_fst_950_ = lean_ctor_get(v_snd_941_, 0);
v_snd_951_ = lean_ctor_get(v_snd_941_, 1);
v_isSharedCheck_1006_ = !lean_is_exclusive(v_snd_941_);
if (v_isSharedCheck_1006_ == 0)
{
v___x_953_ = v_snd_941_;
v_isShared_954_ = v_isSharedCheck_1006_;
goto v_resetjp_952_;
}
else
{
lean_inc(v_snd_951_);
lean_inc(v_fst_950_);
lean_dec(v_snd_941_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_1006_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
lean_object* v___x_955_; lean_object* v_fst_956_; lean_object* v_snd_957_; lean_object* v___x_959_; uint8_t v_isShared_960_; uint8_t v_isSharedCheck_1005_; 
lean_inc(v_amv_936_);
lean_inc(v_av_935_);
lean_inc_ref(v_f_933_);
v___x_955_ = l_G2Num_PilotF5d_dev5___redArg(v_f_933_, v_data_934_, v_av_935_, v_amv_936_, v_fst_946_);
v_fst_956_ = lean_ctor_get(v___x_955_, 0);
v_snd_957_ = lean_ctor_get(v___x_955_, 1);
v_isSharedCheck_1005_ = !lean_is_exclusive(v___x_955_);
if (v_isSharedCheck_1005_ == 0)
{
v___x_959_ = v___x_955_;
v_isShared_960_ = v_isSharedCheck_1005_;
goto v_resetjp_958_;
}
else
{
lean_inc(v_snd_957_);
lean_inc(v_fst_956_);
lean_dec(v___x_955_);
v___x_959_ = lean_box(0);
v_isShared_960_ = v_isSharedCheck_1005_;
goto v_resetjp_958_;
}
v_resetjp_958_:
{
lean_object* v___x_961_; lean_object* v_fst_962_; lean_object* v_snd_963_; lean_object* v___x_965_; uint8_t v_isShared_966_; uint8_t v_isSharedCheck_1004_; 
lean_inc(v_amv_936_);
lean_inc(v_av_935_);
lean_inc_ref(v_f_933_);
v___x_961_ = l_G2Num_PilotF5d_dev5___redArg(v_f_933_, v_data_934_, v_av_935_, v_amv_936_, v_fst_950_);
v_fst_962_ = lean_ctor_get(v___x_961_, 0);
v_snd_963_ = lean_ctor_get(v___x_961_, 1);
v_isSharedCheck_1004_ = !lean_is_exclusive(v___x_961_);
if (v_isSharedCheck_1004_ == 0)
{
v___x_965_ = v___x_961_;
v_isShared_966_ = v_isSharedCheck_1004_;
goto v_resetjp_964_;
}
else
{
lean_inc(v_snd_963_);
lean_inc(v_fst_962_);
lean_dec(v___x_961_);
v___x_965_ = lean_box(0);
v_isShared_966_ = v_isSharedCheck_1004_;
goto v_resetjp_964_;
}
v_resetjp_964_:
{
lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v_p_969_; lean_object* v_L1_970_; lean_object* v_LE_971_; lean_object* v_c_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_976_; 
v___x_967_ = l_G2Num_PilotF5c_instInhabitedCData_default;
v___x_968_ = lean_array_get_borrowed(v___x_967_, v_data_934_, v_fst_950_);
v_p_969_ = lean_ctor_get(v_f_933_, 0);
v_L1_970_ = lean_ctor_get(v___x_968_, 11);
v_LE_971_ = lean_ctor_get(v___x_968_, 12);
v_c_972_ = lean_ctor_get(v_p_969_, 1);
lean_inc_ref(v_L1_970_);
v___x_973_ = l_G2Num_PilotF5c_vnorm(v_c_972_, v_L1_970_);
lean_inc_ref(v_LE_971_);
v___x_974_ = l_G2Num_PilotF5c_vnorm(v_c_972_, v_LE_971_);
if (v_isShared_966_ == 0)
{
lean_ctor_set(v___x_965_, 1, v_x_937_);
lean_ctor_set(v___x_965_, 0, v_snd_963_);
v___x_976_ = v___x_965_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v_snd_963_);
lean_ctor_set(v_reuseFailAlloc_1003_, 1, v_x_937_);
v___x_976_ = v_reuseFailAlloc_1003_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
lean_object* v___x_978_; 
if (v_isShared_960_ == 0)
{
lean_ctor_set(v___x_959_, 1, v___x_976_);
lean_ctor_set(v___x_959_, 0, v_fst_962_);
v___x_978_ = v___x_959_;
goto v_reusejp_977_;
}
else
{
lean_object* v_reuseFailAlloc_1002_; 
v_reuseFailAlloc_1002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1002_, 0, v_fst_962_);
lean_ctor_set(v_reuseFailAlloc_1002_, 1, v___x_976_);
v___x_978_ = v_reuseFailAlloc_1002_;
goto v_reusejp_977_;
}
v_reusejp_977_:
{
lean_object* v___x_980_; 
if (v_isShared_954_ == 0)
{
lean_ctor_set(v___x_953_, 1, v___x_978_);
lean_ctor_set(v___x_953_, 0, v___x_974_);
v___x_980_ = v___x_953_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_1001_; 
v_reuseFailAlloc_1001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1001_, 0, v___x_974_);
lean_ctor_set(v_reuseFailAlloc_1001_, 1, v___x_978_);
v___x_980_ = v_reuseFailAlloc_1001_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
lean_object* v___x_982_; 
if (v_isShared_949_ == 0)
{
lean_ctor_set(v___x_948_, 1, v___x_980_);
lean_ctor_set(v___x_948_, 0, v___x_973_);
v___x_982_ = v___x_948_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_1000_; 
v_reuseFailAlloc_1000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1000_, 0, v___x_973_);
lean_ctor_set(v_reuseFailAlloc_1000_, 1, v___x_980_);
v___x_982_ = v_reuseFailAlloc_1000_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
lean_object* v___x_984_; 
lean_inc_ref(v_LE_971_);
if (v_isShared_945_ == 0)
{
lean_ctor_set_tag(v___x_944_, 0);
lean_ctor_set(v___x_944_, 1, v___x_982_);
lean_ctor_set(v___x_944_, 0, v_LE_971_);
v___x_984_ = v___x_944_;
goto v_reusejp_983_;
}
else
{
lean_object* v_reuseFailAlloc_999_; 
v_reuseFailAlloc_999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_999_, 0, v_LE_971_);
lean_ctor_set(v_reuseFailAlloc_999_, 1, v___x_982_);
v___x_984_ = v_reuseFailAlloc_999_;
goto v_reusejp_983_;
}
v_reusejp_983_:
{
lean_object* v_st0_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; 
lean_inc_ref(v_L1_970_);
v_st0_985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_st0_985_, 0, v_L1_970_);
lean_ctor_set(v_st0_985_, 1, v___x_984_);
v___x_986_ = lean_unsigned_to_nat(1u);
v___x_987_ = lean_box(0);
lean_inc(v_snd_951_);
v___x_988_ = l_List_range_x27TR_go(v___x_986_, v_snd_951_, v_snd_951_, v___x_987_);
lean_inc_ref(v_p_969_);
v___x_989_ = l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__0(v_p_969_, v_data_934_, v_fst_946_, v_fst_950_, v_fst_956_, v_snd_957_, v_st0_985_, v___x_988_);
lean_dec(v___x_988_);
lean_dec(v_snd_957_);
lean_dec(v_fst_956_);
lean_dec(v_fst_950_);
lean_dec(v_fst_946_);
if (lean_obj_tag(v___x_989_) == 0)
{
lean_object* v___x_990_; 
lean_dec(v_tail_942_);
lean_dec(v_amv_936_);
lean_dec(v_av_935_);
lean_dec_ref(v_f_933_);
v___x_990_ = lean_box(0);
return v___x_990_;
}
else
{
lean_object* v_val_991_; lean_object* v_snd_992_; lean_object* v_snd_993_; lean_object* v_snd_994_; lean_object* v_snd_995_; lean_object* v_snd_996_; lean_object* v_snd_997_; 
v_val_991_ = lean_ctor_get(v___x_989_, 0);
lean_inc(v_val_991_);
lean_dec_ref_known(v___x_989_, 1);
v_snd_992_ = lean_ctor_get(v_val_991_, 1);
lean_inc(v_snd_992_);
lean_dec(v_val_991_);
v_snd_993_ = lean_ctor_get(v_snd_992_, 1);
lean_inc(v_snd_993_);
lean_dec(v_snd_992_);
v_snd_994_ = lean_ctor_get(v_snd_993_, 1);
lean_inc(v_snd_994_);
lean_dec(v_snd_993_);
v_snd_995_ = lean_ctor_get(v_snd_994_, 1);
lean_inc(v_snd_995_);
lean_dec(v_snd_994_);
v_snd_996_ = lean_ctor_get(v_snd_995_, 1);
lean_inc(v_snd_996_);
lean_dec(v_snd_995_);
v_snd_997_ = lean_ctor_get(v_snd_996_, 1);
lean_inc(v_snd_997_);
lean_dec(v_snd_996_);
v_x_937_ = v_snd_997_;
v_x_938_ = v_tail_942_;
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
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__1___redArg___boxed(lean_object* v_f_1011_, lean_object* v_data_1012_, lean_object* v_av_1013_, lean_object* v_amv_1014_, lean_object* v_x_1015_, lean_object* v_x_1016_){
_start:
{
lean_object* v_res_1017_; 
v_res_1017_ = l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__1___redArg(v_f_1011_, v_data_1012_, v_av_1013_, v_amv_1014_, v_x_1015_, v_x_1016_);
lean_dec_ref(v_data_1012_);
return v_res_1017_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_c65(lean_object* v_f_1018_, lean_object* v_data_1019_, lean_object* v_etav_1020_, lean_object* v_av_1021_, lean_object* v_amv_1022_, lean_object* v_need_1023_){
_start:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; uint8_t v___x_1040_; 
v___x_1024_ = lean_array_get_size(v_need_1023_);
v___x_1025_ = lean_unsigned_to_nat(0u);
v___x_1040_ = lean_nat_dec_eq(v___x_1024_, v___x_1025_);
if (v___x_1040_ == 0)
{
uint8_t v___x_1041_; 
v___x_1041_ = lean_nat_dec_lt(v___x_1025_, v___x_1024_);
if (v___x_1041_ == 0)
{
goto v___jp_1026_;
}
else
{
if (v___x_1041_ == 0)
{
goto v___jp_1026_;
}
else
{
size_t v___x_1042_; size_t v___x_1043_; uint8_t v___x_1044_; 
v___x_1042_ = ((size_t)0ULL);
v___x_1043_ = lean_usize_of_nat(v___x_1024_);
v___x_1044_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00G2Num_PilotF5d_c65_spec__2(v_need_1023_, v___x_1042_, v___x_1043_);
if (v___x_1044_ == 0)
{
goto v___jp_1026_;
}
else
{
lean_object* v___x_1045_; lean_object* v___x_1046_; 
lean_dec_ref(v_need_1023_);
lean_dec(v_amv_1022_);
lean_dec(v_av_1021_);
lean_dec_ref(v_f_1018_);
v___x_1045_ = lean_box(v___x_1040_);
v___x_1046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1046_, 0, v___x_1045_);
return v___x_1046_;
}
}
}
}
else
{
lean_object* v___x_1047_; lean_object* v___x_1048_; 
lean_dec_ref(v_need_1023_);
lean_dec(v_amv_1022_);
lean_dec(v_av_1021_);
lean_dec_ref(v_f_1018_);
v___x_1047_ = lean_box(v___x_1040_);
v___x_1048_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1048_, 0, v___x_1047_);
return v___x_1048_;
}
v___jp_1026_:
{
lean_object* v___x_1027_; lean_object* v_total_1028_; 
v___x_1027_ = lean_array_to_list(v_need_1023_);
v_total_1028_ = l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__1___redArg(v_f_1018_, v_data_1019_, v_av_1021_, v_amv_1022_, v___x_1025_, v___x_1027_);
if (lean_obj_tag(v_total_1028_) == 0)
{
lean_object* v___x_1029_; 
v___x_1029_ = lean_box(0);
return v___x_1029_;
}
else
{
lean_object* v_val_1030_; lean_object* v___x_1032_; uint8_t v_isShared_1033_; uint8_t v_isSharedCheck_1039_; 
v_val_1030_ = lean_ctor_get(v_total_1028_, 0);
v_isSharedCheck_1039_ = !lean_is_exclusive(v_total_1028_);
if (v_isSharedCheck_1039_ == 0)
{
v___x_1032_ = v_total_1028_;
v_isShared_1033_ = v_isSharedCheck_1039_;
goto v_resetjp_1031_;
}
else
{
lean_inc(v_val_1030_);
lean_dec(v_total_1028_);
v___x_1032_ = lean_box(0);
v_isShared_1033_ = v_isSharedCheck_1039_;
goto v_resetjp_1031_;
}
v_resetjp_1031_:
{
uint8_t v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1037_; 
v___x_1034_ = lean_nat_dec_eq(v_val_1030_, v___x_1025_);
lean_dec(v_val_1030_);
v___x_1035_ = lean_box(v___x_1034_);
if (v_isShared_1033_ == 0)
{
lean_ctor_set(v___x_1032_, 0, v___x_1035_);
v___x_1037_ = v___x_1032_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1038_; 
v_reuseFailAlloc_1038_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1038_, 0, v___x_1035_);
v___x_1037_ = v_reuseFailAlloc_1038_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
return v___x_1037_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_c65___boxed(lean_object* v_f_1049_, lean_object* v_data_1050_, lean_object* v_etav_1051_, lean_object* v_av_1052_, lean_object* v_amv_1053_, lean_object* v_need_1054_){
_start:
{
lean_object* v_res_1055_; 
v_res_1055_ = l_G2Num_PilotF5d_c65(v_f_1049_, v_data_1050_, v_etav_1051_, v_av_1052_, v_amv_1053_, v_need_1054_);
lean_dec(v_etav_1051_);
lean_dec_ref(v_data_1050_);
return v_res_1055_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__1(lean_object* v_f_1056_, lean_object* v_data_1057_, lean_object* v_etav_1058_, lean_object* v_av_1059_, lean_object* v_amv_1060_, lean_object* v_x_1061_, lean_object* v_x_1062_){
_start:
{
lean_object* v___x_1063_; 
v___x_1063_ = l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__1___redArg(v_f_1056_, v_data_1057_, v_av_1059_, v_amv_1060_, v_x_1061_, v_x_1062_);
return v___x_1063_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__1___boxed(lean_object* v_f_1064_, lean_object* v_data_1065_, lean_object* v_etav_1066_, lean_object* v_av_1067_, lean_object* v_amv_1068_, lean_object* v_x_1069_, lean_object* v_x_1070_){
_start:
{
lean_object* v_res_1071_; 
v_res_1071_ = l_List_foldlM___at___00G2Num_PilotF5d_c65_spec__1(v_f_1064_, v_data_1065_, v_etav_1066_, v_av_1067_, v_amv_1068_, v_x_1069_, v_x_1070_);
lean_dec(v_etav_1066_);
lean_dec_ref(v_data_1065_);
return v_res_1071_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_negc5_spec__0(lean_object* v_s_1072_, lean_object* v_c_1073_, size_t v_sz_1074_, size_t v_i_1075_, lean_object* v_bs_1076_){
_start:
{
uint8_t v___x_1077_; 
v___x_1077_ = lean_usize_dec_lt(v_i_1075_, v_sz_1074_);
if (v___x_1077_ == 0)
{
return v_bs_1076_;
}
else
{
lean_object* v_fst_1078_; lean_object* v_v_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v_bs_x27_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; size_t v___x_1085_; size_t v___x_1086_; lean_object* v___x_1087_; 
v_fst_1078_ = lean_ctor_get(v_s_1072_, 0);
v_v_1079_ = lean_array_uget(v_bs_1076_, v_i_1075_);
v___x_1080_ = l_G2Num_PilotF5c_instInhabitedVT_default;
v___x_1081_ = lean_unsigned_to_nat(0u);
v_bs_x27_1082_ = lean_array_uset(v_bs_1076_, v_i_1075_, v___x_1081_);
v___x_1083_ = lean_array_get_borrowed(v___x_1080_, v_fst_1078_, v_v_1079_);
lean_dec(v_v_1079_);
lean_inc(v___x_1083_);
v___x_1084_ = l_G2Num_PilotF5c_vnorm(v_c_1073_, v___x_1083_);
v___x_1085_ = ((size_t)1ULL);
v___x_1086_ = lean_usize_add(v_i_1075_, v___x_1085_);
v___x_1087_ = lean_array_uset(v_bs_x27_1082_, v_i_1075_, v___x_1084_);
v_i_1075_ = v___x_1086_;
v_bs_1076_ = v___x_1087_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_negc5_spec__0___boxed(lean_object* v_s_1089_, lean_object* v_c_1090_, lean_object* v_sz_1091_, lean_object* v_i_1092_, lean_object* v_bs_1093_){
_start:
{
size_t v_sz_boxed_1094_; size_t v_i_boxed_1095_; lean_object* v_res_1096_; 
v_sz_boxed_1094_ = lean_unbox_usize(v_sz_1091_);
lean_dec(v_sz_1091_);
v_i_boxed_1095_ = lean_unbox_usize(v_i_1092_);
lean_dec(v_i_1092_);
v_res_1096_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_negc5_spec__0(v_s_1089_, v_c_1090_, v_sz_boxed_1094_, v_i_boxed_1095_, v_bs_1093_);
lean_dec_ref(v_c_1090_);
lean_dec_ref(v_s_1089_);
return v_res_1096_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1___lam__0(lean_object* v_s_1097_, lean_object* v___x_1098_, lean_object* v_iL_1099_, lean_object* v___x_1100_, lean_object* v_head_1101_, lean_object* v_c_1102_, lean_object* v_e_1103_, lean_object* v_k_1104_){
_start:
{
lean_object* v_snd_1105_; lean_object* v_snd_1106_; lean_object* v_fst_1107_; lean_object* v_snd_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
v_snd_1105_ = lean_ctor_get(v_s_1097_, 1);
v_snd_1106_ = lean_ctor_get(v_snd_1105_, 1);
v_fst_1107_ = lean_ctor_get(v_s_1097_, 0);
v_snd_1108_ = lean_ctor_get(v_snd_1106_, 1);
v___x_1109_ = lean_array_get_borrowed(v___x_1098_, v_fst_1107_, v_iL_1099_);
v___x_1110_ = lean_array_get_borrowed(v___x_1100_, v_snd_1108_, v_head_1101_);
v___x_1111_ = lean_array_get_borrowed(v___x_1098_, v___x_1110_, v_k_1104_);
lean_inc(v___x_1111_);
lean_inc(v___x_1109_);
v___x_1112_ = l_G2Num_PilotF5c_vdot(v_c_1102_, v___x_1109_, v___x_1111_);
v___x_1113_ = l_G2Num_PilotF5c_TM_addball(v___x_1112_, v_e_1103_);
return v___x_1113_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1___lam__0___boxed(lean_object* v_s_1114_, lean_object* v___x_1115_, lean_object* v_iL_1116_, lean_object* v___x_1117_, lean_object* v_head_1118_, lean_object* v_c_1119_, lean_object* v_e_1120_, lean_object* v_k_1121_){
_start:
{
lean_object* v_res_1122_; 
v_res_1122_ = l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1___lam__0(v_s_1114_, v___x_1115_, v_iL_1116_, v___x_1117_, v_head_1118_, v_c_1119_, v_e_1120_, v_k_1121_);
lean_dec(v_k_1121_);
lean_dec(v_e_1120_);
lean_dec_ref(v_c_1119_);
lean_dec(v_head_1118_);
lean_dec_ref(v___x_1117_);
lean_dec(v_iL_1116_);
lean_dec_ref(v___x_1115_);
lean_dec_ref(v_s_1114_);
return v_res_1122_;
}
}
static lean_object* _init_l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1123_; 
v___x_1123_ = l_Array_instInhabited___redArg();
return v___x_1123_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1(lean_object* v_f_1124_, lean_object* v_nl_1125_, lean_object* v_iL_1126_, lean_object* v___x_1127_, lean_object* v_s_1128_, lean_object* v_c_1129_, lean_object* v_x_1130_, lean_object* v_x_1131_){
_start:
{
if (lean_obj_tag(v_x_1131_) == 0)
{
lean_dec_ref(v_c_1129_);
return v_x_1130_;
}
else
{
lean_object* v_head_1132_; lean_object* v_tail_1133_; lean_object* v_dy_1134_; lean_object* v_ed_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___y_1142_; lean_object* v___y_1143_; lean_object* v___y_1144_; lean_object* v___y_1145_; lean_object* v___x_1182_; lean_object* v___y_1184_; uint8_t v___x_1194_; 
v_head_1132_ = lean_ctor_get(v_x_1131_, 0);
v_tail_1133_ = lean_ctor_get(v_x_1131_, 1);
v_dy_1134_ = lean_ctor_get(v_f_1124_, 8);
v_ed_1135_ = lean_ctor_get(v_f_1124_, 12);
v___x_1136_ = l_Int_instInhabited;
v___x_1137_ = l_G2Num_PilotF5c_instInhabitedVT_default;
v___x_1138_ = lean_obj_once(&l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1___closed__0, &l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1___closed__0_once, _init_l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1___closed__0);
v___x_1139_ = lean_unsigned_to_nat(2u);
v___x_1140_ = lean_unsigned_to_nat(1u);
v___x_1182_ = lean_unsigned_to_nat(7u);
v___x_1194_ = lean_nat_dec_eq(v_iL_1126_, v___x_1182_);
if (v___x_1194_ == 0)
{
lean_object* v___x_1195_; 
v___x_1195_ = lean_obj_once(&l_G2Num_PilotF5d_sgnC5___closed__0, &l_G2Num_PilotF5d_sgnC5___closed__0_once, _init_l_G2Num_PilotF5d_sgnC5___closed__0);
v___y_1184_ = v___x_1195_;
goto v___jp_1183_;
}
else
{
v___y_1184_ = v_ed_1135_;
goto v___jp_1183_;
}
v___jp_1141_:
{
lean_object* v_lhi0_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v_dR_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v_e_1166_; lean_object* v___x_1167_; lean_object* v_vS_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v_cv_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; uint8_t v___x_1178_; 
v_lhi0_1146_ = lean_ctor_get(v___x_1127_, 21);
v___x_1147_ = lean_int_add(v_dy_1134_, v___y_1145_);
v___x_1148_ = lean_array_get_borrowed(v___x_1136_, v_nl_1125_, v_head_1132_);
v___x_1149_ = lean_int_mul(v___x_1147_, v___x_1148_);
lean_dec(v___x_1147_);
v___x_1150_ = lean_int_neg(v___x_1149_);
lean_dec(v___x_1149_);
v___x_1151_ = lean_int_ediv(v___x_1150_, v___y_1142_);
lean_dec(v___x_1150_);
v_dR_1152_ = lean_int_neg(v___x_1151_);
lean_dec(v___x_1151_);
v___x_1153_ = lean_int_add(v___x_1148_, v_dR_1152_);
v___x_1154_ = lean_int_mul(v___y_1144_, v___x_1153_);
lean_dec(v___x_1153_);
lean_dec(v___y_1144_);
v___x_1155_ = lean_int_neg(v___x_1154_);
lean_dec(v___x_1154_);
v___x_1156_ = lean_int_ediv(v___x_1155_, v___y_1142_);
lean_dec(v___x_1155_);
v___x_1157_ = lean_int_neg(v___x_1156_);
lean_dec(v___x_1156_);
v___x_1158_ = lean_int_mul(v___y_1143_, v_dR_1152_);
lean_dec(v_dR_1152_);
v___x_1159_ = lean_int_neg(v___x_1158_);
lean_dec(v___x_1158_);
v___x_1160_ = lean_int_ediv(v___x_1159_, v___y_1142_);
lean_dec(v___x_1159_);
v___x_1161_ = lean_int_neg(v___x_1160_);
lean_dec(v___x_1160_);
v___x_1162_ = lean_int_add(v___x_1157_, v___x_1161_);
lean_dec(v___x_1161_);
lean_dec(v___x_1157_);
v___x_1163_ = lean_int_mul(v_lhi0_1146_, v___x_1162_);
lean_dec(v___x_1162_);
v___x_1164_ = lean_int_neg(v___x_1163_);
lean_dec(v___x_1163_);
v___x_1165_ = lean_int_ediv(v___x_1164_, v___y_1142_);
lean_dec(v___x_1164_);
v_e_1166_ = lean_int_neg(v___x_1165_);
lean_dec(v___x_1165_);
v___x_1167_ = lean_unsigned_to_nat(0u);
v_vS_1168_ = l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1___lam__0(v_s_1128_, v___x_1137_, v_iL_1126_, v___x_1138_, v_head_1132_, v_c_1129_, v_e_1166_, v___x_1167_);
v___x_1169_ = lean_unsigned_to_nat(3u);
v___x_1170_ = l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1___lam__0(v_s_1128_, v___x_1137_, v_iL_1126_, v___x_1138_, v_head_1132_, v_c_1129_, v_e_1166_, v___x_1169_);
lean_inc_ref_n(v_c_1129_, 2);
v___x_1171_ = l_G2Num_PilotF5c_TM_mul(v_c_1129_, v___x_1170_, v_vS_1168_);
v___x_1172_ = l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1___lam__0(v_s_1128_, v___x_1137_, v_iL_1126_, v___x_1138_, v_head_1132_, v_c_1129_, v_e_1166_, v___x_1140_);
v___x_1173_ = l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1___lam__0(v_s_1128_, v___x_1137_, v_iL_1126_, v___x_1138_, v_head_1132_, v_c_1129_, v_e_1166_, v___x_1139_);
lean_dec(v_e_1166_);
v___x_1174_ = l_G2Num_PilotF5c_TM_mul(v_c_1129_, v___x_1172_, v___x_1173_);
v_cv_1175_ = l_G2Num_PilotF5c_TM_sub(v___x_1171_, v___x_1174_);
v___x_1176_ = lean_obj_once(&l_G2Num_PilotF5d_sgnC5___closed__0, &l_G2Num_PilotF5d_sgnC5___closed__0_once, _init_l_G2Num_PilotF5d_sgnC5___closed__0);
v___x_1177_ = l_G2Num_PilotF5c_TM_lower(v_c_1129_, v_cv_1175_);
v___x_1178_ = lean_int_dec_lt(v___x_1176_, v___x_1177_);
lean_dec(v___x_1177_);
if (v___x_1178_ == 0)
{
lean_object* v___x_1179_; 
v___x_1179_ = lean_nat_add(v_x_1130_, v___x_1140_);
lean_dec(v_x_1130_);
v_x_1130_ = v___x_1179_;
v_x_1131_ = v_tail_1133_;
goto _start;
}
else
{
v_x_1131_ = v_tail_1133_;
goto _start;
}
}
v___jp_1183_:
{
lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v_dL_1191_; uint8_t v___x_1192_; 
v___x_1185_ = lean_int_add(v_dy_1134_, v___y_1184_);
v___x_1186_ = lean_array_get_borrowed(v___x_1136_, v_nl_1125_, v_iL_1126_);
v___x_1187_ = lean_int_mul(v___x_1185_, v___x_1186_);
lean_dec(v___x_1185_);
v___x_1188_ = lean_int_neg(v___x_1187_);
lean_dec(v___x_1187_);
v___x_1189_ = l_G2Num_PilotF5c_SQ;
v___x_1190_ = lean_int_ediv(v___x_1188_, v___x_1189_);
lean_dec(v___x_1188_);
v_dL_1191_ = lean_int_neg(v___x_1190_);
lean_dec(v___x_1190_);
v___x_1192_ = lean_nat_dec_eq(v_head_1132_, v___x_1182_);
if (v___x_1192_ == 0)
{
lean_object* v___x_1193_; 
v___x_1193_ = lean_obj_once(&l_G2Num_PilotF5d_sgnC5___closed__0, &l_G2Num_PilotF5d_sgnC5___closed__0_once, _init_l_G2Num_PilotF5d_sgnC5___closed__0);
v___y_1142_ = v___x_1189_;
v___y_1143_ = v___x_1186_;
v___y_1144_ = v_dL_1191_;
v___y_1145_ = v___x_1193_;
goto v___jp_1141_;
}
else
{
v___y_1142_ = v___x_1189_;
v___y_1143_ = v___x_1186_;
v___y_1144_ = v_dL_1191_;
v___y_1145_ = v_ed_1135_;
goto v___jp_1141_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1___boxed(lean_object* v_f_1196_, lean_object* v_nl_1197_, lean_object* v_iL_1198_, lean_object* v___x_1199_, lean_object* v_s_1200_, lean_object* v_c_1201_, lean_object* v_x_1202_, lean_object* v_x_1203_){
_start:
{
lean_object* v_res_1204_; 
v_res_1204_ = l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1(v_f_1196_, v_nl_1197_, v_iL_1198_, v___x_1199_, v_s_1200_, v_c_1201_, v_x_1202_, v_x_1203_);
lean_dec(v_x_1203_);
lean_dec_ref(v_s_1200_);
lean_dec_ref(v___x_1199_);
lean_dec(v_iL_1198_);
lean_dec_ref(v_nl_1197_);
lean_dec_ref(v_f_1196_);
return v_res_1204_;
}
}
static lean_object* _init_l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__2___closed__0(void){
_start:
{
lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; 
v___x_1205_ = lean_box(0);
v___x_1206_ = lean_unsigned_to_nat(8u);
v___x_1207_ = lean_unsigned_to_nat(1u);
v___x_1208_ = l_List_range_x27TR_go(v___x_1207_, v___x_1206_, v___x_1206_, v___x_1205_);
return v___x_1208_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__2(lean_object* v_f_1209_, lean_object* v_nl_1210_, lean_object* v___x_1211_, lean_object* v_s_1212_, lean_object* v_c_1213_, lean_object* v_x_1214_, lean_object* v_x_1215_){
_start:
{
if (lean_obj_tag(v_x_1215_) == 0)
{
lean_dec_ref(v_c_1213_);
return v_x_1214_;
}
else
{
lean_object* v_head_1216_; lean_object* v_tail_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; 
v_head_1216_ = lean_ctor_get(v_x_1215_, 0);
v_tail_1217_ = lean_ctor_get(v_x_1215_, 1);
v___x_1218_ = lean_obj_once(&l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__2___closed__0, &l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__2___closed__0_once, _init_l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__2___closed__0);
lean_inc_ref(v_c_1213_);
v___x_1219_ = l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__1(v_f_1209_, v_nl_1210_, v_head_1216_, v___x_1211_, v_s_1212_, v_c_1213_, v_x_1214_, v___x_1218_);
v_x_1214_ = v___x_1219_;
v_x_1215_ = v_tail_1217_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__2___boxed(lean_object* v_f_1221_, lean_object* v_nl_1222_, lean_object* v___x_1223_, lean_object* v_s_1224_, lean_object* v_c_1225_, lean_object* v_x_1226_, lean_object* v_x_1227_){
_start:
{
lean_object* v_res_1228_; 
v_res_1228_ = l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__2(v_f_1221_, v_nl_1222_, v___x_1223_, v_s_1224_, v_c_1225_, v_x_1226_, v_x_1227_);
lean_dec(v_x_1227_);
lean_dec_ref(v_s_1224_);
lean_dec_ref(v___x_1223_);
lean_dec_ref(v_nl_1222_);
lean_dec_ref(v_f_1221_);
return v_res_1228_;
}
}
static lean_object* _init_l_G2Num_PilotF5d_negc5___closed__0(void){
_start:
{
lean_object* v___x_1229_; lean_object* v___x_1230_; 
v___x_1229_ = lean_unsigned_to_nat(8u);
v___x_1230_ = l_Array_range(v___x_1229_);
return v___x_1230_;
}
}
static size_t _init_l_G2Num_PilotF5d_negc5___closed__1(void){
_start:
{
lean_object* v___x_1231_; size_t v_sz_1232_; 
v___x_1231_ = lean_obj_once(&l_G2Num_PilotF5d_negc5___closed__0, &l_G2Num_PilotF5d_negc5___closed__0_once, _init_l_G2Num_PilotF5d_negc5___closed__0);
v_sz_1232_ = lean_array_size(v___x_1231_);
return v_sz_1232_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_negc5(lean_object* v_f_1233_){
_start:
{
lean_object* v_p_1234_; lean_object* v_s_1235_; lean_object* v_c_1236_; lean_object* v___x_1237_; size_t v_sz_1238_; size_t v___x_1239_; lean_object* v_nl_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; 
v_p_1234_ = lean_ctor_get(v_f_1233_, 0);
lean_inc_ref(v_p_1234_);
v_s_1235_ = lean_ctor_get(v_f_1233_, 1);
lean_inc_ref(v_s_1235_);
v_c_1236_ = lean_ctor_get(v_p_1234_, 1);
lean_inc_ref(v_c_1236_);
v___x_1237_ = lean_obj_once(&l_G2Num_PilotF5d_negc5___closed__0, &l_G2Num_PilotF5d_negc5___closed__0_once, _init_l_G2Num_PilotF5d_negc5___closed__0);
v_sz_1238_ = lean_usize_once(&l_G2Num_PilotF5d_negc5___closed__1, &l_G2Num_PilotF5d_negc5___closed__1_once, _init_l_G2Num_PilotF5d_negc5___closed__1);
v___x_1239_ = ((size_t)0ULL);
v_nl_1240_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_PilotF5d_negc5_spec__0(v_s_1235_, v_c_1236_, v_sz_1238_, v___x_1239_, v___x_1237_);
v___x_1241_ = lean_unsigned_to_nat(0u);
v___x_1242_ = lean_obj_once(&l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__2___closed__0, &l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__2___closed__0_once, _init_l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__2___closed__0);
v___x_1243_ = l_List_foldl___at___00G2Num_PilotF5d_negc5_spec__2(v_f_1233_, v_nl_1240_, v_p_1234_, v_s_1235_, v_c_1236_, v___x_1241_, v___x_1242_);
lean_dec_ref(v_s_1235_);
lean_dec_ref(v_p_1234_);
lean_dec_ref(v_nl_1240_);
lean_dec_ref(v_f_1233_);
return v___x_1243_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_par5(lean_object* v_e_1244_){
_start:
{
lean_object* v_p_1245_; lean_object* v_p_1246_; lean_object* v_p_1247_; lean_object* v_p_1248_; lean_object* v_p_1249_; lean_object* v_st_1250_; lean_object* v_c_1251_; lean_object* v_flip_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; 
v_p_1245_ = lean_ctor_get(v_e_1244_, 0);
lean_inc_ref(v_p_1245_);
v_p_1246_ = lean_ctor_get(v_p_1245_, 0);
v_p_1247_ = lean_ctor_get(v_p_1246_, 0);
v_p_1248_ = lean_ctor_get(v_p_1247_, 0);
v_p_1249_ = lean_ctor_get(v_p_1248_, 0);
v_st_1250_ = lean_ctor_get(v_p_1249_, 3);
v_c_1251_ = lean_ctor_get(v_e_1244_, 1);
lean_inc_ref(v_c_1251_);
lean_dec_ref(v_e_1244_);
v_flip_1252_ = lean_ctor_get(v_st_1250_, 3);
lean_inc_ref(v_flip_1252_);
v___x_1253_ = lean_unsigned_to_nat(2u);
v___x_1254_ = l_G2Num_PilotF5d_vlnF(v_p_1245_, v___x_1253_);
lean_inc_ref(v___x_1254_);
v___x_1255_ = l_G2Num_PilotF5c_VT_perm(v___x_1254_, v_flip_1252_);
v___x_1256_ = l_G2Num_PilotF5c_vdot(v_c_1251_, v___x_1254_, v___x_1255_);
v___x_1257_ = l_G2Num_PilotF5c_TM_upper(v_c_1251_, v___x_1256_);
lean_dec_ref(v_c_1251_);
return v___x_1257_;
}
}
static lean_object* _init_l_G2Num_PilotF5d_parityOk5___closed__0(void){
_start:
{
lean_object* v___x_1258_; lean_object* v___x_1259_; 
v___x_1258_ = lean_unsigned_to_nat(2u);
v___x_1259_ = lean_nat_to_int(v___x_1258_);
return v___x_1259_;
}
}
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_parityOk5(lean_object* v_e_1260_){
_start:
{
lean_object* v_p_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; uint8_t v___x_1274_; 
v_p_1261_ = lean_ctor_get(v_e_1260_, 0);
lean_inc_ref(v_p_1261_);
v___x_1262_ = l_G2Num_PilotF5d_par5(v_e_1260_);
v___x_1263_ = l_G2Num_PilotF5c_SQ;
v___x_1264_ = lean_unsigned_to_nat(2u);
v___x_1265_ = lean_obj_once(&l_G2Num_PilotF5d_parityOk5___closed__0, &l_G2Num_PilotF5d_parityOk5___closed__0_once, _init_l_G2Num_PilotF5d_parityOk5___closed__0);
v___x_1266_ = l_G2Num_PilotF5d_sq2C5;
v___x_1267_ = l_G2Num_PilotF5d_thetaF(v_p_1261_, v___x_1264_);
v___x_1268_ = lean_int_mul(v___x_1266_, v___x_1267_);
lean_dec(v___x_1267_);
v___x_1269_ = lean_int_neg(v___x_1268_);
lean_dec(v___x_1268_);
v___x_1270_ = lean_int_ediv(v___x_1269_, v___x_1263_);
lean_dec(v___x_1269_);
v___x_1271_ = lean_int_neg(v___x_1270_);
lean_dec(v___x_1270_);
v___x_1272_ = lean_int_mul(v___x_1265_, v___x_1271_);
lean_dec(v___x_1271_);
v___x_1273_ = lean_int_sub(v___x_1263_, v___x_1272_);
lean_dec(v___x_1272_);
v___x_1274_ = lean_int_dec_lt(v___x_1262_, v___x_1273_);
lean_dec(v___x_1273_);
lean_dec(v___x_1262_);
return v___x_1274_;
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_parityOk5___boxed(lean_object* v_e_1275_){
_start:
{
uint8_t v_res_1276_; lean_object* v_r_1277_; 
v_res_1276_ = l_G2Num_PilotF5d_parityOk5(v_e_1275_);
v_r_1277_ = lean_box(v_res_1276_);
return v_r_1277_;
}
}
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_verdict5(lean_object* v_iv_1278_){
_start:
{
lean_object* v___y_1280_; lean_object* v___y_1281_; lean_object* v___y_1282_; lean_object* v___y_1283_; lean_object* v___y_1284_; lean_object* v___y_1294_; uint8_t v___y_1295_; lean_object* v___y_1296_; lean_object* v___y_1297_; lean_object* v___y_1298_; lean_object* v___y_1299_; lean_object* v___y_1300_; lean_object* v___y_1301_; lean_object* v___y_1302_; lean_object* v___y_1303_; lean_object* v___y_1304_; lean_object* v___y_1305_; uint8_t v___y_1306_; uint8_t v___x_1314_; 
lean_inc_ref(v_iv_1278_);
v___x_1314_ = l_G2Num_PilotF5d_setupOk5(v_iv_1278_);
if (v___x_1314_ == 0)
{
lean_dec_ref(v_iv_1278_);
return v___x_1314_;
}
else
{
lean_object* v_x_1315_; lean_object* v_snd_1316_; lean_object* v_fst_1317_; lean_object* v_fst_1318_; lean_object* v_snd_1319_; lean_object* v___x_1320_; lean_object* v_e1_1321_; uint8_t v___x_1322_; 
lean_inc_ref(v_iv_1278_);
v_x_1315_ = l_G2Num_PilotF5d_splitOf(v_iv_1278_);
v_snd_1316_ = lean_ctor_get(v_x_1315_, 1);
lean_inc(v_snd_1316_);
v_fst_1317_ = lean_ctor_get(v_x_1315_, 0);
lean_inc(v_fst_1317_);
lean_dec_ref(v_x_1315_);
v_fst_1318_ = lean_ctor_get(v_snd_1316_, 0);
lean_inc(v_fst_1318_);
v_snd_1319_ = lean_ctor_get(v_snd_1316_, 1);
lean_inc(v_snd_1319_);
lean_dec(v_snd_1316_);
v___x_1320_ = l_G2Num_PilotF5d_r0Of(v_iv_1278_, v_fst_1317_, v_fst_1318_, v_snd_1319_);
v_e1_1321_ = l_G2Num_PilotF5d_r1Of(v___x_1320_);
lean_inc_ref(v_e1_1321_);
v___x_1322_ = l_G2Num_PilotF5d_frameOk5(v_e1_1321_);
if (v___x_1322_ == 0)
{
lean_dec_ref(v_e1_1321_);
return v___x_1322_;
}
else
{
lean_object* v_e2_1323_; uint8_t v___x_1324_; 
v_e2_1323_ = l_G2Num_PilotF5d_r2Of(v_e1_1321_);
lean_inc_ref(v_e2_1323_);
v___x_1324_ = l_G2Num_PilotF5d_gapsOk5(v_e2_1323_);
if (v___x_1324_ == 0)
{
lean_dec_ref(v_e2_1323_);
return v___x_1324_;
}
else
{
lean_object* v_e3_1325_; lean_object* v___y_1327_; lean_object* v___y_1328_; lean_object* v___y_1329_; uint8_t v___y_1330_; uint8_t v___y_1362_; uint8_t v___x_1376_; 
v_e3_1325_ = l_G2Num_PilotF5d_r3Of(v_e2_1323_);
v___x_1376_ = l_G2Num_PilotF5d_truncOk5(v_e3_1325_);
if (v___x_1376_ == 0)
{
v___y_1362_ = v___x_1376_;
goto v___jp_1361_;
}
else
{
uint8_t v___x_1377_; 
lean_inc_ref(v_e3_1325_);
v___x_1377_ = l_G2Num_PilotF5d_schurOk15(v_e3_1325_);
v___y_1362_ = v___x_1377_;
goto v___jp_1361_;
}
v___jp_1326_:
{
if (v___y_1330_ == 0)
{
lean_dec_ref(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec_ref(v___y_1327_);
lean_dec_ref(v_e3_1325_);
return v___y_1330_;
}
else
{
lean_object* v___x_1331_; 
lean_inc_ref(v___y_1327_);
v___x_1331_ = l_G2Num_PilotF5d_deepFold5(v___y_1327_);
if (lean_obj_tag(v___x_1331_) == 0)
{
uint8_t v___x_1332_; 
lean_dec_ref(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec_ref(v___y_1327_);
lean_dec_ref(v_e3_1325_);
v___x_1332_ = 0;
return v___x_1332_;
}
else
{
lean_object* v_val_1333_; lean_object* v_snd_1334_; lean_object* v_fst_1335_; lean_object* v_fst_1336_; lean_object* v_snd_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; uint8_t v___x_1340_; 
v_val_1333_ = lean_ctor_get(v___x_1331_, 0);
lean_inc(v_val_1333_);
lean_dec_ref_known(v___x_1331_, 1);
v_snd_1334_ = lean_ctor_get(v_val_1333_, 1);
lean_inc(v_snd_1334_);
v_fst_1335_ = lean_ctor_get(v_val_1333_, 0);
lean_inc(v_fst_1335_);
lean_dec(v_val_1333_);
v_fst_1336_ = lean_ctor_get(v_snd_1334_, 0);
lean_inc(v_fst_1336_);
v_snd_1337_ = lean_ctor_get(v_snd_1334_, 1);
lean_inc(v_snd_1337_);
lean_dec(v_snd_1334_);
v___x_1338_ = lean_unsigned_to_nat(0u);
v___x_1339_ = lean_obj_once(&l_G2Num_PilotF5d_sgnC5___closed__0, &l_G2Num_PilotF5d_sgnC5___closed__0_once, _init_l_G2Num_PilotF5d_sgnC5___closed__0);
v___x_1340_ = lean_int_dec_lt(v___x_1339_, v_fst_1336_);
if (v___x_1340_ == 0)
{
lean_dec(v_snd_1337_);
lean_dec(v_fst_1336_);
lean_dec(v_fst_1335_);
lean_dec_ref(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec_ref(v___y_1327_);
lean_dec_ref(v_e3_1325_);
return v___x_1340_;
}
else
{
uint8_t v___x_1341_; 
v___x_1341_ = lean_int_dec_lt(v___x_1339_, v_snd_1337_);
if (v___x_1341_ == 0)
{
lean_dec(v_snd_1337_);
lean_dec(v_fst_1336_);
lean_dec(v_fst_1335_);
lean_dec_ref(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec_ref(v___y_1327_);
lean_dec_ref(v_e3_1325_);
return v___x_1341_;
}
else
{
lean_object* v_c_1342_; lean_object* v_dataF_1343_; lean_object* v___x_1344_; lean_object* v_snd_1345_; lean_object* v_snd_1346_; lean_object* v_snd_1347_; lean_object* v_fst_1348_; lean_object* v_fst_1349_; lean_object* v_fst_1350_; lean_object* v_fst_1351_; lean_object* v_snd_1352_; lean_object* v___x_1353_; 
v_c_1342_ = lean_ctor_get(v___y_1328_, 1);
lean_inc_ref(v_c_1342_);
lean_inc(v_snd_1337_);
lean_inc(v_fst_1336_);
lean_inc(v_fst_1335_);
lean_inc_ref_n(v___y_1327_, 2);
v_dataF_1343_ = l_G2Num_PilotF5d_dataF5(v___y_1327_, v_fst_1335_, v_fst_1336_, v_snd_1337_);
lean_inc_ref(v___y_1328_);
v___x_1344_ = l_G2Num_PilotF5d_pairLoop5(v___y_1328_, v_dataF_1343_);
v_snd_1345_ = lean_ctor_get(v___x_1344_, 1);
lean_inc(v_snd_1345_);
v_snd_1346_ = lean_ctor_get(v_snd_1345_, 1);
lean_inc(v_snd_1346_);
v_snd_1347_ = lean_ctor_get(v_snd_1346_, 1);
lean_inc(v_snd_1347_);
v_fst_1348_ = lean_ctor_get(v___x_1344_, 0);
lean_inc(v_fst_1348_);
lean_dec_ref(v___x_1344_);
v_fst_1349_ = lean_ctor_get(v_snd_1345_, 0);
lean_inc(v_fst_1349_);
lean_dec(v_snd_1345_);
v_fst_1350_ = lean_ctor_get(v_snd_1346_, 0);
lean_inc(v_fst_1350_);
lean_dec(v_snd_1346_);
v_fst_1351_ = lean_ctor_get(v_snd_1347_, 0);
lean_inc(v_fst_1351_);
v_snd_1352_ = lean_ctor_get(v_snd_1347_, 1);
lean_inc(v_snd_1352_);
lean_dec(v_snd_1347_);
v___x_1353_ = l_G2Num_PilotF5d_c65(v___y_1327_, v_dataF_1343_, v_fst_1335_, v_fst_1336_, v_snd_1337_, v_snd_1352_);
lean_dec(v_fst_1335_);
if (lean_obj_tag(v___x_1353_) == 0)
{
uint8_t v___x_1354_; 
lean_dec(v_fst_1351_);
lean_dec(v_fst_1350_);
lean_dec(v_fst_1349_);
lean_dec(v_fst_1348_);
lean_dec_ref(v_dataF_1343_);
lean_dec_ref(v_c_1342_);
lean_dec_ref(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec_ref(v___y_1327_);
lean_dec_ref(v_e3_1325_);
v___x_1354_ = 0;
return v___x_1354_;
}
else
{
lean_object* v_val_1355_; uint8_t v___x_1356_; 
v_val_1355_ = lean_ctor_get(v___x_1353_, 0);
lean_inc(v_val_1355_);
lean_dec_ref_known(v___x_1353_, 1);
lean_inc_ref(v_e3_1325_);
v___x_1356_ = l_G2Num_PilotF5d_orderOk5(v_e3_1325_);
if (v___x_1356_ == 0)
{
uint8_t v___x_1357_; 
lean_dec_ref(v_e3_1325_);
v___x_1357_ = lean_unbox(v_val_1355_);
lean_dec(v_val_1355_);
v___y_1294_ = v___y_1327_;
v___y_1295_ = v___x_1357_;
v___y_1296_ = v_fst_1351_;
v___y_1297_ = v___y_1328_;
v___y_1298_ = v___x_1339_;
v___y_1299_ = v_dataF_1343_;
v___y_1300_ = v_fst_1350_;
v___y_1301_ = v_fst_1349_;
v___y_1302_ = v_fst_1348_;
v___y_1303_ = v___y_1329_;
v___y_1304_ = v___x_1338_;
v___y_1305_ = v_c_1342_;
v___y_1306_ = v___x_1356_;
goto v___jp_1293_;
}
else
{
lean_object* v___x_1358_; uint8_t v___x_1359_; uint8_t v___x_1360_; 
v___x_1358_ = l_G2Num_PilotF5d_convLo5(v_e3_1325_);
v___x_1359_ = lean_int_dec_lt(v___x_1339_, v___x_1358_);
lean_dec(v___x_1358_);
v___x_1360_ = lean_unbox(v_val_1355_);
lean_dec(v_val_1355_);
v___y_1294_ = v___y_1327_;
v___y_1295_ = v___x_1360_;
v___y_1296_ = v_fst_1351_;
v___y_1297_ = v___y_1328_;
v___y_1298_ = v___x_1339_;
v___y_1299_ = v_dataF_1343_;
v___y_1300_ = v_fst_1350_;
v___y_1301_ = v_fst_1349_;
v___y_1302_ = v_fst_1348_;
v___y_1303_ = v___y_1329_;
v___y_1304_ = v___x_1338_;
v___y_1305_ = v_c_1342_;
v___y_1306_ = v___x_1359_;
goto v___jp_1293_;
}
}
}
}
}
}
}
v___jp_1361_:
{
if (v___y_1362_ == 0)
{
lean_dec_ref(v_e3_1325_);
return v___y_1362_;
}
else
{
uint8_t v___x_1363_; 
lean_inc_ref(v_e3_1325_);
v___x_1363_ = l_G2Num_PilotF5d_schurOk25(v_e3_1325_);
if (v___x_1363_ == 0)
{
lean_dec_ref(v_e3_1325_);
return v___x_1363_;
}
else
{
lean_object* v_e4_1364_; uint8_t v___x_1365_; 
lean_inc_ref(v_e3_1325_);
v_e4_1364_ = l_G2Num_PilotF5d_r4Of(v_e3_1325_);
v___x_1365_ = l_G2Num_PilotF5d_angleOk5(v_e4_1364_);
if (v___x_1365_ == 0)
{
lean_dec_ref(v_e4_1364_);
lean_dec_ref(v_e3_1325_);
return v___x_1365_;
}
else
{
lean_object* v_e5_1366_; lean_object* v___x_1367_; 
lean_inc_ref(v_e4_1364_);
v_e5_1366_ = l_G2Num_PilotF5d_r5Of(v_e4_1364_);
lean_inc_ref(v_e5_1366_);
v___x_1367_ = l_G2Num_PilotF5d_it5(v_e5_1366_);
if (lean_obj_tag(v___x_1367_) == 0)
{
uint8_t v___x_1368_; 
lean_dec_ref(v_e5_1366_);
lean_dec_ref(v_e4_1364_);
lean_dec_ref(v_e3_1325_);
v___x_1368_ = 0;
return v___x_1368_;
}
else
{
lean_object* v_val_1369_; lean_object* v___x_1370_; 
v_val_1369_ = lean_ctor_get(v___x_1367_, 0);
lean_inc_n(v_val_1369_, 2);
lean_dec_ref_known(v___x_1367_, 1);
lean_inc_ref(v_e5_1366_);
v___x_1370_ = l_G2Num_PilotF5d_data05(v_e5_1366_, v_val_1369_);
if (lean_obj_tag(v___x_1370_) == 0)
{
uint8_t v___x_1371_; 
lean_dec(v_val_1369_);
lean_dec_ref(v_e5_1366_);
lean_dec_ref(v_e4_1364_);
lean_dec_ref(v_e3_1325_);
v___x_1371_ = 0;
return v___x_1371_;
}
else
{
lean_object* v_val_1372_; lean_object* v_f_1373_; uint8_t v___x_1374_; 
v_val_1372_ = lean_ctor_get(v___x_1370_, 0);
lean_inc(v_val_1372_);
lean_dec_ref_known(v___x_1370_, 1);
lean_inc_ref(v_e5_1366_);
v_f_1373_ = l_G2Num_PilotF5d_r6Of(v_e5_1366_, v_val_1369_, v_val_1372_);
lean_inc_ref(v_f_1373_);
v___x_1374_ = l_G2Num_PilotF5d_truncClassOk5(v_f_1373_);
if (v___x_1374_ == 0)
{
v___y_1327_ = v_f_1373_;
v___y_1328_ = v_e5_1366_;
v___y_1329_ = v_e4_1364_;
v___y_1330_ = v___x_1374_;
goto v___jp_1326_;
}
else
{
uint8_t v___x_1375_; 
lean_inc_ref(v_f_1373_);
v___x_1375_ = l_G2Num_PilotF5d_vertNormOk5(v_f_1373_);
v___y_1327_ = v_f_1373_;
v___y_1328_ = v_e5_1366_;
v___y_1329_ = v_e4_1364_;
v___y_1330_ = v___x_1375_;
goto v___jp_1326_;
}
}
}
}
}
}
}
}
}
}
v___jp_1279_:
{
lean_object* v___x_1285_; uint8_t v___x_1286_; 
v___x_1285_ = l_G2Num_PilotF5d_negc5(v___y_1280_);
v___x_1286_ = lean_nat_dec_eq(v___x_1285_, v___y_1284_);
lean_dec(v___x_1285_);
if (v___x_1286_ == 0)
{
lean_dec_ref(v___y_1283_);
lean_dec_ref(v___y_1282_);
lean_dec(v___y_1281_);
return v___x_1286_;
}
else
{
lean_object* v___x_1287_; lean_object* v___x_1288_; uint8_t v___x_1289_; 
v___x_1287_ = l_G2Num_PilotF5d_00x22__45(v___y_1283_);
v___x_1288_ = l_G2Num_PilotF5c_SQ;
v___x_1289_ = lean_int_dec_lt(v___x_1287_, v___x_1288_);
lean_dec(v___x_1287_);
if (v___x_1289_ == 0)
{
lean_dec_ref(v___y_1282_);
lean_dec(v___y_1281_);
return v___x_1289_;
}
else
{
lean_object* v___x_1290_; uint8_t v___x_1291_; 
v___x_1290_ = lean_unsigned_to_nat(1u);
v___x_1291_ = lean_nat_dec_le(v___y_1281_, v___x_1290_);
lean_dec(v___y_1281_);
if (v___x_1291_ == 0)
{
lean_dec_ref(v___y_1282_);
return v___x_1291_;
}
else
{
uint8_t v___x_1292_; 
v___x_1292_ = l_G2Num_PilotF5d_parityOk5(v___y_1282_);
return v___x_1292_;
}
}
}
}
v___jp_1293_:
{
if (v___y_1306_ == 0)
{
lean_dec_ref(v___y_1305_);
lean_dec_ref(v___y_1303_);
lean_dec(v___y_1302_);
lean_dec(v___y_1301_);
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1299_);
lean_dec_ref(v___y_1297_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1294_);
return v___y_1306_;
}
else
{
uint8_t v___x_1307_; 
v___x_1307_ = l_G2Num_PilotF5d_ok2__5(v___y_1305_, v___y_1299_);
if (v___x_1307_ == 0)
{
lean_dec_ref(v___y_1305_);
lean_dec_ref(v___y_1303_);
lean_dec(v___y_1302_);
lean_dec(v___y_1301_);
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1299_);
lean_dec_ref(v___y_1297_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1294_);
return v___x_1307_;
}
else
{
uint8_t v___x_1308_; 
v___x_1308_ = l_G2Num_PilotF5d_ok3__5(v___y_1305_, v___y_1299_);
if (v___x_1308_ == 0)
{
lean_dec_ref(v___y_1305_);
lean_dec_ref(v___y_1303_);
lean_dec(v___y_1302_);
lean_dec(v___y_1301_);
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1299_);
lean_dec_ref(v___y_1297_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1294_);
return v___x_1308_;
}
else
{
uint8_t v___x_1309_; 
v___x_1309_ = l_G2Num_PilotF5d_ok4__5(v___y_1305_, v___y_1299_);
lean_dec_ref(v___y_1299_);
lean_dec_ref(v___y_1305_);
if (v___x_1309_ == 0)
{
lean_dec_ref(v___y_1303_);
lean_dec(v___y_1302_);
lean_dec(v___y_1301_);
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1297_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1294_);
return v___x_1309_;
}
else
{
uint8_t v___x_1310_; 
v___x_1310_ = lean_int_dec_lt(v___y_1298_, v___y_1301_);
lean_dec(v___y_1301_);
if (v___x_1310_ == 0)
{
lean_dec_ref(v___y_1303_);
lean_dec(v___y_1302_);
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1297_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1294_);
return v___x_1310_;
}
else
{
uint8_t v___x_1311_; 
v___x_1311_ = lean_int_dec_lt(v___y_1298_, v___y_1302_);
lean_dec(v___y_1302_);
if (v___x_1311_ == 0)
{
lean_dec_ref(v___y_1303_);
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1297_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1294_);
return v___x_1311_;
}
else
{
uint8_t v___x_1312_; 
v___x_1312_ = lean_int_dec_lt(v___y_1298_, v___y_1300_);
lean_dec(v___y_1300_);
if (v___x_1312_ == 0)
{
lean_dec_ref(v___y_1303_);
lean_dec_ref(v___y_1297_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1294_);
return v___x_1312_;
}
else
{
uint8_t v___x_1313_; 
v___x_1313_ = lean_nat_dec_eq(v___y_1296_, v___y_1304_);
if (v___x_1313_ == 0)
{
if (v___y_1295_ == 0)
{
lean_dec_ref(v___y_1303_);
lean_dec_ref(v___y_1297_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1294_);
return v___y_1295_;
}
else
{
v___y_1280_ = v___y_1294_;
v___y_1281_ = v___y_1296_;
v___y_1282_ = v___y_1297_;
v___y_1283_ = v___y_1303_;
v___y_1284_ = v___y_1304_;
goto v___jp_1279_;
}
}
else
{
v___y_1280_ = v___y_1294_;
v___y_1281_ = v___y_1296_;
v___y_1282_ = v___y_1297_;
v___y_1283_ = v___y_1303_;
v___y_1284_ = v___y_1304_;
goto v___jp_1279_;
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_verdict5___boxed(lean_object* v_iv_1378_){
_start:
{
uint8_t v_res_1379_; lean_object* v_r_1380_; 
v_res_1379_ = l_G2Num_PilotF5d_verdict5(v_iv_1378_);
v_r_1380_ = lean_box(v_res_1379_);
return v_r_1380_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_G2Num_PilotFullCore5dB(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_G2Num_PilotFullCore5d(uint8_t builtin) {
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
res = initialize_G2Num_PilotFullCore5dB(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
