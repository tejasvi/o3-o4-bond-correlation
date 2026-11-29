// Lean compiler output
// Module: G2SJ.StageGC3y
// Imports: public import Init public meta import Init public import G2SJ.Stage3y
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
lean_object* l_List_range(lean_object*);
extern lean_object* l_Int_instInhabited;
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
extern lean_object* l_G2Num_PilotS3c_instInhabitedTM_default;
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_TM_sub(lean_object*, lean_object*);
lean_object* l_G2Num_PilotS3c_TM_lower(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_CertSJ3Y_gapCondOkR_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_CertSJ3Y_gapCondOkR_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_G2Num_CertSJ3Y_gapCondOkR___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_CertSJ3Y_gapCondOkR___closed__0;
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_gapCondOkR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_gapCondOkR___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00G2Num_CertSJ3Y_gapCondOkR_spec__0(lean_object* v_g_1_, lean_object* v_s_2_, lean_object* v_r_3_, lean_object* v_x_4_){
_start:
{
if (lean_obj_tag(v_x_4_) == 0)
{
uint8_t v___x_5_; 
v___x_5_ = 1;
return v___x_5_;
}
else
{
lean_object* v_head_6_; lean_object* v_tail_7_; lean_object* v___x_8_; lean_object* v___x_21_; lean_object* v___x_36_; uint8_t v___x_37_; 
v_head_6_ = lean_ctor_get(v_x_4_, 0);
v_tail_7_ = lean_ctor_get(v_x_4_, 1);
v___x_8_ = l_Int_instInhabited;
v___x_21_ = l_G2Num_PilotS3c_instInhabitedTM_default;
v___x_36_ = lean_unsigned_to_nat(0u);
v___x_37_ = lean_nat_dec_lt(v___x_36_, v_head_6_);
if (v___x_37_ == 0)
{
goto v___jp_22_;
}
else
{
lean_object* v_gaps_38_; lean_object* v_c_39_; lean_object* v_lamT_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; uint8_t v___x_48_; 
v_gaps_38_ = lean_ctor_get(v_g_1_, 3);
v_c_39_ = lean_ctor_get(v_r_3_, 4);
v_lamT_40_ = lean_ctor_get(v_s_2_, 8);
v___x_41_ = lean_array_get_borrowed(v___x_8_, v_gaps_38_, v_head_6_);
v___x_42_ = lean_unsigned_to_nat(1u);
v___x_43_ = lean_nat_sub(v_head_6_, v___x_42_);
v___x_44_ = lean_array_get_borrowed(v___x_21_, v_lamT_40_, v___x_43_);
lean_dec(v___x_43_);
v___x_45_ = lean_array_get_borrowed(v___x_21_, v_lamT_40_, v_head_6_);
lean_inc(v___x_45_);
lean_inc(v___x_44_);
v___x_46_ = l_G2Num_PilotS3c_TM_sub(v___x_44_, v___x_45_);
v___x_47_ = l_G2Num_PilotS3c_TM_lower(v_c_39_, v___x_46_);
v___x_48_ = lean_int_dec_le(v___x_41_, v___x_47_);
lean_dec(v___x_47_);
if (v___x_48_ == 0)
{
return v___x_48_;
}
else
{
goto v___jp_22_;
}
}
v___jp_9_:
{
lean_object* v___x_10_; uint8_t v___x_11_; 
v___x_10_ = lean_unsigned_to_nat(3u);
v___x_11_ = lean_nat_dec_eq(v_head_6_, v___x_10_);
if (v___x_11_ == 0)
{
v_x_4_ = v_tail_7_;
goto _start;
}
else
{
lean_object* v_gaps_13_; lean_object* v_lam5full_14_; lean_object* v_llo_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; uint8_t v___x_19_; 
v_gaps_13_ = lean_ctor_get(v_g_1_, 3);
v_lam5full_14_ = lean_ctor_get(v_s_2_, 9);
v_llo_15_ = lean_ctor_get(v_s_2_, 11);
v___x_16_ = lean_array_get_borrowed(v___x_8_, v_gaps_13_, v___x_10_);
v___x_17_ = lean_array_get_borrowed(v___x_8_, v_llo_15_, v___x_10_);
v___x_18_ = lean_int_sub(v___x_17_, v_lam5full_14_);
v___x_19_ = lean_int_dec_le(v___x_16_, v___x_18_);
lean_dec(v___x_18_);
if (v___x_19_ == 0)
{
return v___x_19_;
}
else
{
v_x_4_ = v_tail_7_;
goto _start;
}
}
}
v___jp_22_:
{
lean_object* v___x_23_; uint8_t v___x_24_; 
v___x_23_ = lean_unsigned_to_nat(3u);
v___x_24_ = lean_nat_dec_lt(v_head_6_, v___x_23_);
if (v___x_24_ == 0)
{
goto v___jp_9_;
}
else
{
lean_object* v_gaps_25_; lean_object* v_c_26_; lean_object* v_lamT_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; uint8_t v___x_35_; 
v_gaps_25_ = lean_ctor_get(v_g_1_, 3);
v_c_26_ = lean_ctor_get(v_r_3_, 4);
v_lamT_27_ = lean_ctor_get(v_s_2_, 8);
v___x_28_ = lean_array_get_borrowed(v___x_8_, v_gaps_25_, v_head_6_);
v___x_29_ = lean_array_get_borrowed(v___x_21_, v_lamT_27_, v_head_6_);
v___x_30_ = lean_unsigned_to_nat(1u);
v___x_31_ = lean_nat_add(v_head_6_, v___x_30_);
v___x_32_ = lean_array_get_borrowed(v___x_21_, v_lamT_27_, v___x_31_);
lean_dec(v___x_31_);
lean_inc(v___x_32_);
lean_inc(v___x_29_);
v___x_33_ = l_G2Num_PilotS3c_TM_sub(v___x_29_, v___x_32_);
v___x_34_ = l_G2Num_PilotS3c_TM_lower(v_c_26_, v___x_33_);
v___x_35_ = lean_int_dec_le(v___x_28_, v___x_34_);
lean_dec(v___x_34_);
if (v___x_35_ == 0)
{
return v___x_35_;
}
else
{
goto v___jp_9_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00G2Num_CertSJ3Y_gapCondOkR_spec__0___boxed(lean_object* v_g_49_, lean_object* v_s_50_, lean_object* v_r_51_, lean_object* v_x_52_){
_start:
{
uint8_t v_res_53_; lean_object* v_r_54_; 
v_res_53_ = l_List_all___at___00G2Num_CertSJ3Y_gapCondOkR_spec__0(v_g_49_, v_s_50_, v_r_51_, v_x_52_);
lean_dec(v_x_52_);
lean_dec_ref(v_r_51_);
lean_dec_ref(v_s_50_);
lean_dec_ref(v_g_49_);
v_r_54_ = lean_box(v_res_53_);
return v_r_54_;
}
}
static lean_object* _init_l_G2Num_CertSJ3Y_gapCondOkR___closed__0(void){
_start:
{
lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_55_ = lean_unsigned_to_nat(4u);
v___x_56_ = l_List_range(v___x_55_);
return v___x_56_;
}
}
LEAN_EXPORT uint8_t l_G2Num_CertSJ3Y_gapCondOkR(lean_object* v_r_57_, lean_object* v_g_58_, lean_object* v_s_59_){
_start:
{
lean_object* v___x_60_; uint8_t v___x_61_; 
v___x_60_ = lean_obj_once(&l_G2Num_CertSJ3Y_gapCondOkR___closed__0, &l_G2Num_CertSJ3Y_gapCondOkR___closed__0_once, _init_l_G2Num_CertSJ3Y_gapCondOkR___closed__0);
v___x_61_ = l_List_all___at___00G2Num_CertSJ3Y_gapCondOkR_spec__0(v_g_58_, v_s_59_, v_r_57_, v___x_60_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l_G2Num_CertSJ3Y_gapCondOkR___boxed(lean_object* v_r_62_, lean_object* v_g_63_, lean_object* v_s_64_){
_start:
{
uint8_t v_res_65_; lean_object* v_r_66_; 
v_res_65_ = l_G2Num_CertSJ3Y_gapCondOkR(v_r_62_, v_g_63_, v_s_64_);
lean_dec_ref(v_s_64_);
lean_dec_ref(v_g_63_);
lean_dec_ref(v_r_62_);
v_r_66_ = lean_box(v_res_65_);
return v_r_66_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_G2SJ_Stage3y(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_G2SJ_StageGC3y(uint8_t builtin) {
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
res = initialize_G2SJ_Stage3y(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
