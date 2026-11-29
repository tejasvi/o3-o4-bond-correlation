// Lean compiler output
// Module: G2Num.SixJCore2
// Imports: public import Init public meta import Init public import G2Num.SixJCore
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
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* l_Nat_sqrt(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_G2Num_SixJ_racahInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_SixJ_sixjSqQ(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_sqrtFloorQ(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_sqrtFloorQ___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_sqrtCeilQ(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_sqrtCeilQ___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_signedSqrtP(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_signedSqrtP___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_G2Num_SixJ_sixjIntP___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_SixJ_sixjIntP___closed__0;
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjIntP(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjIntP___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_G2Num_SixJ_three0SqQ___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_G2Num_SixJ_three0SqQ___closed__0 = (const lean_object*)&l_G2Num_SixJ_three0SqQ___closed__0_value;
LEAN_EXPORT lean_object* l_G2Num_SixJ_three0SqQ(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_three0SqQ___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_gFacP(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_gFacP___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_sqrtFloorQ(lean_object* v_n_1_, lean_object* v_d_2_, lean_object* v_P_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_4_ = lean_unsigned_to_nat(4u);
v___x_5_ = lean_nat_pow(v___x_4_, v_P_3_);
v___x_6_ = lean_nat_mul(v_n_1_, v___x_5_);
lean_dec(v___x_5_);
v___x_7_ = lean_nat_div(v___x_6_, v_d_2_);
lean_dec(v___x_6_);
v___x_8_ = l_Nat_sqrt(v___x_7_);
lean_dec(v___x_7_);
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_sqrtFloorQ___boxed(lean_object* v_n_9_, lean_object* v_d_10_, lean_object* v_P_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_G2Num_SixJ_sqrtFloorQ(v_n_9_, v_d_10_, v_P_11_);
lean_dec(v_P_11_);
lean_dec(v_d_10_);
lean_dec(v_n_9_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_sqrtCeilQ(lean_object* v_n_13_, lean_object* v_d_14_, lean_object* v_P_15_){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v_m_22_; lean_object* v_r_23_; lean_object* v___x_24_; uint8_t v___x_25_; 
v___x_16_ = lean_unsigned_to_nat(4u);
v___x_17_ = lean_nat_pow(v___x_16_, v_P_15_);
v___x_18_ = lean_nat_mul(v_n_13_, v___x_17_);
lean_dec(v___x_17_);
v___x_19_ = lean_nat_add(v___x_18_, v_d_14_);
lean_dec(v___x_18_);
v___x_20_ = lean_unsigned_to_nat(1u);
v___x_21_ = lean_nat_sub(v___x_19_, v___x_20_);
lean_dec(v___x_19_);
v_m_22_ = lean_nat_div(v___x_21_, v_d_14_);
lean_dec(v___x_21_);
v_r_23_ = l_Nat_sqrt(v_m_22_);
v___x_24_ = lean_nat_mul(v_r_23_, v_r_23_);
v___x_25_ = lean_nat_dec_lt(v___x_24_, v_m_22_);
lean_dec(v_m_22_);
lean_dec(v___x_24_);
if (v___x_25_ == 0)
{
return v_r_23_;
}
else
{
lean_object* v___x_26_; 
v___x_26_ = lean_nat_add(v_r_23_, v___x_20_);
lean_dec(v_r_23_);
return v___x_26_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_sqrtCeilQ___boxed(lean_object* v_n_27_, lean_object* v_d_28_, lean_object* v_P_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l_G2Num_SixJ_sqrtCeilQ(v_n_27_, v_d_28_, v_P_29_);
lean_dec(v_P_29_);
lean_dec(v_d_28_);
lean_dec(v_n_27_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_signedSqrtP(uint8_t v_neg_31_, lean_object* v_n_32_, lean_object* v_d_33_, lean_object* v_P_34_){
_start:
{
if (v_neg_31_ == 0)
{
lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_35_ = l_G2Num_SixJ_sqrtFloorQ(v_n_32_, v_d_33_, v_P_34_);
v___x_36_ = lean_nat_to_int(v___x_35_);
v___x_37_ = l_G2Num_SixJ_sqrtCeilQ(v_n_32_, v_d_33_, v_P_34_);
v___x_38_ = lean_nat_to_int(v___x_37_);
v___x_39_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_39_, 0, v___x_36_);
lean_ctor_set(v___x_39_, 1, v___x_38_);
return v___x_39_;
}
else
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_40_ = l_G2Num_SixJ_sqrtCeilQ(v_n_32_, v_d_33_, v_P_34_);
v___x_41_ = lean_nat_to_int(v___x_40_);
v___x_42_ = lean_int_neg(v___x_41_);
lean_dec(v___x_41_);
v___x_43_ = l_G2Num_SixJ_sqrtFloorQ(v_n_32_, v_d_33_, v_P_34_);
v___x_44_ = lean_nat_to_int(v___x_43_);
v___x_45_ = lean_int_neg(v___x_44_);
lean_dec(v___x_44_);
v___x_46_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_46_, 0, v___x_42_);
lean_ctor_set(v___x_46_, 1, v___x_45_);
return v___x_46_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_signedSqrtP___boxed(lean_object* v_neg_47_, lean_object* v_n_48_, lean_object* v_d_49_, lean_object* v_P_50_){
_start:
{
uint8_t v_neg_boxed_51_; lean_object* v_res_52_; 
v_neg_boxed_51_ = lean_unbox(v_neg_47_);
v_res_52_ = l_G2Num_SixJ_signedSqrtP(v_neg_boxed_51_, v_n_48_, v_d_49_, v_P_50_);
lean_dec(v_P_50_);
lean_dec(v_d_49_);
lean_dec(v_n_48_);
return v_res_52_;
}
}
static lean_object* _init_l_G2Num_SixJ_sixjIntP___closed__0(void){
_start:
{
lean_object* v___x_53_; lean_object* v___x_54_; 
v___x_53_ = lean_unsigned_to_nat(0u);
v___x_54_ = lean_nat_to_int(v___x_53_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjIntP(lean_object* v_F_55_, lean_object* v_P_56_, lean_object* v_j1_57_, lean_object* v_j2_58_, lean_object* v_j3_59_, lean_object* v_j4_60_, lean_object* v_j5_61_, lean_object* v_j6_62_){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v_fst_71_; lean_object* v_q_72_; lean_object* v_fst_73_; lean_object* v_snd_74_; lean_object* v___x_75_; uint8_t v___x_76_; lean_object* v___x_77_; 
v___x_63_ = lean_unsigned_to_nat(2u);
v___x_64_ = lean_nat_mul(v___x_63_, v_j1_57_);
v___x_65_ = lean_nat_mul(v___x_63_, v_j2_58_);
v___x_66_ = lean_nat_mul(v___x_63_, v_j3_59_);
v___x_67_ = lean_nat_mul(v___x_63_, v_j4_60_);
v___x_68_ = lean_nat_mul(v___x_63_, v_j5_61_);
v___x_69_ = lean_nat_mul(v___x_63_, v_j6_62_);
v___x_70_ = l_G2Num_SixJ_racahInt(v_F_55_, v___x_64_, v___x_65_, v___x_66_, v___x_67_, v___x_68_, v___x_69_);
v_fst_71_ = lean_ctor_get(v___x_70_, 0);
lean_inc(v_fst_71_);
lean_dec_ref(v___x_70_);
v_q_72_ = l_G2Num_SixJ_sixjSqQ(v_F_55_, v___x_64_, v___x_65_, v___x_66_, v___x_67_, v___x_68_, v___x_69_);
lean_dec(v___x_69_);
lean_dec(v___x_68_);
lean_dec(v___x_67_);
lean_dec(v___x_66_);
lean_dec(v___x_65_);
lean_dec(v___x_64_);
v_fst_73_ = lean_ctor_get(v_q_72_, 0);
lean_inc(v_fst_73_);
v_snd_74_ = lean_ctor_get(v_q_72_, 1);
lean_inc(v_snd_74_);
lean_dec_ref(v_q_72_);
v___x_75_ = lean_obj_once(&l_G2Num_SixJ_sixjIntP___closed__0, &l_G2Num_SixJ_sixjIntP___closed__0_once, _init_l_G2Num_SixJ_sixjIntP___closed__0);
v___x_76_ = lean_int_dec_lt(v_fst_71_, v___x_75_);
lean_dec(v_fst_71_);
v___x_77_ = l_G2Num_SixJ_signedSqrtP(v___x_76_, v_fst_73_, v_snd_74_, v_P_56_);
lean_dec(v_snd_74_);
lean_dec(v_fst_73_);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjIntP___boxed(lean_object* v_F_78_, lean_object* v_P_79_, lean_object* v_j1_80_, lean_object* v_j2_81_, lean_object* v_j3_82_, lean_object* v_j4_83_, lean_object* v_j5_84_, lean_object* v_j6_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = l_G2Num_SixJ_sixjIntP(v_F_78_, v_P_79_, v_j1_80_, v_j2_81_, v_j3_82_, v_j4_83_, v_j5_84_, v_j6_85_);
lean_dec(v_j6_85_);
lean_dec(v_j5_84_);
lean_dec(v_j4_83_);
lean_dec(v_j3_82_);
lean_dec(v_j2_81_);
lean_dec(v_j1_80_);
lean_dec(v_P_79_);
lean_dec_ref(v_F_78_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_three0SqQ(lean_object* v_F_90_, lean_object* v_x_91_, lean_object* v_y_92_, lean_object* v_z_93_){
_start:
{
lean_object* v___x_94_; lean_object* v_L_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; uint8_t v___x_101_; 
v___x_94_ = lean_nat_add(v_x_91_, v_y_92_);
v_L_95_ = lean_nat_add(v___x_94_, v_z_93_);
v___x_96_ = lean_unsigned_to_nat(2u);
v___x_97_ = lean_nat_mod(v_L_95_, v___x_96_);
v___x_98_ = lean_unsigned_to_nat(0u);
v___x_101_ = lean_nat_dec_eq(v___x_97_, v___x_98_);
lean_dec(v___x_97_);
if (v___x_101_ == 0)
{
lean_dec(v_L_95_);
lean_dec(v___x_94_);
goto v___jp_99_;
}
else
{
lean_object* v___x_102_; uint8_t v___x_103_; 
v___x_102_ = lean_nat_add(v_y_92_, v_z_93_);
v___x_103_ = lean_nat_dec_le(v_x_91_, v___x_102_);
lean_dec(v___x_102_);
if (v___x_103_ == 0)
{
lean_dec(v_L_95_);
lean_dec(v___x_94_);
goto v___jp_99_;
}
else
{
lean_object* v___x_104_; uint8_t v___x_105_; 
v___x_104_ = lean_nat_add(v_x_91_, v_z_93_);
v___x_105_ = lean_nat_dec_le(v_y_92_, v___x_104_);
lean_dec(v___x_104_);
if (v___x_105_ == 0)
{
lean_dec(v_L_95_);
lean_dec(v___x_94_);
goto v___jp_99_;
}
else
{
uint8_t v___x_106_; 
v___x_106_ = lean_nat_dec_le(v_z_93_, v___x_94_);
lean_dec(v___x_94_);
if (v___x_106_ == 0)
{
lean_dec(v_L_95_);
goto v___jp_99_;
}
else
{
lean_object* v___x_107_; lean_object* v_g_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v_dd_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_107_ = lean_unsigned_to_nat(1u);
v_g_108_ = lean_nat_shiftr(v_L_95_, v___x_107_);
v___x_109_ = lean_nat_sub(v_g_108_, v_x_91_);
v___x_110_ = lean_array_get_borrowed(v___x_98_, v_F_90_, v___x_109_);
lean_dec(v___x_109_);
v___x_111_ = lean_nat_sub(v_g_108_, v_y_92_);
v___x_112_ = lean_array_get_borrowed(v___x_98_, v_F_90_, v___x_111_);
lean_dec(v___x_111_);
v___x_113_ = lean_nat_mul(v___x_110_, v___x_112_);
v___x_114_ = lean_nat_sub(v_g_108_, v_z_93_);
v___x_115_ = lean_array_get_borrowed(v___x_98_, v_F_90_, v___x_114_);
lean_dec(v___x_114_);
v_dd_116_ = lean_nat_mul(v___x_113_, v___x_115_);
lean_dec(v___x_113_);
v___x_117_ = lean_nat_mul(v___x_96_, v_x_91_);
v___x_118_ = lean_nat_sub(v_L_95_, v___x_117_);
lean_dec(v___x_117_);
v___x_119_ = lean_array_get_borrowed(v___x_98_, v_F_90_, v___x_118_);
lean_dec(v___x_118_);
v___x_120_ = lean_nat_mul(v___x_96_, v_y_92_);
v___x_121_ = lean_nat_sub(v_L_95_, v___x_120_);
lean_dec(v___x_120_);
v___x_122_ = lean_array_get_borrowed(v___x_98_, v_F_90_, v___x_121_);
lean_dec(v___x_121_);
v___x_123_ = lean_nat_mul(v___x_119_, v___x_122_);
v___x_124_ = lean_nat_mul(v___x_96_, v_z_93_);
v___x_125_ = lean_nat_sub(v_L_95_, v___x_124_);
lean_dec(v___x_124_);
v___x_126_ = lean_array_get_borrowed(v___x_98_, v_F_90_, v___x_125_);
lean_dec(v___x_125_);
v___x_127_ = lean_nat_mul(v___x_123_, v___x_126_);
lean_dec(v___x_123_);
v___x_128_ = lean_array_get_borrowed(v___x_98_, v_F_90_, v_g_108_);
lean_dec(v_g_108_);
v___x_129_ = lean_nat_mul(v___x_128_, v___x_128_);
v___x_130_ = lean_nat_mul(v___x_127_, v___x_129_);
lean_dec(v___x_129_);
lean_dec(v___x_127_);
v___x_131_ = lean_nat_add(v_L_95_, v___x_107_);
lean_dec(v_L_95_);
v___x_132_ = lean_array_get_borrowed(v___x_98_, v_F_90_, v___x_131_);
lean_dec(v___x_131_);
v___x_133_ = lean_nat_mul(v_dd_116_, v_dd_116_);
lean_dec(v_dd_116_);
v___x_134_ = lean_nat_mul(v___x_132_, v___x_133_);
lean_dec(v___x_133_);
v___x_135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_135_, 0, v___x_130_);
lean_ctor_set(v___x_135_, 1, v___x_134_);
return v___x_135_;
}
}
}
}
v___jp_99_:
{
lean_object* v___x_100_; 
v___x_100_ = ((lean_object*)(l_G2Num_SixJ_three0SqQ___closed__0));
return v___x_100_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_three0SqQ___boxed(lean_object* v_F_136_, lean_object* v_x_137_, lean_object* v_y_138_, lean_object* v_z_139_){
_start:
{
lean_object* v_res_140_; 
v_res_140_ = l_G2Num_SixJ_three0SqQ(v_F_136_, v_x_137_, v_y_138_, v_z_139_);
lean_dec(v_z_139_);
lean_dec(v_y_138_);
lean_dec(v_x_137_);
lean_dec_ref(v_F_136_);
return v_res_140_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_gFacP(lean_object* v_F_141_, lean_object* v_P_142_, lean_object* v_x_143_, lean_object* v_y_144_, lean_object* v_z_145_){
_start:
{
lean_object* v_q_146_; lean_object* v_fst_147_; lean_object* v_snd_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; uint8_t v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v_q_146_ = l_G2Num_SixJ_three0SqQ(v_F_141_, v_x_143_, v_y_144_, v_z_145_);
v_fst_147_ = lean_ctor_get(v_q_146_, 0);
lean_inc(v_fst_147_);
v_snd_148_ = lean_ctor_get(v_q_146_, 1);
lean_inc(v_snd_148_);
lean_dec_ref(v_q_146_);
v___x_149_ = lean_nat_add(v_x_143_, v_y_144_);
v___x_150_ = lean_nat_add(v___x_149_, v_z_145_);
lean_dec(v___x_149_);
v___x_151_ = lean_unsigned_to_nat(2u);
v___x_152_ = lean_unsigned_to_nat(1u);
v___x_153_ = lean_nat_shiftr(v___x_150_, v___x_152_);
lean_dec(v___x_150_);
v___x_154_ = lean_nat_mod(v___x_153_, v___x_151_);
lean_dec(v___x_153_);
v___x_155_ = lean_nat_dec_eq(v___x_154_, v___x_152_);
lean_dec(v___x_154_);
v___x_156_ = lean_nat_mul(v___x_151_, v_x_143_);
v___x_157_ = lean_nat_add(v___x_156_, v___x_152_);
lean_dec(v___x_156_);
v___x_158_ = lean_nat_mul(v___x_151_, v_y_144_);
v___x_159_ = lean_nat_add(v___x_158_, v___x_152_);
lean_dec(v___x_158_);
v___x_160_ = lean_nat_mul(v___x_157_, v___x_159_);
lean_dec(v___x_159_);
lean_dec(v___x_157_);
v___x_161_ = lean_nat_mul(v___x_151_, v_z_145_);
v___x_162_ = lean_nat_add(v___x_161_, v___x_152_);
lean_dec(v___x_161_);
v___x_163_ = lean_nat_mul(v___x_160_, v___x_162_);
lean_dec(v___x_162_);
lean_dec(v___x_160_);
v___x_164_ = lean_nat_mul(v___x_163_, v_fst_147_);
lean_dec(v_fst_147_);
lean_dec(v___x_163_);
v___x_165_ = l_G2Num_SixJ_signedSqrtP(v___x_155_, v___x_164_, v_snd_148_, v_P_142_);
lean_dec(v_snd_148_);
lean_dec(v___x_164_);
return v___x_165_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_gFacP___boxed(lean_object* v_F_166_, lean_object* v_P_167_, lean_object* v_x_168_, lean_object* v_y_169_, lean_object* v_z_170_){
_start:
{
lean_object* v_res_171_; 
v_res_171_ = l_G2Num_SixJ_gFacP(v_F_166_, v_P_167_, v_x_168_, v_y_169_, v_z_170_);
lean_dec(v_z_170_);
lean_dec(v_y_169_);
lean_dec(v_x_168_);
lean_dec(v_P_167_);
lean_dec_ref(v_F_166_);
return v_res_171_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_G2Num_SixJCore(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_G2Num_SixJCore2(uint8_t builtin) {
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
res = initialize_G2Num_SixJCore(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
