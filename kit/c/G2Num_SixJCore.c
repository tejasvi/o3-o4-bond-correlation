// Lean compiler output
// Module: G2Num.SixJCore
// Imports: public import Init public meta import Init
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
lean_object* l_List_range(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_List_foldr___at___00Lean_Omega_IntList_sum_spec__0(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
LEAN_EXPORT uint8_t l_G2Num_SixJ_triadB(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_triadB___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_fact(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_fact___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_SixJ_factTable_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_SixJ_factTable_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_factTable(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_factTable___boxed(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_racahTermG(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_racahTermG___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00G2Num_SixJ_racahIntG_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00G2Num_SixJ_racahIntG_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_List_sum___at___00G2Num_SixJ_racahIntG_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_sum___at___00G2Num_SixJ_racahIntG_spec__1___closed__0;
LEAN_EXPORT lean_object* l_List_sum___at___00G2Num_SixJ_racahIntG_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_sum___at___00G2Num_SixJ_racahIntG_spec__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_racahIntG(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_racahIntG___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_racahInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_racahInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjSqQ___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjSqQ___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjSqQ___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjSqQ___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_G2Num_SixJ_sixjSqQ___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_G2Num_SixJ_sixjSqQ___closed__0 = (const lean_object*)&l_G2Num_SixJ_sixjSqQ___closed__0_value;
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjSqQ(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjSqQ___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjSqP(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjSqP___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_sort3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_encCols(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_encCols___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_canonKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_canonKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_decodeKey(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_SixJ_decodeKey___boxed(lean_object*);
LEAN_EXPORT uint8_t l_G2Num_SixJ_triadB(lean_object* v_a_1_, lean_object* v_b_2_, lean_object* v_c_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; uint8_t v___x_9_; 
v___x_4_ = lean_nat_add(v_a_1_, v_b_2_);
v___x_5_ = lean_nat_add(v___x_4_, v_c_3_);
v___x_6_ = lean_unsigned_to_nat(2u);
v___x_7_ = lean_nat_mod(v___x_5_, v___x_6_);
lean_dec(v___x_5_);
v___x_8_ = lean_unsigned_to_nat(0u);
v___x_9_ = lean_nat_dec_eq(v___x_7_, v___x_8_);
lean_dec(v___x_7_);
if (v___x_9_ == 0)
{
lean_dec(v___x_4_);
return v___x_9_;
}
else
{
lean_object* v___x_10_; uint8_t v___x_11_; 
v___x_10_ = lean_nat_add(v_b_2_, v_c_3_);
v___x_11_ = lean_nat_dec_le(v_a_1_, v___x_10_);
lean_dec(v___x_10_);
if (v___x_11_ == 0)
{
lean_dec(v___x_4_);
return v___x_11_;
}
else
{
lean_object* v___x_12_; uint8_t v___x_13_; 
v___x_12_ = lean_nat_add(v_a_1_, v_c_3_);
v___x_13_ = lean_nat_dec_le(v_b_2_, v___x_12_);
lean_dec(v___x_12_);
if (v___x_13_ == 0)
{
lean_dec(v___x_4_);
return v___x_13_;
}
else
{
uint8_t v___x_14_; 
v___x_14_ = lean_nat_dec_le(v_c_3_, v___x_4_);
lean_dec(v___x_4_);
return v___x_14_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_triadB___boxed(lean_object* v_a_15_, lean_object* v_b_16_, lean_object* v_c_17_){
_start:
{
uint8_t v_res_18_; lean_object* v_r_19_; 
v_res_18_ = l_G2Num_SixJ_triadB(v_a_15_, v_b_16_, v_c_17_);
lean_dec(v_c_17_);
lean_dec(v_b_16_);
lean_dec(v_a_15_);
v_r_19_ = lean_box(v_res_18_);
return v_r_19_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_fact(lean_object* v_x_20_){
_start:
{
lean_object* v_zero_21_; uint8_t v_isZero_22_; 
v_zero_21_ = lean_unsigned_to_nat(0u);
v_isZero_22_ = lean_nat_dec_eq(v_x_20_, v_zero_21_);
if (v_isZero_22_ == 1)
{
lean_object* v___x_23_; 
v___x_23_ = lean_unsigned_to_nat(1u);
return v___x_23_;
}
else
{
lean_object* v_one_24_; lean_object* v_n_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; 
v_one_24_ = lean_unsigned_to_nat(1u);
v_n_25_ = lean_nat_sub(v_x_20_, v_one_24_);
v___x_26_ = lean_nat_add(v_n_25_, v_one_24_);
v___x_27_ = l_G2Num_SixJ_fact(v_n_25_);
lean_dec(v_n_25_);
v___x_28_ = lean_nat_mul(v___x_26_, v___x_27_);
lean_dec(v___x_27_);
lean_dec(v___x_26_);
return v___x_28_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_fact___boxed(lean_object* v_x_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l_G2Num_SixJ_fact(v_x_29_);
lean_dec(v_x_29_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_SixJ_factTable_spec__0(size_t v_sz_31_, size_t v_i_32_, lean_object* v_bs_33_){
_start:
{
uint8_t v___x_34_; 
v___x_34_ = lean_usize_dec_lt(v_i_32_, v_sz_31_);
if (v___x_34_ == 0)
{
return v_bs_33_;
}
else
{
lean_object* v_v_35_; lean_object* v___x_36_; lean_object* v_bs_x27_37_; lean_object* v___x_38_; size_t v___x_39_; size_t v___x_40_; lean_object* v___x_41_; 
v_v_35_ = lean_array_uget(v_bs_33_, v_i_32_);
v___x_36_ = lean_unsigned_to_nat(0u);
v_bs_x27_37_ = lean_array_uset(v_bs_33_, v_i_32_, v___x_36_);
v___x_38_ = l_G2Num_SixJ_fact(v_v_35_);
lean_dec(v_v_35_);
v___x_39_ = ((size_t)1ULL);
v___x_40_ = lean_usize_add(v_i_32_, v___x_39_);
v___x_41_ = lean_array_uset(v_bs_x27_37_, v_i_32_, v___x_38_);
v_i_32_ = v___x_40_;
v_bs_33_ = v___x_41_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_SixJ_factTable_spec__0___boxed(lean_object* v_sz_43_, lean_object* v_i_44_, lean_object* v_bs_45_){
_start:
{
size_t v_sz_boxed_46_; size_t v_i_boxed_47_; lean_object* v_res_48_; 
v_sz_boxed_46_ = lean_unbox_usize(v_sz_43_);
lean_dec(v_sz_43_);
v_i_boxed_47_ = lean_unbox_usize(v_i_44_);
lean_dec(v_i_44_);
v_res_48_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_SixJ_factTable_spec__0(v_sz_boxed_46_, v_i_boxed_47_, v_bs_45_);
return v_res_48_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_factTable(lean_object* v_m_49_){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; size_t v_sz_54_; size_t v___x_55_; lean_object* v___x_56_; 
v___x_50_ = lean_unsigned_to_nat(1u);
v___x_51_ = lean_nat_add(v_m_49_, v___x_50_);
v___x_52_ = l_List_range(v___x_51_);
v___x_53_ = lean_array_mk(v___x_52_);
v_sz_54_ = lean_array_size(v___x_53_);
v___x_55_ = ((size_t)0ULL);
v___x_56_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00G2Num_SixJ_factTable_spec__0(v_sz_54_, v___x_55_, v___x_53_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_factTable___boxed(lean_object* v_m_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_G2Num_SixJ_factTable(v_m_57_);
lean_dec(v_m_57_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_racahTermG(lean_object* v_F_59_, lean_object* v_x1_60_, lean_object* v_x2_61_, lean_object* v_x3_62_, lean_object* v_x4_63_, lean_object* v_y1_64_, lean_object* v_y2_65_, lean_object* v_y3_66_, lean_object* v_zl_67_, lean_object* v_zh_68_, lean_object* v_z_69_){
_start:
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v_t_115_; lean_object* v___x_116_; lean_object* v___x_117_; uint8_t v___x_118_; 
v___x_70_ = lean_unsigned_to_nat(0u);
v___x_71_ = lean_unsigned_to_nat(1u);
v___x_72_ = lean_nat_add(v_z_69_, v___x_71_);
v___x_73_ = lean_array_get_borrowed(v___x_70_, v_F_59_, v___x_72_);
lean_dec(v___x_72_);
v___x_74_ = lean_nat_sub(v_zh_68_, v_x1_60_);
v___x_75_ = lean_array_get_borrowed(v___x_70_, v_F_59_, v___x_74_);
lean_dec(v___x_74_);
v___x_76_ = lean_nat_sub(v_z_69_, v_x1_60_);
v___x_77_ = lean_array_get_borrowed(v___x_70_, v_F_59_, v___x_76_);
lean_dec(v___x_76_);
v___x_78_ = lean_nat_div(v___x_75_, v___x_77_);
v___x_79_ = lean_nat_mul(v___x_73_, v___x_78_);
lean_dec(v___x_78_);
v___x_80_ = lean_nat_sub(v_zh_68_, v_x2_61_);
v___x_81_ = lean_array_get_borrowed(v___x_70_, v_F_59_, v___x_80_);
lean_dec(v___x_80_);
v___x_82_ = lean_nat_sub(v_z_69_, v_x2_61_);
v___x_83_ = lean_array_get_borrowed(v___x_70_, v_F_59_, v___x_82_);
lean_dec(v___x_82_);
v___x_84_ = lean_nat_div(v___x_81_, v___x_83_);
v___x_85_ = lean_nat_mul(v___x_79_, v___x_84_);
lean_dec(v___x_84_);
lean_dec(v___x_79_);
v___x_86_ = lean_nat_sub(v_zh_68_, v_x3_62_);
v___x_87_ = lean_array_get_borrowed(v___x_70_, v_F_59_, v___x_86_);
lean_dec(v___x_86_);
v___x_88_ = lean_nat_sub(v_z_69_, v_x3_62_);
v___x_89_ = lean_array_get_borrowed(v___x_70_, v_F_59_, v___x_88_);
lean_dec(v___x_88_);
v___x_90_ = lean_nat_div(v___x_87_, v___x_89_);
v___x_91_ = lean_nat_mul(v___x_85_, v___x_90_);
lean_dec(v___x_90_);
lean_dec(v___x_85_);
v___x_92_ = lean_nat_sub(v_zh_68_, v_x4_63_);
v___x_93_ = lean_array_get_borrowed(v___x_70_, v_F_59_, v___x_92_);
lean_dec(v___x_92_);
v___x_94_ = lean_nat_sub(v_z_69_, v_x4_63_);
v___x_95_ = lean_array_get_borrowed(v___x_70_, v_F_59_, v___x_94_);
lean_dec(v___x_94_);
v___x_96_ = lean_nat_div(v___x_93_, v___x_95_);
v___x_97_ = lean_nat_mul(v___x_91_, v___x_96_);
lean_dec(v___x_96_);
lean_dec(v___x_91_);
v___x_98_ = lean_nat_sub(v_y1_64_, v_zl_67_);
v___x_99_ = lean_array_get_borrowed(v___x_70_, v_F_59_, v___x_98_);
lean_dec(v___x_98_);
v___x_100_ = lean_nat_sub(v_y1_64_, v_z_69_);
v___x_101_ = lean_array_get_borrowed(v___x_70_, v_F_59_, v___x_100_);
lean_dec(v___x_100_);
v___x_102_ = lean_nat_div(v___x_99_, v___x_101_);
v___x_103_ = lean_nat_mul(v___x_97_, v___x_102_);
lean_dec(v___x_102_);
lean_dec(v___x_97_);
v___x_104_ = lean_nat_sub(v_y2_65_, v_zl_67_);
v___x_105_ = lean_array_get_borrowed(v___x_70_, v_F_59_, v___x_104_);
lean_dec(v___x_104_);
v___x_106_ = lean_nat_sub(v_y2_65_, v_z_69_);
v___x_107_ = lean_array_get_borrowed(v___x_70_, v_F_59_, v___x_106_);
lean_dec(v___x_106_);
v___x_108_ = lean_nat_div(v___x_105_, v___x_107_);
v___x_109_ = lean_nat_mul(v___x_103_, v___x_108_);
lean_dec(v___x_108_);
lean_dec(v___x_103_);
v___x_110_ = lean_nat_sub(v_y3_66_, v_zl_67_);
v___x_111_ = lean_array_get_borrowed(v___x_70_, v_F_59_, v___x_110_);
lean_dec(v___x_110_);
v___x_112_ = lean_nat_sub(v_y3_66_, v_z_69_);
v___x_113_ = lean_array_get_borrowed(v___x_70_, v_F_59_, v___x_112_);
lean_dec(v___x_112_);
v___x_114_ = lean_nat_div(v___x_111_, v___x_113_);
v_t_115_ = lean_nat_mul(v___x_109_, v___x_114_);
lean_dec(v___x_114_);
lean_dec(v___x_109_);
v___x_116_ = lean_unsigned_to_nat(2u);
v___x_117_ = lean_nat_mod(v_z_69_, v___x_116_);
v___x_118_ = lean_nat_dec_eq(v___x_117_, v___x_70_);
lean_dec(v___x_117_);
if (v___x_118_ == 0)
{
lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_119_ = lean_nat_to_int(v_t_115_);
v___x_120_ = lean_int_neg(v___x_119_);
lean_dec(v___x_119_);
return v___x_120_;
}
else
{
lean_object* v___x_121_; 
v___x_121_ = lean_nat_to_int(v_t_115_);
return v___x_121_;
}
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_racahTermG___boxed(lean_object* v_F_122_, lean_object* v_x1_123_, lean_object* v_x2_124_, lean_object* v_x3_125_, lean_object* v_x4_126_, lean_object* v_y1_127_, lean_object* v_y2_128_, lean_object* v_y3_129_, lean_object* v_zl_130_, lean_object* v_zh_131_, lean_object* v_z_132_){
_start:
{
lean_object* v_res_133_; 
v_res_133_ = l_G2Num_SixJ_racahTermG(v_F_122_, v_x1_123_, v_x2_124_, v_x3_125_, v_x4_126_, v_y1_127_, v_y2_128_, v_y3_129_, v_zl_130_, v_zh_131_, v_z_132_);
lean_dec(v_z_132_);
lean_dec(v_zh_131_);
lean_dec(v_zl_130_);
lean_dec(v_y3_129_);
lean_dec(v_y2_128_);
lean_dec(v_y1_127_);
lean_dec(v_x4_126_);
lean_dec(v_x3_125_);
lean_dec(v_x2_124_);
lean_dec(v_x1_123_);
lean_dec_ref(v_F_122_);
return v_res_133_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00G2Num_SixJ_racahIntG_spec__0(lean_object* v___y_134_, lean_object* v_F_135_, lean_object* v_x1_136_, lean_object* v_x2_137_, lean_object* v_x3_138_, lean_object* v_x4_139_, lean_object* v_y1_140_, lean_object* v_y2_141_, lean_object* v_y3_142_, lean_object* v___y_143_, lean_object* v_a_144_, lean_object* v_a_145_){
_start:
{
if (lean_obj_tag(v_a_144_) == 0)
{
lean_object* v___x_146_; 
v___x_146_ = l_List_reverse___redArg(v_a_145_);
return v___x_146_;
}
else
{
lean_object* v_head_147_; lean_object* v_tail_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_158_; 
v_head_147_ = lean_ctor_get(v_a_144_, 0);
v_tail_148_ = lean_ctor_get(v_a_144_, 1);
v_isSharedCheck_158_ = !lean_is_exclusive(v_a_144_);
if (v_isSharedCheck_158_ == 0)
{
v___x_150_ = v_a_144_;
v_isShared_151_ = v_isSharedCheck_158_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_tail_148_);
lean_inc(v_head_147_);
lean_dec(v_a_144_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_158_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_155_; 
v___x_152_ = lean_nat_add(v___y_134_, v_head_147_);
lean_dec(v_head_147_);
v___x_153_ = l_G2Num_SixJ_racahTermG(v_F_135_, v_x1_136_, v_x2_137_, v_x3_138_, v_x4_139_, v_y1_140_, v_y2_141_, v_y3_142_, v___y_134_, v___y_143_, v___x_152_);
lean_dec(v___x_152_);
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 1, v_a_145_);
lean_ctor_set(v___x_150_, 0, v___x_153_);
v___x_155_ = v___x_150_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_157_; 
v_reuseFailAlloc_157_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_157_, 0, v___x_153_);
lean_ctor_set(v_reuseFailAlloc_157_, 1, v_a_145_);
v___x_155_ = v_reuseFailAlloc_157_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
v_a_144_ = v_tail_148_;
v_a_145_ = v___x_155_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00G2Num_SixJ_racahIntG_spec__0___boxed(lean_object* v___y_159_, lean_object* v_F_160_, lean_object* v_x1_161_, lean_object* v_x2_162_, lean_object* v_x3_163_, lean_object* v_x4_164_, lean_object* v_y1_165_, lean_object* v_y2_166_, lean_object* v_y3_167_, lean_object* v___y_168_, lean_object* v_a_169_, lean_object* v_a_170_){
_start:
{
lean_object* v_res_171_; 
v_res_171_ = l_List_mapTR_loop___at___00G2Num_SixJ_racahIntG_spec__0(v___y_159_, v_F_160_, v_x1_161_, v_x2_162_, v_x3_163_, v_x4_164_, v_y1_165_, v_y2_166_, v_y3_167_, v___y_168_, v_a_169_, v_a_170_);
lean_dec(v___y_168_);
lean_dec(v_y3_167_);
lean_dec(v_y2_166_);
lean_dec(v_y1_165_);
lean_dec(v_x4_164_);
lean_dec(v_x3_163_);
lean_dec(v_x2_162_);
lean_dec(v_x1_161_);
lean_dec_ref(v_F_160_);
lean_dec(v___y_159_);
return v_res_171_;
}
}
static lean_object* _init_l_List_sum___at___00G2Num_SixJ_racahIntG_spec__1___closed__0(void){
_start:
{
lean_object* v___x_172_; lean_object* v___x_173_; 
v___x_172_ = lean_unsigned_to_nat(0u);
v___x_173_ = lean_nat_to_int(v___x_172_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l_List_sum___at___00G2Num_SixJ_racahIntG_spec__1(lean_object* v_l_174_){
_start:
{
lean_object* v___x_175_; lean_object* v___x_176_; 
v___x_175_ = lean_obj_once(&l_List_sum___at___00G2Num_SixJ_racahIntG_spec__1___closed__0, &l_List_sum___at___00G2Num_SixJ_racahIntG_spec__1___closed__0_once, _init_l_List_sum___at___00G2Num_SixJ_racahIntG_spec__1___closed__0);
v___x_176_ = l_List_foldr___at___00Lean_Omega_IntList_sum_spec__0(v___x_175_, v_l_174_);
return v___x_176_;
}
}
LEAN_EXPORT lean_object* l_List_sum___at___00G2Num_SixJ_racahIntG_spec__1___boxed(lean_object* v_l_177_){
_start:
{
lean_object* v_res_178_; 
v_res_178_ = l_List_sum___at___00G2Num_SixJ_racahIntG_spec__1(v_l_177_);
lean_dec(v_l_177_);
return v_res_178_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_racahIntG(lean_object* v_F_179_, lean_object* v_x1_180_, lean_object* v_x2_181_, lean_object* v_x3_182_, lean_object* v_x4_183_, lean_object* v_y1_184_, lean_object* v_y2_185_, lean_object* v_y3_186_){
_start:
{
lean_object* v___x_187_; lean_object* v___y_189_; lean_object* v___y_190_; lean_object* v___y_220_; lean_object* v___y_221_; lean_object* v___y_224_; lean_object* v___y_227_; lean_object* v___y_228_; lean_object* v___y_231_; uint8_t v___x_233_; 
v___x_187_ = lean_unsigned_to_nat(0u);
v___x_233_ = lean_nat_dec_le(v_x1_180_, v_x2_181_);
if (v___x_233_ == 0)
{
v___y_231_ = v_x1_180_;
goto v___jp_230_;
}
else
{
v___y_231_ = v_x2_181_;
goto v___jp_230_;
}
v___jp_188_:
{
lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v_K_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; 
v___x_191_ = lean_nat_sub(v___y_190_, v_x1_180_);
v___x_192_ = lean_array_get_borrowed(v___x_187_, v_F_179_, v___x_191_);
lean_dec(v___x_191_);
v___x_193_ = lean_nat_sub(v___y_190_, v_x2_181_);
v___x_194_ = lean_array_get_borrowed(v___x_187_, v_F_179_, v___x_193_);
lean_dec(v___x_193_);
v___x_195_ = lean_nat_mul(v___x_192_, v___x_194_);
v___x_196_ = lean_nat_sub(v___y_190_, v_x3_182_);
v___x_197_ = lean_array_get_borrowed(v___x_187_, v_F_179_, v___x_196_);
lean_dec(v___x_196_);
v___x_198_ = lean_nat_mul(v___x_195_, v___x_197_);
lean_dec(v___x_195_);
v___x_199_ = lean_nat_sub(v___y_190_, v_x4_183_);
v___x_200_ = lean_array_get_borrowed(v___x_187_, v_F_179_, v___x_199_);
lean_dec(v___x_199_);
v___x_201_ = lean_nat_mul(v___x_198_, v___x_200_);
lean_dec(v___x_198_);
v___x_202_ = lean_nat_sub(v_y1_184_, v___y_189_);
v___x_203_ = lean_array_get_borrowed(v___x_187_, v_F_179_, v___x_202_);
lean_dec(v___x_202_);
v___x_204_ = lean_nat_mul(v___x_201_, v___x_203_);
lean_dec(v___x_201_);
v___x_205_ = lean_nat_sub(v_y2_185_, v___y_189_);
v___x_206_ = lean_array_get_borrowed(v___x_187_, v_F_179_, v___x_205_);
lean_dec(v___x_205_);
v___x_207_ = lean_nat_mul(v___x_204_, v___x_206_);
lean_dec(v___x_204_);
v___x_208_ = lean_nat_sub(v_y3_186_, v___y_189_);
v___x_209_ = lean_array_get_borrowed(v___x_187_, v_F_179_, v___x_208_);
lean_dec(v___x_208_);
v_K_210_ = lean_nat_mul(v___x_207_, v___x_209_);
lean_dec(v___x_207_);
v___x_211_ = lean_unsigned_to_nat(1u);
v___x_212_ = lean_nat_add(v___y_190_, v___x_211_);
v___x_213_ = lean_nat_sub(v___x_212_, v___y_189_);
lean_dec(v___x_212_);
v___x_214_ = l_List_range(v___x_213_);
v___x_215_ = lean_box(0);
v___x_216_ = l_List_mapTR_loop___at___00G2Num_SixJ_racahIntG_spec__0(v___y_189_, v_F_179_, v_x1_180_, v_x2_181_, v_x3_182_, v_x4_183_, v_y1_184_, v_y2_185_, v_y3_186_, v___y_190_, v___x_214_, v___x_215_);
v___x_217_ = l_List_sum___at___00G2Num_SixJ_racahIntG_spec__1(v___x_216_);
lean_dec(v___x_216_);
v___x_218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_218_, 0, v___x_217_);
lean_ctor_set(v___x_218_, 1, v_K_210_);
return v___x_218_;
}
v___jp_219_:
{
uint8_t v___x_222_; 
v___x_222_ = lean_nat_dec_le(v___y_221_, v_y3_186_);
if (v___x_222_ == 0)
{
v___y_189_ = v___y_220_;
v___y_190_ = v_y3_186_;
goto v___jp_188_;
}
else
{
v___y_189_ = v___y_220_;
v___y_190_ = v___y_221_;
goto v___jp_188_;
}
}
v___jp_223_:
{
uint8_t v___x_225_; 
v___x_225_ = lean_nat_dec_le(v_y1_184_, v_y2_185_);
if (v___x_225_ == 0)
{
v___y_220_ = v___y_224_;
v___y_221_ = v_y2_185_;
goto v___jp_219_;
}
else
{
v___y_220_ = v___y_224_;
v___y_221_ = v_y1_184_;
goto v___jp_219_;
}
}
v___jp_226_:
{
uint8_t v___x_229_; 
v___x_229_ = lean_nat_dec_le(v___y_227_, v___y_228_);
if (v___x_229_ == 0)
{
v___y_224_ = v___y_227_;
goto v___jp_223_;
}
else
{
v___y_224_ = v___y_228_;
goto v___jp_223_;
}
}
v___jp_230_:
{
uint8_t v___x_232_; 
v___x_232_ = lean_nat_dec_le(v_x3_182_, v_x4_183_);
if (v___x_232_ == 0)
{
v___y_227_ = v___y_231_;
v___y_228_ = v_x3_182_;
goto v___jp_226_;
}
else
{
v___y_227_ = v___y_231_;
v___y_228_ = v_x4_183_;
goto v___jp_226_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_racahIntG___boxed(lean_object* v_F_234_, lean_object* v_x1_235_, lean_object* v_x2_236_, lean_object* v_x3_237_, lean_object* v_x4_238_, lean_object* v_y1_239_, lean_object* v_y2_240_, lean_object* v_y3_241_){
_start:
{
lean_object* v_res_242_; 
v_res_242_ = l_G2Num_SixJ_racahIntG(v_F_234_, v_x1_235_, v_x2_236_, v_x3_237_, v_x4_238_, v_y1_239_, v_y2_240_, v_y3_241_);
lean_dec(v_y3_241_);
lean_dec(v_y2_240_);
lean_dec(v_y1_239_);
lean_dec(v_x4_238_);
lean_dec(v_x3_237_);
lean_dec(v_x2_236_);
lean_dec(v_x1_235_);
lean_dec_ref(v_F_234_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_racahInt(lean_object* v_F_243_, lean_object* v_a_244_, lean_object* v_b_245_, lean_object* v_c_246_, lean_object* v_d_247_, lean_object* v_e_248_, lean_object* v_f_249_){
_start:
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; 
v___x_250_ = lean_nat_add(v_a_244_, v_b_245_);
v___x_251_ = lean_nat_add(v___x_250_, v_c_246_);
v___x_252_ = lean_unsigned_to_nat(1u);
v___x_253_ = lean_nat_shiftr(v___x_251_, v___x_252_);
lean_dec(v___x_251_);
v___x_254_ = lean_nat_add(v_a_244_, v_e_248_);
v___x_255_ = lean_nat_add(v___x_254_, v_f_249_);
lean_dec(v___x_254_);
v___x_256_ = lean_nat_shiftr(v___x_255_, v___x_252_);
lean_dec(v___x_255_);
v___x_257_ = lean_nat_add(v_d_247_, v_b_245_);
v___x_258_ = lean_nat_add(v___x_257_, v_f_249_);
lean_dec(v___x_257_);
v___x_259_ = lean_nat_shiftr(v___x_258_, v___x_252_);
lean_dec(v___x_258_);
v___x_260_ = lean_nat_add(v_d_247_, v_e_248_);
v___x_261_ = lean_nat_add(v___x_260_, v_c_246_);
lean_dec(v___x_260_);
v___x_262_ = lean_nat_shiftr(v___x_261_, v___x_252_);
lean_dec(v___x_261_);
v___x_263_ = lean_nat_add(v___x_250_, v_d_247_);
lean_dec(v___x_250_);
v___x_264_ = lean_nat_add(v___x_263_, v_e_248_);
lean_dec(v___x_263_);
v___x_265_ = lean_nat_shiftr(v___x_264_, v___x_252_);
lean_dec(v___x_264_);
v___x_266_ = lean_nat_add(v_b_245_, v_c_246_);
v___x_267_ = lean_nat_add(v___x_266_, v_e_248_);
lean_dec(v___x_266_);
v___x_268_ = lean_nat_add(v___x_267_, v_f_249_);
lean_dec(v___x_267_);
v___x_269_ = lean_nat_shiftr(v___x_268_, v___x_252_);
lean_dec(v___x_268_);
v___x_270_ = lean_nat_add(v_c_246_, v_a_244_);
v___x_271_ = lean_nat_add(v___x_270_, v_f_249_);
lean_dec(v___x_270_);
v___x_272_ = lean_nat_add(v___x_271_, v_d_247_);
lean_dec(v___x_271_);
v___x_273_ = lean_nat_shiftr(v___x_272_, v___x_252_);
lean_dec(v___x_272_);
v___x_274_ = l_G2Num_SixJ_racahIntG(v_F_243_, v___x_253_, v___x_256_, v___x_259_, v___x_262_, v___x_265_, v___x_269_, v___x_273_);
lean_dec(v___x_273_);
lean_dec(v___x_269_);
lean_dec(v___x_265_);
lean_dec(v___x_262_);
lean_dec(v___x_259_);
lean_dec(v___x_256_);
lean_dec(v___x_253_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_racahInt___boxed(lean_object* v_F_275_, lean_object* v_a_276_, lean_object* v_b_277_, lean_object* v_c_278_, lean_object* v_d_279_, lean_object* v_e_280_, lean_object* v_f_281_){
_start:
{
lean_object* v_res_282_; 
v_res_282_ = l_G2Num_SixJ_racahInt(v_F_275_, v_a_276_, v_b_277_, v_c_278_, v_d_279_, v_e_280_, v_f_281_);
lean_dec(v_f_281_);
lean_dec(v_e_280_);
lean_dec(v_d_279_);
lean_dec(v_c_278_);
lean_dec(v_b_277_);
lean_dec(v_a_276_);
lean_dec_ref(v_F_275_);
return v_res_282_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjSqQ___lam__0(lean_object* v___x_283_, lean_object* v_F_284_, lean_object* v_x_285_, lean_object* v_y_286_, lean_object* v_w_287_){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_288_ = lean_nat_add(v_x_285_, v_y_286_);
v___x_289_ = lean_nat_sub(v___x_288_, v_w_287_);
lean_dec(v___x_288_);
v___x_290_ = lean_unsigned_to_nat(1u);
v___x_291_ = lean_nat_shiftr(v___x_289_, v___x_290_);
lean_dec(v___x_289_);
v___x_292_ = lean_array_get_borrowed(v___x_283_, v_F_284_, v___x_291_);
lean_dec(v___x_291_);
v___x_293_ = lean_nat_add(v_x_285_, v_w_287_);
v___x_294_ = lean_nat_sub(v___x_293_, v_y_286_);
lean_dec(v___x_293_);
v___x_295_ = lean_nat_shiftr(v___x_294_, v___x_290_);
lean_dec(v___x_294_);
v___x_296_ = lean_array_get_borrowed(v___x_283_, v_F_284_, v___x_295_);
lean_dec(v___x_295_);
v___x_297_ = lean_nat_mul(v___x_292_, v___x_296_);
v___x_298_ = lean_nat_add(v_y_286_, v_w_287_);
v___x_299_ = lean_nat_sub(v___x_298_, v_x_285_);
lean_dec(v___x_298_);
v___x_300_ = lean_nat_shiftr(v___x_299_, v___x_290_);
lean_dec(v___x_299_);
v___x_301_ = lean_array_get_borrowed(v___x_283_, v_F_284_, v___x_300_);
lean_dec(v___x_300_);
v___x_302_ = lean_nat_mul(v___x_297_, v___x_301_);
lean_dec(v___x_297_);
return v___x_302_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjSqQ___lam__0___boxed(lean_object* v___x_303_, lean_object* v_F_304_, lean_object* v_x_305_, lean_object* v_y_306_, lean_object* v_w_307_){
_start:
{
lean_object* v_res_308_; 
v_res_308_ = l_G2Num_SixJ_sixjSqQ___lam__0(v___x_303_, v_F_304_, v_x_305_, v_y_306_, v_w_307_);
lean_dec(v_w_307_);
lean_dec(v_y_306_);
lean_dec(v_x_305_);
lean_dec_ref(v_F_304_);
lean_dec(v___x_303_);
return v_res_308_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjSqQ___lam__1(lean_object* v___x_309_, lean_object* v_F_310_, lean_object* v_x_311_, lean_object* v_y_312_, lean_object* v_w_313_){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_314_ = lean_nat_add(v_x_311_, v_y_312_);
v___x_315_ = lean_nat_add(v___x_314_, v_w_313_);
lean_dec(v___x_314_);
v___x_316_ = lean_unsigned_to_nat(1u);
v___x_317_ = lean_nat_shiftr(v___x_315_, v___x_316_);
lean_dec(v___x_315_);
v___x_318_ = lean_nat_add(v___x_317_, v___x_316_);
lean_dec(v___x_317_);
v___x_319_ = lean_array_get_borrowed(v___x_309_, v_F_310_, v___x_318_);
lean_dec(v___x_318_);
lean_inc(v___x_319_);
return v___x_319_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjSqQ___lam__1___boxed(lean_object* v___x_320_, lean_object* v_F_321_, lean_object* v_x_322_, lean_object* v_y_323_, lean_object* v_w_324_){
_start:
{
lean_object* v_res_325_; 
v_res_325_ = l_G2Num_SixJ_sixjSqQ___lam__1(v___x_320_, v_F_321_, v_x_322_, v_y_323_, v_w_324_);
lean_dec(v_w_324_);
lean_dec(v_y_323_);
lean_dec(v_x_322_);
lean_dec_ref(v_F_321_);
lean_dec(v___x_320_);
return v_res_325_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjSqQ(lean_object* v_F_329_, lean_object* v_a_330_, lean_object* v_b_331_, lean_object* v_c_332_, lean_object* v_d_333_, lean_object* v_e_334_, lean_object* v_f_335_){
_start:
{
lean_object* v___x_338_; uint8_t v___y_340_; uint8_t v___x_372_; 
v___x_338_ = lean_unsigned_to_nat(0u);
v___x_372_ = l_G2Num_SixJ_triadB(v_a_330_, v_b_331_, v_c_332_);
if (v___x_372_ == 0)
{
v___y_340_ = v___x_372_;
goto v___jp_339_;
}
else
{
uint8_t v___x_373_; 
v___x_373_ = l_G2Num_SixJ_triadB(v_a_330_, v_e_334_, v_f_335_);
v___y_340_ = v___x_373_;
goto v___jp_339_;
}
v___jp_336_:
{
lean_object* v___x_337_; 
v___x_337_ = ((lean_object*)(l_G2Num_SixJ_sixjSqQ___closed__0));
return v___x_337_;
}
v___jp_339_:
{
if (v___y_340_ == 0)
{
goto v___jp_336_;
}
else
{
uint8_t v___x_341_; 
v___x_341_ = l_G2Num_SixJ_triadB(v_d_333_, v_b_331_, v_f_335_);
if (v___x_341_ == 0)
{
goto v___jp_336_;
}
else
{
uint8_t v___x_342_; 
v___x_342_ = l_G2Num_SixJ_triadB(v_d_333_, v_e_334_, v_c_332_);
if (v___x_342_ == 0)
{
goto v___jp_336_;
}
else
{
lean_object* v_r_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v_fst_346_; lean_object* v_snd_347_; lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_371_; 
v_r_343_ = l_G2Num_SixJ_racahInt(v_F_329_, v_a_330_, v_b_331_, v_c_332_, v_d_333_, v_e_334_, v_f_335_);
v___x_344_ = l_G2Num_SixJ_sixjSqQ___lam__0(v___x_338_, v_F_329_, v_a_330_, v_b_331_, v_c_332_);
v___x_345_ = l_G2Num_SixJ_sixjSqQ___lam__0(v___x_338_, v_F_329_, v_a_330_, v_e_334_, v_f_335_);
v_fst_346_ = lean_ctor_get(v_r_343_, 0);
v_snd_347_ = lean_ctor_get(v_r_343_, 1);
v_isSharedCheck_371_ = !lean_is_exclusive(v_r_343_);
if (v_isSharedCheck_371_ == 0)
{
v___x_349_ = v_r_343_;
v_isShared_350_ = v_isSharedCheck_371_;
goto v_resetjp_348_;
}
else
{
lean_inc(v_snd_347_);
lean_inc(v_fst_346_);
lean_dec(v_r_343_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_371_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_369_; 
v___x_351_ = l_G2Num_SixJ_sixjSqQ___lam__0(v___x_338_, v_F_329_, v_d_333_, v_b_331_, v_f_335_);
v___x_352_ = lean_nat_mul(v___x_344_, v___x_345_);
lean_dec(v___x_345_);
lean_dec(v___x_344_);
v___x_353_ = lean_nat_mul(v___x_352_, v___x_351_);
lean_dec(v___x_351_);
lean_dec(v___x_352_);
v___x_354_ = l_G2Num_SixJ_sixjSqQ___lam__0(v___x_338_, v_F_329_, v_d_333_, v_e_334_, v_c_332_);
v___x_355_ = lean_nat_mul(v___x_353_, v___x_354_);
lean_dec(v___x_354_);
lean_dec(v___x_353_);
v___x_356_ = lean_nat_abs(v_fst_346_);
lean_dec(v_fst_346_);
v___x_357_ = lean_nat_mul(v___x_356_, v___x_356_);
lean_dec(v___x_356_);
v___x_358_ = lean_nat_mul(v___x_355_, v___x_357_);
lean_dec(v___x_357_);
lean_dec(v___x_355_);
v___x_359_ = l_G2Num_SixJ_sixjSqQ___lam__1(v___x_338_, v_F_329_, v_a_330_, v_b_331_, v_c_332_);
v___x_360_ = l_G2Num_SixJ_sixjSqQ___lam__1(v___x_338_, v_F_329_, v_a_330_, v_e_334_, v_f_335_);
v___x_361_ = lean_nat_mul(v___x_359_, v___x_360_);
lean_dec(v___x_360_);
lean_dec(v___x_359_);
v___x_362_ = l_G2Num_SixJ_sixjSqQ___lam__1(v___x_338_, v_F_329_, v_d_333_, v_b_331_, v_f_335_);
v___x_363_ = lean_nat_mul(v___x_361_, v___x_362_);
lean_dec(v___x_362_);
lean_dec(v___x_361_);
v___x_364_ = l_G2Num_SixJ_sixjSqQ___lam__1(v___x_338_, v_F_329_, v_d_333_, v_e_334_, v_c_332_);
v___x_365_ = lean_nat_mul(v___x_363_, v___x_364_);
lean_dec(v___x_364_);
lean_dec(v___x_363_);
v___x_366_ = lean_nat_mul(v_snd_347_, v_snd_347_);
lean_dec(v_snd_347_);
v___x_367_ = lean_nat_mul(v___x_365_, v___x_366_);
lean_dec(v___x_366_);
lean_dec(v___x_365_);
if (v_isShared_350_ == 0)
{
lean_ctor_set(v___x_349_, 1, v___x_367_);
lean_ctor_set(v___x_349_, 0, v___x_358_);
v___x_369_ = v___x_349_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_370_; 
v_reuseFailAlloc_370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_370_, 0, v___x_358_);
lean_ctor_set(v_reuseFailAlloc_370_, 1, v___x_367_);
v___x_369_ = v_reuseFailAlloc_370_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
return v___x_369_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjSqQ___boxed(lean_object* v_F_374_, lean_object* v_a_375_, lean_object* v_b_376_, lean_object* v_c_377_, lean_object* v_d_378_, lean_object* v_e_379_, lean_object* v_f_380_){
_start:
{
lean_object* v_res_381_; 
v_res_381_ = l_G2Num_SixJ_sixjSqQ(v_F_374_, v_a_375_, v_b_376_, v_c_377_, v_d_378_, v_e_379_, v_f_380_);
lean_dec(v_f_380_);
lean_dec(v_e_379_);
lean_dec(v_d_378_);
lean_dec(v_c_377_);
lean_dec(v_b_376_);
lean_dec(v_a_375_);
lean_dec_ref(v_F_374_);
return v_res_381_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjSqP(lean_object* v_F_382_, lean_object* v_P_383_, lean_object* v_a_384_, lean_object* v_b_385_, lean_object* v_c_386_, lean_object* v_d_387_, lean_object* v_e_388_, lean_object* v_f_389_){
_start:
{
lean_object* v_q_390_; lean_object* v_fst_391_; lean_object* v_snd_392_; lean_object* v___x_394_; uint8_t v_isShared_395_; uint8_t v_isSharedCheck_407_; 
v_q_390_ = l_G2Num_SixJ_sixjSqQ(v_F_382_, v_a_384_, v_b_385_, v_c_386_, v_d_387_, v_e_388_, v_f_389_);
v_fst_391_ = lean_ctor_get(v_q_390_, 0);
v_snd_392_ = lean_ctor_get(v_q_390_, 1);
v_isSharedCheck_407_ = !lean_is_exclusive(v_q_390_);
if (v_isSharedCheck_407_ == 0)
{
v___x_394_ = v_q_390_;
v_isShared_395_ = v_isSharedCheck_407_;
goto v_resetjp_393_;
}
else
{
lean_inc(v_snd_392_);
lean_inc(v_fst_391_);
lean_dec(v_q_390_);
v___x_394_ = lean_box(0);
v_isShared_395_ = v_isSharedCheck_407_;
goto v_resetjp_393_;
}
v_resetjp_393_:
{
lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_405_; 
v___x_396_ = lean_unsigned_to_nat(2u);
v___x_397_ = lean_nat_pow(v___x_396_, v_P_383_);
v___x_398_ = lean_nat_mul(v_fst_391_, v___x_397_);
lean_dec(v___x_397_);
lean_dec(v_fst_391_);
v___x_399_ = lean_nat_div(v___x_398_, v_snd_392_);
v___x_400_ = lean_nat_add(v___x_398_, v_snd_392_);
lean_dec(v___x_398_);
v___x_401_ = lean_unsigned_to_nat(1u);
v___x_402_ = lean_nat_sub(v___x_400_, v___x_401_);
lean_dec(v___x_400_);
v___x_403_ = lean_nat_div(v___x_402_, v_snd_392_);
lean_dec(v_snd_392_);
lean_dec(v___x_402_);
if (v_isShared_395_ == 0)
{
lean_ctor_set(v___x_394_, 1, v___x_403_);
lean_ctor_set(v___x_394_, 0, v___x_399_);
v___x_405_ = v___x_394_;
goto v_reusejp_404_;
}
else
{
lean_object* v_reuseFailAlloc_406_; 
v_reuseFailAlloc_406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_406_, 0, v___x_399_);
lean_ctor_set(v_reuseFailAlloc_406_, 1, v___x_403_);
v___x_405_ = v_reuseFailAlloc_406_;
goto v_reusejp_404_;
}
v_reusejp_404_:
{
return v___x_405_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_sixjSqP___boxed(lean_object* v_F_408_, lean_object* v_P_409_, lean_object* v_a_410_, lean_object* v_b_411_, lean_object* v_c_412_, lean_object* v_d_413_, lean_object* v_e_414_, lean_object* v_f_415_){
_start:
{
lean_object* v_res_416_; 
v_res_416_ = l_G2Num_SixJ_sixjSqP(v_F_408_, v_P_409_, v_a_410_, v_b_411_, v_c_412_, v_d_413_, v_e_414_, v_f_415_);
lean_dec(v_f_415_);
lean_dec(v_e_414_);
lean_dec(v_d_413_);
lean_dec(v_c_412_);
lean_dec(v_b_411_);
lean_dec(v_a_410_);
lean_dec(v_P_409_);
lean_dec_ref(v_F_408_);
return v_res_416_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_sort3(lean_object* v_x_417_, lean_object* v_y_418_, lean_object* v_z_419_){
_start:
{
uint8_t v___x_420_; 
v___x_420_ = lean_nat_dec_le(v_x_417_, v_y_418_);
if (v___x_420_ == 0)
{
uint8_t v___x_421_; 
v___x_421_ = lean_nat_dec_le(v_x_417_, v_z_419_);
if (v___x_421_ == 0)
{
uint8_t v___x_422_; 
v___x_422_ = lean_nat_dec_le(v_y_418_, v_z_419_);
if (v___x_422_ == 0)
{
lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_423_, 0, v_y_418_);
lean_ctor_set(v___x_423_, 1, v_x_417_);
v___x_424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_424_, 0, v_z_419_);
lean_ctor_set(v___x_424_, 1, v___x_423_);
return v___x_424_;
}
else
{
lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_425_, 0, v_z_419_);
lean_ctor_set(v___x_425_, 1, v_x_417_);
v___x_426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_426_, 0, v_y_418_);
lean_ctor_set(v___x_426_, 1, v___x_425_);
return v___x_426_;
}
}
else
{
lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_427_, 0, v_x_417_);
lean_ctor_set(v___x_427_, 1, v_z_419_);
v___x_428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_428_, 0, v_y_418_);
lean_ctor_set(v___x_428_, 1, v___x_427_);
return v___x_428_;
}
}
else
{
uint8_t v___x_429_; 
v___x_429_ = lean_nat_dec_le(v_y_418_, v_z_419_);
if (v___x_429_ == 0)
{
uint8_t v___x_430_; 
v___x_430_ = lean_nat_dec_le(v_x_417_, v_z_419_);
if (v___x_430_ == 0)
{
lean_object* v___x_431_; lean_object* v___x_432_; 
v___x_431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_431_, 0, v_x_417_);
lean_ctor_set(v___x_431_, 1, v_y_418_);
v___x_432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_432_, 0, v_z_419_);
lean_ctor_set(v___x_432_, 1, v___x_431_);
return v___x_432_;
}
else
{
lean_object* v___x_433_; lean_object* v___x_434_; 
v___x_433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_433_, 0, v_z_419_);
lean_ctor_set(v___x_433_, 1, v_y_418_);
v___x_434_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_434_, 0, v_x_417_);
lean_ctor_set(v___x_434_, 1, v___x_433_);
return v___x_434_;
}
}
else
{
lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_435_, 0, v_y_418_);
lean_ctor_set(v___x_435_, 1, v_z_419_);
v___x_436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_436_, 0, v_x_417_);
lean_ctor_set(v___x_436_, 1, v___x_435_);
return v___x_436_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_encCols(lean_object* v_t1_437_, lean_object* v_b1_438_, lean_object* v_t2_439_, lean_object* v_b2_440_, lean_object* v_t3_441_, lean_object* v_b3_442_){
_start:
{
lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v_s_450_; lean_object* v_snd_451_; lean_object* v_fst_452_; lean_object* v_fst_453_; lean_object* v_snd_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; 
v___x_443_ = lean_unsigned_to_nat(128u);
v___x_444_ = lean_nat_mul(v_t1_437_, v___x_443_);
v___x_445_ = lean_nat_add(v___x_444_, v_b1_438_);
lean_dec(v___x_444_);
v___x_446_ = lean_nat_mul(v_t2_439_, v___x_443_);
v___x_447_ = lean_nat_add(v___x_446_, v_b2_440_);
lean_dec(v___x_446_);
v___x_448_ = lean_nat_mul(v_t3_441_, v___x_443_);
v___x_449_ = lean_nat_add(v___x_448_, v_b3_442_);
lean_dec(v___x_448_);
v_s_450_ = l_G2Num_SixJ_sort3(v___x_445_, v___x_447_, v___x_449_);
v_snd_451_ = lean_ctor_get(v_s_450_, 1);
lean_inc(v_snd_451_);
v_fst_452_ = lean_ctor_get(v_s_450_, 0);
lean_inc(v_fst_452_);
lean_dec_ref(v_s_450_);
v_fst_453_ = lean_ctor_get(v_snd_451_, 0);
lean_inc(v_fst_453_);
v_snd_454_ = lean_ctor_get(v_snd_451_, 1);
lean_inc(v_snd_454_);
lean_dec(v_snd_451_);
v___x_455_ = lean_unsigned_to_nat(7u);
v___x_456_ = lean_nat_shiftr(v_fst_452_, v___x_455_);
v___x_457_ = lean_nat_mul(v___x_456_, v___x_443_);
lean_dec(v___x_456_);
v___x_458_ = lean_nat_shiftr(v_fst_453_, v___x_455_);
v___x_459_ = lean_nat_add(v___x_457_, v___x_458_);
lean_dec(v___x_458_);
lean_dec(v___x_457_);
v___x_460_ = lean_nat_mul(v___x_459_, v___x_443_);
lean_dec(v___x_459_);
v___x_461_ = lean_nat_shiftr(v_snd_454_, v___x_455_);
v___x_462_ = lean_nat_add(v___x_460_, v___x_461_);
lean_dec(v___x_461_);
lean_dec(v___x_460_);
v___x_463_ = lean_nat_mul(v___x_462_, v___x_443_);
lean_dec(v___x_462_);
v___x_464_ = lean_nat_mod(v_fst_452_, v___x_443_);
lean_dec(v_fst_452_);
v___x_465_ = lean_nat_add(v___x_463_, v___x_464_);
lean_dec(v___x_464_);
lean_dec(v___x_463_);
v___x_466_ = lean_nat_mul(v___x_465_, v___x_443_);
lean_dec(v___x_465_);
v___x_467_ = lean_nat_mod(v_fst_453_, v___x_443_);
lean_dec(v_fst_453_);
v___x_468_ = lean_nat_add(v___x_466_, v___x_467_);
lean_dec(v___x_467_);
lean_dec(v___x_466_);
v___x_469_ = lean_nat_mul(v___x_468_, v___x_443_);
lean_dec(v___x_468_);
v___x_470_ = lean_nat_mod(v_snd_454_, v___x_443_);
lean_dec(v_snd_454_);
v___x_471_ = lean_nat_add(v___x_469_, v___x_470_);
lean_dec(v___x_470_);
lean_dec(v___x_469_);
return v___x_471_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_encCols___boxed(lean_object* v_t1_472_, lean_object* v_b1_473_, lean_object* v_t2_474_, lean_object* v_b2_475_, lean_object* v_t3_476_, lean_object* v_b3_477_){
_start:
{
lean_object* v_res_478_; 
v_res_478_ = l_G2Num_SixJ_encCols(v_t1_472_, v_b1_473_, v_t2_474_, v_b2_475_, v_t3_476_, v_b3_477_);
lean_dec(v_b3_477_);
lean_dec(v_t3_476_);
lean_dec(v_b2_475_);
lean_dec(v_t2_474_);
lean_dec(v_b1_473_);
lean_dec(v_t1_472_);
return v_res_478_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_canonKey(lean_object* v_a_479_, lean_object* v_b_480_, lean_object* v_c_481_, lean_object* v_d_482_, lean_object* v_e_483_, lean_object* v_f_484_){
_start:
{
lean_object* v___y_486_; lean_object* v___y_487_; lean_object* v___y_490_; lean_object* v___x_494_; lean_object* v___x_495_; uint8_t v___x_496_; 
v___x_494_ = l_G2Num_SixJ_encCols(v_a_479_, v_d_482_, v_b_480_, v_e_483_, v_c_481_, v_f_484_);
v___x_495_ = l_G2Num_SixJ_encCols(v_d_482_, v_a_479_, v_e_483_, v_b_480_, v_c_481_, v_f_484_);
v___x_496_ = lean_nat_dec_le(v___x_494_, v___x_495_);
if (v___x_496_ == 0)
{
lean_dec(v___x_494_);
v___y_490_ = v___x_495_;
goto v___jp_489_;
}
else
{
lean_dec(v___x_495_);
v___y_490_ = v___x_494_;
goto v___jp_489_;
}
v___jp_485_:
{
uint8_t v___x_488_; 
v___x_488_ = lean_nat_dec_le(v___y_486_, v___y_487_);
if (v___x_488_ == 0)
{
lean_dec(v___y_486_);
return v___y_487_;
}
else
{
lean_dec(v___y_487_);
return v___y_486_;
}
}
v___jp_489_:
{
lean_object* v___x_491_; lean_object* v___x_492_; uint8_t v___x_493_; 
v___x_491_ = l_G2Num_SixJ_encCols(v_d_482_, v_a_479_, v_b_480_, v_e_483_, v_f_484_, v_c_481_);
v___x_492_ = l_G2Num_SixJ_encCols(v_a_479_, v_d_482_, v_e_483_, v_b_480_, v_f_484_, v_c_481_);
v___x_493_ = lean_nat_dec_le(v___x_491_, v___x_492_);
if (v___x_493_ == 0)
{
lean_dec(v___x_491_);
v___y_486_ = v___y_490_;
v___y_487_ = v___x_492_;
goto v___jp_485_;
}
else
{
lean_dec(v___x_492_);
v___y_486_ = v___y_490_;
v___y_487_ = v___x_491_;
goto v___jp_485_;
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_canonKey___boxed(lean_object* v_a_497_, lean_object* v_b_498_, lean_object* v_c_499_, lean_object* v_d_500_, lean_object* v_e_501_, lean_object* v_f_502_){
_start:
{
lean_object* v_res_503_; 
v_res_503_ = l_G2Num_SixJ_canonKey(v_a_497_, v_b_498_, v_c_499_, v_d_500_, v_e_501_, v_f_502_);
lean_dec(v_f_502_);
lean_dec(v_e_501_);
lean_dec(v_d_500_);
lean_dec(v_c_499_);
lean_dec(v_b_498_);
lean_dec(v_a_497_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_decodeKey(lean_object* v_k_504_){
_start:
{
lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; 
v___x_505_ = lean_unsigned_to_nat(128u);
v___x_506_ = lean_unsigned_to_nat(35u);
v___x_507_ = lean_nat_shiftr(v_k_504_, v___x_506_);
v___x_508_ = lean_nat_mod(v___x_507_, v___x_505_);
lean_dec(v___x_507_);
v___x_509_ = lean_unsigned_to_nat(28u);
v___x_510_ = lean_nat_shiftr(v_k_504_, v___x_509_);
v___x_511_ = lean_nat_mod(v___x_510_, v___x_505_);
lean_dec(v___x_510_);
v___x_512_ = lean_unsigned_to_nat(21u);
v___x_513_ = lean_nat_shiftr(v_k_504_, v___x_512_);
v___x_514_ = lean_nat_mod(v___x_513_, v___x_505_);
lean_dec(v___x_513_);
v___x_515_ = lean_unsigned_to_nat(14u);
v___x_516_ = lean_nat_shiftr(v_k_504_, v___x_515_);
v___x_517_ = lean_nat_mod(v___x_516_, v___x_505_);
lean_dec(v___x_516_);
v___x_518_ = lean_unsigned_to_nat(7u);
v___x_519_ = lean_nat_shiftr(v_k_504_, v___x_518_);
v___x_520_ = lean_nat_mod(v___x_519_, v___x_505_);
lean_dec(v___x_519_);
v___x_521_ = lean_nat_mod(v_k_504_, v___x_505_);
v___x_522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_522_, 0, v___x_520_);
lean_ctor_set(v___x_522_, 1, v___x_521_);
v___x_523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_523_, 0, v___x_517_);
lean_ctor_set(v___x_523_, 1, v___x_522_);
v___x_524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_524_, 0, v___x_514_);
lean_ctor_set(v___x_524_, 1, v___x_523_);
v___x_525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_525_, 0, v___x_511_);
lean_ctor_set(v___x_525_, 1, v___x_524_);
v___x_526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_526_, 0, v___x_508_);
lean_ctor_set(v___x_526_, 1, v___x_525_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_G2Num_SixJ_decodeKey___boxed(lean_object* v_k_527_){
_start:
{
lean_object* v_res_528_; 
v_res_528_ = l_G2Num_SixJ_decodeKey(v_k_527_);
lean_dec(v_k_527_);
return v_res_528_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_G2Num_SixJCore(uint8_t builtin) {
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
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
