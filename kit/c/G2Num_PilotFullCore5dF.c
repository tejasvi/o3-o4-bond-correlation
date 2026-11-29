// Lean compiler output
// Module: G2Num.PilotFullCore5dF
// Imports: public import Init public meta import Init public import G2Num.PilotFullCore5dBF public import G2Num.PilotFullCore5d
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
lean_object* l_G2Num_PilotF5d_negc5(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5d_00x22__45(lean_object*);
extern lean_object* l_G2Num_PilotF5c_SQ;
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t l_G2Num_PilotF5d_parityOk5(lean_object*);
uint8_t l_G2Num_PilotF5d_ok2__5(lean_object*, lean_object*);
uint8_t l_G2Num_PilotF5d_ok3__5(lean_object*, lean_object*);
uint8_t l_G2Num_PilotF5d_ok4__5(lean_object*, lean_object*);
uint8_t l_G2Num_PilotF5d_setupOk5(lean_object*);
lean_object* l_G2Num_PilotF5d_splitOf(lean_object*);
lean_object* l_G2Num_PilotF5d_r0Of(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5d_r1Of(lean_object*);
uint8_t l_G2Num_PilotF5d_frameOk5(lean_object*);
lean_object* l_G2Num_PilotF5d_r2Of(lean_object*);
uint8_t l_G2Num_PilotF5d_gapsOk5(lean_object*);
lean_object* l_G2Num_PilotF5d_r3Of(lean_object*);
lean_object* l_G2Num_PilotF5d_deepFold5(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_G2Num_PilotF5d_dataF5(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5d_pairLoop5(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5d_c65(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_G2Num_PilotF5d_orderOk5(lean_object*);
lean_object* l_G2Num_PilotF5d_convLo5(lean_object*);
uint8_t l_G2Num_PilotF5d_schurOk25(lean_object*);
lean_object* l_G2Num_PilotF5d_r4Of(lean_object*);
uint8_t l_G2Num_PilotF5d_angleOk5(lean_object*);
lean_object* l_G2Num_PilotF5d_r5OfF(lean_object*);
lean_object* l_G2Num_PilotF5d_it5(lean_object*);
lean_object* l_G2Num_PilotF5d_data05(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5d_r6Of(lean_object*, lean_object*, lean_object*);
uint8_t l_G2Num_PilotF5d_truncClassOk5(lean_object*);
uint8_t l_G2Num_PilotF5d_vertNormOk5(lean_object*);
uint8_t l_G2Num_PilotF5d_truncOk5(lean_object*);
uint8_t l_G2Num_PilotF5d_schurOk15(lean_object*);
static lean_once_cell_t l_G2Num_PilotF5d_verdict5F___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_PilotF5d_verdict5F___closed__0;
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_verdict5F(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_verdict5F___boxed(lean_object*);
static lean_object* _init_l_G2Num_PilotF5d_verdict5F___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; 
v___x_1_ = lean_unsigned_to_nat(0u);
v___x_2_ = lean_nat_to_int(v___x_1_);
return v___x_2_;
}
}
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_verdict5F(lean_object* v_iv_3_){
_start:
{
lean_object* v___y_5_; lean_object* v___y_6_; lean_object* v___y_7_; lean_object* v___y_8_; lean_object* v___y_9_; lean_object* v___y_19_; lean_object* v___y_20_; lean_object* v___y_21_; lean_object* v___y_22_; lean_object* v___y_23_; lean_object* v___y_24_; lean_object* v___y_25_; lean_object* v___y_26_; lean_object* v___y_27_; lean_object* v___y_28_; uint8_t v___y_29_; lean_object* v___y_30_; uint8_t v___y_31_; uint8_t v___x_39_; 
lean_inc_ref(v_iv_3_);
v___x_39_ = l_G2Num_PilotF5d_setupOk5(v_iv_3_);
if (v___x_39_ == 0)
{
lean_dec_ref(v_iv_3_);
return v___x_39_;
}
else
{
lean_object* v_x_40_; lean_object* v_snd_41_; lean_object* v_fst_42_; lean_object* v_fst_43_; lean_object* v_snd_44_; lean_object* v___x_45_; lean_object* v_e1_46_; uint8_t v___x_47_; 
lean_inc_ref(v_iv_3_);
v_x_40_ = l_G2Num_PilotF5d_splitOf(v_iv_3_);
v_snd_41_ = lean_ctor_get(v_x_40_, 1);
lean_inc(v_snd_41_);
v_fst_42_ = lean_ctor_get(v_x_40_, 0);
lean_inc(v_fst_42_);
lean_dec_ref(v_x_40_);
v_fst_43_ = lean_ctor_get(v_snd_41_, 0);
lean_inc(v_fst_43_);
v_snd_44_ = lean_ctor_get(v_snd_41_, 1);
lean_inc(v_snd_44_);
lean_dec(v_snd_41_);
v___x_45_ = l_G2Num_PilotF5d_r0Of(v_iv_3_, v_fst_42_, v_fst_43_, v_snd_44_);
v_e1_46_ = l_G2Num_PilotF5d_r1Of(v___x_45_);
lean_inc_ref(v_e1_46_);
v___x_47_ = l_G2Num_PilotF5d_frameOk5(v_e1_46_);
if (v___x_47_ == 0)
{
lean_dec_ref(v_e1_46_);
return v___x_47_;
}
else
{
lean_object* v_e2_48_; uint8_t v___x_49_; 
v_e2_48_ = l_G2Num_PilotF5d_r2Of(v_e1_46_);
lean_inc_ref(v_e2_48_);
v___x_49_ = l_G2Num_PilotF5d_gapsOk5(v_e2_48_);
if (v___x_49_ == 0)
{
lean_dec_ref(v_e2_48_);
return v___x_49_;
}
else
{
lean_object* v_e3_50_; lean_object* v___y_52_; lean_object* v___y_53_; lean_object* v___y_54_; uint8_t v___y_55_; uint8_t v___y_87_; uint8_t v___x_101_; 
v_e3_50_ = l_G2Num_PilotF5d_r3Of(v_e2_48_);
v___x_101_ = l_G2Num_PilotF5d_truncOk5(v_e3_50_);
if (v___x_101_ == 0)
{
v___y_87_ = v___x_101_;
goto v___jp_86_;
}
else
{
uint8_t v___x_102_; 
lean_inc_ref(v_e3_50_);
v___x_102_ = l_G2Num_PilotF5d_schurOk15(v_e3_50_);
v___y_87_ = v___x_102_;
goto v___jp_86_;
}
v___jp_51_:
{
if (v___y_55_ == 0)
{
lean_dec_ref(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec_ref(v___y_52_);
lean_dec_ref(v_e3_50_);
return v___y_55_;
}
else
{
lean_object* v___x_56_; 
lean_inc_ref(v___y_54_);
v___x_56_ = l_G2Num_PilotF5d_deepFold5(v___y_54_);
if (lean_obj_tag(v___x_56_) == 0)
{
uint8_t v___x_57_; 
lean_dec_ref(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec_ref(v___y_52_);
lean_dec_ref(v_e3_50_);
v___x_57_ = 0;
return v___x_57_;
}
else
{
lean_object* v_val_58_; lean_object* v_snd_59_; lean_object* v_fst_60_; lean_object* v_fst_61_; lean_object* v_snd_62_; lean_object* v___x_63_; lean_object* v___x_64_; uint8_t v___x_65_; 
v_val_58_ = lean_ctor_get(v___x_56_, 0);
lean_inc(v_val_58_);
lean_dec_ref_known(v___x_56_, 1);
v_snd_59_ = lean_ctor_get(v_val_58_, 1);
lean_inc(v_snd_59_);
v_fst_60_ = lean_ctor_get(v_val_58_, 0);
lean_inc(v_fst_60_);
lean_dec(v_val_58_);
v_fst_61_ = lean_ctor_get(v_snd_59_, 0);
lean_inc(v_fst_61_);
v_snd_62_ = lean_ctor_get(v_snd_59_, 1);
lean_inc(v_snd_62_);
lean_dec(v_snd_59_);
v___x_63_ = lean_unsigned_to_nat(0u);
v___x_64_ = lean_obj_once(&l_G2Num_PilotF5d_verdict5F___closed__0, &l_G2Num_PilotF5d_verdict5F___closed__0_once, _init_l_G2Num_PilotF5d_verdict5F___closed__0);
v___x_65_ = lean_int_dec_lt(v___x_64_, v_fst_61_);
if (v___x_65_ == 0)
{
lean_dec(v_snd_62_);
lean_dec(v_fst_61_);
lean_dec(v_fst_60_);
lean_dec_ref(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec_ref(v___y_52_);
lean_dec_ref(v_e3_50_);
return v___x_65_;
}
else
{
uint8_t v___x_66_; 
v___x_66_ = lean_int_dec_lt(v___x_64_, v_snd_62_);
if (v___x_66_ == 0)
{
lean_dec(v_snd_62_);
lean_dec(v_fst_61_);
lean_dec(v_fst_60_);
lean_dec_ref(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec_ref(v___y_52_);
lean_dec_ref(v_e3_50_);
return v___x_66_;
}
else
{
lean_object* v_c_67_; lean_object* v_dataF_68_; lean_object* v___x_69_; lean_object* v_snd_70_; lean_object* v_snd_71_; lean_object* v_snd_72_; lean_object* v_fst_73_; lean_object* v_fst_74_; lean_object* v_fst_75_; lean_object* v_fst_76_; lean_object* v_snd_77_; lean_object* v___x_78_; 
v_c_67_ = lean_ctor_get(v___y_53_, 1);
lean_inc_ref(v_c_67_);
lean_inc(v_snd_62_);
lean_inc(v_fst_61_);
lean_inc(v_fst_60_);
lean_inc_ref_n(v___y_54_, 2);
v_dataF_68_ = l_G2Num_PilotF5d_dataF5(v___y_54_, v_fst_60_, v_fst_61_, v_snd_62_);
lean_inc_ref(v___y_53_);
v___x_69_ = l_G2Num_PilotF5d_pairLoop5(v___y_53_, v_dataF_68_);
v_snd_70_ = lean_ctor_get(v___x_69_, 1);
lean_inc(v_snd_70_);
v_snd_71_ = lean_ctor_get(v_snd_70_, 1);
lean_inc(v_snd_71_);
v_snd_72_ = lean_ctor_get(v_snd_71_, 1);
lean_inc(v_snd_72_);
v_fst_73_ = lean_ctor_get(v___x_69_, 0);
lean_inc(v_fst_73_);
lean_dec_ref(v___x_69_);
v_fst_74_ = lean_ctor_get(v_snd_70_, 0);
lean_inc(v_fst_74_);
lean_dec(v_snd_70_);
v_fst_75_ = lean_ctor_get(v_snd_71_, 0);
lean_inc(v_fst_75_);
lean_dec(v_snd_71_);
v_fst_76_ = lean_ctor_get(v_snd_72_, 0);
lean_inc(v_fst_76_);
v_snd_77_ = lean_ctor_get(v_snd_72_, 1);
lean_inc(v_snd_77_);
lean_dec(v_snd_72_);
v___x_78_ = l_G2Num_PilotF5d_c65(v___y_54_, v_dataF_68_, v_fst_60_, v_fst_61_, v_snd_62_, v_snd_77_);
lean_dec(v_fst_60_);
if (lean_obj_tag(v___x_78_) == 0)
{
uint8_t v___x_79_; 
lean_dec(v_fst_76_);
lean_dec(v_fst_75_);
lean_dec(v_fst_74_);
lean_dec(v_fst_73_);
lean_dec_ref(v_dataF_68_);
lean_dec_ref(v_c_67_);
lean_dec_ref(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec_ref(v___y_52_);
lean_dec_ref(v_e3_50_);
v___x_79_ = 0;
return v___x_79_;
}
else
{
lean_object* v_val_80_; uint8_t v___x_81_; 
v_val_80_ = lean_ctor_get(v___x_78_, 0);
lean_inc(v_val_80_);
lean_dec_ref_known(v___x_78_, 1);
lean_inc_ref(v_e3_50_);
v___x_81_ = l_G2Num_PilotF5d_orderOk5(v_e3_50_);
if (v___x_81_ == 0)
{
uint8_t v___x_82_; 
lean_dec_ref(v_e3_50_);
v___x_82_ = lean_unbox(v_val_80_);
lean_dec(v_val_80_);
v___y_19_ = v_fst_76_;
v___y_20_ = v___y_52_;
v___y_21_ = v_fst_74_;
v___y_22_ = v_fst_73_;
v___y_23_ = v___y_53_;
v___y_24_ = v_dataF_68_;
v___y_25_ = v___x_63_;
v___y_26_ = v_fst_75_;
v___y_27_ = v___y_54_;
v___y_28_ = v_c_67_;
v___y_29_ = v___x_82_;
v___y_30_ = v___x_64_;
v___y_31_ = v___x_81_;
goto v___jp_18_;
}
else
{
lean_object* v___x_83_; uint8_t v___x_84_; uint8_t v___x_85_; 
v___x_83_ = l_G2Num_PilotF5d_convLo5(v_e3_50_);
v___x_84_ = lean_int_dec_lt(v___x_64_, v___x_83_);
lean_dec(v___x_83_);
v___x_85_ = lean_unbox(v_val_80_);
lean_dec(v_val_80_);
v___y_19_ = v_fst_76_;
v___y_20_ = v___y_52_;
v___y_21_ = v_fst_74_;
v___y_22_ = v_fst_73_;
v___y_23_ = v___y_53_;
v___y_24_ = v_dataF_68_;
v___y_25_ = v___x_63_;
v___y_26_ = v_fst_75_;
v___y_27_ = v___y_54_;
v___y_28_ = v_c_67_;
v___y_29_ = v___x_85_;
v___y_30_ = v___x_64_;
v___y_31_ = v___x_84_;
goto v___jp_18_;
}
}
}
}
}
}
}
v___jp_86_:
{
if (v___y_87_ == 0)
{
lean_dec_ref(v_e3_50_);
return v___y_87_;
}
else
{
uint8_t v___x_88_; 
lean_inc_ref(v_e3_50_);
v___x_88_ = l_G2Num_PilotF5d_schurOk25(v_e3_50_);
if (v___x_88_ == 0)
{
lean_dec_ref(v_e3_50_);
return v___x_88_;
}
else
{
lean_object* v_e4_89_; uint8_t v___x_90_; 
lean_inc_ref(v_e3_50_);
v_e4_89_ = l_G2Num_PilotF5d_r4Of(v_e3_50_);
v___x_90_ = l_G2Num_PilotF5d_angleOk5(v_e4_89_);
if (v___x_90_ == 0)
{
lean_dec_ref(v_e4_89_);
lean_dec_ref(v_e3_50_);
return v___x_90_;
}
else
{
lean_object* v_e5_91_; lean_object* v___x_92_; 
lean_inc_ref(v_e4_89_);
v_e5_91_ = l_G2Num_PilotF5d_r5OfF(v_e4_89_);
lean_inc_ref(v_e5_91_);
v___x_92_ = l_G2Num_PilotF5d_it5(v_e5_91_);
if (lean_obj_tag(v___x_92_) == 0)
{
uint8_t v___x_93_; 
lean_dec_ref(v_e5_91_);
lean_dec_ref(v_e4_89_);
lean_dec_ref(v_e3_50_);
v___x_93_ = 0;
return v___x_93_;
}
else
{
lean_object* v_val_94_; lean_object* v___x_95_; 
v_val_94_ = lean_ctor_get(v___x_92_, 0);
lean_inc_n(v_val_94_, 2);
lean_dec_ref_known(v___x_92_, 1);
lean_inc_ref(v_e5_91_);
v___x_95_ = l_G2Num_PilotF5d_data05(v_e5_91_, v_val_94_);
if (lean_obj_tag(v___x_95_) == 0)
{
uint8_t v___x_96_; 
lean_dec(v_val_94_);
lean_dec_ref(v_e5_91_);
lean_dec_ref(v_e4_89_);
lean_dec_ref(v_e3_50_);
v___x_96_ = 0;
return v___x_96_;
}
else
{
lean_object* v_val_97_; lean_object* v_f_98_; uint8_t v___x_99_; 
v_val_97_ = lean_ctor_get(v___x_95_, 0);
lean_inc(v_val_97_);
lean_dec_ref_known(v___x_95_, 1);
lean_inc_ref(v_e5_91_);
v_f_98_ = l_G2Num_PilotF5d_r6Of(v_e5_91_, v_val_94_, v_val_97_);
lean_inc_ref(v_f_98_);
v___x_99_ = l_G2Num_PilotF5d_truncClassOk5(v_f_98_);
if (v___x_99_ == 0)
{
v___y_52_ = v_e4_89_;
v___y_53_ = v_e5_91_;
v___y_54_ = v_f_98_;
v___y_55_ = v___x_99_;
goto v___jp_51_;
}
else
{
uint8_t v___x_100_; 
lean_inc_ref(v_f_98_);
v___x_100_ = l_G2Num_PilotF5d_vertNormOk5(v_f_98_);
v___y_52_ = v_e4_89_;
v___y_53_ = v_e5_91_;
v___y_54_ = v_f_98_;
v___y_55_ = v___x_100_;
goto v___jp_51_;
}
}
}
}
}
}
}
}
}
}
v___jp_4_:
{
lean_object* v___x_10_; uint8_t v___x_11_; 
v___x_10_ = l_G2Num_PilotF5d_negc5(v___y_9_);
v___x_11_ = lean_nat_dec_eq(v___x_10_, v___y_8_);
lean_dec(v___x_10_);
if (v___x_11_ == 0)
{
lean_dec_ref(v___y_7_);
lean_dec_ref(v___y_6_);
lean_dec(v___y_5_);
return v___x_11_;
}
else
{
lean_object* v___x_12_; lean_object* v___x_13_; uint8_t v___x_14_; 
v___x_12_ = l_G2Num_PilotF5d_00x22__45(v___y_6_);
v___x_13_ = l_G2Num_PilotF5c_SQ;
v___x_14_ = lean_int_dec_lt(v___x_12_, v___x_13_);
lean_dec(v___x_12_);
if (v___x_14_ == 0)
{
lean_dec_ref(v___y_7_);
lean_dec(v___y_5_);
return v___x_14_;
}
else
{
lean_object* v___x_15_; uint8_t v___x_16_; 
v___x_15_ = lean_unsigned_to_nat(1u);
v___x_16_ = lean_nat_dec_le(v___y_5_, v___x_15_);
lean_dec(v___y_5_);
if (v___x_16_ == 0)
{
lean_dec_ref(v___y_7_);
return v___x_16_;
}
else
{
uint8_t v___x_17_; 
v___x_17_ = l_G2Num_PilotF5d_parityOk5(v___y_7_);
return v___x_17_;
}
}
}
}
v___jp_18_:
{
if (v___y_31_ == 0)
{
lean_dec_ref(v___y_28_);
lean_dec_ref(v___y_27_);
lean_dec(v___y_26_);
lean_dec_ref(v___y_24_);
lean_dec_ref(v___y_23_);
lean_dec(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
return v___y_31_;
}
else
{
uint8_t v___x_32_; 
v___x_32_ = l_G2Num_PilotF5d_ok2__5(v___y_28_, v___y_24_);
if (v___x_32_ == 0)
{
lean_dec_ref(v___y_28_);
lean_dec_ref(v___y_27_);
lean_dec(v___y_26_);
lean_dec_ref(v___y_24_);
lean_dec_ref(v___y_23_);
lean_dec(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
return v___x_32_;
}
else
{
uint8_t v___x_33_; 
v___x_33_ = l_G2Num_PilotF5d_ok3__5(v___y_28_, v___y_24_);
if (v___x_33_ == 0)
{
lean_dec_ref(v___y_28_);
lean_dec_ref(v___y_27_);
lean_dec(v___y_26_);
lean_dec_ref(v___y_24_);
lean_dec_ref(v___y_23_);
lean_dec(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
return v___x_33_;
}
else
{
uint8_t v___x_34_; 
v___x_34_ = l_G2Num_PilotF5d_ok4__5(v___y_28_, v___y_24_);
lean_dec_ref(v___y_24_);
lean_dec_ref(v___y_28_);
if (v___x_34_ == 0)
{
lean_dec_ref(v___y_27_);
lean_dec(v___y_26_);
lean_dec_ref(v___y_23_);
lean_dec(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
return v___x_34_;
}
else
{
uint8_t v___x_35_; 
v___x_35_ = lean_int_dec_lt(v___y_30_, v___y_21_);
lean_dec(v___y_21_);
if (v___x_35_ == 0)
{
lean_dec_ref(v___y_27_);
lean_dec(v___y_26_);
lean_dec_ref(v___y_23_);
lean_dec(v___y_22_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
return v___x_35_;
}
else
{
uint8_t v___x_36_; 
v___x_36_ = lean_int_dec_lt(v___y_30_, v___y_22_);
lean_dec(v___y_22_);
if (v___x_36_ == 0)
{
lean_dec_ref(v___y_27_);
lean_dec(v___y_26_);
lean_dec_ref(v___y_23_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
return v___x_36_;
}
else
{
uint8_t v___x_37_; 
v___x_37_ = lean_int_dec_lt(v___y_30_, v___y_26_);
lean_dec(v___y_26_);
if (v___x_37_ == 0)
{
lean_dec_ref(v___y_27_);
lean_dec_ref(v___y_23_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
return v___x_37_;
}
else
{
uint8_t v___x_38_; 
v___x_38_ = lean_nat_dec_eq(v___y_19_, v___y_25_);
if (v___x_38_ == 0)
{
if (v___y_29_ == 0)
{
lean_dec_ref(v___y_27_);
lean_dec_ref(v___y_23_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
return v___y_29_;
}
else
{
v___y_5_ = v___y_19_;
v___y_6_ = v___y_20_;
v___y_7_ = v___y_23_;
v___y_8_ = v___y_25_;
v___y_9_ = v___y_27_;
goto v___jp_4_;
}
}
else
{
v___y_5_ = v___y_19_;
v___y_6_ = v___y_20_;
v___y_7_ = v___y_23_;
v___y_8_ = v___y_25_;
v___y_9_ = v___y_27_;
goto v___jp_4_;
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_verdict5F___boxed(lean_object* v_iv_103_){
_start:
{
uint8_t v_res_104_; lean_object* v_r_105_; 
v_res_104_ = l_G2Num_PilotF5d_verdict5F(v_iv_103_);
v_r_105_ = lean_box(v_res_104_);
return v_r_105_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_G2Num_PilotFullCore5dBF(uint8_t builtin);
lean_object* initialize_G2Num_PilotFullCore5d(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_G2Num_PilotFullCore5dF(uint8_t builtin) {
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
res = initialize_G2Num_PilotFullCore5dBF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_G2Num_PilotFullCore5d(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
