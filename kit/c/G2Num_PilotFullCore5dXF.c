// Lean compiler output
// Module: G2Num.PilotFullCore5dXF
// Imports: public import Init public meta import Init public import G2Num.PilotFullCore5dF public import G2Num.PilotFullCore5dX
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
lean_object* lean_nat_to_int(lean_object*);
uint8_t l_G2Num_PilotF5d_setupOk5(lean_object*);
lean_object* l_G2Num_PilotF5d_splitOf(lean_object*);
lean_object* l_G2Num_PilotF5d_r0Of(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5d_r1Of(lean_object*);
uint8_t l_G2Num_PilotF5d_frameOk5(lean_object*);
lean_object* l_G2Num_PilotF5d_r2Of(lean_object*);
uint8_t l_G2Num_PilotF5d_gapsOk5(lean_object*);
lean_object* l_G2Num_PilotF5d_r3Of(lean_object*);
lean_object* l_G2Num_PilotF5d_negc5(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5d_00x22__45(lean_object*);
extern lean_object* l_G2Num_PilotF5c_SQ;
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t l_G2Num_PilotF5d_parityOk5(lean_object*);
uint8_t l_G2Num_PilotF5d_extraOk5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_G2Num_PilotF5d_ok2__5(lean_object*, lean_object*);
uint8_t l_G2Num_PilotF5d_ok3__5(lean_object*, lean_object*);
uint8_t l_G2Num_PilotF5d_ok4__5(lean_object*, lean_object*);
lean_object* l_G2Num_PilotF5d_deepFold5(lean_object*);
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
static lean_once_cell_t l_G2Num_PilotF5d_verdict5xF___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_G2Num_PilotF5d_verdict5xF___closed__0;
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_verdict5xF(lean_object*);
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_verdict5xF___boxed(lean_object*);
static lean_object* _init_l_G2Num_PilotF5d_verdict5xF___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; 
v___x_1_ = lean_unsigned_to_nat(0u);
v___x_2_ = lean_nat_to_int(v___x_1_);
return v___x_2_;
}
}
LEAN_EXPORT uint8_t l_G2Num_PilotF5d_verdict5xF(lean_object* v_iv_3_){
_start:
{
uint8_t v___x_4_; 
lean_inc_ref(v_iv_3_);
v___x_4_ = l_G2Num_PilotF5d_setupOk5(v_iv_3_);
if (v___x_4_ == 0)
{
lean_dec_ref(v_iv_3_);
return v___x_4_;
}
else
{
lean_object* v_x_5_; lean_object* v_snd_6_; lean_object* v_fst_7_; lean_object* v_fst_8_; lean_object* v_snd_9_; lean_object* v___x_10_; lean_object* v_e1_11_; uint8_t v___x_12_; 
lean_inc_ref_n(v_iv_3_, 2);
v_x_5_ = l_G2Num_PilotF5d_splitOf(v_iv_3_);
v_snd_6_ = lean_ctor_get(v_x_5_, 1);
lean_inc(v_snd_6_);
v_fst_7_ = lean_ctor_get(v_x_5_, 0);
lean_inc(v_fst_7_);
lean_dec_ref(v_x_5_);
v_fst_8_ = lean_ctor_get(v_snd_6_, 0);
lean_inc(v_fst_8_);
v_snd_9_ = lean_ctor_get(v_snd_6_, 1);
lean_inc(v_snd_9_);
lean_dec(v_snd_6_);
v___x_10_ = l_G2Num_PilotF5d_r0Of(v_iv_3_, v_fst_7_, v_fst_8_, v_snd_9_);
v_e1_11_ = l_G2Num_PilotF5d_r1Of(v___x_10_);
lean_inc_ref(v_e1_11_);
v___x_12_ = l_G2Num_PilotF5d_frameOk5(v_e1_11_);
if (v___x_12_ == 0)
{
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___x_12_;
}
else
{
lean_object* v_e2_13_; uint8_t v___x_14_; 
lean_inc_ref(v_e1_11_);
v_e2_13_ = l_G2Num_PilotF5d_r2Of(v_e1_11_);
lean_inc_ref(v_e2_13_);
v___x_14_ = l_G2Num_PilotF5d_gapsOk5(v_e2_13_);
if (v___x_14_ == 0)
{
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___x_14_;
}
else
{
lean_object* v_e3_15_; lean_object* v___y_17_; lean_object* v___y_18_; lean_object* v___y_19_; lean_object* v___y_20_; lean_object* v___y_21_; lean_object* v___y_22_; lean_object* v___y_33_; lean_object* v___y_34_; lean_object* v___y_35_; lean_object* v___y_36_; lean_object* v___y_37_; lean_object* v___y_38_; lean_object* v___y_39_; uint8_t v___y_40_; lean_object* v___y_41_; lean_object* v___y_42_; lean_object* v___y_43_; lean_object* v___y_44_; lean_object* v___y_45_; uint8_t v___y_46_; lean_object* v___y_55_; lean_object* v___y_56_; lean_object* v___y_57_; lean_object* v___y_58_; uint8_t v___y_59_; uint8_t v___y_91_; uint8_t v___x_105_; 
lean_inc_ref(v_e2_13_);
v_e3_15_ = l_G2Num_PilotF5d_r3Of(v_e2_13_);
v___x_105_ = l_G2Num_PilotF5d_truncOk5(v_e3_15_);
if (v___x_105_ == 0)
{
v___y_91_ = v___x_105_;
goto v___jp_90_;
}
else
{
uint8_t v___x_106_; 
lean_inc_ref(v_e3_15_);
v___x_106_ = l_G2Num_PilotF5d_schurOk15(v_e3_15_);
v___y_91_ = v___x_106_;
goto v___jp_90_;
}
v___jp_16_:
{
lean_object* v___x_23_; uint8_t v___x_24_; 
v___x_23_ = l_G2Num_PilotF5d_negc5(v___y_22_);
v___x_24_ = lean_nat_dec_eq(v___x_23_, v___y_21_);
lean_dec(v___x_23_);
if (v___x_24_ == 0)
{
lean_dec_ref(v___y_20_);
lean_dec_ref(v___y_19_);
lean_dec(v___y_18_);
lean_dec_ref(v___y_17_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___x_24_;
}
else
{
lean_object* v___x_25_; lean_object* v___x_26_; uint8_t v___x_27_; 
lean_inc_ref(v___y_19_);
v___x_25_ = l_G2Num_PilotF5d_00x22__45(v___y_19_);
v___x_26_ = l_G2Num_PilotF5c_SQ;
v___x_27_ = lean_int_dec_lt(v___x_25_, v___x_26_);
lean_dec(v___x_25_);
if (v___x_27_ == 0)
{
lean_dec_ref(v___y_20_);
lean_dec_ref(v___y_19_);
lean_dec(v___y_18_);
lean_dec_ref(v___y_17_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___x_27_;
}
else
{
lean_object* v___x_28_; uint8_t v___x_29_; 
v___x_28_ = lean_unsigned_to_nat(1u);
v___x_29_ = lean_nat_dec_le(v___y_18_, v___x_28_);
lean_dec(v___y_18_);
if (v___x_29_ == 0)
{
lean_dec_ref(v___y_20_);
lean_dec_ref(v___y_19_);
lean_dec_ref(v___y_17_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___x_29_;
}
else
{
uint8_t v___x_30_; 
lean_inc_ref(v___y_20_);
v___x_30_ = l_G2Num_PilotF5d_parityOk5(v___y_20_);
if (v___x_30_ == 0)
{
lean_dec_ref(v___y_20_);
lean_dec_ref(v___y_19_);
lean_dec_ref(v___y_17_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___x_30_;
}
else
{
uint8_t v___x_31_; 
v___x_31_ = l_G2Num_PilotF5d_extraOk5(v_iv_3_, v_e1_11_, v_e2_13_, v_e3_15_, v___y_19_, v___y_20_, v___y_17_);
lean_dec_ref(v___y_17_);
lean_dec_ref(v___y_20_);
lean_dec_ref(v_iv_3_);
return v___x_31_;
}
}
}
}
}
v___jp_32_:
{
if (v___y_46_ == 0)
{
lean_dec(v___y_45_);
lean_dec_ref(v___y_44_);
lean_dec_ref(v___y_43_);
lean_dec(v___y_42_);
lean_dec_ref(v___y_39_);
lean_dec(v___y_38_);
lean_dec_ref(v___y_37_);
lean_dec(v___y_35_);
lean_dec_ref(v___y_34_);
lean_dec_ref(v___y_33_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___y_46_;
}
else
{
uint8_t v___x_47_; 
v___x_47_ = l_G2Num_PilotF5d_ok2__5(v___y_39_, v___y_43_);
if (v___x_47_ == 0)
{
lean_dec(v___y_45_);
lean_dec_ref(v___y_44_);
lean_dec_ref(v___y_43_);
lean_dec(v___y_42_);
lean_dec_ref(v___y_39_);
lean_dec(v___y_38_);
lean_dec_ref(v___y_37_);
lean_dec(v___y_35_);
lean_dec_ref(v___y_34_);
lean_dec_ref(v___y_33_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___x_47_;
}
else
{
uint8_t v___x_48_; 
v___x_48_ = l_G2Num_PilotF5d_ok3__5(v___y_39_, v___y_43_);
if (v___x_48_ == 0)
{
lean_dec(v___y_45_);
lean_dec_ref(v___y_44_);
lean_dec_ref(v___y_43_);
lean_dec(v___y_42_);
lean_dec_ref(v___y_39_);
lean_dec(v___y_38_);
lean_dec_ref(v___y_37_);
lean_dec(v___y_35_);
lean_dec_ref(v___y_34_);
lean_dec_ref(v___y_33_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___x_48_;
}
else
{
uint8_t v___x_49_; 
v___x_49_ = l_G2Num_PilotF5d_ok4__5(v___y_39_, v___y_43_);
lean_dec_ref(v___y_43_);
lean_dec_ref(v___y_39_);
if (v___x_49_ == 0)
{
lean_dec(v___y_45_);
lean_dec_ref(v___y_44_);
lean_dec(v___y_42_);
lean_dec(v___y_38_);
lean_dec_ref(v___y_37_);
lean_dec(v___y_35_);
lean_dec_ref(v___y_34_);
lean_dec_ref(v___y_33_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___x_49_;
}
else
{
uint8_t v___x_50_; 
v___x_50_ = lean_int_dec_lt(v___y_41_, v___y_35_);
lean_dec(v___y_35_);
if (v___x_50_ == 0)
{
lean_dec(v___y_45_);
lean_dec_ref(v___y_44_);
lean_dec(v___y_42_);
lean_dec(v___y_38_);
lean_dec_ref(v___y_37_);
lean_dec_ref(v___y_34_);
lean_dec_ref(v___y_33_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___x_50_;
}
else
{
uint8_t v___x_51_; 
v___x_51_ = lean_int_dec_lt(v___y_41_, v___y_45_);
lean_dec(v___y_45_);
if (v___x_51_ == 0)
{
lean_dec_ref(v___y_44_);
lean_dec(v___y_42_);
lean_dec(v___y_38_);
lean_dec_ref(v___y_37_);
lean_dec_ref(v___y_34_);
lean_dec_ref(v___y_33_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___x_51_;
}
else
{
uint8_t v___x_52_; 
v___x_52_ = lean_int_dec_lt(v___y_41_, v___y_38_);
lean_dec(v___y_38_);
if (v___x_52_ == 0)
{
lean_dec_ref(v___y_44_);
lean_dec(v___y_42_);
lean_dec_ref(v___y_37_);
lean_dec_ref(v___y_34_);
lean_dec_ref(v___y_33_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___x_52_;
}
else
{
uint8_t v___x_53_; 
v___x_53_ = lean_nat_dec_eq(v___y_42_, v___y_36_);
if (v___x_53_ == 0)
{
if (v___y_40_ == 0)
{
lean_dec_ref(v___y_44_);
lean_dec(v___y_42_);
lean_dec_ref(v___y_37_);
lean_dec_ref(v___y_34_);
lean_dec_ref(v___y_33_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___y_40_;
}
else
{
v___y_17_ = v___y_33_;
v___y_18_ = v___y_42_;
v___y_19_ = v___y_34_;
v___y_20_ = v___y_44_;
v___y_21_ = v___y_36_;
v___y_22_ = v___y_37_;
goto v___jp_16_;
}
}
else
{
v___y_17_ = v___y_33_;
v___y_18_ = v___y_42_;
v___y_19_ = v___y_34_;
v___y_20_ = v___y_44_;
v___y_21_ = v___y_36_;
v___y_22_ = v___y_37_;
goto v___jp_16_;
}
}
}
}
}
}
}
}
}
v___jp_54_:
{
if (v___y_59_ == 0)
{
lean_dec_ref(v___y_58_);
lean_dec_ref(v___y_57_);
lean_dec_ref(v___y_56_);
lean_dec_ref(v___y_55_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___y_59_;
}
else
{
lean_object* v___x_60_; 
lean_inc_ref(v___y_58_);
v___x_60_ = l_G2Num_PilotF5d_deepFold5(v___y_58_);
if (lean_obj_tag(v___x_60_) == 0)
{
uint8_t v___x_61_; 
lean_dec_ref(v___y_58_);
lean_dec_ref(v___y_57_);
lean_dec_ref(v___y_56_);
lean_dec_ref(v___y_55_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
v___x_61_ = 0;
return v___x_61_;
}
else
{
lean_object* v_val_62_; lean_object* v_snd_63_; lean_object* v_fst_64_; lean_object* v_fst_65_; lean_object* v_snd_66_; lean_object* v___x_67_; lean_object* v___x_68_; uint8_t v___x_69_; 
v_val_62_ = lean_ctor_get(v___x_60_, 0);
lean_inc(v_val_62_);
lean_dec_ref_known(v___x_60_, 1);
v_snd_63_ = lean_ctor_get(v_val_62_, 1);
lean_inc(v_snd_63_);
v_fst_64_ = lean_ctor_get(v_val_62_, 0);
lean_inc(v_fst_64_);
lean_dec(v_val_62_);
v_fst_65_ = lean_ctor_get(v_snd_63_, 0);
lean_inc(v_fst_65_);
v_snd_66_ = lean_ctor_get(v_snd_63_, 1);
lean_inc(v_snd_66_);
lean_dec(v_snd_63_);
v___x_67_ = lean_unsigned_to_nat(0u);
v___x_68_ = lean_obj_once(&l_G2Num_PilotF5d_verdict5xF___closed__0, &l_G2Num_PilotF5d_verdict5xF___closed__0_once, _init_l_G2Num_PilotF5d_verdict5xF___closed__0);
v___x_69_ = lean_int_dec_lt(v___x_68_, v_fst_65_);
if (v___x_69_ == 0)
{
lean_dec(v_snd_66_);
lean_dec(v_fst_65_);
lean_dec(v_fst_64_);
lean_dec_ref(v___y_58_);
lean_dec_ref(v___y_57_);
lean_dec_ref(v___y_56_);
lean_dec_ref(v___y_55_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___x_69_;
}
else
{
uint8_t v___x_70_; 
v___x_70_ = lean_int_dec_lt(v___x_68_, v_snd_66_);
if (v___x_70_ == 0)
{
lean_dec(v_snd_66_);
lean_dec(v_fst_65_);
lean_dec(v_fst_64_);
lean_dec_ref(v___y_58_);
lean_dec_ref(v___y_57_);
lean_dec_ref(v___y_56_);
lean_dec_ref(v___y_55_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___x_70_;
}
else
{
lean_object* v_c_71_; lean_object* v_dataF_72_; lean_object* v___x_73_; lean_object* v_snd_74_; lean_object* v_snd_75_; lean_object* v_snd_76_; lean_object* v_fst_77_; lean_object* v_fst_78_; lean_object* v_fst_79_; lean_object* v_fst_80_; lean_object* v_snd_81_; lean_object* v___x_82_; 
v_c_71_ = lean_ctor_get(v___y_57_, 1);
lean_inc_ref(v_c_71_);
lean_inc(v_snd_66_);
lean_inc(v_fst_65_);
lean_inc(v_fst_64_);
lean_inc_ref_n(v___y_58_, 2);
v_dataF_72_ = l_G2Num_PilotF5d_dataF5(v___y_58_, v_fst_64_, v_fst_65_, v_snd_66_);
lean_inc_ref(v___y_57_);
v___x_73_ = l_G2Num_PilotF5d_pairLoop5(v___y_57_, v_dataF_72_);
v_snd_74_ = lean_ctor_get(v___x_73_, 1);
lean_inc(v_snd_74_);
v_snd_75_ = lean_ctor_get(v_snd_74_, 1);
lean_inc(v_snd_75_);
v_snd_76_ = lean_ctor_get(v_snd_75_, 1);
lean_inc(v_snd_76_);
v_fst_77_ = lean_ctor_get(v___x_73_, 0);
lean_inc(v_fst_77_);
lean_dec_ref(v___x_73_);
v_fst_78_ = lean_ctor_get(v_snd_74_, 0);
lean_inc(v_fst_78_);
lean_dec(v_snd_74_);
v_fst_79_ = lean_ctor_get(v_snd_75_, 0);
lean_inc(v_fst_79_);
lean_dec(v_snd_75_);
v_fst_80_ = lean_ctor_get(v_snd_76_, 0);
lean_inc(v_fst_80_);
v_snd_81_ = lean_ctor_get(v_snd_76_, 1);
lean_inc(v_snd_81_);
lean_dec(v_snd_76_);
v___x_82_ = l_G2Num_PilotF5d_c65(v___y_58_, v_dataF_72_, v_fst_64_, v_fst_65_, v_snd_66_, v_snd_81_);
lean_dec(v_fst_64_);
if (lean_obj_tag(v___x_82_) == 0)
{
uint8_t v___x_83_; 
lean_dec(v_fst_80_);
lean_dec(v_fst_79_);
lean_dec(v_fst_78_);
lean_dec(v_fst_77_);
lean_dec_ref(v_dataF_72_);
lean_dec_ref(v_c_71_);
lean_dec_ref(v___y_58_);
lean_dec_ref(v___y_57_);
lean_dec_ref(v___y_56_);
lean_dec_ref(v___y_55_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
v___x_83_ = 0;
return v___x_83_;
}
else
{
lean_object* v_val_84_; uint8_t v___x_85_; 
v_val_84_ = lean_ctor_get(v___x_82_, 0);
lean_inc(v_val_84_);
lean_dec_ref_known(v___x_82_, 1);
lean_inc_ref(v_e3_15_);
v___x_85_ = l_G2Num_PilotF5d_orderOk5(v_e3_15_);
if (v___x_85_ == 0)
{
uint8_t v___x_86_; 
v___x_86_ = lean_unbox(v_val_84_);
lean_dec(v_val_84_);
v___y_33_ = v___y_55_;
v___y_34_ = v___y_56_;
v___y_35_ = v_fst_78_;
v___y_36_ = v___x_67_;
v___y_37_ = v___y_58_;
v___y_38_ = v_fst_79_;
v___y_39_ = v_c_71_;
v___y_40_ = v___x_86_;
v___y_41_ = v___x_68_;
v___y_42_ = v_fst_80_;
v___y_43_ = v_dataF_72_;
v___y_44_ = v___y_57_;
v___y_45_ = v_fst_77_;
v___y_46_ = v___x_85_;
goto v___jp_32_;
}
else
{
lean_object* v___x_87_; uint8_t v___x_88_; uint8_t v___x_89_; 
lean_inc_ref(v_e3_15_);
v___x_87_ = l_G2Num_PilotF5d_convLo5(v_e3_15_);
v___x_88_ = lean_int_dec_lt(v___x_68_, v___x_87_);
lean_dec(v___x_87_);
v___x_89_ = lean_unbox(v_val_84_);
lean_dec(v_val_84_);
v___y_33_ = v___y_55_;
v___y_34_ = v___y_56_;
v___y_35_ = v_fst_78_;
v___y_36_ = v___x_67_;
v___y_37_ = v___y_58_;
v___y_38_ = v_fst_79_;
v___y_39_ = v_c_71_;
v___y_40_ = v___x_89_;
v___y_41_ = v___x_68_;
v___y_42_ = v_fst_80_;
v___y_43_ = v_dataF_72_;
v___y_44_ = v___y_57_;
v___y_45_ = v_fst_77_;
v___y_46_ = v___x_88_;
goto v___jp_32_;
}
}
}
}
}
}
}
v___jp_90_:
{
if (v___y_91_ == 0)
{
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___y_91_;
}
else
{
uint8_t v___x_92_; 
lean_inc_ref(v_e3_15_);
v___x_92_ = l_G2Num_PilotF5d_schurOk25(v_e3_15_);
if (v___x_92_ == 0)
{
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___x_92_;
}
else
{
lean_object* v_e4_93_; uint8_t v___x_94_; 
lean_inc_ref(v_e3_15_);
v_e4_93_ = l_G2Num_PilotF5d_r4Of(v_e3_15_);
v___x_94_ = l_G2Num_PilotF5d_angleOk5(v_e4_93_);
if (v___x_94_ == 0)
{
lean_dec_ref(v_e4_93_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
return v___x_94_;
}
else
{
lean_object* v_e5_95_; lean_object* v___x_96_; 
lean_inc_ref(v_e4_93_);
v_e5_95_ = l_G2Num_PilotF5d_r5OfF(v_e4_93_);
lean_inc_ref(v_e5_95_);
v___x_96_ = l_G2Num_PilotF5d_it5(v_e5_95_);
if (lean_obj_tag(v___x_96_) == 0)
{
uint8_t v___x_97_; 
lean_dec_ref(v_e5_95_);
lean_dec_ref(v_e4_93_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
v___x_97_ = 0;
return v___x_97_;
}
else
{
lean_object* v_val_98_; lean_object* v___x_99_; 
v_val_98_ = lean_ctor_get(v___x_96_, 0);
lean_inc_n(v_val_98_, 2);
lean_dec_ref_known(v___x_96_, 1);
lean_inc_ref(v_e5_95_);
v___x_99_ = l_G2Num_PilotF5d_data05(v_e5_95_, v_val_98_);
if (lean_obj_tag(v___x_99_) == 0)
{
uint8_t v___x_100_; 
lean_dec(v_val_98_);
lean_dec_ref(v_e5_95_);
lean_dec_ref(v_e4_93_);
lean_dec_ref(v_e3_15_);
lean_dec_ref(v_e2_13_);
lean_dec_ref(v_e1_11_);
lean_dec_ref(v_iv_3_);
v___x_100_ = 0;
return v___x_100_;
}
else
{
lean_object* v_val_101_; lean_object* v_f_102_; uint8_t v___x_103_; 
v_val_101_ = lean_ctor_get(v___x_99_, 0);
lean_inc(v_val_101_);
lean_dec_ref_known(v___x_99_, 1);
lean_inc(v_val_98_);
lean_inc_ref(v_e5_95_);
v_f_102_ = l_G2Num_PilotF5d_r6Of(v_e5_95_, v_val_98_, v_val_101_);
lean_inc_ref(v_f_102_);
v___x_103_ = l_G2Num_PilotF5d_truncClassOk5(v_f_102_);
if (v___x_103_ == 0)
{
v___y_55_ = v_val_98_;
v___y_56_ = v_e4_93_;
v___y_57_ = v_e5_95_;
v___y_58_ = v_f_102_;
v___y_59_ = v___x_103_;
goto v___jp_54_;
}
else
{
uint8_t v___x_104_; 
lean_inc_ref(v_f_102_);
v___x_104_ = l_G2Num_PilotF5d_vertNormOk5(v_f_102_);
v___y_55_ = v_val_98_;
v___y_56_ = v_e4_93_;
v___y_57_ = v_e5_95_;
v___y_58_ = v_f_102_;
v___y_59_ = v___x_104_;
goto v___jp_54_;
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_G2Num_PilotF5d_verdict5xF___boxed(lean_object* v_iv_107_){
_start:
{
uint8_t v_res_108_; lean_object* v_r_109_; 
v_res_108_ = l_G2Num_PilotF5d_verdict5xF(v_iv_107_);
v_r_109_ = lean_box(v_res_108_);
return v_r_109_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_G2Num_PilotFullCore5dF(uint8_t builtin);
lean_object* initialize_G2Num_PilotFullCore5dX(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_G2Num_PilotFullCore5dXF(uint8_t builtin) {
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
res = initialize_G2Num_PilotFullCore5dF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_G2Num_PilotFullCore5dX(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
