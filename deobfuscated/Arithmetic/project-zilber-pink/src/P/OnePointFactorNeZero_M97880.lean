module

public import P.ModelTransformBounds_M98076
public import P.PairingTopEq_M03773
public import P.NormKroneckerEqMul_M07387
public import P.ResidueWeightEqSucc_M71103

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone weighted_atlas_transform

theorem bilinear_form_continuity_bound {L : Type} [CompleteValuedLattice L] (x : Mri_100 L) :
    LipschitzWith (Real.toNNReal (isi_100 x)) fun y : Mri_100 L => matrix_family_bilinear_form x y := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (matrix_norm_nonneg x)]
  exact pairing_sub_profile_bound x y y'


theorem model_le_const_top {K : Type} [Field K] {M : Fin_101.{0} K} (𝔟 : SaturatedSiegelFamilyData M) : 𝔟 ≤ SaturatedSiegelFamilyData.const (⊤ : M.Sub Unit) :=
  SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => by rw [SaturatedSiegelFamilyData.const_top_apply e]; exact le_top

theorem const_bot_le {K : Type} [Field K] {M : Fin_101.{0} K} (𝔟 : SaturatedSiegelFamilyData M) : SaturatedSiegelFamilyData.const (⊥ : M.Sub Unit) ≤ 𝔟 :=
  SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => by rw [SaturatedSiegelFamilyData.const_bot_apply e]; exact bot_le

theorem one_point_factor_ne_zero {K : Type} [Field K] (s : OnePoint K) : weighted_atlas_transform.field_range_le_of_ratios_generate s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => intro h; exact one_ne_zero (congrArg Prod.fst h : (1 : K) = 0)
  | coe a => intro h; exact one_ne_zero (congrArg Prod.snd h : (1 : K) = 0)

theorem exists_step_top_bot_thresholds {L : Type} [CompleteValuedLattice L] {y : Mri_100 L} (hy : (Set.range y.step).Finite) :
    ∃ b₀ b₁ : ℝ, (∀ b ≤ b₀, y.step b = ⊤) ∧ ∀ b, b₁ ≤ b → y.step b = ⊥ := by
  have hex : ∀ U ∈ Set.range y.step, ∃ a, y.step a = U := fun U hU => hU
  choose! f hf using hex
  set S := ∑ U ∈ hy.toFinset, |f U|
  have hle : ∀ a, |f (y.step a)| ≤ S := fun a =>
    Finset.single_le_sum (f := fun U => |f U|) (fun _ _ => abs_nonneg _) (by simp)
  refine ⟨-S, S, fun b hb => ?_, fun b hb => ?_⟩
  · refine le_antisymm le_top ?_
    rw [← y.top]
    refine iSup_le fun a => ?_
    have h1 : b ≤ f (y.step a) := by linarith [neg_abs_le (f (y.step a)), hle a]
    calc y.step a = y.step (f (y.step a)) := (hf _ ⟨a, rfl⟩).symm
      _ ≤ y.step b := y.anti h1
  · refine le_antisymm ?_ bot_le
    rw [← y.bot]
    refine le_iInf fun a => ?_
    have h1 : f (y.step a) ≤ b := by linarith [le_abs_self (f (y.step a)), hle a]
    calc y.step b ≤ y.step (f (y.step a)) := y.anti h1
      _ = y.step a := hf _ ⟨a, rfl⟩

end com_125
