module
public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.BaseChangeCompatibility_M95510
public import P.GaloisMeasureCondition_M50202
public import P.MeasureParameterBounds_M06398
public import P.UniformEncodingSizeBounds_M52649
public import P.ExistsDerivationOverAlgebraicExtension_M42796

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

def local_ball_estimate (κ : ℕ) (ω : indexed_polynomial_family_parameter_condition) (g : FiniteSetWithZeroAndFinset) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) : Prop :=
  MeasureParameterBounds κ ω g Lp m h k Y ℓ S G wd ∧ w.parameter_size_condition ω Y (S ^ κ)⁻¹ ∧ w.extension_set_of_finset ≤ ℓ

variable {w} {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}

private theorem index_and_power_bounds (hR : w.local_ball_estimate κ ω g Lp m h k Y ℓ S G wd) :
    ℓ ≤ m ∧ (1 : ℝ) ≤ m ∧ (m : ℝ) ^ 10 ≤ S := by
  have hC := hR.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hC.m_ge
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [hC.log_bound_3]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [hC.kappa_bound] : κ ≠ 0)
    linarith [hC.log_sum_identity, hC.log_bound_3]
  have hlo_156 : (m : ℝ) ^ 10 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by linarith [hC.kappa_bound])
  exact ⟨hℓ, hm1, hlo_156.trans hC.bound_refl⟩

private theorem one_le_extension_bound (hR : w.local_ball_estimate κ ω g Lp m h k Y ℓ S G wd) : (1 : ℝ) ≤ w.extension_set_of_finset := by
  obtain ⟨_, _, m₀, _, _, h0, hm, _⟩ := hR.2.1
  have : (1 : ℝ) ≤ m₀ := by exact_mod_cast h0
  linarith

theorem local_ball_estimate.ultrafilter_scale_of_bounds (hR : w.local_ball_estimate κ ω g Lp m h k Y ℓ S G wd) : w.UltrafilterScale ω S G := by
  obtain ⟨hℓ, -, hlo_156⟩ := index_and_power_bounds hR
  have hc := one_le_extension_bound hR
  refine ⟨hR.1.ultrafilter_scale_of_bounds, hR.2.1.generated_algebra_of_ideal_bounds, ?_⟩
  have : w.extension_set_of_finset ^ 10 ≤ (m : ℝ) ^ 10 := pow_le_pow_left₀ (by linarith) (hR.2.2.trans hℓ) 10
  linarith

theorem local_ball_estimate.mono {κ' : ℕ} (hR : w.local_ball_estimate κ' ω g Lp m h k Y ℓ S G wd) (hκ : 10 ≤ κ)
    (hκκ' : κ ≤ κ') : w.local_ball_estimate κ ω g Lp m h k Y ℓ S G wd := by
  have hS : (100 : ℝ) ≤ S := hR.1.ultrafilter_scale_of_bounds.1
  refine ⟨hR.1.mono hκ hκκ', FlatUltrafilterModel.parameter_size_condition.mono w ?_ hR.2.1, hR.2.2⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hκκ')

theorem local_ball_estimate.uniform_encoding_size_bounds (hR : w.local_ball_estimate κ ω g Lp m h k Y ℓ S G wd) {n q : ℕ}
    (hq : polynomial_scale_bound κ ω m ℓ S wd n q) (hd : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ S)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    w.EncodingSizeBounds ω S n (fun _ : ι => q) ∧ ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
  obtain ⟨hF, h_loc_9582⟩ := ArithmeticAverages.uniform_encoding_size_bounds hR.1 hq ι
  refine ⟨fun α => ⟨?_, (hF α).2⟩, h_loc_9582⟩
  exact (mul_le_mul_of_nonneg_left hq.2 (Nat.cast_nonneg _)).trans hd

theorem local_ball_estimate.ultrascale_bounds (hR : w.local_ball_estimate κ ω g Lp m h k Y ℓ S G wd) :
    (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ S := by
  obtain ⟨hℓ, hm1, hlo_156⟩ := index_and_power_bounds hR
  have h_ne_zero_134 : 0 ≤ ℓ := by linarith [hR.1.log_bound_3]
  have hd : (Fintype.card w.D : ℝ) ≤ m := (w.card_domain_le_bound.trans hR.2.2).trans hℓ
  have h2 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_ne_zero_134 hℓ 2
  have h4 : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ (m : ℝ) * (m * (m : ℝ) ^ 2) :=
    mul_le_mul hd (mul_le_mul_of_nonneg_left h2 (by linarith)) (by positivity) (by linarith)
  have h5 : (m : ℝ) * (m * (m : ℝ) ^ 2) ≤ (m : ℝ) ^ 10 := by
    calc (m : ℝ) * (m * (m : ℝ) ^ 2) = (m : ℝ) ^ 4 := by ring
      _ ≤ (m : ℝ) ^ 10 := pow_le_pow_right₀ hm1 (by norm_num)
  linarith

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
