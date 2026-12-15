module

public import P.EstimateAddLimitLeTranslate_M74262
import P.FiltrationDegreeEqIntegral_M45105

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
namespace PolynomialIntegrals
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem measure_eq_sum_range {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) (S : M.Sub Unit) {n : ℕ} (hn : 2 * R ≤ n) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) z + (n - R) * Fin_101.eta_100 S = ∑ i ∈ Finset.range n, Fin_101.eta_100 (M := M) (S ⊓ z.step (R - i)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [← h.bilinear_form_add_eq_sum]
    push_cast
    ring
  | succ n hn ih =>
    have hn' : (2 * R : ℝ) ≤ n := by exact_mod_cast hn
    have top : z.step (R - n) = ⊤ := top_unique (h.2.1.ge.trans (z.anti (by linarith)))
    rw [Finset.sum_range_succ, ← ih, top, inf_top_eq]
    push_cast
    ring

theorem sum_partial_sums_eq_weighted_sum (a : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ fun j => ((n + 1 : ℕ) - j : ℝ) * a j,
      Finset.sum_range_succ a, ← add_assoc, ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem model_le_const_top (𝔟 : SaturatedSiegelFamilyData M) : 𝔟 ≤ SaturatedSiegelFamilyData.const ⊤ := SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => le_top.trans (SaturatedSiegelFamilyData.const_top_apply e).ge
theorem const_bot_le (𝔟 : SaturatedSiegelFamilyData M) : SaturatedSiegelFamilyData.const ⊥ ≤ 𝔟 := SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => (SaturatedSiegelFamilyData.const_bot_apply e).le.trans bot_le

private theorem indicator_nonpos_ae_eq_neg (r : ℝ) : (fun a : ℝ => if a ≤ 0 then r else 0) =ᵐ[volume] fun a => if a < 0 then r else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show a ≠ 0 from ha, or_false]

theorem integrable_step_sub_indicator_2 (c : FixedPairDecomposition M) (χ : SaturatedSiegelFamilyData M → ℝ) (h₀ : χ (SaturatedSiegelFamilyData.const ⊥) = 0) {r : ℝ}
    (h₁ : χ (SaturatedSiegelFamilyData.const ⊤) = r) : Integrable fun a => χ (c.step a) - if a < 0 then r else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have := integrable_sub_step c.anti c.fin (fun a ha => (model_le_const_top _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha : c.step a ≤ _).antisymm (const_bot_le _)) χ h₀
  exact this.congr (EventuallyEq.rfl.sub (h₁ ▸ indicator_nonpos_ae_eq_neg _))

theorem integrable_and_pairing_eq_integral {L : Type*} [CompleteValuedLattice L] (x y : Mri_100 L) :
    Integrable (fun a => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a)) y - if a < 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) ∧
      matrix_family_bilinear_form x y = ∫ a, (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a)) y - if a < 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) :=
  ⟨(x.integrable_centered_weighted_tail y).congr (EventuallyEq.rfl.sub (indicator_nonpos_ae_eq_neg _)),
    (x.integrable_and_pairing_eq_integral y).trans (integral_congr_ae (EventuallyEq.rfl.sub (indicator_nonpos_ae_eq_neg _)))⟩

theorem const_model_transform_eq {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R)
    (S : M.Sub Unit) : (SaturatedSiegelFamilyData.const S).matrix_action_weight g z R = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) z := by
  rw [← SaturatedSiegelFamilyData.estimate_eq_of_bounded_filtration hg _ hz, SaturatedSiegelFamilyData.residual_bilinear_identity hg]

theorem polynomial_measure_constant_symm (c c' : FixedPairDecomposition M) : c.polynomial_measure_constant c' = c'.polynomial_measure_constant c := by simp only [FixedPairDecomposition.polynomial_measure_constant, matrix_family_pairing_comm]

theorem sqrt_le_mul_sqrt {x C : ℝ} (hC : 0 ≤ C) (h : x ≤ C * √x) : √x ≤ C := by
  by_contra! lt
  have pos : 0 < √x := hC.trans_lt lt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 pos).le]

end PolynomialIntegrals
end weighted_atlas_transform
end Ari_102
