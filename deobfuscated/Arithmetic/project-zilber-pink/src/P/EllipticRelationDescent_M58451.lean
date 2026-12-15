module

public import P.EightLeLevel_M25942
import P.MemOfCoordinateExtension_M43370
import P.RatioMultiplierMono_M87874

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem LocalMatrixApproximation.weighted_integral_bound (S : LocalMatrixApproximation dep) (t : PolynomialElimination_2.RelationTerm dep → ℕ) {a : PolynomialElimination_2.Mat_100 dep}
    (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.bounded_range_condition) :
    eta_100 (S.one_le_valuation_of_integral_ratios t) - eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image) ≤ eta_100 (S.one_le_valuation_of_integral_ratios (t + a)) := by
  have e := submodule_measure_eq_image_add_kernel (S.h.μ (MvPolynomial.monomial a 1)) (S.one_le_valuation_of_integral_ratios t)
  have h₁ := ratio_multiplier_mono ((S.monomial_translated_frame a).one_le_valuation_of_integral_ratios t)
  have h₂ := ratio_multiplier_mono (inf_le_inf_left (S.one_le_valuation_of_integral_ratios t) (S.monomial_image_le_local_bound h))
  linarith

namespace PolynomialMeasure_7
variable (S : LocalMatrixApproximation dep)

private theorem rank_monotone_under_scale {t t' : PolynomialElimination_2.RelationTerm dep → ℕ}
    (ht : t ∈ eli_100 (relation_term_weight S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ eli_100 (relation_term_weight S) (3 * S.P.Δ) S.P.Δ) :
    eta_100 (S.one_le_valuation_of_integral_ratios t) - eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image) ≤ eta_100 (S.one_le_valuation_of_integral_ratios t') := by
  have hq β : (0 : ℝ) < relation_term_weight S β := one_pos.trans_le (one_le_relation_weight S β)
  simp only [mem_combined_iff (one_le_relation_weight S), div_lt_iff₀ (hq _), le_div_iff₀ (hq _)] at ht ht'
  have hN : 4 * S.P.Δ ≤ S.bounded_range_condition := by
    linarith [hundred_mul_delta_le S, S.eight_le_delta, show S.P.N ≤ S.bounded_range_condition from Nat.le_ceil _]
  have hle β : t β ≤ t' β := by
    exact_mod_cast (by linarith [(ht β).2, (ht' β).1] : (t β : ℝ) ≤ t' β)
  convert S.weighted_integral_bound t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => ?_ using 3
  · funext β; simp [Nat.add_sub_cancel' (hle β)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, Pi.sub_apply]
  refine (Nat.sub_le _ _).trans ((Nat.cast_le (α := ℝ)).1 ?_)
  push_cast
  nlinarith [(ht' β).2, hq β]

private theorem modular_pairs_ratio_bound (a : ℝ) :
    ∑ t ∈ eli_100 (relation_term_weight S) a S.P.Δ, eta_100 (S.one_le_valuation_of_integral_ratios t) = eta_100 (S.m.a.G.fg_adjoin_and_is_transcendence_basis (modular_pairs S a)) := by
  simpa only [top_inf_eq] using (eventual_intersection_bound (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

private theorem rank_error_power_bound : ∑ t ∈ eli_100 (relation_term_weight S) (2 * S.P.Δ) S.P.Δ, eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image) ≤
    5 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε ^ 2 *
      (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) := by
  simp only [inf_comm (S.one_le_valuation_of_integral_ratios _)]
  rw [← eventual_intersection_bound S.graded_witt_action_of_intertwining]
  refine le_trans (ratio_multiplier_mono (inf_le_inf_left _ (S.m.a.G.span_mono_of_nonzero_mem fun d hd _ => ?_))) S.kernel
  intro β
  linarith [(modular_pair_bounds hd β).2, hundred_mul_delta_le S, S.eight_le_delta, show S.P.N ≤ S.bounded_range_condition from Nat.le_ceil _]

private theorem elliptic_relation_descent {a : ℝ} (ha : 0 ≤ a) : (eli_100 (relation_term_weight S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) *
      S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.polynomial_measure_constant_2 := by
  refine (card_elimination_set_le (one_le_relation_weight S) ha (by linarith [S.eight_le_delta])).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (add_pow_le_linear_error (by linarith [S.eight_le_delta]) zero_le_one
    S.ok.ε_pos.le (by linarith [S.ok.exi_138])
    (by linarith [ultrascale_bounds S, card_mul_bound_nonneg S, S.ok.ε_pos])) S.measure_parameter_pos.le

private theorem prime_le_card_fixed_points {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) *
      S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.polynomial_measure_constant_2 ≤
      (eli_100 (relation_term_weight S) a S.P.Δ).card := by
  refine le_trans ?_ (product_le_box_card (one_le_relation_weight S) ha (by linarith [S.eight_le_delta]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (linear_error_le_sub_pow _ (by linarith [S.eight_le_delta]) (by linarith [epsilon_le_one_div_hundred S])
    (by linarith [S.ok.exi_138])) S.measure_parameter_pos.le

private theorem intersection_rank_estimate {η : ℝ}
    (hη : η = (13 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + 1) * S.P.ε) :
    ∃ t ∈ eli_100 (relation_term_weight S) (2 * S.P.Δ) S.P.Δ,
      |eta_100 (S.one_le_valuation_of_integral_ratios t) - S.P.r / S.polynomial_measure_constant_2| ≤ 5 * η * (S.P.r / S.polynomial_measure_constant_2) ∧
      eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image) ≤ 5 * η * (S.P.r / S.polynomial_measure_constant_2) := by
  have hΔ : 0 < S.P.Δ := by linarith [S.eight_le_delta]
  have hV := mul_pos (pow_pos hΔ (Fintype.card (PolynomialElimination_2.RelationTerm dep))) S.measure_parameter_pos
  have hVr : S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.polynomial_measure_constant_2 * (S.P.r / S.polynomial_measure_constant_2) =
      S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) := by field_simp [S.measure_parameter_pos.ne']
  have := ultrascale_bounds S
  have := card_mul_bound_nonneg S
  have hε := S.ok.ε_pos
  subst hη
  refine weighted_finset_estimate hV (div_pos S.ok.r_pos S.measure_parameter_pos) (by positivity) (by linarith) hε
    (by linarith) (fun _ => subspace_measure_nonneg_1 _) (Finset.card_pos.1 ?_) ((elliptic_relation_descent S (by linarith)).trans ?_)
    ((prime_le_card_fixed_points S (by linarith)).trans' ?_) ?_ ?_ ?_ fun _ ht _ ht' => rank_monotone_under_scale S ht ht'
  · exact_mod_cast (mul_pos (mul_pos (by linarith) (pow_pos hΔ _)) S.measure_parameter_pos).trans_le
      (prime_le_card_fixed_points S (a := 2 * S.P.Δ) (by linarith))
  all_goals try rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hV.le
  all_goals rw [hVr]
  · rw [modular_pairs_ratio_bound]; exact modular_pairs_ratio_bound_1 le_rfl (by linarith [hundred_mul_delta_le S])
  · rw [modular_pairs_ratio_bound]; exact relation_measure_bound (by linarith) (by linarith [hundred_mul_delta_le S])
  · exact (rank_error_power_bound S).trans (mul_le_mul_of_nonneg_right (by nlinarith)
      (mul_pos S.ok.r_pos (pow_pos hΔ _)).le)
end PolynomialMeasure_7

theorem exists_witt_coefficients_of_support_bound (dep : ι → ℕ) : AbelianUniformization dep fun S C => ∃ t, S.GeneralPosition_1 t C := by
  refine ⟨5 * (13 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + 1), 1, by positivity, one_pos,
    fun S _ => ?_⟩
  obtain ⟨t, ht, hm, hk⟩ := PolynomialMeasure_7.intersection_rank_estimate S rfl
  rw [PolynomialMeasure_7.mem_combined_iff (PolynomialMeasure_7.one_le_relation_weight S)] at ht
  have hP := S.measure_parameter_pos
  rw [← mul_div_assoc, le_div_iff₀ hP] at hm hk
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, by linarith⟩
  rw [show S.polynomial_measure_constant_2 * eta_100 (S.one_le_valuation_of_integral_ratios t) - S.P.r = (eta_100 (S.one_le_valuation_of_integral_ratios t) - S.P.r / S.polynomial_measure_constant_2) * S.polynomial_measure_constant_2 by
    field_simp [hP.ne'], abs_mul, abs_of_pos hP]
  linarith

end Ari_102.Pri_101.prime_power_bound_condition
