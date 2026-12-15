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

theorem LocalMatrixApproximation.weighted_integral_bound (S : LocalMatrixApproximation dep) (t : PolynomialElimination_2.RelationTerm dep → ℕ) {a : PolynomialElimination_2.Mat_100 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.bounded_range_condition) :
    eta_100 (S.one_le_valuation_of_integral_ratios t) - eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image) ≤ eta_100 (S.one_le_valuation_of_integral_ratios (t + a)) := by
  have rank := submodule_measure_eq_image_add_kernel (S.h.μ (MvPolynomial.monomial a 1)) (S.one_le_valuation_of_integral_ratios t)
  have image := ratio_multiplier_mono ((S.monomial_translated_frame a).one_le_valuation_of_integral_ratios t)
  have kernel := ratio_multiplier_mono (inf_le_inf_left (S.one_le_valuation_of_integral_ratios t) (S.monomial_image_le_local_bound h))
  linarith

namespace PolynomialMeasure_7
variable (S : LocalMatrixApproximation dep)

private theorem rank_monotone_under_scale {t t' : PolynomialElimination_2.RelationTerm dep → ℕ} (ht : t ∈ eli_100 (relation_term_weight S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ eli_100 (relation_term_weight S) (3 * S.P.Δ) S.P.Δ) : eta_100 (S.one_le_valuation_of_integral_ratios t) - eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image) ≤ eta_100 (S.one_le_valuation_of_integral_ratios t') := by
  rw [mem_combined_iff (one_le_relation_weight S)] at ht ht'
  have pos : ∀ β, 0 < relation_term_weight S β := fun β => one_pos.trans_le (one_le_relation_weight S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.weighted_integral_bound t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.bounded_range_condition * relation_term_weight S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, hundred_mul_delta_le S, S.eight_le_delta, show S.P.N ≤ S.bounded_range_condition from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.bounded_range_condition := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

private theorem modular_pairs_ratio_bound (a : ℝ) :
    ∑ t ∈ eli_100 (relation_term_weight S) a S.P.Δ, eta_100 (S.one_le_valuation_of_integral_ratios t) = eta_100 (S.m.a.G.fg_adjoin_and_is_transcendence_basis (modular_pairs S a)) := by
  simpa only [top_inf_eq] using (eventual_intersection_bound (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

private theorem rank_error_power_bound : ∑ t ∈ eli_100 (relation_term_weight S) (2 * S.P.Δ) S.P.Δ, eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image) ≤
    5 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) := by
  simp only [inf_comm _ S.local_bound_matrix_image]
  rw [← eventual_intersection_bound S.graded_witt_action_of_intertwining]
  refine le_trans (ratio_multiplier_mono (inf_le_inf_left _ (S.m.a.G.span_mono_of_nonzero_mem ?_))) S.kernel
  intro d hd _ β
  linarith [(modular_pair_bounds hd β).2, hundred_mul_delta_le S, S.eight_le_delta, show S.P.N ≤ S.bounded_range_condition from Nat.le_ceil _]

private theorem elliptic_relation_descent {a : ℝ} (ha : 0 ≤ a) : (eli_100 (relation_term_weight S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.polynomial_measure_constant_2 := by
  refine (card_elimination_set_le (one_le_relation_weight S) ha (by linarith [S.eight_le_delta])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (add_pow_le_linear_error (by linarith [S.eight_le_delta]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.exi_138]) (by linarith [ultrascale_bounds S, card_mul_bound_nonneg S, S.ok.ε_pos])) S.measure_parameter_pos.le

private theorem prime_le_card_fixed_points {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.polynomial_measure_constant_2 ≤
      (eli_100 (relation_term_weight S) a S.P.Δ).card := by
  refine le_trans ?_ (product_le_box_card (one_le_relation_weight S) ha (by linarith [S.eight_le_delta]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (linear_error_le_sub_pow _ (by linarith [S.eight_le_delta]) (by linarith [epsilon_le_one_div_hundred S])
    (by linarith [S.ok.exi_138])) S.measure_parameter_pos.le

private theorem intersection_rank_estimate {η : ℝ} (hη : η = (13 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + 1) * S.P.ε) :
    ∃ t ∈ eli_100 (relation_term_weight S) (2 * S.P.Δ) S.P.Δ, |eta_100 (S.one_le_valuation_of_integral_ratios t) - S.P.r / S.polynomial_measure_constant_2| ≤ 5 * η * (S.P.r / S.polynomial_measure_constant_2) ∧
      eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image) ≤ 5 * η * (S.P.r / S.polynomial_measure_constant_2) := by
  have hΔ := S.eight_le_delta
  have hN := hundred_mul_delta_le S
  have hb := ultrascale_bounds S
  have hb₀ := card_mul_bound_nonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.polynomial_measure_constant_2 := mul_pos (pow_pos (by linarith) _) S.measure_parameter_pos
  have total : S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.polynomial_measure_constant_2 * (S.P.r / S.polynomial_measure_constant_2) =
      S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) := by field_simp [S.measure_parameter_pos.ne']
  have up : 1 + 2 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.polynomial_measure_constant_2) ≤ (eli_100 (relation_term_weight S) a S.P.Δ).card :=
    fun a ha => by linarith [prime_le_card_fixed_points S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine weighted_finset_estimate (T₂ := eli_100 (relation_term_weight S) (3 * S.P.Δ) S.P.Δ) (m := fun t => eta_100 (S.one_le_valuation_of_integral_ratios t))
    (k := fun t => eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image)) hV (div_pos S.ok.r_pos S.measure_parameter_pos) (by linarith) (by linarith) hε
    (by linarith) (fun _ => subspace_measure_nonneg_1 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => rank_monotone_under_scale S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [elliptic_relation_descent S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, modular_pairs_ratio_bound, hη]
    exact modular_pairs_ratio_bound_1 le_rfl (by linarith)
  · rw [total, modular_pairs_ratio_bound, hη]
    exact relation_measure_bound (by linarith) (by linarith)
  · rw [total]
    refine (rank_error_power_bound S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end PolynomialMeasure_7

theorem exists_witt_coefficients_of_support_bound (dep : ι → ℕ) : AbelianUniformization dep fun S C => ∃ t, S.GeneralPosition_1 t C := by
  refine ⟨5 * (13 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + 1), 1, by positivity, one_pos, fun S _ => ?_⟩
  obtain ⟨t, ht, mass, ker⟩ := PolynomialMeasure_7.intersection_rank_estimate S rfl
  rw [PolynomialMeasure_7.mem_combined_iff (PolynomialMeasure_7.one_le_relation_weight S)] at ht
  have back : S.polynomial_measure_constant_2 * (S.P.r / S.polynomial_measure_constant_2) = S.P.r := mul_div_cancel₀ _ S.measure_parameter_pos.ne'
  have bound : S.polynomial_measure_constant_2 * (5 * ((13 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + 1) * S.P.ε) * (S.P.r / S.polynomial_measure_constant_2)) =
      5 * (13 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.measure_parameter_pos, back]
    exact mul_le_mul_of_nonneg_left mass S.measure_parameter_pos.le
  · exact (mul_le_mul_of_nonneg_left ker S.measure_parameter_pos.le).trans_eq bound

end Ari_102.Pri_101.prime_power_bound_condition
