import P.HilbertGrowthAndCardBound_M63122

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace weighted_log_prime_sum_lower_bound
variable {A : MaskedCoefficientBounds} {k : ℕ} (E : A.B.IntegralUnimodularTuple k)

theorem generated_sublattice_of_unimodular (e : ℕ) : A.B.toNormalizedMeasureAction.GeneratedSublattice (E.map_111 e) :=
  (E.generated_polynomial_filtrations (fun v => (E.fin v).2) e e).2

theorem weight_parity_transform {q : A.F × A.F} (hq : E.uniform_polynomial_criterion q) : A.type_a_weight_parity_condition (E.exi_113 q) := by
  rw [← E.fiber_value_eq_of_criterion hq]
  refine ⟨(E.finite_range_level_models.image (·.exi_113 q)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
      fun a => ?_⟩
  rw [weighted_atlas_transform.Data_1.binary_monomial_pushforward, E.fiber_eq_map_binary_monomial_1 _ hq.1]
  exact int_102.GeneratedSublattice.map _ (E.generated_polynomial_filtrations (fun v => (E.fin v).2) _ _).1

theorem integral_filtration_at_infty {q : A.F × A.F} (hq : E.uniform_polynomial_criterion q) : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 q) E.arithmetic_compatibility_of_three_comparisons :=
  E.fiber_value_eq_of_criterion hq ▸ E.integral_filtration_at_infty hq.1

theorem masked_coefficient_bot (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.local_subspace_mass ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [PrimeLocalModels.local_subspace_mass, A.B.pointwise_eq, (A.exi_101 ℓ).local_image_bot, Closed_1.measure_bot_eq_zero n.pt.2]

theorem top_coeff_eq_zero_of_density_eq_zero (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.exi_101 ℓ).compact_chart_density_gluing n = 0) :
    A.B.local_subspace_mass ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed_1.measure_pow_eq_card_mul (ι := Unit) n.pt.2
  rw [Closed_1.pow_unit_1] at top
  rw [PrimeLocalModels.local_subspace_mass, A.B.pointwise_eq, (A.exi_101 ℓ).image_top_eq_power, top]
  exact mul_eq_zero_of_right _ hn

theorem local_mass_eq_sum_steps (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) {n : A.X ℓ}
    (hn : (A.exi_101 ℓ).compact_chart_density_gluing n = 0) :
    (A.exi_101 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.local_subspace_mass ℓ (y.step i) n := by
  have hy' := scale_radius_one_iff.2 hy
  have integral : (A.exi_101 ℓ).b y n = ∫ c, A.B.local_subspace_mass ℓ (y.step c) n := by
    simp only [(A.exi_101 ℓ).coefficient_eq_step_integral y (hy'.finite_range_of_map_mem_finset one_pos) n hn, PrimeLocalModels.local_subspace_mass,
        A.B.pointwise_eq]
  rw [integral, hy'.integral_step_eq_sum_1 one_pos (fun S => A.B.local_subspace_mass ℓ S n) (masked_coefficient_bot ℓ n) (top_coeff_eq_zero_of_density_eq_zero ℓ hn)
      (mul_one _).ge]
  simp

theorem sum_integer_interval_eq_range (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_)
      (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem shifted_step_sum_eq {y : A.M.F} {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) :
    ∑ j ∈ Finset.range (2 * R), Fin_101.eta_100 (y.step (R - j)) = R + y.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [← hy.projection_coloring_eq, A.paired_integrals_eq_diagonal, mul_one, add_comm]

theorem sum_triangular_eq_weighted_sum_1 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem valuation_square_difference_bound {q : A.F × A.F} (hq : E.uniform_polynomial_criterion q) :
    ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (E.map_111 j) - j * Fin_101.eta_100 ((E.exi_113 q).step (E.arithmetic_compatibility_of_three_comparisons - j))) =
      isi_100 (E.exi_113 q) ^ 2 - E.arithmetic_compatibility_of_three_comparisons ^ 2 := by
  simp only [E.finite_fiber_of_ne_zero hq.1, E.fiber_value_eq_of_criterion hq]
  rw [(integral_filtration_at_infty E hq).norm_sq_eq_step_sum, A.paired_integrals_eq_diagonal, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib,
      sum_triangular_eq_weighted_sum_1,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem sum_log_bounds_le (R : ℕ) : (2 * R : ℕ) * (5 * scaled_observable_preserves_invariant_tensors (4 * R + 1)) ≤
    200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : scaled_observable_preserves_invariant_tensors (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [scaled_observable_preserves_invariant_tensors, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end weighted_log_prime_sum_lower_bound

open weighted_log_prime_sum_lower_bound in
theorem number_field_prime_of_decomposition (h_loc_22189 : hilbert_growth_prime_splitting_condition) (h_arg_12820 : prime_place_condition_2) (h_loc_2605 : number_field_prime_decomposition_condition) :
    weighted_log_prime_sum_lower_bound := by
  intro A k E p 𝔓 hc hp hd
  have int := integral_filtration_at_infty E hp
  have fin := weight_parity_transform E hp
  have h_loc_6681 := valuation_square_difference_bound E hp
  have recursive_weight_bound := A.dg.nonpos _ (generated_sublattice_of_unimodular E 0)
  set y := E.exi_113 ((p.1 : A.F), (p.2 : A.F))
  set L := ∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (affine_function_ratio E v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.local_subspace_mass ℓ (y.step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j))
    ((A.exi_101 ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ (affine_function_ratio E v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), ((A.dg.deg (E.map_111 (j + 1)) - A.dg.deg (E.map_111 j)) +
      ht p * (Fin_101.eta_100 (E.map_111 j) - j * Fin_101.eta_100 (y.step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j))) + Fin_101.eta_100
          (y.step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)) * L -
      5 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons + 1)) ≤ ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
          (b j + A.finrank_adjoin_le_card_of_galois_labels (y.step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [h_loc_22189 A E p 𝔓 j hc hp hd, h_arg_12820 A E p j hc hp hj,
        integral_bound_mono_1 (show 2 * j + 1 ≤ 4 * E.arithmetic_compatibility_of_three_comparisons + 1 by omega)]
  have auxiliary_bound_of_induction : ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.exi_101 ℓ).b y
      ((A.exi_101 ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ (affine_function_ratio E v p) : ℝ≥0) • E.z v)) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ =>
        Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [local_mass_eq_sum_steps ℓ int ((A.exi_101 ℓ).filtration_projection_properties _ 0).2.1, ← Finset.mul_sum,
      sum_integer_interval_eq_range _ fun a => A.B.local_subspace_mass ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), A.finrank_adjoin_le_card_of_galois_labels (y.step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)) = -A.D y := by
    rw [h_loc_2605 A y E.arithmetic_compatibility_of_three_comparisons fin int, neg_neg, sum_integer_interval_eq_range _ fun a => A.finrank_adjoin_le_card_of_galois_labels (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * scaled_observable_preserves_invariant_tensors _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => A.dg.deg (E.map_111 j), h_loc_6681, shifted_step_sum_eq int, auxiliary_bound_of_induction, height,
      Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at steps
  linarith [sum_log_bounds_le E.arithmetic_compatibility_of_three_comparisons]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
