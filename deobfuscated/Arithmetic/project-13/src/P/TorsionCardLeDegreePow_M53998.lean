import P.LocalDegreeErrorBound_M17792

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace prime_condition_over_number_fields_1

variable {A : MaskedCoefficientBounds} {k : ℕ}

open Classical in
def exists_large_parameter_threshold (E : A.B.IntegralUnimodularTuple k) (π : A.IntegralFieldRealization) : ℝ :=
  if h : ∃ E' : weighted_atlas_transform.Data_1 (A.A₀.res π.1).M k, E.IsValuationRingSpecialization π E' then
    ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (h.choose.map_111 (j + 1)) - Fin_101.eta_100 (E.map_111 (j + 1)))
  else 0

def torsion_card_le_degree_pow (E : A.B.IntegralUnimodularTuple k) (P : Nat.Primes) (j : ℕ) : ℝ :=
  (A.B.local_matrix_error P (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R (j + 1)))
    ((⊤ : A.M.Sub (Fin (j + 1))).sum_index_submodule (PrimeMatrixMethods.lam E.z E.R))).toReal

def finite_number_field_estimate_1 (E : A.B.IntegralUnimodularTuple k) (P : Nat.Primes) : ℝ := ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), torsion_card_le_degree_pow E P j

theorem generated_sublattice_of_unimodular (E : A.B.IntegralUnimodularTuple k) (e : ℕ) : A.B.toNormalizedMeasureAction.GeneratedSublattice (E.map_111 e) :=
  (E.generated_polynomial_filtrations (fun v => (E.fin v).2) e e).2

theorem integral_tuple_rank_bound (E : A.B.IntegralUnimodularTuple k) {π : A.IntegralFieldRealization} (h : ∃ E' : weighted_atlas_transform.Data_1 (A.A₀.res π.1).M k, E.IsValuationRingSpecialization π E') :
    exists_large_parameter_threshold E π = ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (h.choose.map_111 (j + 1)) - Fin_101.eta_100 (E.map_111 (j + 1))) := by
  rw [exists_large_parameter_threshold, dif_pos h]

theorem parameter_threshold_nonneg (length : NumberFieldPrimeMeasures.local_degree_error_bound) (E : A.B.IntegralUnimodularTuple k) (π : A.IntegralFieldRealization) : 0 ≤ exists_large_parameter_threshold E π := by
  by_cases h : ∃ E' : weighted_atlas_transform.Data_1 (A.A₀.res π.1).M k, E.IsValuationRingSpecialization π E'
  · rw [integral_tuple_rank_bound E h]
    refine Finset.sum_nonneg fun j _ => sub_nonneg.2 ?_
    exact (length A E π.1 {π.2} (fun _ => h.choose) (j + 1) (by simpa using h.choose_spec)).1 π.2
      (Finset.mem_singleton_self _)
  · rw [exists_large_parameter_threshold, dif_neg h]

theorem finite_place_estimate_nonneg (E : A.B.IntegralUnimodularTuple k) (P : Nat.Primes) : 0 ≤ finite_number_field_estimate_1 E P :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem sum_threshold_le (length : NumberFieldPrimeMeasures.local_degree_error_bound) (E : A.B.IntegralUnimodularTuple k) (P : Nat.Primes)
    (s : Finset (A.Pol_101 →+* witt_vector_ring P)) : ∑ τ ∈ s, exists_large_parameter_threshold E ⟨P, τ⟩ ≤ A.dim * finite_number_field_estimate_1 E P := by
  classical
  set t := s.filter fun τ => ∃ E' : weighted_atlas_transform.Data_1 (A.A₀.res P).M k, E.IsValuationRingSpecialization ⟨P, τ⟩ E'
  have split : ∑ τ ∈ s, exists_large_parameter_threshold E ⟨P, τ⟩ = ∑ τ ∈ t, exists_large_parameter_threshold E ⟨P, τ⟩ := by
    refine (Finset.sum_filter_of_ne fun τ _ eva_108 => ?_).symm
    by_contra h
    exact eva_108 (by rw [exists_large_parameter_threshold, dif_neg h])
  rw [split]
  rcases t.eq_empty_or_nonempty with ht | ⟨τ₀, h_loc_6163⟩
  · rw [ht, Finset.sum_empty]
    exact mul_nonneg (le_trans zero_le_one A.one_le_dim) (finite_place_estimate_nonneg E P)
  have h₀ := (Finset.mem_filter.1 h_loc_6163).2
  let E' : (A.Pol_101 →+* witt_vector_ring P) → weighted_atlas_transform.Data_1 (A.A₀.res P).M k := fun τ =>
    if h : ∃ E' : weighted_atlas_transform.Data_1 (A.A₀.res P).M k, E.IsValuationRingSpecialization ⟨P, τ⟩ E' then h.choose else h₀.choose
  have red : ∀ τ ∈ t, E.IsValuationRingSpecialization ⟨P, τ⟩ (E' τ) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    simp only [E', dif_pos h]
    exact h.choose_spec
  have theta_addition_condition_of_plane_curve : ∀ τ ∈ t, exists_large_parameter_threshold E ⟨P, τ⟩ =
      ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 ((E' τ).map_111 (j + 1)) - Fin_101.eta_100 (E.map_111 (j + 1))) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    rw [integral_tuple_rank_bound E h]
    simp only [E', dif_pos h]
  rw [Finset.sum_congr rfl theta_addition_condition_of_plane_curve, Finset.sum_comm, finite_number_field_estimate_1, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (length A E P t E' (j + 1) red).2

theorem height_log_estimate (recursive_weight_bound : NumberFieldPrimeMeasures.number_field_prime_condition_8) (E : A.B.IntegralUnimodularTuple k) (t : Finset Nat.Primes) :
    ∑ P ∈ t, finite_number_field_estimate_1 E P * Real.log (P : ℕ) ≤
      2 * E.arithmetic_compatibility_of_three_comparisons * (∑ v, A.D (E.z v) + 90 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) := by
  rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with h0 | hpos
  · simp [finite_number_field_estimate_1, h0]
  have theta_addition_condition_of_plane_curve : ∀ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), ∑ P ∈ t, Real.log (P : ℕ) * torsion_card_le_degree_pow E P j ≤
      ∑ v, A.D (E.z v) + 90 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := fun j hj => by
    have hj' : j + 1 ≤ 2 * E.arithmetic_compatibility_of_three_comparisons + 1 := by have := Finset.mem_range.1 hj; omega
    have low := recursive_weight_bound A E (j + 1) t hpos hj'
    have top := A.dg.nonpos _ (generated_sublattice_of_unimodular E (j + 1))
    simp only [Finset.sum_neg_distrib] at low
    unfold torsion_card_le_degree_pow
    linarith
  calc ∑ P ∈ t, finite_number_field_estimate_1 E P * Real.log (P : ℕ)
      = ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), ∑ P ∈ t, Real.log (P : ℕ) * torsion_card_le_degree_pow E P j := by
        simp only [finite_number_field_estimate_1, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ _j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (∑ v, A.D (E.z v) + 90 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) :=
        Finset.sum_le_sum theta_addition_condition_of_plane_curve
    _ = 2 * E.arithmetic_compatibility_of_three_comparisons * (∑ v, A.D (E.z v) + 90 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem fixed_pair_count {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.FixedPairDecomposition k R H N z) : C.E.arithmetic_compatibility_of_three_comparisons = k * R := by
  simp [Data_1.arithmetic_compatibility_of_three_comparisons, C.range]

theorem witt_unit_difference_criterion {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.FixedPairDecomposition k R H N z) (π : A.IntegralFieldRealization)
    (E' : weighted_atlas_transform.Data_1 (A.A₀.res π.1).M k) (hE : C.E.IsValuationRingSpecialization π E') (s : A.Pol_101)
    (unit : ∀ v, IsUnit (π.2 s - (N v : witt_vector_ring π.1))) : E'.uniform_polynomial_criterion (Pair.exists_residue_specialization π s, 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have hu := ((unit v).map (WittVector.constantCoeff (p := π.1))).ne_zero
  rw [map_sub, map_intCast] at hu
  simpa [Data_1.polynomial_expression_bound_map_of_monomials, hE.1 v, C.exists_factorial_unit_threshold_of_std v, PrimeResidues_4.prime_ideal_extension_step, Pair.exists_residue_specialization, sub_eq_add_neg] using hu

end prime_condition_over_number_fields_1

open prime_condition_over_number_fields_1 in
theorem prime_condition_of_recursive_weight (data : NumberFieldPrimeMeasures.exists_injective_reduction) (length : NumberFieldPrimeMeasures.local_degree_error_bound) (fiber : NumberFieldPrimeMeasures.is_totally_split)
    (growth_sub_sq_le_sub_dist_sq : NumberFieldPrimeMeasures.reduction_evaluation_identity_1) (recursive_weight_bound : NumberFieldPrimeMeasures.number_field_prime_condition_8) : prime_condition_over_number_fields_1 := by
  intro A k R H N z C
  have rr : (C.E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := by exact_mod_cast fixed_pair_count C
  refine ⟨exists_large_parameter_threshold C.E, finite_number_field_estimate_1 C.E, ⟨parameter_threshold_nonneg length C.E, sum_threshold_le length C.E⟩,
    ⟨finite_place_estimate_nonneg C.E, fun t => ?_⟩, fun P s hP unit => ?_⟩
  · refine (height_log_estimate recursive_weight_bound C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.scaled_pair_sum
    simp only [hz, C.bounded_weight_decomposition, rr, prime_counting_scale]
    have exists_bounded_integer_kernel_generators : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  · obtain ⟨hex, inj⟩ := data A C P hP
    have off := witt_unit_difference_criterion C P hex.choose hex.choose_spec s unit
    rw [growth_sub_sq_le_sub_dist_sq A C P hex.choose s hex.choose_spec inj off, integral_tuple_rank_bound C.E hex, ← rr]
    exact fiber A C.E P hex.choose s hex.choose_spec off

end w_arith.AllDegreesForm_1.EquivariantRadialContraction
