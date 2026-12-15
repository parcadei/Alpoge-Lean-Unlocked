import P.ScaleDominates_M61470
import P.MemLevelThreeOfRelated_M08380

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.FilteredSections.C
open Set MvPowerSeries UniformBounds_1
theorem minimal_prime_eq_ker_aeval (exists_unique_power_series_lift : UniformBounds_1.intermediate_field_ideal_condition_2) : UniformPoints_1.C.siegel_family_number_field_valuation_condition_1 := by
  intro k K _ _ _ _ fg σ _ _ f D exists_valuation_comparison_family N V θ exists_theta_ne_zero h
  obtain ⟨⟨τ, ty⟩, e⟩ := exists_unique_power_series_lift.1 k K fg σ f D exists_valuation_comparison_family
  generalize hU : Submodule.span k (insert 1 (range f)) = U at h
  have x : ∀ i, (X i : MvPowerSeries σ K) ∈ FilteredRationalSection τ (U : Set K) := fun i => by
    have := AlgebraicSubextensions.mem_filtered_section_of_step (τ := τ) (S := (U : Set K)) (u := ![1, f i]) (Fin.forall_fin_two.2 ⟨hU.le (Submodule.subset_span (.inl rfl)), hU.le (Submodule.subset_span (.inr ⟨i, rfl⟩))⟩) ![f i, -1]
    simpa [valuation_bound_of_derivation_stability, e τ ty] using this
  have p : ∀ s : Finset σ, (∏ i ∈ s, X i : MvPowerSeries σ K) ∈ FilteredRationalSection τ ((U ^ s.card :) : Set K) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact AlgebraicSubextensions.pow_succ_mem_filtered_section (AlgebraicSubextensions.constant_mem_filtered_section U.zero_mem) 0
    | insert i s n ih =>
      rw [Finset.prod_insert n, Finset.card_insert_of_notMem n, _root_.pow_succ, _root_.mul_comm (X i)]
      exact AlgebraicSubextensions.mul_mem_filtered_rational_section ih (x i)
  have q := AlgebraicSubextensions.pow_succ_mem_filtered_section (p Finset.univ) N
  rw [← _root_.pow_mul, ← Finset.prod_pow] at q
  simp only [X_pow_eq, prod_monomial, Finset.prod_const_one] at q
  obtain ⟨n, u, c, m, q⟩ := q
  have r : valuation_bound_of_derivation_stability τ (fun j => θ * u j) c = C θ * monomial (∑ i, Finsupp.single i N) 1 := by
    rw [q]
    simp only [valuation_bound_of_derivation_stability, _root_.map_mul, Finset.mul_sum, _root_.mul_assoc]
  refine ⟨σ, inferInstance, inferInstance, f, D, τ, fun _ => 1, ∑ i, Finsupp.single i N, ty, fun i => ⟨one_pos, by simp [Finsupp.single_apply]⟩, valuation_bound_of_derivation_stability τ (fun j => θ * u j) c, AlgebraicSubextensions.mem_filtered_section_of_step (fun j => h _ (m ⟨j, rfl⟩)) c, ?_, fun γ n z => (z ?_).elim⟩
  · rwa [r, coeff_C_mul, coeff_monomial_same, _root_.mul_one]
  · rw [r, coeff_C_mul, coeff_monomial_ne n, mul_zero]
end UniformPoints_1.FilteredSections.C
