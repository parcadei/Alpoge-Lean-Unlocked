import P.ArithmeticFunctionFamily_M32806
import P.AevalPderivPolynomialAeval_M93094

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.ValuationSupport_2
open MvPowerSeries Set

section
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] {τ : F →ₐ[k] MvPowerSeries σ F}

theorem mem_filtered_section_of_step {ι : Type} [Fintype ι] {U : Set K} (u : ι → K) (c : ι → F) (h : ∀ i, u i ∈ U) : valuation_bound_of_derivation_stability τ u c ∈ FilteredRationalSection τ U := by
  refine ⟨Fintype.card ι, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact h _
  · exact ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * map (algebraMap F K) (τ (c i))).symm

theorem mul_mem_filtered_rational_section {U U' : Submodule k K} {s s' : MvPowerSeries σ K} (h : s ∈ FilteredRationalSection τ (U : Set K)) (h' : s' ∈ FilteredRationalSection τ (U' : Set K)) :
    s * s' ∈ FilteredRationalSection τ ((U * U' :) : Set K) := by
  obtain ⟨n, u, c, hu, rfl⟩ := h
  obtain ⟨n', u', c', hu', rfl⟩ := h'
  have e : valuation_bound_of_derivation_stability τ u c * valuation_bound_of_derivation_stability τ u' c' = valuation_bound_of_derivation_stability τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [valuation_bound_of_derivation_stability, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  exact mem_filtered_section_of_step _ _ fun p => Submodule.mul_mem_mul (hu ⟨_, rfl⟩) (hu' ⟨_, rfl⟩)

theorem const_mul_map_mem_section : (1 : MvPowerSeries σ K) ∈ FilteredRationalSection τ ((1 : Submodule k K) : Set K) := by
  have e : (1 : MvPowerSeries σ K) = valuation_bound_of_derivation_stability τ (fun _ : Unit => (1 : K)) fun _ => 1 := by simp [valuation_bound_of_derivation_stability]
  rw [e]
  exact mem_filtered_section_of_step _ _ fun _ => Submodule.one_le.1 le_rfl

theorem boolean_product_sum_eq_monomial {ι : Type} (T : Finset ι) {U : Submodule k K} {s : ι → MvPowerSeries σ K} (h : ∀ i, s i ∈ FilteredRationalSection τ (U : Set K)) :
    ∏ i ∈ T, s i ∈ FilteredRationalSection τ ((U ^ T.card :) : Set K) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, pow_zero]; exact const_mul_map_mem_section
  | insert a T ha ih => rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']; exact mul_mem_filtered_rational_section (h a) ih

theorem coeff_taylor_derivation [Fintype σ] [DecidableEq σ] {t : σ → F} {D : σ → Derivation k F F} (T : DifferentialTaylorMap t D τ) {ι : Type} [Fintype ι] (u : ι → K) (c : ι → F) (i : σ) (α : σ →₀ ℕ) :
    coeff α (valuation_bound_of_derivation_stability τ u fun j => D i (c j)) = (α i + 1) * coeff (α + Finsupp.single i 1) (valuation_bound_of_derivation_stability τ u c) := by
  simp only [valuation_bound_of_derivation_stability, map_sum, coeff_C_mul, coeff_map, T.aev_100, Finset.mul_sum, map_mul, map_add, map_natCast, map_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
end

theorem filtered_sum_congr {K ι : Type} [Field K] {q : ℕ} (T : Finset ι) {s : ι → MvPowerSeries (Fin q) K} {γ : ι → Fin q →₀ ℕ} (h : ∀ i, polynomial_variable_condition_1 (s i) (γ i)) :
    polynomial_variable_condition_1 (∏ i ∈ T, s i) (∑ i ∈ T, γ i) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact measure_difference_le_transform
  | insert a T ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha]; exact (h a).mul ih

theorem even_theta_relation_estimate : UniformBounds_1.ExtendedRiemannHypothesis_1 := by
  intro k F K _ _ _ _ _ _ _ _ _ _ q t D τ U T _
  haveI := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k K
  have low : IsLowerSet (leading_exponents τ (U : Set K)) := by
    refine eventually_plane_integral_estimate ?_
    rintro γ i ⟨_, ⟨n, u, c, hu, rfl⟩, h⟩
    exact ⟨_, ⟨n, u, fun j => D i (c j), hu, rfl⟩, polynomial_variable_condition_1.aev_100 h (coeff_taylor_derivation T u c i)⟩
  refine ⟨low, fun s hs h0 => ?_, fun B N hB hN => ?_⟩
  · obtain ⟨γ, h⟩ := exists_initial_exponent h0
    exact ⟨γ, ⟨s, hs, h⟩, h.order⟩
  have affine_relation_system_and : ∀ i, ∃ s ∈ FilteredRationalSection τ (U : Set K), polynomial_variable_condition_1 s (Finsupp.single i N) := by
    intro i
    obtain ⟨γ, hγ, l⟩ := drop_nonpos_of_zero_direction hB hN i
    exact low (Finsupp.single_le_iff.2 l) hγ
  choose s hs hl using affine_relation_system_and
  have L := filtered_sum_congr Finset.univ hl
  have S := boolean_product_sum_eq_monomial Finset.univ hs
  rw [Finset.card_univ, Fintype.card_fin] at S
  obtain ⟨ω, hω, hw⟩ := exists_positive_weight_separating_deglex (∑ i : Fin q, Finsupp.single i N)
  refine ⟨Fin q, inferInstance, inferInstance, t, D, τ, ω, _, T, fun i => ⟨hω i, ?_⟩, _, S, L.1, fun γ' eva_108 h => hw γ' ?_⟩
  · simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  · exact lt_of_le_of_ne (L.2 γ' h) fun e => eva_108 (toDegLex.injective e).symm

end UniformBounds_1.ValuationSupport_2
