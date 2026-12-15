import P.NuEqCoordinatePowSmul_M63534
import P.VecMulSurjectiveOfLeftInverse_M72566

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {Y : ProjectiveImageCriterion k K}
  {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)} (ψ : chart_prime_subring Y b q →+* ℂ)
  {auxiliary_matrix_minor : Fin n → Derivation k K K} {z : Fin n → K}

theorem specialize_minor_sum (derivation_mem_2 : ∀ m, ∀ w ∈ Y.localRing_1 b q, auxiliary_matrix_minor m w ∈ Y.localRing_1 b q) (c : Fin n → ℂ)
    {u w : K} (hu : u ∈ Y.localRing_1 b q) (hw : w ∈ Y.localRing_1 b q) :
    ∑ m, c m * complex_specialization ψ (auxiliary_matrix_minor m (u * w)) =
      complex_specialization ψ u * ∑ m, c m * complex_specialization ψ (auxiliary_matrix_minor m w) +
        complex_specialization ψ w * ∑ m, c m * complex_specialization ψ (auxiliary_matrix_minor m u) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    complex_specialization_add ψ (mul_mem_local_ring hu (derivation_mem_2 m w hw)) (mul_mem_local_ring hw (derivation_mem_2 m u hu)),
    complex_specialization_mul ψ hu (derivation_mem_2 m w hw), complex_specialization_mul ψ hw (derivation_mem_2 m u hu)]
  ring

theorem specialization_minor_monomial
    (hunit : ∀ t : Y.exists_chart_for_parameter_fiber b, t ∉ q.asIdeal → complex_specialization ψ t ≠ 0)
    (hDz : ∀ m i, auxiliary_matrix_minor m (z i) = if i = m then 1 else 0)
    (derivation_mem_2 : ∀ m, ∀ w ∈ Y.localRing_1 b q, auxiliary_matrix_minor m w ∈ Y.localRing_1 b q)
    (hz : ∀ i, z i ∈ Y.localRing_1 b q) :
    LinearIndependent ℂ (fun m : Fin n => fun l : Fin (Y.M + 1) =>
      complex_specialization ψ (auxiliary_matrix_minor m (Y.x l / Y.x b))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hgen : ∀ l, ∑ m, c m * complex_specialization ψ (auxiliary_matrix_minor m (Y.x l / Y.x b)) = 0 := by
    intro l
    have := congrFun hc l
    simpa [Finset.sum_apply] using this
  have h_loc_84 : ∀ w ∈ Y.exists_chart_for_parameter_fiber b, ∑ m, c m * complex_specialization ψ (auxiliary_matrix_minor m w) = 0 := by
    intro w hw
    change w ∈ Algebra.adjoin k _ at hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw
      exact hgen l
    | algebraMap r => simp [Derivation.map_algebraMap, complex_specialization_zero]
    | add u w hu hw h_loc_21950 h_arg_11415 =>
      have hu' := mem_local_ring_of_mem_chart Y b q hu
      have hw' := mem_local_ring_of_mem_chart Y b q hw
      simp only [map_add, complex_specialization_add ψ (derivation_mem_2 _ u hu') (derivation_mem_2 _ w hw'), mul_add,
        Finset.sum_add_distrib, h_loc_21950, h_arg_11415, add_zero]
    | mul u w hu hw h_loc_21950 h_arg_11415 =>
      rw [specialize_minor_sum ψ derivation_mem_2 c (mem_local_ring_of_mem_chart Y b q hu)
        (mem_local_ring_of_mem_chart Y b q hw), h_loc_21950, h_arg_11415, mul_zero, mul_zero, add_zero]
  have hloc : ∀ w ∈ Y.localRing_1 b q, ∑ m, c m * complex_specialization ψ (auxiliary_matrix_minor m w) = 0 := by
    intro w hw
    obtain ⟨t, even_theta_relations_of_arithmetic_data, hlo_166⟩ := id hw
    have h1 := h_loc_84 _ hlo_166
    have h2 := h_loc_84 _ t.2
    rw [specialize_minor_sum ψ derivation_mem_2 c (mem_local_ring_of_mem_chart Y b q t.2) hw, h2, mul_zero,
      add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hunit t even_theta_relations_of_arithmetic_data)
  have := hloc _ (hz i)
  simp only [hDz, apply_ite (complex_specialization ψ), complex_specialization_one, complex_specialization_zero, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
  exact this

theorem specialized_monomial_ne_zero_iff {a : Fin n → ℕ} (hz : ∀ i, z i ∈ Y.localRing_1 b q) :
    (∀ m, complex_specialization ψ (indexed_monomial_value z a m) ≠ 0) ↔ complex_specialization ψ (∏ i, z i ^ a i) ≠ 0 := by
  rw [specialization_prod ψ _ fun i _ => pow_mem_local_ring (hz i) (a i), Finset.prod_ne_zero_iff]
  refine forall_congr' fun m => ?_
  rw [specialization_pow ψ (hz m)]
  simp only [Finset.mem_univ, true_implies, indexed_monomial_value]
  by_cases h : a m = 0
  · simp [h, complex_specialization_one]
  · simp only [Nat.pos_of_ne_zero h, ite_true]
    exact (pow_ne_zero_iff h).symm

end w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3
