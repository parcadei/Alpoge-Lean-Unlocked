import Mathlib
import P.EventuallyAndOfFieldExtensions_M17692
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false

open Matrix Complex MvPolynomial

namespace SiegelGeometry.DifferentialMatrices

private theorem eval_smul_of_homogeneous_ternary {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : σ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : d.degree = k := by
    by_contra h
    exact (mem_support_iff.1 hd) (hP.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem homogeneous_component_vanishes_1 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ}
    {x : σ → ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = 0) (k : ℕ) :
    eval x (homogeneousComponent k P) = 0 := by
  classical
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent j P)) * Polynomial.X ^ j
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun s hs => ?_
    have hs0 := h s (Set.mem_compl_singleton_iff.1 hs)
    rw [← sum_homogeneousComponent P, map_sum] at hs0
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Q, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← hs0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_smul_of_homogeneous_ternary (homogeneousComponent_isHomogeneous j P), mul_comm]
  by_cases hk : k ∈ Finset.range (P.totalDegree + 1)
  · have hc := congrArg (fun p : Polynomial ℂ => p.coeff k) hQ
    simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hk] using hc
  · rw [homogeneousComponent_eq_zero k P (by simpa [Nat.lt_succ_iff] using hk), map_zero]

end SiegelGeometry.DifferentialMatrices

theorem SiegelGeometry.DifferentialMatrices.polynomial_condition_of_smooth_continuity : SiegelGeometry.coefficientNorm_1 → SiegelGeometry.small_range_lie_subspace_laws → SiegelGeometry.binary_lie_comparison_property → SiegelGeometry.smooth_continuity_condition_2 → SiegelGeometry.extension_multivariate_degree_condition := by
  intro _ polynomial_matrix_data_4 _ h_loc_18327 g M 𝒯 h_arg_1258 b u hu
  have h_exists_155 : ∃ c', Base g M c' 𝒯 := by
    obtain ⟨-, -, -, c', -, -, -, -, -, -, hB⟩ := h_arg_1258
    exact ⟨c', hB⟩
  obtain ⟨c', hB⟩ := h_exists_155
  refine ⟨{f | f ∈ level_function_space M ∧ ∀ τ ∈ exi_130 g, u τ = 0 → f τ = 0}, fun f hf => hf.1, ?_⟩
  ext τ
  constructor
  · rintro ⟨hτ, hu0⟩
    exact ⟨hτ, fun f hf => hf.2 τ hτ hu0⟩
  rintro ⟨hτ, hf⟩
  refine ⟨hτ, ?_⟩
  obtain ⟨-, -, 𝔰, h_loc_5708, hdom, -⟩ := (polynomial_matrix_data_4 g τ).2.2.2 hτ
  obtain ⟨h_arg_13564, hws, -⟩ := (polynomial_matrix_data_4 g τ).2.1 𝔰 h_loc_5708
  have h_loc_573 : analytic_sequence_of_auxiliary_hypotheses 𝔰 τ = exi_130 g := hws.symm.trans hdom
  have key := h_loc_18327 g M 𝒯 h_arg_1258 𝔰 τ h_arg_13564 Unit (fun _ => b) (fun _ => u) (fun _ => hu)
  simp only [h_loc_573] at key
  set A := con_100 (Sum.elim (fun _ => 1) fun _ : Unit => b)
    (Sum.elim (fun i τ => number_field_evaluation_estimate M τ i) fun _ : Unit => u) (exi_130 g)
  let cut : MvPolynomial (FiniteRelationWitnesses g M ⊕ Unit) ℂ → MvPolynomial (FiniteRelationWitnesses g M) ℂ :=
    fun R => aeval (Sum.elim X fun _ => 0) R
  have h_loc_11894 : ∀ R (y : FiniteRelationWitnesses g M → ℂ), eval y (cut R) = aeval (Sum.elim y fun _ => 0) R := by
    intro R y
    induction R using MvPolynomial.induction_on with
    | C a => simp [cut]
    | add p q hp hq => simp_all [cut]
    | mul_X p i hp => cases i <;> simp_all [cut]
  have house_zero_2 : Sum.elim (number_field_evaluation_estimate M τ) (fun _ => (0 : ℂ)) ∈ zeroLocus ℂ (vanishingIdeal ℂ A) := by
    rw [mem_zeroLocus_iff]
    intro R hR
    rw [← h_loc_11894, ← sum_homogeneousComponent (cut R), map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine hf (fun τ' => eval (number_field_evaluation_estimate M τ') (homogeneousComponent k (cut R)))
      ⟨⟨k, _, homogeneousComponent_isHomogeneous k _, fun _ => trivial, rfl⟩, ?_⟩
    intro τ' hτ' hu'
    refine homogeneous_component_vanishes_1 (fun s hs => ?_) k
    rw [h_loc_11894]
    refine (mem_vanishingIdeal_iff.1 hR) _ ⟨s, hs, τ', hτ', fun i => ?_⟩
    cases i <;> simp [hu']
  obtain ⟨T, hT, adj_101⟩ := hB.exists_bounded_eliminant_of_invariant_family τ hτ
  obtain ⟨s, hs, τ', hτ', hx⟩ := key _ house_zero_2 ⟨T, hT, by simpa using adj_101⟩
  have hθ : number_field_evaluation_estimate M τ = s • number_field_evaluation_estimate M τ' := by
    funext i
    simpa using hx (.inl i)
  have hu' : u τ' = 0 := by
    have h0 := hx (.inr ())
    simp only [Sum.elim_inr] at h0
    exact (mul_eq_zero.1 h0.symm).resolve_left (pow_ne_zero _ hs)
  rw [hu.inv τ' hτ' τ hτ s hθ, hu', mul_zero]
