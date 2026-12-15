import Mathlib
import P.RationalBoxApproximation_M64158
import P.PeriodFunctionInvariance_M27327
set_option autoImplicit false

open Matrix Complex MvPolynomial

namespace differential_continuity_condition.is_regular_within_at
open SiegelGeometry (zilber_pink_height_bound_1 Base FiniteRelationWitnesses con_100 number_field_evaluation_estimate analytic_sequence_of_auxiliary_hypotheses level_function_space)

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

theorem sum_mul_vec_smul (hF : zilber_pink_height_bound_1) : differential_continuity_condition.is_regular_within_at := by
  intro g M 𝒯 h_arg_1258 𝔩 τ₀ hN b u hu
  have h_exists_155 : ∃ c', Base g M c' 𝒯 := by
    obtain ⟨-, -, -, c', -, -, -, -, -, -, hB⟩ := h_arg_1258
    exact ⟨c', hB⟩
  obtain ⟨c', hB⟩ := h_exists_155
  refine ⟨{f | f ∈ level_function_space M ∧ ∀ τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, u τ = 0 → f τ = 0}, fun f hf => hf.1, ?_⟩
  ext τ
  constructor
  · rintro ⟨hτ, hu0⟩
    exact ⟨hτ, fun f hf => hf.2 τ hτ hu0⟩
  rintro ⟨hτ, hf⟩
  refine ⟨hτ, ?_⟩
  have key := filtration_polynomial_data hF h_arg_1258 hN (trace_span_inf_condition h_arg_1258 _) (fun _ : Unit => b) (fun _ => u) fun _ =>
    ⟨hu.integral_of_derivation_valuation_bounds, fun σ hσ σ' hσ' s h => hu.inv σ hσ σ' hσ' s h.2, hu.bdd⟩
  set A := con_100 (Sum.elim (fun _ => 1) fun _ : Unit => b)
    (Sum.elim (fun i τ => number_field_evaluation_estimate M τ i) fun _ : Unit => u) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)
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
  obtain ⟨T, hT, adj_101⟩ := hB.exists_bounded_eliminant_of_invariant_family τ hτ.1
  obtain ⟨s, hs, τ', hτ', hx⟩ := key _ house_zero_2 ⟨T, hT, by simpa using adj_101⟩
  have hθ : number_field_evaluation_estimate M τ = s • number_field_evaluation_estimate M τ' := by
    funext i
    simpa using hx (.inl i)
  have hu' : u τ' = 0 := by
    have h0 := hx (.inr ())
    simp only [Sum.elim_inr] at h0
    exact (mul_eq_zero.1 h0.symm).resolve_left (pow_ne_zero _ hs)
  rw [hu.inv τ' hτ' τ hτ s hθ, hu', mul_zero]

end differential_continuity_condition.is_regular_within_at
