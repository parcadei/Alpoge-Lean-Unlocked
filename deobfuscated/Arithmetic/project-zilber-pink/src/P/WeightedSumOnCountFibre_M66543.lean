import P.LocalCongruenceOfIntertwining_M77392
import P.ExistsPosOfLocalEvalBounds_M56217

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M.IntegralPolynomialRelations_1
open Polynomial PolynomialMethods.K AckermannBounds_1
variable {κ : Type} [Fintype κ] {R : ℕ} {g : MvPolynomial (κ ⊕ Unit) ℂ}
theorem finite_zero_free_polydisc (κ : Type) [Fintype κ] (R : ℕ) : {P : MvPolynomial κ ℂ | ZeroFreePolydisc R P}.Finite := by
  classical
  exact ((Set.Finite.pi' fun _ : MonomialPhaseOperator κ R => estimate_le_of_index_le.finite_dependent_elements (K := ℂ) R).image valuation_bound_polynomial_eval).subset fun P h => ⟨_, fun _ => h.2 _, reconstruct_from_coefficients h.1⟩
def exists_generic_point_of_prime (ζ : κ → ℂ) : MvPolynomial (κ ⊕ Unit) ℂ →ₐ[ℂ] ℂ[X] := MvPolynomial.aeval (Sum.elim (fun i => C (ζ i)) fun _ => X)
omit [Fintype κ] in
theorem eval_specialization_eq_eval_sum (ζ : κ → ℂ) (t : ℂ) (g) : (exists_generic_point_of_prime ζ g).eval t = MvPolynomial.eval (Sum.elim ζ fun _ => t) g :=
  (MvPolynomial.comp_aeval_apply _ (aeval t) g).trans (congrArg (MvPolynomial.eval · g) (funext (Sum.rec (by simp) (by simp))))
def coefficient_condition_2 (d : ℕ) (g : MvPolynomial (κ ⊕ Unit) ℂ) : Prop := ∀ (s : ℂ) ζ, exists_generic_point_of_prime (s • ζ) g = C (s ^ d) * exists_generic_point_of_prime ζ g
theorem weighted_sum_on_count_fibre (h : ZeroFreePolydisc R g) {h_loc_4676} (n : exists_generic_point_of_prime h_loc_4676 g ≠ 0) : ∃ d ≤ R, ∃ g', ZeroFreePolydisc R g' ∧ exists_generic_point_of_prime h_loc_4676 g' ≠ 0 ∧ coefficient_condition_2 d g' ∧
    ∀ ζ t, (∀ s : ℂ, s ≠ 0 → (exists_generic_point_of_prime (s • ζ) g).eval t = 0) → (exists_generic_point_of_prime ζ g').eval t = 0 := by
  classical
  let w : κ ⊕ Unit → ℕ := Sum.elim 1 0
  let c := fun d => MvPolynomial.weightedHomogeneousComponent w d g
  have co := fun d => MvPolynomial.coeff_weightedHomogeneousComponent (w := w) d g
  have e : g = ∑ d ∈ Finset.range (R + 1), c d := MvPolynomial.ext _ _ fun μ => by
    simp only [MvPolynomial.coeff_sum, c, co, Finset.sum_ite_eq, Finset.mem_range]
    refine (ite_eq_left_iff.2 fun z => by_contra fun q => z (Nat.lt_succ_of_le (le_trans ?_
      ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 (Ne.symm q))).trans h.1)))).symm
    exact Finset.sum_le_sum fun i _ => by cases i <;> simp [w]
  have hg : ∀ d, coefficient_condition_2 d (c d) := fun d s ζ => by
    rw [(c d).as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ m => ?_
    rw [← MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d g (MvPolynomial.mem_support_iff.1 m)]
    simp [exists_generic_point_of_prime, MvPolynomial.aeval_monomial, Finsupp.weight_apply, Finsupp.sum_fintype, w, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, mul_left_comm, mul_assoc]
  obtain ⟨d, m, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((map_sum (exists_generic_point_of_prime h_loc_4676) c _).symm.trans_ne (e ▸ n))
  refine ⟨d, Nat.le_of_lt_succ (Finset.mem_range.1 m), c d, ⟨(MvPolynomial.totalDegree_le_of_support_subset fun μ => ?_).trans h.1, fun μ => ?_⟩,
    n, hg d, fun ζ t z => ?_⟩
  · simp +contextual [c, co]
  · rw [co]; split_ifs; exacts [h.2 μ, zero_is_dependent (projective_scaling_pos (h.2 μ))]
  have := congrArg (coeff · d) (eq_zero_of_infinite_isRoot (∑ k ∈ Finset.range (R + 1), monomial k ((exists_generic_point_of_prime ζ (c k)).eval t))
    ((Set.finite_singleton 0).infinite_compl.mono fun s q => Eq.trans (by
      conv_rhs => rw [e]
      simp [eval_finset_sum, hg _ s ζ, mul_comm]) (z s q)))
  simpa [coeff_monomial, Finset.mem_range.1 m] using this
theorem zero_free_polydisc_pow {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} (n : Fintype.card σ ≤ R) (h : ZeroFreePolydisc R P) {e : ℕ} (l : e ≤ R) : ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[8] R) (P ^ e) := by
  simpa using polynomial_bounds_prod n (s := Finset.range e) (by simpa) fun _ _ => h
def absolute_value_profile_condition (R : ℕ) (u : (κ → ℂ) × ℂ) : Prop := ∃ (g : {g : MvPolynomial (κ ⊕ Unit) ℂ // ZeroFreePolydisc R g}) (i j : Fin (R + 1)) (p h : Fin (R + 1) → ℂ),
  (∀ t, (∑ k, p k * t ^ k.1) * ∑ k, h k * t ^ k.1 = MvPolynomial.eval (Sum.elim u.1 fun _ => t) g.1) ∧ u.2 = p i * h j
theorem finite_absolute_value_profile_fiber (ζ : κ → ℂ) : {c | absolute_value_profile_condition R (ζ, c)}.Finite := by
  haveI := (finite_zero_free_polydisc (κ ⊕ Unit) R).to_subtype
  refine (Set.finite_iUnion fun v : {g : MvPolynomial (κ ⊕ Unit) ℂ | ZeroFreePolydisc R g} × Fin (R + 1) × Fin (R + 1) => finite_factor_coefficient_products (exists_generic_point_of_prime ζ v.1) v.2.1 v.2.2).subset
    fun c ⟨g, i, j, p, h, e, q⟩ => Set.mem_iUnion_of_mem (g, i, j) ⟨∑ k, monomial k.1 (p k), ∑ k, monomial k.1 (h k), Polynomial.funext fun t => ?_, ?_⟩
  · simpa [eval_finset_sum, eval_specialization_eq_eval_sum] using e t
  · simpa [coeff_monomial, Fin.val_inj] using q
omit [Fintype κ] in
theorem profile_mul_coeff (k : ZeroFreePolydisc R g) {ζ p h} (n : exists_generic_point_of_prime ζ g ≠ 0) (e : p * h = exists_generic_point_of_prime ζ g) {i j} (l : i ≤ R) (l' : h.coeff j ≠ 0) : absolute_value_profile_condition R (ζ, p.coeff i * h.coeff j) := by
  have d : (exists_generic_point_of_prime ζ g).natDegree ≤ R := (MvPolynomial.aeval_natDegree_le (n := 1) _ k.1 _ (Sum.rec (by simp) (by simp))).trans_eq (mul_one R)
  have d1 := Nat.lt_succ_of_le ((natDegree_le_of_dvd ⟨_, e.symm⟩ n).trans d)
  have d2 := Nat.lt_succ_of_le ((natDegree_le_of_dvd (Dvd.intro_left _ e) n).trans d)
  exact ⟨⟨g, k⟩, ⟨i, Nat.lt_succ_of_le l⟩, ⟨j, (le_natDegree_of_ne_zero l').trans_lt d2⟩, fun k => p.coeff k, fun k => h.coeff k, fun t => by
    rw [← eval_specialization_eq_eval_sum, ← e, eval_mul, eval_eq_sum_range' d1, eval_eq_sum_range' d2, Finset.sum_range, Finset.sum_range], rfl⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem bounded_automorphy_absolute_value_profile (B : ContainsSpecialLinear_1 R) (n : Fintype.card κ ≤ R) : bounded_automorphy_condition (A 1 R) (absolute_value_profile_condition (κ := κ) R) := by
  classical
  rintro w a w' a' e ⟨g, i, j, k⟩
  refine ⟨g, i, j, (?_ : bounded_automorphy_condition (A 1 R) fun u : (κ → ℂ) × ℂ => ∃ p h : Fin (R + 1) → ℂ, (∀ t, (∑ k, p k * t ^ k.1) * ∑ k, h k * t ^ k.1 =
    MvPolynomial.eval (Sum.elim u.1 fun _ => t) g.1) ∧ u.2 = p i * h j) w a w' a' e k⟩
  have : ScaleDominates (det_102 B) (Fintype.card κ) 0 := ⟨n⟩
  have := PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 B) g.2
  exact bounded_relation_estimate B
end PolynomialMethods.M.IntegralPolynomialRelations_1
