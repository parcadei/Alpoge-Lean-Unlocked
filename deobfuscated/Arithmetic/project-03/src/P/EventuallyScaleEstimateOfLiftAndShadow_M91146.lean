import P.DistLeOfRareResidueError_M44587

namespace is_dependent_over_set

open Complex ComplexArithmetic ComplexArithmetic.K
namespace FiniteMatrixSums_3

open AdjointGeneratingTriple Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {F : V n → ℂ} {m : ℕ}

noncomputable def Q (m : ℕ) (β : V n) (F : V n → ℂ) : V n → ℂ :=
  ∑ c : FiniteRelationWitnesses n m, ex (-2 * sym β (exists_kernel_vector_or_bounded_multiplier (up c))) • S (up c) F

theorem eve_101 (hm : Even m) (hl : ∀ l, trdeg_of_independent_coordinate_polynomials 1 ((m : ℝ) • exists_kernel_vector_or_bounded_multiplier l) F = F) {β : V n}
    {u : (n → ℤ) × (n → ℤ)} (hu : (m : ℝ) • β = exists_kernel_vector_or_bounded_multiplier u) (c c' : (n → ℤ) × (n → ℤ)) :
    ex (-2 * sym β (exists_kernel_vector_or_bounded_multiplier (c + (m : ℤ) • c'))) • S (c + (m : ℤ) • c') F =
      ex (-2 * sym β (exists_kernel_vector_or_bounded_multiplier c)) • S c F := by
  rw [lattice_action_add_multiple hm hl]
  congr 1
  refine ex_eq_of_sub_even (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
  rw [weierstrass_p_add, period_pair_smul_1, sym_add_right_1, sym_smul_right_2, ← sym_smul_left, Int.cast_natCast, hu,
    sym_lattice_embedding]
  push_cast
  ring

theorem exists_scalar_multiple_of_normalized_form [NeZero m] (h : Adj_101 Ω) (hm : Even m) (hF : DifferentiablePointGerm Ω 1 F)
    (hl : ∀ l, trdeg_of_independent_coordinate_polynomials 1 ((m : ℝ) • exists_kernel_vector_or_bounded_multiplier l) F = F) {β : V n} {u : (n → ℤ) × (n → ℤ)}
    (hu : (m : ℝ) • β = exists_kernel_vector_or_bounded_multiplier u) : ∃ c : ℂ, Q m β F = c • trdeg_of_independent_coordinate_polynomials 1 β (EvenAutomorphicFunctionConditions Ω) := by
  have h₁ : DifferentiablePointGerm Ω 1 (Q m β F) := Finset.sum_induction _ _ (fun _ _ => DifferentiablePointGerm.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.trdeg_of_independent_coordinate_polynomials h _).smul _).smul _
  have h₂ : ∀ l, trdeg_of_independent_coordinate_polynomials 1 (exists_kernel_vector_or_bounded_multiplier l) (Q m β F) =
      ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym β (exists_kernel_vector_or_bounded_multiplier l)) • Q m β F := by
    intro l
    rw [Q, theta_series_translation, ← infinite_place_log_sum (fun c => ex (-2 * sym β (exists_kernel_vector_or_bounded_multiplier c)) • S c F) (eve_101 hm hl hu) l,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [valuation_polynomial_smul, lattice_translation_formula, smul_comm, smul_smul (ex (2 * _)), ← determinant_product_equations_add, weierstrass_p_add, sym_add_right_1]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.plane_interpolation_bound (h₁.trdeg_of_independent_coordinate_polynomials h (-β)) fun l => by
    have e := congrArg (trdeg_of_independent_coordinate_polynomials 1 (-β)) (h₂ l)
    rw [period_uniformization_comp, valuation_polynomial_smul, valuation_polynomial_smul, quadratic_exp_invariant_int_shift, smul_comm, ← inv_smul_eq_iff₀ (ex_pow_succ_ne_zero _)] at e
    rw [← e, period_uniformization_comp, add_comm, smul_smul, sym_skew (exists_kernel_vector_or_bounded_multiplier l), sym_neg_left]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (ex_pow_succ_ne_zero _), ← determinant_product_equations_add]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← valuation_polynomial_smul, ← hc, period_uniformization_comp, sym_neg_left, sym_self_eq_zero, add_neg_cancel, period_action_zero]
  simp [ex_zero_2]

omit [Fintype n] [DecidableEq n] in
theorem lattice_embedding_injective : Function.Injective (exists_kernel_vector_or_bounded_multiplier (n := n)) := fun _ _ e =>
  Prod.ext (funext fun i => Int.cast_injective (congrFun (congrArg Prod.fst e) i))
    (funext fun i => Int.cast_injective (congrFun (congrArg Prod.snd e) i))

omit [Fintype n] [DecidableEq n] in
theorem eq_of_lift_congruent {c c' : FiniteRelationWitnesses n m} {l : (n → ℤ) × (n → ℤ)} (e : up c = up c' + (m : ℤ) • l) :
    c = c' := by
  have k : ∀ (x y : Fin m) (z : ℤ), ((x : ℕ) : ℤ) = (y : ℕ) + m * z → x = y := fun x y z e => by
    have := congrArg (· % (m : ℤ)) e
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt x.2,
      Nat.mod_eq_of_lt y.2, Nat.cast_inj] at this
    exact Fin.ext this
  exact Prod.ext (funext fun i => k _ _ _ (congrFun (congrArg Prod.fst e) i))
    (funext fun i => k _ _ _ (congrFun (congrArg Prod.snd e) i))

end

end FiniteMatrixSums_3

variable {κ N : ℕ} {σ : RingAut ℂ} {τ : ℂ}
end is_dependent_over_set
