import P.ExIntMul_M55249

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix

theorem algebraic_of_fourth_power_relations {ι α : Type} [Finite ι] [Fintype α] {y : ι → ℂ}
    (h : ∀ i, ∃ (c : α → ℂ) (r : α → ι), (∀ a, IsAlgebraic ℚ (c a)) ∧ y i ^ 4 = ∑ a, c a * y (r a)) (i : ι) :
    IsAlgebraic ℚ (y i) := by
  by_contra hi
  obtain ⟨W, hW, hy⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure ℚ ℂ).toSubring) (x := y i) fun h => hi (IsIntegral.isAlgebraic h)
  have := Nonempty.intro i
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => W.valuation (y j)
  have lt : 1 < W.valuation (y j) := (not_le.1 (mt (W.valuation_le_one_iff _).1 hy)).trans_le (hj i)
  obtain ⟨c, r, hc, e⟩ := h j
  have le : W.valuation (y j ^ 4) ≤ W.valuation (y j) := by
    rw [e]
    refine Valuation.map_sum_le _ fun a _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hc a).isIntegral))).trans (hj _)
  rw [map_pow] at le
  exact le.not_gt (by simpa using pow_lt_pow_right₀ lt (show 1 < 4 by norm_num))

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem finite_theta_fourier_sum (h : Adj_101 Ω) : ∃ c : FiniteRelationWitnesses ν 2 → ℂ,
    (∀ x, Fintype.card (FiniteRelationWitnesses ν 2) * EvenAutomorphicFunctionConditions Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b, c b * exi_109 2 Ω x b) ∧
      ∀ b, c b * EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b) = ∑ d : FiniteRelationWitnesses ν 2,
        ex (-2 * sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier (up d))) * (ex ((up d).1 ⬝ᵥ (up d).2 : ℤ) * EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate d) ^ 4) := by
  have integral_of_derivation_valuation_bounds : DifferentiablePointGerm Ω 1 fun x => EvenAutomorphicFunctionConditions Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using automorphic_product_half h (a := 0) (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using exists_smul_translate_of_periodic (m := 2) h even_two integral_of_derivation_valuation_bounds fun l => funext fun x => by
    rw [trdeg_of_independent_coordinate_polynomials, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, one_smul, automorphic_norm_formula h, ← quadratic_exp_invariant_int_shift,
      ← determinant_product_equations_add, mul_pow, ← mul_assoc, ← zpow_natCast (ex _), ← ex_int_mul, ← determinant_product_equations_add,
      ex_eq_of_sub_even (t := 0) (2 * (l.1 ⬝ᵥ l.2)), ex_zero_2, one_mul]
    rw [sym_smul_left, sym_smul_right_2]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b => ?_⟩
  · exact (congrFun (sum_relation_operators (m := 2) (F := fun x => EvenAutomorphicFunctionConditions Ω ((1 / 2 : ℝ) • x) ^ 4)) x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ => generic_point_eq_orbit_eval h x b ▸ congrFun (hc b) x))
  · simpa [P, S, trdeg_of_independent_coordinate_polynomials, sym_zero_1, ex_zero_2, integral_generator_mod_prime] using (congrFun (hc b) 0).symm

theorem theta_algebraicity_transfer (h : Adj_101 Ω) {κ : ℂ} (infinite_place_bounds_1 : κ ≠ 0) (alg : ∀ d : FiniteRelationWitnesses ν 2, IsAlgebraic ℚ (EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate d) / κ))
    (odd : ∀ b : FiniteRelationWitnesses ν 2, EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b) = 0 → ∀ x, exi_109 2 Ω (-x) b = -exi_109 2 Ω x b) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M)
    (r : FiniteRelationWitnesses ν M) : IsAlgebraic ℚ (theta_coefficient M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := finite_theta_fourier_sum h
  have card : (Fintype.card (FiniteRelationWitnesses ν 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let c' := fun b => c b * EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b) / κ ^ 4 / (EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b) / κ) / ((2 * Fintype.card (FiniteRelationWitnesses ν 2) : ℕ) : ℂ)
  have mul_inv_mul_cancel_1 : ∀ b (n : ℤ), IsAlgebraic ℚ (c' b * ex (1 / M ^ 2) ^ n) := fun b n => by
    refine ((IsAlgebraic.mul ?_ (alg b).inv).mul (isAlgebraic_natCast _).inv).mul ?_
    · rw [hc', Finset.sum_div]
      refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun d _ => ?_
      rw [mul_div_assoc, mul_div_assoc, ← div_pow]
      exact IsAlgebraic.mul (by simpa using is_algebraic_ex_sym_of_rat (exists_equivariant_coordinate_algebra_1 b) (is_rat_lattice_embedding (up d)) (-2))
        (IsAlgebraic.mul (by simpa using algebraic_ex_rational ((up d).1 ⬝ᵥ (up d).2 : ℤ)) ((alg d).pow 4))
    · rw [← ex_int_mul]
      simpa using algebraic_ex_rational (n * (1 / M ^ (2 : ℕ)))
  refine algebraic_of_fourth_power_relations (α := FiniteRelationWitnesses ν 2 ⊕ FiniteRelationWitnesses ν 2) (y := fun r => theta_coefficient M Ω r / κ) (fun r => ?_) r
  choose n₁ r₁ h₁ using normalized_generic_point_eq_exp h M₀ hM ((2 : ℤ) • up r)
  choose n₂ r₂ h₂ using normalized_generic_point_eq_exp h M₀ hM ((-2 : ℤ) • up r)
  rw [torsion_card_le_degree_pow, period_pair_smul_1, smul_comm, ← integral_generator_mod_prime] at h₁ h₂
  rw [Int.cast_neg, neg_smul] at h₂
  have e₁ := hc (((2 : ℤ) : ℝ) • field_range_le_of_ratios_generate r)
  have e₂ := hc (-(((2 : ℤ) : ℝ) • field_range_le_of_ratios_generate r))
  rw [smul_neg, automorphic_norm_neg] at e₂
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁ e₂
  refine ⟨Sum.elim (fun b => c' b * ex (1 / M ^ 2) ^ n₁ b) fun b => c' b * ex (1 / M ^ 2) ^ n₂ b, Sum.elim r₁ r₂,
    fun a => a.rec (fun b => mul_inv_mul_cancel_1 b _) fun b => mul_inv_mul_cancel_1 b _, ?_⟩
  have e : (theta_coefficient M Ω r / κ) ^ 4 = (Fintype.card (FiniteRelationWitnesses ν 2) * EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate r) ^ 4 + Fintype.card (FiniteRelationWitnesses ν 2) * EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate r) ^ 4) /
      (κ ^ 4 * (2 * Fintype.card (FiniteRelationWitnesses ν 2))) := by
    rw [theta_coefficient]
    field_simp
    ring
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [e, congrArg₂ (· + ·) e₁ e₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b) = 0
  · rw [odd b hb]
    simp [c', hb]
  · simp only [c', h₁, h₂]
    push_cast
    field_simp

omit [Fintype ν] in
theorem siegel_diagonal_mul_i [Finite ν] {τ : ℂ} (h : 0 < τ.im) : Adj_101 (diagonal fun _ : ν => τ) :=
  ⟨isSymm_diagonal _, by
    rw [diagonal_map Complex.zero_im]
    exact posDef_diagonal_iff.2 fun _ => h⟩

theorem sum_over_determinant_fiber {τ : ℂ} (h : 0 < τ.im) : ∃ c : ℂ, c ≠ 0 ∧ ∀ a : V ν, EvenAutomorphicFunctionConditions (diagonal fun _ => τ) a =
    c * ∏ i, EvenAutomorphicFunctionConditions (diagonal fun _ : Unit => τ) (fun _ => a.1 i, fun _ => a.2 i) := by
  have h₁ := siegel_diagonal_mul_i (ν := Unit) h
  have h₂ := siegel_diagonal_mul_i (ν := ν) h
  let T : ν → V ν →ₗ[ℝ] V Unit := fun i =>
    { toFun a := (fun _ => a.1 i, fun _ => a.2 i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hs : ∀ a b, ∑ i, sym (T i a) (T i b) = sym a b := fun a b => by simp [T, sym, dotProduct]
  obtain ⟨c, hc⟩ := h₂.plane_interpolation_bound (DifferentiablePointGerm.witt_filtration_finset_prod h₂ (k := 1) (fun _ => h₁) (fun _ => h₁.integral_of_derivation_valuation_bounds) T
    (fun i => of fun _ => Pi.single i 1) (fun i a => by ext; simp [T, eve_101, complex_of_rooted_direction_system, mulVec])
    (by simpa using hs)) fun l => funext fun a => by
      have e : ∀ i, T i (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier (fun _ => l.1 i, fun _ => l.2 i) := fun i => rfl
      simp only [trdeg_of_independent_coordinate_polynomials, map_add, e, automorphic_norm_formula h₁, ← quadratic_exp_invariant_int_shift, ← determinant_product_equations_add, Finset.prod_mul_distrib, ← ex_sum,
        ← mul_assoc, Pi.smul_apply, smul_eq_mul, ← hs (exists_kernel_vector_or_bounded_multiplier l)]
      congr 2
      simp [Finset.sum_add_distrib, dotProduct]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h₁.automorphic_norm_ne_zero
  have c₀ : c ≠ 0 := left_ne_zero_of_mul ((congrFun hc (fun _ => x.1 (), fun _ => x.2 ())).symm.trans_ne
    (Finset.prod_ne_zero_iff.2 fun _ _ => hx))
  exact ⟨c⁻¹, inv_ne_zero c₀, fun a => (eq_inv_mul_iff_mul_eq₀ c₀).2 (congrFun hc a).symm⟩

end NumberFieldEmbeddings_1
