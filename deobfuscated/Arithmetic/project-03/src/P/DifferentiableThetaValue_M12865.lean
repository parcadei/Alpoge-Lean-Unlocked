import P.OrbitTermInr_M08914
import P.MemPeriodLatticeIff_M06372
import P.AeNeZeroOfDifferentiable_M41622

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem automorphic_norm_comparison (h : Adj_101 Ω) (a : V (Fin g)) (b : FiniteRelationWitnesses (Fin g) M) :
    the_102 M Ω (eve_101 Ω a) b = ex (-(complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)) * complex_relation_coefficient b * trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) a := by
  have e := congrFun (orbit_term_inr (P := (Ω, eve_101 Ω a)) h b) (.inl (.inl true))
  simp only [theta_value_derivative_vector, matrix_polynomial_eval, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, theta_summand_1,
    quadratic_feature_vector, one_mul] at e
  rw [e, theta_term_translation h.1, mul_mul_mul_comm, ← ex_add, neg_add_cancel, ex_zero_3, one_mul]

theorem normalized_point_identity (h : Adj_101 Ω) (a : V (Fin g)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ b : FiniteRelationWitnesses (Fin g) M, the_102 M Ω (eve_101 Ω a) b = d * complex_relation_coefficient b * exi_109 M Ω a b := by
  exact ⟨_, ex_ne_zero_2 _, fun b => by rw [automorphic_norm_comparison h, generic_point_eq_orbit_eval h]⟩

theorem differentiable_theta_value (h : Adj_101 Ω) (b : FiniteRelationWitnesses (Fin g) M) :
    Differentiable ℂ fun z => the_102 M Ω z b := by
  obtain ⟨f, f₁, f₂⟩ := h.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials h (field_range_le_of_ratios_generate b)
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  have e : (fun z => the_102 M Ω z b) = fun z => complex_relation_coefficient b * f z := by
    funext z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, automorphic_norm_comparison h, f₂, ofReal_one, one_mul, mul_mul_mul_comm, ← ex_add, neg_add_cancel,
      ex_zero_3, one_mul]
  rw [e]
  exact f₁.const_mul _

theorem theta_value_ne_zero_2 (h : Adj_101 Ω) (b : FiniteRelationWitnesses (Fin g) M) : (fun z => the_102 M Ω z b) ≠ 0 := by
  refine fun e => h.automorphic_norm_ne_zero (funext fun a => ?_)
  have e₁ := congrFun e (eve_101 Ω (a - field_range_le_of_ratios_generate b))
  rw [automorphic_norm_comparison h, trdeg_of_independent_coordinate_polynomials, sub_add_cancel] at e₁
  simpa [complex_relation_coefficient, ex_ne_zero_2] using e₁

private theorem height_bound_of_orbit_approximation (h : Adj_101 Ω) (hM : M ≠ 0) {a a' : V (Fin g)} {c : ℂ}
    (e : exi_109 M Ω a = c • exi_109 M Ω a') (u : (Fin g → ℤ) × (Fin g → ℤ)) :
    trdeg_of_independent_coordinate_polynomials 1 (torsion_card_le_degree_pow M u) (EvenAutomorphicFunctionConditions Ω) a = c * trdeg_of_independent_coordinate_polynomials 1 (torsion_card_le_degree_pow M u) (EvenAutomorphicFunctionConditions Ω) a' := by
  have : NeZero M := ⟨hM⟩
  obtain ⟨r, hr⟩ := dist_le_of_rare_residue_error (m := M) u
  obtain ⟨v, wed_100⟩ := hr 0
  have e₀ : up (0 : FiniteRelationWitnesses (Fin g) M) = 0 := by ext <;> simp [up]
  rw [e₀, zero_add, zero_add] at wed_100
  have e₁ : torsion_card_le_degree_pow M u = field_range_le_of_ratios_generate r + exists_kernel_vector_or_bounded_multiplier v := by
    rw [torsion_card_le_degree_pow, wed_100, weierstrass_p_add, period_pair_smul_1, smul_add, integral_generator_mod_prime, Int.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 hM)]
  have e₂ := period_uniformization_comp 1 (field_range_le_of_ratios_generate r) (exists_kernel_vector_or_bounded_multiplier v) (EvenAutomorphicFunctionConditions Ω)
  rw [h.lattice_action_eq_sign_smul, valuation_polynomial_smul] at e₂
  have e₃ := congrFun e r
  rw [Pi.smul_apply, generic_point_eq_orbit_eval h, generic_point_eq_orbit_eval h, smul_eq_mul] at e₃
  have e₄ := congrFun e₂ a
  have e₅ := congrFun e₂ a'
  simp only [Pi.smul_apply, smul_eq_mul] at e₄ e₅
  rw [e₁]
  refine mul_left_cancel₀ (ex_pow_succ_ne_zero ((1 : ℝ) * sym (exists_kernel_vector_or_bounded_multiplier v) (field_range_le_of_ratios_generate r))) ?_
  rw [mul_left_comm, ← e₄, ← e₅, e₃, mul_left_comm]

theorem lattice_embedding_smul (h : Adj_101 Ω) (hM : M ≠ 0) (h₂ : Even M) {a a' : V (Fin g)} {c : ℂ}
    (e : exi_109 M Ω a = c • exi_109 M Ω a') : ∃ l, a - a' = (M : ℝ) • exists_kernel_vector_or_bounded_multiplier l := by
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  obtain ⟨j, hj⟩ := h₂
  have mat_110 (u) (t : FiniteRelationWitnesses (Fin g) 2) : torsion_card_le_degree_pow M (u + (j : ℤ) • up t) = torsion_card_le_degree_pow M u + field_range_le_of_ratios_generate t := by
    rw [torsion_card_le_degree_pow, torsion_card_le_degree_pow, weierstrass_p_add, period_pair_smul_1, smul_add, integral_generator_mod_prime, smul_smul]
    congr 2
    rw [inv_mul_eq_iff_eq_mul₀ M₀, hj]
    push_cast
    ring
  have zero : torsion_card_le_degree_pow M (0 : (Fin g → ℤ) × (Fin g → ℤ)) = 0 := by rw [torsion_card_le_degree_pow, lattice_embedding_zero, smul_zero]
  obtain ⟨m, hm⟩ := h.has_lattice_difference_of_proportional (a := (2 : ℝ)⁻¹ • a) (a' := (2 : ℝ)⁻¹ • a') (c := c) (funext fun t => by
    have e₁ := height_bound_of_orbit_approximation h hM e (0 + (j : ℤ) • up t)
    rw [mat_110, zero, zero_add] at e₁
    simpa only [ComplexArithmetic.K.exi_110, Nat.cast_ofNat, smul_inv_smul₀ (two_ne_zero' ℝ), Pi.smul_apply, smul_eq_mul] using e₁)
  have ha : a = a' + exists_kernel_vector_or_bounded_multiplier ((2 : ℤ) • m) := by
    rw [inv_smul_eq_iff₀ two_ne_zero, smul_add, smul_inv_smul₀ two_ne_zero] at hm
    rw [hm, period_pair_smul_1, Int.cast_ofNat]
  set l := (2 : ℤ) • m with hl
  have phase (u) : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (exists_kernel_vector_or_bounded_multiplier l) a' : ℝ)) *
      ex ((2 * sym (torsion_card_le_degree_pow M u) (exists_kernel_vector_or_bounded_multiplier l) : ℝ) : ℂ) = c := by
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (normalized_point_ne_zero h even_two two_ne_zero (a' + torsion_card_le_degree_pow M u))
    have e₁ := height_bound_of_orbit_approximation h hM e (u + (j : ℤ) • up t)
    rw [mat_110, ha, automorphic_lattice_translate h] at e₁
    have n₁ : trdeg_of_independent_coordinate_polynomials 1 (torsion_card_le_degree_pow M u + field_range_le_of_ratios_generate t) (EvenAutomorphicFunctionConditions Ω) a' ≠ 0 := by
      rw [generic_point_eq_orbit_eval h, trdeg_of_independent_coordinate_polynomials, add_assoc] at ht
      exact mul_ne_zero (ex_pow_succ_ne_zero _) (right_ne_zero_of_mul ht)
    have e₂ : sym (field_range_le_of_ratios_generate t) (exists_kernel_vector_or_bounded_multiplier l) = sym (exists_kernel_vector_or_bounded_multiplier (up t)) (exists_kernel_vector_or_bounded_multiplier m) := by
      rw [hl, period_pair_smul_1, integral_generator_mod_prime, sym_smul_left, sym_smul_right_2]
      push_cast
      ring
    rw [← mul_right_cancel₀ n₁ e₁, sym_add_left_2, e₂, sym_lattice_embedding]
    congr 1
    refine (ex_eq_of_sub_even ((up t).1 ⬝ᵥ m.2 - (up t).2 ⬝ᵥ m.1) ?_).symm
    push_cast
    ring
  have int (u) : ∃ k : ℤ, sym (exists_kernel_vector_or_bounded_multiplier u) (exists_kernel_vector_or_bounded_multiplier l) = M * k := by
    have e₁ := (phase u).trans (phase 0).symm
    rw [zero, sym_swap (exists_kernel_vector_or_bounded_multiplier l) 0, sym_zero_1, neg_zero, mul_zero, ofReal_zero, ex_zero_2,
      mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (ex_pow_succ_ne_zero _))] at e₁
    obtain ⟨k, hk⟩ := exists_int_of_ex_two_mul_eq_one e₁
    rw [torsion_card_le_degree_pow, sym_smul_left, inv_mul_eq_iff_eq_mul₀ M₀] at hk
    exact ⟨k, hk⟩
  choose k₂ hk₂ using fun i => int (Pi.single i 1, 0)
  choose k₁ hk₁ using fun i => int (0, Pi.single i 1)
  refine ⟨(-k₁, k₂), ?_⟩
  rw [ha, add_sub_cancel_left]
  ext i
  · have := hk₁ i
    rw [embedding_single_eq] at this
    simp [sym, exists_kernel_vector_or_bounded_multiplier] at this ⊢
    linarith
  · have := hk₂ i
    rw [lattice_embedding_basis] at this
    simpa [sym, exists_kernel_vector_or_bounded_multiplier] using this

theorem exists_exceptional_set_for_theta (h : Siegel_1 Ω) (hM : M ≠ 0) (h₂ : Even M) (b : Der_100 g M) :
    ∃ Z : Set (Fin g → ℂ), MeasureTheory.volume Z = 0 ∧ (∀ z ∉ Z, the_102 M Ω z b ≠ 0) ∧
      ∀ p q p' q' : Fin g → ℝ, (∀ j, p j ∈ Set.Ico (0 : ℝ) M ∧ q j ∈ Set.Ico (0 : ℝ) M) →
        (∀ j, p' j ∈ Set.Ico (0 : ℝ) M ∧ q' j ∈ Set.Ico (0 : ℝ) M) → ∀ z ∉ Z, ∀ z' ∉ Z,
          z = (fun j => (p j : ℂ)) + Ω *ᵥ (fun j => (q j : ℂ)) → z' = (fun j => (p' j : ℂ)) + Ω *ᵥ (fun j => (q' j : ℂ)) →
          z ≠ z' → ∃ c, the_102 M Ω z c / the_102 M Ω z b ≠
            the_102 M Ω z' c / the_102 M Ω z' b := by
  refine ⟨_, volume_zero_set_eq_zero_of_differentiable (differentiable_theta_value (M := M) h b) (theta_value_ne_zero_2 h b),
    fun _ hz => hz, fun p q p' q' hp hp' z hz z' hz' specialize_integer_variables h_loc_5276 ne => ?_⟩
  by_contra hc
  push Not at hc
  have h_loc_3090 : z = eve_101 Ω (q, p) := specialize_integer_variables.trans (add_comm _ _)
  have h_loc_192 : z' = eve_101 Ω (q', p') := h_loc_5276.trans (add_comm _ _)
  obtain ⟨d, d₀, hd⟩ := normalized_point_identity (M := M) h (q, p)
  obtain ⟨d', -, hd'⟩ := normalized_point_identity (M := M) h (q', p')
  rw [← h_loc_3090] at hd
  rw [← h_loc_192] at hd'
  obtain ⟨l, hl⟩ := lattice_embedding_smul h hM h₂ (a := (q, p)) (a' := (q', p'))
    (c := d' * the_102 M Ω z b / (d * the_102 M Ω z' b)) (funext fun c => by
      have e := hc c
      have n₁ : the_102 M Ω z b ≠ 0 := hz
      have n₂ : the_102 M Ω z' b ≠ 0 := hz'
      have n₃ : complex_relation_coefficient c ≠ 0 := ex_ne_zero_2 _
      rw [div_eq_div_iff n₁ n₂, hd c, hd' c] at e
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero d₀ n₂)]
      exact mul_left_cancel₀ n₃ (by linear_combination e))
  have key {x y : ℝ} {k : ℤ} (hx : x ∈ Set.Ico (0 : ℝ) M) (hy : y ∈ Set.Ico (0 : ℝ) M) (e : x - y = M * k) :
      x = y := by
    have M₀ : (0 : ℝ) < M := hx.1.trans_lt hx.2
    have k₁ : (k : ℝ) < 1 := lt_of_mul_lt_mul_left (by linarith [hx.2, hy.1]) M₀.le
    have k₂ : (-1 : ℝ) < k := lt_of_mul_lt_mul_left (by linarith [hx.1, hy.2]) M₀.le
    have k₀ : k = 0 := by
      have : k < 1 := by exact_mod_cast k₁
      have : -1 < k := by exact_mod_cast k₂
      omega
    simpa [k₀, sub_eq_zero] using e
  have e₁ : q = q' := funext fun i => key (hp i).2 (hp' i).2 (congrFun (congrArg Prod.fst hl) i)
  have e₂ : p = p' := funext fun i => key (hp i).1 (hp' i).1 (congrFun (congrArg Prod.snd hl) i)
  exact ne (by rw [specialize_integer_variables, h_loc_5276, e₁, e₂])

end NumberFieldEmbeddings_1
