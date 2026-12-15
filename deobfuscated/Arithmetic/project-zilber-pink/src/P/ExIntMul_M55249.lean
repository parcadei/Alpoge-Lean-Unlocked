import P.ExistsBoundedLocalIdealExpansion_M64586

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix Height

theorem log_height_congr_abs {L ι : Type} [Field L] [NumberField L] {x y : ι → L}
    (h : ∀ (v : AbsoluteValue L ℝ) i, v (x i) = v (y i)) : logHeight x = logHeight y := by
  classical
  have e : x = 0 ↔ y = 0 := by
    simp only [funext_iff, Pi.zero_apply, ← (AbsoluteValue.trivial (R := L) (S := ℝ)).eq_zero, h]
  by_cases hx : x = 0
  · rw [hx, e.1 hx]
  · simp only [logHeight_eq_log_mulHeight, mulHeight_eq hx, mulHeight_eq (mt e.2 hx), h]

theorem ex_int_mul (n : ℤ) (t : ℂ) : ex (n * t) = ex t ^ n := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

theorem normalized_generic_point_eq_exp {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} (h : Adj_101 Ω) {N M : ℕ} (M₀ : M ≠ 0)
    (hM : N ∣ M) (l : (ν → ℤ) × (ν → ℤ)) (b : FiniteRelationWitnesses ν N) :
    ∃ (n : ℤ) (r : FiniteRelationWitnesses ν M), exi_109 N Ω (torsion_card_le_degree_pow M l) b = ex (1 / M ^ 2) ^ n * theta_coefficient M Ω r := by
  have := NeZero.mk M₀
  obtain ⟨j, hj⟩ := hM
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨u, hu⟩ : ∃ u, field_range_le_of_ratios_generate b = (M : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier u := ⟨(j : ℤ) • up b, by
    rw [integral_generator_mod_prime, period_pair_smul_1, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  obtain ⟨r, hr⟩ := dist_le_of_rare_residue_error (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show up (0 : FiniteRelationWitnesses ν M) = 0 from rfl, zero_add, zero_add] at hq
  have e : torsion_card_le_degree_pow M l + field_range_le_of_ratios_generate b = field_range_le_of_ratios_generate r + exists_kernel_vector_or_bounded_multiplier q := by
    rw [torsion_card_le_degree_pow, hu, ← smul_add, ← weierstrass_p_add, hq, weierstrass_p_add, period_pair_smul_1, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← integral_generator_mod_prime]
  refine ⟨u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q.1 ⬝ᵥ q.2) - M * (q.1 ⬝ᵥ (up r).2 - q.2 ⬝ᵥ (up r).1), r, ?_⟩
  rw [generic_point_eq_orbit_eval h, trdeg_of_independent_coordinate_polynomials, e, automorphic_norm_formula h, ← quadratic_exp_invariant_int_shift, ← determinant_product_equations_add, ← mul_assoc, ← determinant_product_equations_add, ← ex_int_mul, theta_coefficient]
  congr 2
  rw [hu, integral_generator_mod_prime r, torsion_card_le_degree_pow, sym_smul_left, sym_smul_right_2, sym_smul_right_2, sym_lattice_embedding, sym_lattice_embedding]
  push_cast
  field_simp
  ring

theorem polynomial_specialization_condition_holds_9 : etale_presentation_with_log_height_bound := by
  intro g N M L _ _ z M₀ hM l
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := z.torsion_subgroup_reduction
  choose n r hr using normalized_generic_point_eq_exp z.exi_130 M₀ hM l
  have ζ₁ : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← ex_int_mul, ex_eq_of_sub_even (t := 0) 1 (by push_cast; field_simp; ring),
      ex_zero_2])
  refine ⟨fun b => ζ ^ n b * z.y (r b), ⟨κ, infinite_place_bounds_1, funext fun b => ?_⟩, ?_⟩
  · simp only [hr, hκ, Pi.smul_apply, Function.comp_apply, map_mul, map_zpow₀, hζ, smul_eq_mul]
    ring
  · refine (log_height_congr_abs fun v b => ?_).trans_le (logHeight_comp_le r z.y)
    have : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 2 * M ^ 2) (by positivity)).1 (by
      rw [← v.map_pow, ζ₁, v.map_one])
    simp [this]

end NumberFieldEmbeddings_1
