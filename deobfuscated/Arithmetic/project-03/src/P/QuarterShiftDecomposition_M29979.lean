import P.DifferentiableThetaValue_M12865
import P.UniformBoundOnCompactFlats_M52092

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K int_106 finite_place_sum.ControlledFiberMap

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

open AdjointGeneratingTriple in
theorem theta_value_lattice_relation (h : Adj_101 Ω) {b b' : FiniteRelationWitnesses (Fin g) M} {l} (e : field_range_le_of_ratios_generate b' = -field_range_le_of_ratios_generate b + exists_kernel_vector_or_bounded_multiplier l) :
    w_arith.AbelianHeights_1.theta_value_at_level M Ω b' = ex (-2 * ((field_range_le_of_ratios_generate b).1 ⬝ᵥ (exists_kernel_vector_or_bounded_multiplier l).2) : ℝ) * w_arith.AbelianHeights_1.theta_value_at_level M Ω b := by
  have c : ((l.1 ⬝ᵥ l.2 : ℤ) : ℝ) = (exists_kernel_vector_or_bounded_multiplier l).1 ⬝ᵥ (exists_kernel_vector_or_bounded_multiplier l).2 := by simp [exists_kernel_vector_or_bounded_multiplier, dotProduct]
  rw [theta_value_factorization h.1, theta_value_factorization h.1, complex_relation_coefficient, complex_relation_coefficient, e, automorphic_norm_formula h,
    automorphic_norm_neg, ← quadratic_exp_invariant_int_shift, complexify_dot_product_1, complexify_dot_product_1, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← determinant_product_equations_add, ← determinant_product_equations_add, ← determinant_product_equations_add,
    ex_eq_of_sub_even (l.1 ⬝ᵥ l.2)]
  rw [← Complex.ofReal_intCast, c]
  simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, add_dotProduct, dotProduct_add,
    neg_dotProduct, dotProduct_neg, dotProduct_comm (exists_kernel_vector_or_bounded_multiplier l).2 (field_range_le_of_ratios_generate b).1]
  push_cast
  ring

theorem quarter_shift_decomposition {m : ℕ} (m₀ : m ≠ 0) (o : Fin g) (t : FiniteRelationWitnesses (Fin g) 2) :
    ∃ b : FiniteRelationWitnesses (Fin g) (4 * m), field_range_le_of_ratios_generate b = (Pi.single o (1 / 4), fun _ => 1 / 4) + field_range_le_of_ratios_generate t := by
  have lt (x : Fin 2) {k : ℕ} (hk : k ≤ m) : k + 2 * m * x < 4 * m := by
    have : 2 * m * x ≤ 2 * m * 1 := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ x.2)
    omega
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  refine ⟨(fun j => ⟨(if j = o then m else 0) + 2 * m * t.1 j, lt _ (by split_ifs <;> omega)⟩,
    fun j => ⟨m + 2 * m * t.2 j, lt _ le_rfl⟩), Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
  · by_cases hj : j = o <;> simp [field_range_le_of_ratios_generate, hj] <;> field_simp <;> ring
  · simp [field_range_le_of_ratios_generate]; field_simp; ring

open AdjointGeneratingTriple in
theorem exists_preimage_complex_i (g₀ : g ≠ 0) (h : Adj_101 Ω) (M₀ : M ≠ 0) (h4 : 4 ∣ M) {L : Type} [Field L] {i : L →+* ℂ} {y}
    (hy : w_arith.AbelianHeights_1.embedded_coordinate_condition i (w_arith.AbelianHeights_1.theta_value_at_level M Ω) y) : ∃ x, i x = Complex.I := by
  obtain ⟨m, rfl⟩ := h4
  have m₀ : m ≠ 0 := right_ne_zero_of_mul M₀
  let o : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (normalized_point_ne_zero h even_two two_ne_zero (Pi.single o (1 / 4), fun _ => 1 / 4))
  obtain ⟨b, hb⟩ := quarter_shift_decomposition m₀ o t
  obtain ⟨b', hb'⟩ := quarter_shift_decomposition m₀ o (fun j => if j = o then (t.1 j).rev else t.1 j, fun j => (t.2 j).rev)
  have rev (x : Fin 2) : ((x.rev : ℕ) : ℝ) = 1 - x := by fin_cases x <;> simp
  have e := theta_value_lattice_relation h (b := b) (b' := b')
    (l := (fun j => if j = o then 1 else (t.1 j : ℕ), fun _ => 1)) (by
      rw [hb, hb']
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · by_cases hj : j = o <;> simp [field_range_le_of_ratios_generate, exists_kernel_vector_or_bounded_multiplier, hj, rev, -Fin.val_rev] <;> ring
      · simp [field_range_le_of_ratios_generate, exists_kernel_vector_or_bounded_multiplier, rev, -Fin.val_rev]; ring)
  have n : w_arith.AbelianHeights_1.theta_value_at_level (4 * m) Ω b ≠ 0 := by
    rw [generic_point_eq_orbit_eval h, trdeg_of_independent_coordinate_polynomials, ← hb] at ht
    rw [theta_value_factorization h.1]
    exact mul_ne_zero (ex_pow_succ_ne_zero _) (right_ne_zero_of_mul ht)
  obtain ⟨κ, hκ⟩ := hy
  rw [← div_eq_iff n, hκ] at e
  rw [hκ] at n
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at e n
  rw [mul_div_mul_left _ _ (left_ne_zero_of_mul n), ← map_div₀] at e
  have sq : i (y b' / y b) ^ 2 = Complex.I ^ 2 := by
    rw [e, Complex.I_sq, pow_two, ← determinant_product_equations_add, ← zpow_one (-1 : ℂ), ← quadratic_exp_invariant_int_shift, ex_eq_of_sub_even (-1 - ∑ j, (t.1 j : ℕ))]
    have u : (field_range_le_of_ratios_generate b).1 ⬝ᵥ (fun _ => 1) = 1 / 4 + (∑ j, ((t.1 j : ℕ) : ℝ)) / 2 := by
      rw [hb, Prod.fst_add, add_dotProduct, single_dotProduct]
      simp [field_range_le_of_ratios_generate, dotProduct, Finset.sum_div]
    simp only [exists_kernel_vector_or_bounded_multiplier, Int.cast_one, u]
    push_cast
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 sq with k | k
  · exact ⟨_, k⟩
  · exact ⟨-_, by rw [map_neg, k, neg_neg]⟩

theorem theta_uniformization_automorphism_condition (g₀ : g ≠ 0) {K : Equ_100} [NumberField K] {A : Abe_100 K} {e : Alg_100 →+* ℂ} {j : V (Fin g) →+ BoundedCoefficientFamily A e}
    (t : PeriodUniformization A Ω j) (principal : ∀ l, j (exists_kernel_vector_or_bounded_multiplier l) = 0) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z)
    (hI : σ Complex.I = Complex.I) (fixed : ∀ P, 256 • P = 0 → exists_alg_equiv_of_fixed_values A hσ P = P) : σ (ex (1 / 8)) = ex (1 / 8) := by
  obtain ⟨φ, ga, mor, -⟩ := exists_equivariant_period_action t
  have fx (a) (ha : j (256 • a) = 0) : φ ⟨σ, PlaneCurveParametrizationData.J.Dua_101.projection_sum_smul_eq_self hσ⟩ (j a) = j a :=
    (PairedCoreHypotheses.WittCoordinateLift.ext (mor _ _)).trans (fixed _ (by rw [← map_nsmul, ha]))
  have pr := bounded_parameter_extension ga ⟨σ, PlaneCurveParametrizationData.J.Dua_101.projection_sum_smul_eq_self hσ⟩ (fun a ha => fx a (by
    rw [show 256 • a = 32 • 8 • a from mul_nsmul' a 32 8, map_nsmul, ha, nsmul_zero])) hI
  let o : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  have tor (l) : j (256 • (256 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier l) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_inv_smul₀ (by norm_num), principal]
  have k := pr 256 _ _ _ _ (by norm_num) (tor (Pi.single o 1, 0)) (tor (0, Pi.single o 1)) ⟨_, fx _ (tor _)⟩
    ⟨_, fx _ (tor _)⟩
  have s : sym ((256 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier (Pi.single o 1, 0)) ((256 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier (0, Pi.single o 1)) = 1 / 65536 := by
    rw [AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_right_2, AdjointGeneratingTriple.sym_lattice_embedding]
    simp
    norm_num
  rw [DualLieFrames.T.GeometricMatrix.exists_subst_hom_preserving_constant, LinearMap.mk₂_apply, s, ← ex_nat_mul, ← ex_nat_mul] at k
  convert k using 2 <;> push_cast <;> norm_num

end NumberFieldEmbeddings_1
