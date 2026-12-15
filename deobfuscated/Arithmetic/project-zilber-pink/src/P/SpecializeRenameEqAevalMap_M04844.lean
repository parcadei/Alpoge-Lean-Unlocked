import P.ExistsUniformValuationBoundOfIsAlgebra_M74127

set_option autoImplicit false
noncomputable section
namespace MatrixSubmoduleGeometry
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev matrix_rat_cast : Matrix ι ι ℤ →+* Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix
abbrev rational_matrix_to_real_1 : Matrix ι ι ℚ →+* Matrix ι ι ℝ := (Rat.castHom ℝ).mapMatrix
theorem coordinate_map_mul_vec (x y : Matrix ι ι ℤ) : pairing_condition_of_abs_det_le (x * y) = pairing_condition_of_abs_det_le x * pairing_condition_of_abs_det_le y := matrix_rat_cast.map_mul x y
theorem determinant_bound_add (x y : Matrix ι ι ℤ) : pairing_condition_of_abs_det_le (x + y) = pairing_condition_of_abs_det_le x + pairing_condition_of_abs_det_le y := matrix_rat_cast.map_add x y
theorem matrix_bound_neg (x : Matrix ι ι ℤ) : pairing_condition_of_abs_det_le (-x) = -pairing_condition_of_abs_det_le x := matrix_rat_cast.map_neg x
theorem det_bound_one : pairing_condition_of_abs_det_le (1 : Matrix ι ι ℤ) = 1 := matrix_rat_cast.map_one
theorem matrix_transform_mul_1 (x y : Matrix ι ι ℚ) : exists_positive_trace_ratio (x * y) = exists_positive_trace_ratio x * exists_positive_trace_ratio y := rational_matrix_to_real_1.map_mul x y
omit [Fintype ι] [DecidableEq ι] in
theorem matrix_cast_smul (n : ℤ) (x : Matrix ι ι ℤ) : pairing_condition_of_abs_det_le (n • x) = (n : ℚ) • pairing_condition_of_abs_det_le x := by
  ext i j
  simp [pairing_condition_of_abs_det_le]
omit [Fintype ι] [DecidableEq ι] in
theorem representation_ext {x y : Matrix ι ι ℤ} (h : pairing_condition_of_abs_det_le x = pairing_condition_of_abs_det_le y) : x = y := map_injective Int.cast_injective h
omit [Fintype ι] [DecidableEq ι] in
theorem mul_add_eq_iff_of_lt {x y : Matrix ι ι ℚ} (h : exists_positive_trace_ratio x = exists_positive_trace_ratio y) : x = y := map_injective Rat.cast_injective h
omit [DecidableEq ι] in
theorem matrix_action_eq_arithmetic_action_2 (x : Matrix ι ι ℤ) : (pairing_condition_of_abs_det_le x).trace = (x.trace : ℤ) := by simp [pairing_condition_of_abs_det_le, Matrix.trace]
omit [DecidableEq ι] in
theorem trace_pairing_cast (x : Matrix ι ι ℚ) : (exists_positive_trace_ratio x).trace = (x.trace : ℚ) := by simp [exists_positive_trace_ratio, Matrix.trace]
theorem mul_vec_flatten {R : Type} [CommRing R] (x y : Matrix ι ι R) : norm_sq_mul_pow_le_sum_of_squares x *ᵥ valuation_nat_eq_one_of_comap_eq y = valuation_nat_eq_one_of_comap_eq (x * y) := by
  ext ⟨i, j⟩
  simp [norm_sq_mul_pow_le_sum_of_squares, valuation_nat_eq_one_of_comap_eq, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type, mul_apply]
omit [Fintype ι] [DecidableEq ι] in
theorem mixed_monomial_matrix_identity (a : Matrix ι ι ℤ) : mixed_monomial_coordinate (valuation_nat_eq_one_of_comap_eq a) = valuation_nat_eq_one_of_comap_eq (exists_positive_trace_ratio (pairing_condition_of_abs_det_le a)) := by
  ext p
  simp [mixed_monomial_coordinate, valuation_nat_eq_one_of_comap_eq, exists_positive_trace_ratio, pairing_condition_of_abs_det_le]
theorem trace_pairing_eq_matrix_trace (valuation_bound_of_zero_free_polydisc : intermediate_field_property_2) (E : Matrix ι ι ℤ) (x y : Matrix ι ι ℚ) :
    exists_integral_adjoint_separator (norm_sq_mul_pow_le_sum_of_squares E) (valuation_nat_eq_one_of_comap_eq (exists_positive_trace_ratio x)) (valuation_nat_eq_one_of_comap_eq (exists_positive_trace_ratio y)) = ((xᵀ * pairing_condition_of_abs_det_le E * y).trace : ℚ) := by
  rw [((valuation_bound_of_zero_free_polydisc ι E 0 0).1 _ _).1, ← trace_pairing_cast, matrix_transform_mul_1, matrix_transform_mul_1]
  rfl
theorem nat_cast_le_pow_of_two_le_1 {p : ℝ} (hp : 2 ≤ p) (n : ℕ) : n ≤ p ^ n :=
  le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hp n)

theorem matrix_coordinate_bound_of_valuation_bound (valuation_bound_of_zero_free_polydisc : intermediate_field_property_2) {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {X : ℝ} (hE : Std E) (blo_104 : ∀ i j, |J i j| ≤ X) :
    exists_bounded_radical_certificate (norm_sq_mul_pow_le_sum_of_squares E) (norm_sq_mul_pow_le_sum_of_squares J) (mixed_monomial_coordinate (valuation_nat_eq_one_of_comap_eq (2 • (1 : Matrix ι ι ℤ)))) ≤ 4 * Fintype.card ι ^ 2 * X := by
  have e : exists_positive_trace_ratio (pairing_condition_of_abs_det_le (2 • (1 : Matrix ι ι ℤ))) = 2 • 1 := by
    change rational_matrix_to_real_1 (matrix_rat_cast _) = _
    rw [map_nsmul, map_nsmul, map_one, map_one]
  rw [exists_bounded_radical_certificate, mixed_monomial_matrix_identity, mul_vec_flatten, ((valuation_bound_of_zero_free_polydisc ι E 0 0).1 _ _).1, e]
  have : (Jᵀ * exists_positive_trace_ratio (pairing_condition_of_abs_det_le E)).trace ≤ Fintype.card ι ^ 2 * X := by
    simp only [Matrix.trace, diag_apply, mul_apply, transpose_apply]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ X fun j _ =>
      (le_abs_self _).trans ?_).trans_eq (by simp only [Finset.card_univ, nsmul_eq_mul]; ring)
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (blo_104 _ _)
    simp only [exists_positive_trace_ratio, pairing_condition_of_abs_det_le, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 j i
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, transpose_smul, trace_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linarith

theorem spe_100 (P : differential_field_condition_16) (valuation_bound_of_zero_free_polydisc : intermediate_field_property_2) : indexed_polynomial_row := by
  intro ι _ _
  obtain ⟨c, P⟩ := P (ι × ι)
  refine ⟨(4 * Fintype.card ι ^ 2 + Fintype.card ι + 1 + 1) * c, ?_⟩
  intro E J θ k _ η X C 𝒪 N' T D hE first_variable_not_mem_ideal blo_104 env is_compatible_lie_extension hN h1 G
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have eta_pos := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, Nat.cast_one.trans_le (one_le_pow₀ (by linarith)), fun _ _ _ _ _ _ => ⟨0, by simp [Matrix.trace]⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨W, hW, hlo_145⟩ := env.least
    let φ : Matrix ι ι ℤ →+ (ι × ι → ℤ) := AddMonoidHom.mk' (fun a => valuation_nat_eq_one_of_comap_eq (2 • a)) fun a b => by
      rw [smul_add]
      rfl
    have T' := (valuation_bound_of_zero_free_polydisc ι E J θ).2.2.2.1 T
    have ne : valuation_nat_eq_one_of_comap_eq (2 • (1 : Matrix ι ι ℤ)) ≠ 0 := fun h => by
      have : 2 • (1 : Matrix ι ι ℤ) i i = 0 := congrFun h (i, i)
      simp at this
    obtain ⟨δ, δ0, hδ, H⟩ := P _ _ _ k _ (𝒪.map φ) (2 * N') (valuation_nat_eq_one_of_comap_eq (2 • 1)) W T' ((valuation_bound_of_zero_free_polydisc ι E J θ).2.2.2.2.1 k η D) (by omega)
      (fun a => ⟨_, hN (of fun i j => a (i, j)), by rw [mul_smul]; rfl⟩) (by rintro _ ⟨a, -, rfl⟩; exact ⟨valuation_nat_eq_one_of_comap_eq a, rfl⟩)
      ⟨1, h1, rfl⟩ ne (fun σ hσ N is_compatible_lie_extension => by
        obtain ⟨u, eventually_one_le_weighted_norm_sq, hu⟩ := G σ hσ N is_compatible_lie_extension
        refine ⟨_, (valuation_bound_of_zero_free_polydisc ι E J θ).2.2.2.2.2 N σ u eventually_one_le_weighted_norm_sq, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, hu a ha, ((mul_vec_flatten u (2 • a)).trans (by rw [Matrix.mul_smul]; rfl)).symm⟩) hW
    have du : ∀ w : Matrix ι ι ℚ, (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * pairing_condition_of_abs_det_le E * pairing_condition_of_abs_det_le a).trace = z) →
        Dual (norm_sq_mul_pow_le_sum_of_squares E) (𝒪.map φ) (valuation_nat_eq_one_of_comap_eq (exists_positive_trace_ratio w)) := by
      rintro w h _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h _ (nsmul_mem ha 2)
      exact ⟨z, by rw [show φ a = valuation_nat_eq_one_of_comap_eq (2 • a) from rfl, mixed_monomial_matrix_identity, trace_pairing_eq_matrix_trace valuation_bound_of_zero_free_polydisc, hz, Rat.cast_intCast]⟩
    refine ⟨δ, δ0, hδ.trans ?_, fun w hw w' hw' h h' => ?_⟩
    · have n0 := (T'.cont_diff_and_polynomial_of_linear_generators.pos (mixed_monomial_coordinate (valuation_nat_eq_one_of_comap_eq (2 • (1 : Matrix ι ι ℤ)))) fun h => ne (funext fun p => by
        exact_mod_cast (show ((valuation_nat_eq_one_of_comap_eq (2 • (1 : Matrix ι ι ℤ)) p : ℤ) : ℝ) = 0 from congrFun h p))).le
      have n1 := matrix_coordinate_bound_of_valuation_bound valuation_bound_of_zero_free_polydisc hE blo_104
      have power_growth_estimate_of_le_pow := nat_cast_le_pow_of_two_le_1 p2 (4 * Fintype.card ι ^ 2 + Fintype.card ι + 1)
      have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      clear P H hδ
      generalize exists_bounded_radical_certificate (norm_sq_mul_pow_le_sum_of_squares E) (norm_sq_mul_pow_le_sum_of_squares J) _ = s at n0 n1 ⊢
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right power_growth_estimate_of_le_pow (by linarith))
      push_cast
      nlinarith [mul_nonneg c0 d0, mul_nonneg c0 first_variable_not_mem_ideal, mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) d0,
        mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) eta_pos, sq_nonneg (Fintype.card ι : ℝ)]
    · obtain ⟨z, hz⟩ := H _ ((hlo_145 _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)) _
        ((hlo_145 _).2 (Submodule.subset_span ⟨w', hw', rfl⟩)) (du w h) (du w' h')
      rw [trace_pairing_eq_matrix_trace valuation_bound_of_zero_free_polydisc] at hz
      exact ⟨z, by exact_mod_cast hz⟩

end MatrixSubmoduleGeometry
