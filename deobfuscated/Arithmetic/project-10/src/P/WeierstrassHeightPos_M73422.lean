module
public import P.LinearIndependenceBound_M54080

@[expose] public section

namespace Corollaries_1

open Real WeierstrassCurve

section Abstract

variable {G : Type*} [AddCommGroup G] (H : G → ℝ)

private lemma quadratic_three_term_identity
    (hH : ∀ x y, H (x + y) + H (x - y) = 2 * H x + 2 * H y) (x y z : G) :
    H (x + y + z) + H x + H y + H z = H (x + y) + H (y + z) + H (x + z) := by
  have hA := hH (x + y) z
  have hC := hH x (y - z)
  have hD := hH (x + z) y
  have hE := hH y z
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x + z - y by abel] at hC
  rw [show x + z + y = x + y + z by abel] at hD
  linarith

private lemma exists_biadditive_polarization
    (hH : ∀ x y, H (x + y) + H (x - y) = 2 * H x + 2 * H y) :
    ∃ F : G →+ G →+ ℝ, (∀ x y, F x y = (H (x + y) - H x - H y) / 2) ∧ ∀ x, F x x = H x := by
  have h3 := quadratic_three_term_identity H hH
  let F : G →+ G →+ ℝ := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => (H (x + y) - H x - H y) / 2) (fun a b => by
      have := h3 x a b
      rw [← add_assoc]
      linarith))
    (fun a b => by
      ext y
      have := h3 a b y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      linarith)
  refine ⟨F, fun x y => rfl, fun x => ?_⟩
  have h0 := hH 0 0
  have hx := hH x x
  rw [add_zero, sub_zero] at h0
  rw [sub_self] at hx
  change (H (x + x) - H x - H x) / 2 = H x
  linarith

private lemma biadditive_apply_integer_sum (F : G →+ G →+ ℝ) {k : ℕ} (P : Fin k → G) (v : Fin k → ℤ) :
    F (∑ i, v i • P i) (∑ i, v i • P i) = ∑ i, ∑ j, F (P i) (P j) * v i * v j := by
  simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul,
    Pi.smul_apply, zsmul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Abstract

private lemma one_le_complex_curve_height (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ complex_curve_height (W.map (Int.castRingHom ℂ)) := by
  unfold complex_curve_height
  rw [map_c₄, map_c₆, eq_intCast, eq_intCast, Complex.norm_intCast, Complex.norm_intCast]
  by_cases h4 : W.c₄ = 0
  · have abv_100 : W.c₆ ≠ 0 := by
      intro abv_100
      apply hΔ
      have := W.c_relation
      rw [h4, abv_100] at this
      linarith
    have : (1 : ℝ) ≤ |(W.c₆ : ℝ)| := by exact_mod_cast Int.one_le_abs abv_100
    exact le_max_of_le_right (one_le_pow₀ this)
  · have : (1 : ℝ) ≤ |(W.c₄ : ℝ)| := by exact_mod_cast Int.one_le_abs h4
    exact le_max_of_le_left (one_le_pow₀ this)

private lemma weierstrass_height_pos_1 (A B : ℤ) : 0 < weierstrass_height_1 A B :=
  Real.log_pos (lt_max_of_lt_right (by norm_num))

private lemma not_torsion_of_nonzero_combination {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (wed_100 : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  rintro ⟨n, hn, hS⟩
  apply wed_100
  have h1 : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp only [mul_smul, ← Finset.smul_sum, natCast_zsmul, hS]
  funext i
  have := Fintype.linearIndependent_iff.1 hP _ h1 i
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (by exact_mod_cast h) hn.ne'
  · exact h

theorem curve_independence_estimate_1 : curve_independence_estimate := by
  intro d s hSM h_arg_5368 h_arg_9440 h_arg_12672 k W hΔ stable_subspace_of_commuting_span P hP
  obtain ⟨hd, hL⟩ := h_arg_9440
  have has_matrix_derivative_at_ratio : (0 : ℝ) < d := one_div_pos.1 hd
  obtain ⟨A, B, e, hdisc, h_loc_10644, hsize, h_loc_19600⟩ := hSM W hΔ stable_subspace_of_commuting_span
  have hH : ∀ x y, binary_map_height (e (x + y)) + binary_map_height (e (x - y)) =
      2 * binary_map_height (e x) + 2 * binary_map_height (e y) := by
    intro x y
    rw [map_add, map_sub]
    exact h_arg_5368 A B hdisc _ _
  obtain ⟨F, hF, hdiag⟩ := exists_biadditive_polarization (fun x => binary_map_height (e x)) hH
  let pair_indexed_matrix : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => F (P i) (P j)
  have hreg : point_family_regulator (W.baseChange ℚ) P = pair_indexed_matrix.det := by
    unfold point_family_regulator
    congr 1
    ext i j
    simp only [Matrix.of_apply, pair_indexed_matrix, hF, h_loc_19600]
  have hsymm : pair_indexed_matrix.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [Matrix.of_apply, pair_indexed_matrix, hF, add_comm (P j) (P i)]
    ring
  set μ := 1 / (d : ℝ) * weierstrass_height_1 A B with h_arg_11858
  have hμ : 0 < μ := mul_pos hd (weierstrass_height_pos_1 A B)
  have hei_109 : ∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ ∑ i, ∑ j, pair_indexed_matrix i j * v i * v j := by
    intro v wed_100
    have hnt : ¬ IsOfFinAddOrder (e (∑ i, v i • P i)) := by
      rw [← addOrderOf_pos_iff, AddEquiv.addOrderOf_eq, addOrderOf_pos_iff]
      exact not_torsion_of_nonzero_combination hP wed_100
    have h1 := hL A B hdisc h_loc_10644 _ hnt
    rw [← hdiag, biadditive_apply_integer_sum] at h1
    exact h1
  obtain ⟨U, hU⟩ := h_arg_12672 k pair_indexed_matrix μ hsymm hμ hei_109
  have height_bihomogeneous_le : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have h := congrFun (congrFun (Units.mul_inv U) l) l
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simp only [funext_iff, Pi.zero_apply] at hl
    simp [hl] at h
  have height_bound_prod : μ ^ k ≤ ∏ l, ∑ i, ∑ j, pair_indexed_matrix i j * (U : Matrix (Fin k) (Fin k) ℤ) l i *
      (U : Matrix (Fin k) (Fin k) ℤ) l j := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin k => μ)
      (fun _ _ => hμ.le) (fun l _ => hei_109 _ (height_bihomogeneous_le l))
    simpa using this
  set m := k * (k - 1) / 2
  have dif_105 : μ ^ k ≤ (4 / 3) ^ m * pair_indexed_matrix.det := height_bound_prod.trans hU
  have h_loc_2247 : 0 ≤ pair_indexed_matrix.det := by
    have h1 : 0 < (4 / 3 : ℝ) ^ m * pair_indexed_matrix.det := (pow_pos hμ k).trans_le dif_105
    exact (pos_of_mul_pos_right h1 (by positivity)).le
  have exh_100 : 0 ≤ log (complex_curve_height (W.map (Int.castRingHom ℂ))) :=
    Real.log_nonneg (one_le_complex_curve_height W hΔ)
  have hsμ : log (complex_curve_height (W.map (Int.castRingHom ℂ))) ≤ (d : ℝ) * s * μ := by
    rw [h_arg_11858, ← mul_assoc, mul_assoc (d : ℝ), mul_comm (s : ℝ), ← mul_assoc,
      mul_one_div_cancel has_matrix_derivative_at_ratio.ne', one_mul]
    exact hsize
  have ten_101 : log (complex_curve_height (W.map (Int.castRingHom ℂ))) ^ k ≤ ((d : ℝ) * s) ^ k * μ ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ exh_100 hsμ k
  have h_loc_24111 : (4 / 3 : ℝ) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  rw [hreg]
  unfold degree_size_bound
  push_cast
  calc log (complex_curve_height (W.map (Int.castRingHom ℂ))) ^ k ≤ ((d : ℝ) * s) ^ k * μ ^ k := ten_101
    _ ≤ ((d : ℝ) * s) ^ k * ((4 / 3) ^ m * pair_indexed_matrix.det) :=
        mul_le_mul_of_nonneg_left dif_105 (by positivity)
    _ ≤ ((d : ℝ) * s) ^ k * (2 ^ m * pair_indexed_matrix.det) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_loc_24111 h_loc_2247) (by positivity)
    _ = 2 ^ m * ((d : ℝ) * s) ^ k * pair_indexed_matrix.det := by ring

end Corollaries_1
