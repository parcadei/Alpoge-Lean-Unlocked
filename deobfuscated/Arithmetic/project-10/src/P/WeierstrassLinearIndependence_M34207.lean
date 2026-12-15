module

public import P.LinearIndependenceBound_M54080

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real

section Pairing

variable {G : Type*} [AddCommGroup G] {h : G → ℝ}

private lemma quadratic_zero_1
    (to_homogeneous_elimination_data : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) : h 0 = 0 := by
  have := to_homogeneous_elimination_data 0 0
  simp only [add_zero, sub_zero] at this
  linarith

private lemma quadratic_add_three
    (to_homogeneous_elimination_data : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) (x y z : G) :
    h (x + y + z) = h (x + y) + h (y + z) + h (x + z) - h x - h y - h z := by
  have p2 := to_homogeneous_elimination_data (x + y) z
  have projection_eq_of_bracket_eq_zero := to_homogeneous_elimination_data (x + z) y
  have transpose_mul_form_eq_form_mul := to_homogeneous_elimination_data x (y - z)
  have closed_pair_orbit_bound := to_homogeneous_elimination_data y z
  rw [show x + z + y = x + y + z by abel, show x + z - y = x - y + z by abel] at projection_eq_of_bracket_eq_zero
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x - y + z by abel] at transpose_mul_form_eq_form_mul
  linarith

private lemma height_pairing_sum_zsmul
    (to_homogeneous_elimination_data : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) (z : G) :
    h ((∑ i, v i • P i) + z) - h (∑ i, v i • P i) - h z =
      ∑ i, (v i : ℝ) * (h (P i + z) - h (P i) - h z) := by
  let φ : G →+ ℝ := AddMonoidHom.mk' (fun x => h (x + z) - h x - h z) fun x y => by
    have := quadratic_add_three to_homogeneous_elimination_data x y z
    linarith
  have := map_sum φ (fun i => v i • P i) Finset.univ
  simp only [map_zsmul, zsmul_eq_mul] at this
  exact this

private lemma quadratic_sum_zsmul
    (to_homogeneous_elimination_data : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) :
    h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) := by
  have h0 := quadratic_zero_1 to_homogeneous_elimination_data
  have analytic_condition_12 := to_homogeneous_elimination_data (∑ i, v i • P i) (∑ i, v i • P i)
  rw [sub_self, h0] at analytic_condition_12
  have e1 := height_pairing_sum_zsmul to_homogeneous_elimination_data v P (∑ i, v i • P i)
  have e2 : ∀ i, h (P i + ∑ i, v i • P i) - h (P i) - h (∑ i, v i • P i) =
      ∑ j, (v j : ℝ) * (h (P j + P i) - h (P j) - h (P i)) := by
    intro i
    have := height_pairing_sum_zsmul to_homogeneous_elimination_data v P (P i)
    rw [add_comm (P i)]
    linarith
  have h_loc_13741 : 2 * h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ) := by
    rw [show 2 * h (∑ i, v i • P i) = h ((∑ i, v i • P i) + ∑ i, v i • P i) -
      h (∑ i, v i • P i) - h (∑ i, v i • P i) by linarith, e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (P j) (P i)]
    ring
  have h_loc_2946 : ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) =
      (∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h_loc_2946]
  linarith

end Pairing

private lemma entry_mul_pow_le_prod {k : ℕ} (a : Fin k → ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (ha : ∀ l, μ ≤ a l) (l : Fin k) : a l * μ ^ (k - 1) ≤ ∏ m, a m := by
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ l)]
  have hcard : (Finset.univ.erase l).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (hμ.trans (ha l))
  rw [← hcard, ← Finset.prod_const]
  gcongr with m hm
  all_goals first | exact hμ | exact ha _

private lemma not_torsion_of_nonzero_combination {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (wed_100 : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  intro ht
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  have hsum : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp_rw [mul_smul, ← Finset.smul_sum, natCast_zsmul]
    exact hnx
  have house_zero_2 := Fintype.linearIndependent_iff.mp hP _ hsum
  refine wed_100 (funext fun i => ?_)
  rcases mul_eq_zero.mp (house_zero_2 i) with h | h
  · exact absurd h (by exact_mod_cast hn.ne')
  · exact h

private lemma one_le_two_mul_log_two : (1 : ℝ) ≤ 2 * log 2 := by
  have := Real.log_two_gt_d9
  linarith

theorem weierstrass_linear_independence : curve_independence_condition_1 := by
  intro d s h_loc_3054 to_homogeneous_elimination_data h_arg_5763 h_loc_19264 k
  obtain ⟨hc, hl⟩ := h_arg_5763
  set c : ℝ := 1 / (d : ℝ) with h_arg_12545
  have hd : (0 : ℝ) < d := by
    rcases (d.cast_nonneg : (0 : ℝ) ≤ d).lt_or_eq with h | h
    · exact h
    · rw [h_arg_12545, ← h, div_zero] at hc
      exact absurd hc (lt_irrefl 0)
  have hcd : c * d = 1 := by rw [h_arg_12545]; field_simp
  have hμ₀ : 0 < c * log 2 := mul_pos hc (log_pos one_lt_two)
  intro W hΔ stable_subspace_of_commuting_span P hP
  obtain ⟨A₀, B₀, e, hdisc, h_loc_10644, -, h_le_2133⟩ := h_loc_3054 W hΔ stable_subspace_of_commuting_span
  have h_loc_12046 : ∀ x y,
      point_height_1 (W.baseChange ℚ) (x + y) + point_height_1 (W.baseChange ℚ) (x - y) =
      2 * point_height_1 (W.baseChange ℚ) x + 2 * point_height_1 (W.baseChange ℚ) y := by
    intro x y
    simp only [h_le_2133, map_add, map_sub]
    exact to_homogeneous_elimination_data A₀ B₀ hdisc (e x) (e y)
  have hsize : log 2 ≤ weierstrass_height_1 A₀ B₀ := by
    unfold weierstrass_height_1
    exact log_le_log two_pos (le_max_right _ _)
  have hμ : c * log 2 ≤ c * weierstrass_height_1 A₀ B₀ := mul_le_mul_of_nonneg_left hsize hc.le
  have h_loc_9717 : ∀ v : Fin k → ℤ, v ≠ 0 →
      c * weierstrass_height_1 A₀ B₀ ≤ point_height_1 (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v wed_100
    rw [h_le_2133]
    refine hl A₀ B₀ hdisc h_loc_10644 _ fun ht => not_torsion_of_nonzero_combination hP wed_100 ?_
    have ht' : IsOfFinAddOrder (e (∑ i, v i • P i)) := ht
    exact (Function.Injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom) e.injective).mp ht'
  let pair_indexed_matrix : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    (point_height_1 (W.baseChange ℚ) (P i + P j) - point_height_1 (W.baseChange ℚ) (P i) -
      point_height_1 (W.baseChange ℚ) (P j)) / 2
  have complex_function_pairing : ∀ v : Fin k → ℤ, ∑ i, ∑ j, pair_indexed_matrix i j * (v i : ℝ) * (v j : ℝ) =
      point_height_1 (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v
    rw [quadratic_sum_zsmul h_loc_12046 v P]
    rfl
  have hsymm : pair_indexed_matrix.IsSymm := by
    ext i j
    simp only [pair_indexed_matrix, Matrix.transpose_apply, Matrix.of_apply, add_comm (P i) (P j)]
    ring
  obtain ⟨U, hU⟩ := h_loc_19264 k pair_indexed_matrix (c * weierstrass_height_1 A₀ B₀) hsymm (hμ₀.trans_le hμ)
    fun v wed_100 => (h_loc_9717 v wed_100).trans_eq (complex_function_pairing v).symm
  let Q : Fin k → (W.baseChange ℚ).toAffine.Point := fun l =>
    ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i
  have height_bihomogeneous_le : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have hz : ∀ i, (U : Matrix (Fin k) (Fin k) ℤ) l i = 0 := fun i => congrFun hl i
    have h1 : ((U : Matrix (Fin k) (Fin k) ℤ) *
        ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)) l l = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    simp [hz] at h1
  have hQ : ∀ l, c * weierstrass_height_1 A₀ B₀ ≤ point_height_1 (W.baseChange ℚ) (Q l) :=
    fun l => h_loc_9717 _ (height_bihomogeneous_le l)
  have height_bound_prod : ∀ l, point_height_1 (W.baseChange ℚ) (Q l) * (c * weierstrass_height_1 A₀ B₀) ^ (k - 1) ≤
      (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * pair_indexed_matrix.det := by
    intro l
    refine (entry_mul_pow_le_prod (fun m => point_height_1 (W.baseChange ℚ) (Q m))
      (hμ₀.trans_le hμ).le hQ l).trans ?_
    exact (Finset.prod_congr rfl fun m _ => (complex_function_pairing _).symm).trans_le hU
  have hlo_120 : ∀ i,
      P i = ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l • Q l := by
    intro i
    have hinv : ∀ m, ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l *
        (U : Matrix (Fin k) (Fin k) ℤ) l m = if i = m then 1 else 0 := by
      intro m
      rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
    simp only [Q, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hinv, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  refine ⟨Q, le_antisymm ?_ ?_, fun l => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hlo_120 i]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have hreg : point_family_regulator (W.baseChange ℚ) P = pair_indexed_matrix.det := rfl
    have log_height_linear_family : 0 ≤ point_height_1 (W.baseChange ℚ) (Q l) := (hμ₀.trans_le hμ).le.trans (hQ l)
    have exists_square_parameter_configuration : point_height_1 (W.baseChange ℚ) (Q l) * (c * log 2) ^ (k - 1) ≤
        (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * pair_indexed_matrix.det :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ₀.le hμ _) log_height_linear_family).trans (height_bound_prod l)
    have dif_105 : 0 ≤ pair_indexed_matrix.det := by
      have h_loc_24111 : (0 : ℝ) < (4 / 3 : ℝ) ^ (k * (k - 1) / 2) := by positivity
      have := (mul_nonneg log_height_linear_family (pow_pos hμ₀ (k - 1)).le).trans exists_square_parameter_configuration
      exact nonneg_of_mul_nonneg_right (by linarith) h_loc_24111
    have ten_101 : (4 / 3 : ℝ) ^ (k * (k - 1) / 2) ≤ 2 ^ (k * (k - 1) / 2) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have bounded_field_representation_one : (1 : ℝ) ≤ (c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1) := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      have : c * log 2 * (2 * d) = 2 * log 2 := by
        calc c * log 2 * (2 * d) = (c * d) * (2 * log 2) := by ring
          _ = 2 * log 2 := by rw [hcd, one_mul]
      rw [this]
      exact one_le_two_mul_log_two
    rw [hreg]
    simp only [degree_weight_bound]
    push_cast
    calc point_height_1 (W.baseChange ℚ) (Q l)
        ≤ point_height_1 (W.baseChange ℚ) (Q l) * ((c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1)) :=
          le_mul_of_one_le_right log_height_linear_family bounded_field_representation_one
      _ = point_height_1 (W.baseChange ℚ) (Q l) * (c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1) := by
          ring
      _ ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * pair_indexed_matrix.det * (2 * d) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right exists_square_parameter_configuration (by positivity)
      _ ≤ 2 ^ (k * (k - 1) / 2) * pair_indexed_matrix.det * (2 * d) ^ (k - 1) := by
          gcongr
      _ = 2 ^ (k * (k - 1) / 2) * (2 * d) ^ (k - 1) * pair_indexed_matrix.det := by ring

end Corollaries_1
