import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace directional_estimate_of_finite_orbit_cover

theorem valuation_norm_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    n746359 w (u ∘ π) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem pp_comp_perm_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) (a b : Fin 4) :
    pp D w (u ∘ π) a b = pp D w u (π a) (π b) := by
  simp only [pp, valuation_norm_comp_perm]; rfl

def four_coordinate_perm : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem four_coordinate_perm_zero : four_coordinate_perm 0 = 2 := by decide
theorem four_coordinate_perm_one : four_coordinate_perm 1 = 3 := by decide
theorem four_coordinate_perm_two : four_coordinate_perm 2 = 0 := by decide
theorem four_coordinate_perm_three : four_coordinate_perm 3 = 1 := by decide

theorem height_comp_block_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    w_arith.LevelSeven_1.o153732 D w (u ∘ ((σ * four_coordinate_perm : Perm (Fin 4)) : Fin 4 → Fin 4)) = w_arith.LevelSeven_1.o153732 D w (u ∘ σ) := by
  unfold w_arith.LevelSeven_1.o153732
  rw [pp_comp_perm_2, pp_comp_perm_2, pp_comp_perm_2, pp_comp_perm_2]
  simp only [Perm.coe_mul, Function.comp_apply, four_coordinate_perm_zero, four_coordinate_perm_one, four_coordinate_perm_two, four_coordinate_perm_three]
  exact max_comm _ _

theorem log_derivative_div_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w_arith.LevelSeven_1.exists_integral_adjoint_separator D (x / y) = D x / x - D y / y := by
  unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem sum_weighted_log_deriv_sub_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (b : Fin 4) :
    ∑ i, u i * (D (u i) / u i - D (u b) / u b) = 0 := by
  have h1 : ∀ i, u i * (D (u i) / u i - D (u b) / u b) = D (u i) - u i * (D (u b) / u b) := by
    intro i
    rw [mul_sub]
    congr 1
    field_simp [hme_100.ne i]
  simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, hme_100.eq, map_zero,
    zero_mul, sub_zero]

theorem seventh_power_max_bound_right {A B C E e1 e2 spe_100 : Γ} (hA : A ≠ 0) (hC : C ≤ A) (hE : E ≤ A)
    (h : A * e1 ≤ max (C * e2) (E * spe_100)) :
    A * B * e1 ^ 7 ≤ max (C * B * e2 ^ 7) (E * B * spe_100 ^ 7) := by
  have key : ∀ X e : Γ, X ≤ A → A * e1 ≤ X * e → A * B * e1 ^ 7 ≤ X * B * e ^ 7 := by
    intro X e hX h1
    have hpos : (0 : Γ) < A ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ hA)
    have h7 : ∀ Y : Γ, Y ^ 7 = Y ^ 6 * Y := fun Y => pow_succ Y 6
    have h_loc_19995 : A ^ 6 * (A * B * e1 ^ 7) = B * (A * e1) ^ 7 := by
      rw [mul_pow, h7 A]
      simp only [mul_comm, mul_assoc, mul_left_comm]
    have h_loc_9570 : B * (X * e) ^ 7 = X ^ 6 * (X * B * e ^ 7) := by
      rw [mul_pow, h7 X]
      simp only [mul_comm, mul_assoc, mul_left_comm]
    apply le_of_mul_le_mul_left _ hpos
    calc A ^ 6 * (A * B * e1 ^ 7) = B * (A * e1) ^ 7 := h_loc_19995
      _ ≤ B * (X * e) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h1 7)
      _ = X ^ 6 * (X * B * e ^ 7) := h_loc_9570
      _ ≤ A ^ 6 * (X * B * e ^ 7) := mul_le_mul' (pow_le_pow_left' hX 6) le_rfl
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (key C e2 hC h)
  · exact le_max_of_le_right (key E spe_100 hE h)

theorem seventh_power_max_bound_left {A B C e1 e2 spe_100 : Γ} (hA : A ≤ C) (hB : B ≤ C) (h : e1 ≤ max e2 spe_100) :
    A * B * e1 ^ 7 ≤ max (A * C * e2 ^ 7) (C * B * spe_100 ^ 7) := by
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (mul_le_mul' (mul_le_mul' le_rfl hB) (pow_le_pow_left' h 7))
  · exact le_max_of_le_right (mul_le_mul' (mul_le_mul' hA le_rfl) (pow_le_pow_left' h 7))

theorem four_index_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ) (a b c d : Fin 4)
    (hcov : ∀ m : Fin 4, m = a ∨ m = b ∨ m = c ∨ m = d)
    (hPb : u a * (D (u a) / u a - D (u b) / u b) + u c * (D (u c) / u c - D (u b) / u b)
      + u d * (D (u d) / u d - D (u b) / u b) = 0)
    (hPa : u b * (D (u b) / u b - D (u a) / u a) + u c * (D (u c) / u c - D (u a) / u a)
      + u d * (D (u d) / u d - D (u a) / u a) = 0) :
    pp D w u a b ≤
      max (max (pp D w u a c) (pp D w u c b)) (max (pp D w u a d) (pp D w u d b)) := by
  have hpp : ∀ x y, pp D w u x y =
      w (u x) * w (u y) * w (D (u x) / u x - D (u y) / u y) ^ 7 / n746359 w u ^ 2 := by
    intro x y
    unfold pp
    rw [log_derivative_div_1 D (hme_100.ne x) (hme_100.ne y), map_mul, map_mul, map_pow]
  have hmono : Monotone (fun x : Γ => x / n746359 w u ^ 2) := fun x y h => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' h le_rfl
  have par_101 : ∀ x y : Γ, max (x / n746359 w u ^ 2) (y / n746359 w u ^ 2) = max x y / n746359 w u ^ 2 :=
    fun x y => (hmono.map_max (a := x) (b := y)).symm
  rw [hpp a b, hpp a c, hpp c b, hpp a d, hpp d b, par_101, par_101, par_101]
  apply hmono
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hmax : ∀ i, w (u i) ≤ w (u m) := fun i => by
    have := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    rw [hm] at this
    exact this
  have eva_108 : ∀ i, w (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hme_100.ne i)
  set va := D (u a) / u a
  set vb := D (u b) / u b
  set valuation_nat_eq_one_of_comap_eq := D (u c) / u c
  set exists_orbit_parameters := D (u d) / u d
  rcases hcov m with h | h | h | h <;> rw [h] at hmax
  · have mat_106 : w (u a) * w (va - vb) ≤ max (w (u c) * w (valuation_nat_eq_one_of_comap_eq - vb)) (w (u d) * w (exists_orbit_parameters - vb)) := by
      have e : u a * (va - vb) = -(u c * (valuation_nat_eq_one_of_comap_eq - vb) + u d * (exists_orbit_parameters - vb)) := by
        linear_combination hPb
      rw [← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
      exact Valuation.map_add _ _ _
    have := seventh_power_max_bound_right (B := w (u b)) (eva_108 a) (hmax c) (hmax d) mat_106
    exact le_trans this
      (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_of_le_right (le_max_right _ _)))
  · have mat_106 : w (u b) * w (vb - va) ≤ max (w (u c) * w (valuation_nat_eq_one_of_comap_eq - va)) (w (u d) * w (exists_orbit_parameters - va)) := by
      have e : u b * (vb - va) = -(u c * (valuation_nat_eq_one_of_comap_eq - va) + u d * (exists_orbit_parameters - va)) := by
        linear_combination hPa
      rw [← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
      exact Valuation.map_add _ _ _
    have := seventh_power_max_bound_right (B := w (u a)) (eva_108 b) (hmax c) (hmax d) mat_106
    rw [Valuation.map_sub_swap w vb va, Valuation.map_sub_swap w valuation_nat_eq_one_of_comap_eq va,
      Valuation.map_sub_swap w exists_orbit_parameters va, mul_comm (w (u b)) (w (u a)),
      mul_comm (w (u c)) (w (u a)), mul_comm (w (u d)) (w (u a))] at this
    exact le_trans this
      (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)))
  · have h_loc_16003 : w (va - vb) ≤ max (w (va - valuation_nat_eq_one_of_comap_eq)) (w (valuation_nat_eq_one_of_comap_eq - vb)) := by
      have e : va - vb = (va - valuation_nat_eq_one_of_comap_eq) + (valuation_nat_eq_one_of_comap_eq - vb) := by ring
      rw [e]
      exact Valuation.map_add _ _ _
    exact le_max_of_le_left (seventh_power_max_bound_left (hmax a) (hmax b) h_loc_16003)
  · have h_loc_16003 : w (va - vb) ≤ max (w (va - exists_orbit_parameters)) (w (exists_orbit_parameters - vb)) := by
      have e : va - vb = (va - exists_orbit_parameters) + (exists_orbit_parameters - vb) := by ring
      rw [e]
      exact Valuation.map_add _ _ _
    exact le_max_of_le_right (seventh_power_max_bound_left (hmax a) (hmax b) h_loc_16003)

theorem permuted_local_bound (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ) (i j : Fin 3)
    (hi : w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq i u) < w_arith.LevelSeven_1.f670928 D w u)
    (hj : w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq j u) < w_arith.LevelSeven_1.f670928 D w u) : i = j := by
  have hsym : ∀ a b, pp D w u b a = pp D w u a b := by
    intro a b
    unfold pp
    rw [log_derivative_div_1 D (hme_100.ne b) (hme_100.ne a),
      log_derivative_div_1 D (hme_100.ne a) (hme_100.ne b), map_mul, map_mul, map_pow, map_mul,
      map_mul, map_pow, Valuation.map_sub_swap, mul_comm (w (u b))]
  have hdiag : ∀ a, pp D w u a a = 0 := by
    intro a
    unfold pp
    rw [div_self (hme_100.ne a)]
    unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator
    simp
  have joint_observable_some_none := hsym 0 1
  have h_loc_21437 := hsym 0 2
  have h_loc_5350 := hsym 0 3
  have h_loc_9967 := hsym 1 3
  have h_loc_22368 := hsym 2 1
  have f32 := hsym 2 3
  have h_loc_3087 := four_index_pair_bound D u hme_100 w 0 1 2 3 (by decide)
    (by have h := sum_weighted_log_deriv_sub_eq_zero D u hme_100 1; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_weighted_log_deriv_sub_eq_zero D u hme_100 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_le_4899 := four_index_pair_bound D u hme_100 w 2 3 0 1 (by decide)
    (by have h := sum_weighted_log_deriv_sub_eq_zero D u hme_100 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_weighted_log_deriv_sub_eq_zero D u hme_100 2; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_loc_19479 := four_index_pair_bound D u hme_100 w 0 2 1 3 (by decide)
    (by have h := sum_weighted_log_deriv_sub_eq_zero D u hme_100 2; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_weighted_log_deriv_sub_eq_zero D u hme_100 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_le_6086 := four_index_pair_bound D u hme_100 w 1 3 0 2 (by decide)
    (by have h := sum_weighted_log_deriv_sub_eq_zero D u hme_100 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_weighted_log_deriv_sub_eq_zero D u hme_100 1; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_loc_1206 := four_index_pair_bound D u hme_100 w 0 3 1 2 (by decide)
    (by have h := sum_weighted_log_deriv_sub_eq_zero D u hme_100 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_weighted_log_deriv_sub_eq_zero D u hme_100 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_loc_13977 := four_index_pair_bound D u hme_100 w 2 1 0 3 (by decide)
    (by have h := sum_weighted_log_deriv_sub_eq_zero D u hme_100 1; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := sum_weighted_log_deriv_sub_eq_zero D u hme_100 2; rw [Fin.sum_univ_four] at h; linear_combination h)
  have matrix_comparison_of_local_data : max (pp D w u 0 1) (pp D w u 2 3) ≤
      max (max (pp D w u 0 2) (pp D w u 1 3)) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    refine max_le (le_trans h_loc_3087 ?_) (le_trans h_le_4899 ?_) <;>
      simp only [joint_observable_some_none, h_loc_21437, h_loc_5350, h_loc_9967, h_loc_22368, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have val_151 : max (pp D w u 0 2) (pp D w u 1 3) ≤
      max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    refine max_le (le_trans h_loc_19479 ?_) (le_trans h_le_6086 ?_) <;>
      simp only [joint_observable_some_none, h_loc_21437, h_loc_5350, h_loc_9967, h_loc_22368, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have valuation_condition_of_analytic_hypotheses : max (pp D w u 0 3) (pp D w u 2 1) ≤
      max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 2) (pp D w u 1 3)) := by
    refine max_le (le_trans h_loc_1206 ?_) (le_trans h_loc_13977 ?_) <;>
      simp only [joint_observable_some_none, h_loc_21437, h_loc_5350, h_loc_9967, h_loc_22368, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have hlo_110 : ∀ m : Fin 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
  have hep : w_arith.LevelSeven_1.f670928 D w u ≤ max (max (max (pp D w u 0 1) (pp D w u 2 3))
      (max (pp D w u 0 2) (pp D w u 1 3))) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    unfold w_arith.LevelSeven_1.f670928
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨a, b⟩ := c
    rcases hlo_110 a with rfl | rfl | rfl | rfl <;> rcases hlo_110 b with rfl | rfl | rfl | rfl <;>
      simp only [hdiag, joint_observable_some_none, h_loc_21437, h_loc_5350, h_loc_9967, h_loc_22368, f32, zero_le, le_max_iff, le_refl, true_or,
        or_true]
  have form_nonneg_of_mem : w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    unfold w_arith.LevelSeven_1.o153732 mul_eq_map_inv_of_inv_eq
    rw [pp_comp_perm_2, pp_comp_perm_2]
    rfl
  have hn1 : w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    unfold w_arith.LevelSeven_1.o153732 mul_eq_map_inv_of_inv_eq
    rw [pp_comp_perm_2, pp_comp_perm_2]
    rfl
  have hn2 : w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq 2 u) = max (pp D w u 0 3) (pp D w u 2 1) := by
    unfold w_arith.LevelSeven_1.o153732 mul_eq_map_inv_of_inv_eq
    rw [pp_comp_perm_2, pp_comp_perm_2]
    rfl
  have hc3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hc3 i with rfl | rfl | rfl <;> rcases hc3 j with rfl | rfl | rfl <;>
  first
  | rfl
  | (rw [form_nonneg_of_mem, hn1, hn2] at * <;> skip
     first
     | exact absurd hep (not_le.mpr (max_lt (max_lt hi hj) (lt_of_le_of_lt valuation_condition_of_analytic_hypotheses (max_lt hi hj))))
     | exact absurd hep (not_le.mpr (max_lt (max_lt hj hi) (lt_of_le_of_lt valuation_condition_of_analytic_hypotheses (max_lt hj hi))))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt hi (lt_of_le_of_lt val_151 (max_lt hi hj))) hj))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt hj (lt_of_le_of_lt val_151 (max_lt hj hi))) hi))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt (lt_of_le_of_lt matrix_comparison_of_local_data (max_lt hi hj)) hi) hj))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt (lt_of_le_of_lt matrix_comparison_of_local_data (max_lt hj hi)) hj) hi)))

theorem lex_le_iff_3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ eta_100 a < eta_100 b ∨ (eta_100 a = eta_100 b ∧ sum_109 b ≤ sum_109 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_eq_right, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem lex_lt_iff_2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ eta_100 a < eta_100 b ∨ (eta_100 a = eta_100 b ∧ sum_109 b < sum_109 a) := by
  rw [← not_le, lex_le_iff_3 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (eta_100 a) (eta_100 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> linarith

theorem direction_lt_of_center_lt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (d : S.Dir) {g h : F} (H : S.wei_121 g < S.wei_121 h) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [lex_lt_iff_2 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]; exact lt_irrefl _)

theorem mul_zpow_mem_bounded {F : Type} [Field F] {L : List F} {N : ℕ} {g x : F}
    (hg : g ∈ bounded_multi_indices N L) (hx : x ∈ L) (hx0 : x ≠ 0) (k : ℤ) :
    g * x ^ k ∈ bounded_multi_indices (N + k.natAbs) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
  refine ⟨(e + Pi.single i k : Fin L.length → ℤ), fun j => ?_, ?_⟩
  · have := he j
    have := abs_nonneg k
    by_cases hj : j = i
    · subst hj; simp only [Pi.add_apply, Pi.single_eq_same]
      have := abs_add_le (e j) k
      push_cast; linarith
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]; push_cast; linarith
  · have h1 : ∀ j, L.get j ^ ((e + Pi.single i k : Fin L.length → ℤ) j) =
        L.get j ^ e j * L.get j ^ ((Pi.single i k : Fin L.length → ℤ) j) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp only [Pi.add_apply]; exact zpow_add₀ hx0 _ _
      · simp [Pi.single_eq_of_ne hj]
    rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp

theorem inv_mem_bounded_multi_indices {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ bounded_multi_indices N L) : g⁻¹ ∈ bounded_multi_indices N L := by
  obtain ⟨e, he, rfl⟩ := hg
  refine ⟨-e, fun j => by simpa using he j, ?_⟩
  rw [← Finset.prod_inv_distrib]
  simp [zpow_neg]

theorem bounded_indices_mono {F : Type} [Field F] {L : List F} {N M : ℕ} (h : N ≤ M) {g : F}
    (hg : g ∈ bounded_multi_indices N L) : g ∈ bounded_multi_indices M L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun j => (he j).trans (by exact_mod_cast h), rfl⟩

theorem edge_induction {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih =>
      obtain ⟨d, d', e⟩ := e
      exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem strict_pair_product_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c d : Fin 4) :
    pp D w u c d < pp D w u a b ↔
      w (u c * u d * exists_integral_adjoint_separator D (u c / u d) ^ 7) < w (u a * u b * exists_integral_adjoint_separator D (u a / u b) ^ 7) := by
  have hn : n746359 w u ≠ 0 := by
    have h0 : w (u 0) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu 0))) h0)
  unfold pp
  exact div_lt_div_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hn))

theorem pair_product_comparison_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (v v' : Valuation F Γ)
    (hT : ∀ a b c d : Fin 4, u a * u b * exists_integral_adjoint_separator D (u a / u b) ^ 7 ≠ 0 →
      v (u c * u d * exists_integral_adjoint_separator D (u c / u d) ^ 7) < v (u a * u b * exists_integral_adjoint_separator D (u a / u b) ^ 7) →
      v' (u c * u d * exists_integral_adjoint_separator D (u c / u d) ^ 7) < v' (u a * u b * exists_integral_adjoint_separator D (u a / u b) ^ 7))
    (i : Fin 3) (h : w_arith.LevelSeven_1.o153732 D v (mul_eq_map_inv_of_inv_eq i u) < w_arith.LevelSeven_1.f670928 D v u) :
    w_arith.LevelSeven_1.o153732 D v' (mul_eq_map_inv_of_inv_eq i u) < w_arith.LevelSeven_1.f670928 D v' u := by
  obtain ⟨norm_bound_operator_action, -, hab⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D v u c.1 c.2)
  have hep : w_arith.LevelSeven_1.f670928 D v u = pp D v u norm_bound_operator_action.1 norm_bound_operator_action.2 := hab
  have key : ∀ c d, pp D v u c d < w_arith.LevelSeven_1.f670928 D v u →
      pp D v' u c d < w_arith.LevelSeven_1.f670928 D v' u := by
    intro c d hcd
    rw [hep] at hcd
    have hX : u norm_bound_operator_action.1 * u norm_bound_operator_action.2 * exists_integral_adjoint_separator D (u norm_bound_operator_action.1 / u norm_bound_operator_action.2) ^ 7 ≠ 0 := by
      intro h0
      have : pp D v u norm_bound_operator_action.1 norm_bound_operator_action.2 = 0 := by simp [pp, h0]
      rw [this] at hcd
      exact not_lt_zero hcd
    refine lt_of_lt_of_le ((strict_pair_product_comparison D v' u hu _ _ c d).2
      (hT _ _ c d hX ((strict_pair_product_comparison D v u hu _ _ c d).1 hcd))) ?_
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D v' u c.1 c.2) (Finset.mem_univ norm_bound_operator_action)
  unfold w_arith.LevelSeven_1.o153732 at h ⊢
  unfold mul_eq_map_inv_of_inv_eq at h ⊢
  rw [pp_comp_perm_2, pp_comp_perm_2] at h ⊢
  exact max_lt (key _ _ (lt_of_le_of_lt (le_max_left _ _) h))
    (key _ _ (lt_of_le_of_lt (le_max_right _ _) h))

theorem ratio_deriv_cross_product {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c d : Fin 4)
    (hab : exists_integral_adjoint_separator D (u a / u b) ≠ 0) (hcd : exists_integral_adjoint_separator D (u c / u d) ≠ 0) :
    u a * u b * exists_integral_adjoint_separator D (u a / u b) ^ 7 / (u c * u d * exists_integral_adjoint_separator D (u c / u d) ^ 7) ∈ valuation_locus D δ q u := by
  have hu' : ∀ a, u a ∈ exists_finite_bihomogeneous_relations D δ u := fun a => by
    simp only [exists_finite_bihomogeneous_relations, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_ofFn, true_and]
    exact Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))
  have hom : ∀ a b, exists_integral_adjoint_separator D (u a / u b) ∈ exists_finite_bihomogeneous_relations D δ u := fun a b => by
    simp only [exists_finite_bihomogeneous_relations, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_ofFn, true_and]
    exact Or.inl (Or.inr ⟨a, Or.inl (Or.inr ⟨b, rfl⟩)⟩)
  have hL : ∀ {x : F}, x ∈ exists_finite_bihomogeneous_relations D δ u → x ∈ exists_finite_bihomogeneous_relations D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => valuation_parameters D δ q (u ∘ σ) :=
    fun h => List.mem_append_left _ h
  have h1 : (1 : F) ∈ bounded_multi_indices 0 (exists_finite_bihomogeneous_relations D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => valuation_parameters D δ q (u ∘ σ)) :=
    ⟨0, fun _ => by simp, by simp⟩
  have hm := mul_zpow_mem_bounded (mul_zpow_mem_bounded (mul_zpow_mem_bounded
    (mul_zpow_mem_bounded (mul_zpow_mem_bounded (mul_zpow_mem_bounded h1
      (hL (hu' a)) (hu a) 1) (hL (hu' b)) (hu b) 1) (hL (hom a b)) hab 7)
      (hL (hu' c)) (hu c) (-1)) (hL (hu' d)) (hu d) (-1)) (hL (hom c d)) hcd (-7)
  have he : u a * u b * exists_integral_adjoint_separator D (u a / u b) ^ 7 / (u c * u d * exists_integral_adjoint_separator D (u c / u d) ^ 7) =
      1 * u a ^ (1 : ℤ) * u b ^ (1 : ℤ) * exists_integral_adjoint_separator D (u a / u b) ^ (7 : ℤ) * u c ^ (-1 : ℤ) *
        u d ^ (-1 : ℤ) * exists_integral_adjoint_separator D (u c / u d) ^ (-7 : ℤ) := by
    simp only [zpow_neg, zpow_ofNat]
    ring
  rw [he]
  exact bounded_indices_mono (by norm_num) hm

theorem edge_ratio_deriv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (B : Set F) (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u)
    (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e') (a b c d : Fin 4)
    (hX : u a * u b * exists_integral_adjoint_separator D (u a / u b) ^ 7 ≠ 0)
    (hlt : (C.S e.1).w e.2 (u c * u d * exists_integral_adjoint_separator D (u c / u d) ^ 7) <
      (C.S e.1).w e.2 (u a * u b * exists_integral_adjoint_separator D (u a / u b) ^ 7)) :
    (C.S e'.1).w e'.2 (u c * u d * exists_integral_adjoint_separator D (u c / u d) ^ 7) <
      (C.S e'.1).w e'.2 (u a * u b * exists_integral_adjoint_separator D (u a / u b) ^ 7) := by
  set v := (C.S e.1).w e.2
  set v' := (C.S e'.1).w e'.2
  have hX' : v' (u a * u b * exists_integral_adjoint_separator D (u a / u b) ^ 7) ≠ 0 := (Valuation.ne_zero_iff _).2 hX
  by_cases hY : u c * u d * exists_integral_adjoint_separator D (u c / u d) ^ 7 = 0
  · rw [hY, map_zero]
    exact zero_lt_iff.2 hX'
  have hab : exists_integral_adjoint_separator D (u a / u b) ≠ 0 := fun h => hX (by simp [h])
  have hcd : exists_integral_adjoint_separator D (u c / u d) ≠ 0 := fun h => hY (by simp [h])
  have hmem := ratio_deriv_cross_product D ((C.S e.1).δ e.2) (C.q e.1 e.2) u hu a b c d hab hcd
  obtain ⟨-, -, len, -, hE⟩ := C.edge e e' he
  have hiff := (hE _ hmem).2.2
  have h_mem_1528 : 0 < v (u c * u d * exists_integral_adjoint_separator D (u c / u d) ^ 7) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hY)
  have h_loc_14971 : 0 < v' (u c * u d * exists_integral_adjoint_separator D (u c / u d) ^ 7) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hY)
  rw [map_div₀, map_div₀, div_le_one₀ h_mem_1528, div_le_one₀ h_loc_14971] at hiff
  exact not_le.1 fun h => (not_le.2 hlt) (hiff.2 h)

theorem disjoint_valuation_loci (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (B : Set F) (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u)
    (hdisj : ∀ (w : Valuation F Γ) (i j : Fin 3), w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq i u) < w_arith.LevelSeven_1.f670928 D w u →
      w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq j u) < w_arith.LevelSeven_1.f670928 D w u → i = j)
    (int_109 : ∀ x, exists_transformed_value_lt_threshold D (C.S x).wei_121 u) :
    ∃ i : Fin 3, ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (mul_eq_map_inv_of_inv_eq i u) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u := by
  have hu := hme_100.ne
  obtain ⟨i, hi⟩ := int_109 C.root
  have dir : ∀ (x : C.V) (d : (C.S x).Dir) (k : Fin 3),
      w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (mul_eq_map_inv_of_inv_eq k u) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u →
      w_arith.LevelSeven_1.o153732 D ((C.S x).w d) (mul_eq_map_inv_of_inv_eq k u) < w_arith.LevelSeven_1.f670928 D ((C.S x).w d) u :=
    fun x d k => pair_product_comparison_of_ne_zero D u hu _ _
      (fun _ _ _ _ _ h => direction_lt_of_center_lt (C.S x) d h) k
  refine ⟨i, fun y => edge_induction C
    (fun x => w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (mul_eq_map_inv_of_inv_eq i u) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u) ?_ hi y⟩
  intro e e' he hP
  obtain ⟨j, hj⟩ := int_109 e'.1
  have h2 := pair_product_comparison_of_ne_zero D u hu _ _
    (fun a b c d hX h => edge_ratio_deriv D u hu B C e e' he a b c d hX h) i (dir e.1 e.2 i hP)
  obtain rfl := hdisj _ i j h2 (dir e'.1 e'.2 j hj)
  exact hj

theorem value_le_iff_log_order {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ eta_100 a < eta_100 b ∨ (eta_100 a = eta_100 b ∧ sum_109 b ≤ sum_109 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem lt_iff_components {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ eta_100 a < eta_100 b ∨ (eta_100 a = eta_100 b ∧ sum_109 b < sum_109 a) := by
  rw [← not_le, value_le_iff_log_order hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (eta_100 a) (eta_100 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem direction_strict_mono {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : DirectionalValuationData p K F D) (d : S.Dir) {g h : F}
    (H : S.wei_121 g < S.wei_121 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [lt_iff_components (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]; exact lt_irrefl _)

theorem generic_relations_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : w_arith.LevelSeven_1.Com_101 D u) (σ : Perm (Fin 4)) :
    w_arith.LevelSeven_1.Com_101 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  mat_109 := have ⟨i, j, h⟩ := s.mat_109; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem connected_induction {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T)
    (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x)
    (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem adapted_family_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T)
    {u : Fin 4 → F} (s : w_arith.LevelSeven_1.Com_101 D u) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B) (x : C.V) :
    Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.mat_109
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  connected_induction C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem permuted_product_weight {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) (E : F) :
    exists_fixed_tripotent_of_idempotent w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold exists_fixed_tripotent_of_idempotent
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

theorem le_of_component_bound {X N Y : Γ} (hX : sum_109 X = 0) (hY : sum_109 Y = 0) (hl : eta_100 X = eta_100 N)
    (hN : N ≤ Y) (h_le_5481 : X ≠ 0 → N ≠ 0) : X ≤ Y := by
  rcases eq_or_ne X 0 with rfl | h_loc_24386
  · exact zero_le
  have lie_103 := h_le_5481 h_loc_24386
  have h_mem_1528 : Y ≠ 0 := fun h => lie_103 (le_antisymm (h ▸ hN) zero_le)
  have h1 : eta_100 N ≤ eta_100 Y := by
    rcases (value_le_iff_log_order lie_103 h_mem_1528).1 hN with c | ⟨c, -⟩
    exacts [c.le, c.le]
  rcases (hl ▸ h1).lt_or_eq with c | c
  · exact (value_le_iff_log_order h_loc_24386 h_mem_1528).2 (.inl c)
  · exact (value_le_iff_log_order h_loc_24386 h_mem_1528).2 (.inr ⟨c, by rw [hX, hY]⟩)

theorem four_coordinate_order_bound (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) :
    ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u := by
  intro x
  obtain ⟨t, ht, -, -⟩ := C.empty_set_condition x
  have h2 : (C.S x).wei_121 2 < 1 := by simpa using (C.S x).small
  obtain ⟨q0, tan_101⟩ := hG.1.1.1 K F D u hme_100 (C.S x).wei_121 (C.S x).δ0 t h2 (C.S x).mul_vec_projection ht.1
  refine ⟨q0, tan_101, fun σ E hE => ?_⟩
  obtain ⟨hlo_118, h_lt_366, -⟩ := hG.1.2.1 K F D u hme_100 (C.S x).wei_121 (C.S x).δ0 q0 h2 (C.S x).mul_vec_projection tan_101
  obtain ⟨d⟩ := adapted_family_comparison C hme_100 hB x
  have has_deriv_at_linear_mul_difference : (C.S x).w d 2 < 1 := by
    have := direction_strict_mono (C.S x) d (g := 2) (h := 1) (by simpa using h2)
    simpa using this
  have hex := (hG.1.2.2.2.1 K F D u hme_100 ((C.S x).w d) ((C.S x).δ d) (C.q x d) has_deriv_at_linear_mul_difference
    ((C.S x).ap d) (C.frob x d)).1 (σ 0)
  have hex' : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      valuation_constraint D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := by
    obtain ⟨τ, E', h1, h2⟩ := hex
    exact ⟨⟨τ, E'⟩, h1, h2⟩
  obtain ⟨Y, h_mem_1528, h_arg_9736, h_loc_7534⟩ := ((hT.2 x).2 (σ 0) d).2 (Set.notMem_empty _)
  have h_loc_21909 : integral_field_realization_norm_of_coords D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u (σ 0) =
      exists_fixed_tripotent_of_idempotent ((C.S x).w d) (u ∘ hex'.choose.1) hex'.choose.2 := by
    unfold integral_field_realization_norm_of_coords; rw [dif_pos hex']
  set c := hex'.choose with h_arg_12545
  have hc : c.1 0 = σ 0 ∧ valuation_constraint D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 :=
    hex'.choose_spec
  have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c.1) = u ∘ c.1 := by
    funext i; simp
  have h_le_4758 := hG.1.2.2.2.2.1 K F D (u ∘ σ) (generic_relations_comp_perm hme_100 σ) (C.S x) q0 (C.q x)
    ⟨t, ht⟩ tan_101 (C.frob x) d (σ⁻¹ * c.1) E c.2 (by simp [Perm.mul_apply, hc.1]) hE
    (hcomp ▸ hc.2)
  rw [h_lt_366 σ] at h_le_4758
  have hX : exists_fixed_tripotent_of_idempotent (C.S x).wei_121 (u ∘ σ) c.2 ≤ Y := by
    have e1 : exists_fixed_tripotent_of_idempotent (C.S x).wei_121 (u ∘ σ) c.2 = exists_fixed_tripotent_of_idempotent (C.S x).wei_121 (u ∘ c.1) c.2 := by
      rw [permuted_product_weight, permuted_product_weight, hc.1]
    rw [e1]
    refine le_of_component_bound (N := integral_field_realization_norm_of_coords D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u (σ 0))
      ?_ h_mem_1528 ?_ h_arg_9736 ?_
    · unfold exists_fixed_tripotent_of_idempotent; rw [← map_pow]; exact (C.S x).sum_compl_eq_zero_1 _
    · rw [h_loc_21909]; unfold exists_fixed_tripotent_of_idempotent; rw [← map_pow, ← map_pow, (C.S x).size]
    · rw [h_loc_21909]; unfold exists_fixed_tripotent_of_idempotent; rw [← map_pow, ← map_pow]
      intro h h'
      exact h ((map_eq_zero _).2 ((map_eq_zero _).1 h'))
  have hlt : (C.S x).wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D (C.S x).wei_121 (C.S x).δ0 u <
      arithmetic_compatibility_of_three_comparisons D (C.S x).wei_121 (C.S x).δ0 u :=
    mul_lt_of_lt_one_left (zero_lt_iff.2 hlo_118) (pow_lt_one₀ zero_le h2 (by norm_num))
  have hle_121 : (C.S x).wei_121 E ≤ (C.S x).wei_121 (E - c.2) ∨ (C.S x).wei_121 E ≤ (C.S x).wei_121 c.2 := by
    have := (C.S x).wei_121.map_add (E - c.2) c.2
    rw [sub_add_cancel] at this
    exact le_max_iff.1 this
  rw [permuted_product_weight] at h_le_4758 hX ⊢
  rcases hle_121 with h | h
  · exact lt_of_le_of_lt (le_trans (by gcongr) h_le_4758) hlt
  · exact lt_of_le_of_lt (le_trans (by gcongr) hX) h_loc_7534

theorem dvd_of_finsum_eq_zero {ι : Type} (f : ι → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (hsum : ∑ᶠ d, f d = 0) (n : ℤ) (a : ι) (h : ∀ d, d ≠ a → n ∣ f d) : n ∣ f a := by
  have hsub : Function.support f ⊆ ↑(insert a hfin.toFinset) := by
    intro d hd
    simp only [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact Or.inr hd
  rw [finsum_eq_sum_of_support_subset f hsub,
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self a _)] at hsum
  have h_mem_588 : n ∣ ∑ d ∈ (insert a hfin.toFinset).erase a, f d :=
    Finset.dvd_sum fun d hd => h d (Finset.ne_of_mem_erase hd)
  have h0 : n ∣ f a + ∑ d ∈ (insert a hfin.toFinset).erase a, f d := by rw [hsum]; exact dvd_zero n
  exact (dvd_add_left h_mem_588).mp h0

theorem direction_membership_of_local_conditions {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (B : Set F) (T : (F → F) → (F → F) → Set F) (C : RootedValuationFamily D B T) (g : F)
    (hg : ∀ x d, g ∈ T ((C.S x).δ d) (C.q x d)) (n : ℤ) (bilinear_indexed_matrix : (Σ x, (C.S x).Dir) → Prop)
    (h_le_267 : ∀ e e', C.Edge e e' → e.2 ∉ C.eventually_common_zero_condition e.1 → bilinear_indexed_matrix e → ∀ d, d ≠ e'.2 → bilinear_indexed_matrix ⟨e'.1, d⟩)
    (h_loc_17243 : ∀ e, (¬ ∃ e', C.Edge e e') → bilinear_indexed_matrix e → n ∣ sum_109 ((C.S e.1).w e.2 g)) :
    ∀ e, e.2 ∉ C.eventually_common_zero_condition e.1 → bilinear_indexed_matrix e → n ∣ sum_109 ((C.S e.1).w e.2 g) := by
  suffices H : ∀ m, ∀ e : (Σ x, (C.S x).Dir), C.height e.1 = m → e.2 ∉ C.eventually_common_zero_condition e.1 → bilinear_indexed_matrix e →
      n ∣ sum_109 ((C.S e.1).w e.2 g) from fun e => H _ e rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro e hm he hP
  by_cases hE : ∃ e', C.Edge e e'
  · obtain ⟨e', hee'⟩ := hE
    rcases C.side e e' hee' with hx | ⟨h_loc_16384, hlt⟩
    · exact absurd hx he
    obtain ⟨-, -, len, -, finite_criterion_of_specialization⟩ := C.edge e e' hee'
    have h1 := (finite_criterion_of_specialization g (hg e.1 e.2)).1
    have hd : n ∣ sum_109 ((C.S e'.1).w e'.2 g) := by
      refine dvd_of_finsum_eq_zero (fun d => sum_109 ((C.S e'.1).w d g)) ((C.S e'.1).fin g)
        ((C.S e'.1).sum g) n e'.2 fun d hd => ?_
      refine ih (C.height e'.1) (hm ▸ hlt) ⟨e'.1, d⟩ rfl ?_ (h_le_267 e e' hee' he hP d hd)
      show d ∉ C.eventually_common_zero_condition e'.1
      rw [h_loc_16384, Set.mem_singleton_iff]
      exact hd
    have h2 : sum_109 ((C.S e.1).w e.2 g) = -sum_109 ((C.S e'.1).w e'.2 g) := by rw [h1]; ring
    rw [h2]
    exact (dvd_neg).mpr hd
  · exact h_loc_17243 e hE hP

def valuation_permutation_condition (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : Prop :=
  w (u (σ 0)) = w (u (σ 1)) ∧ w (u (σ 0)) < n746359 w u ∧
    ∀ c : K, ¬ w (u (σ 0) / u (σ 1) - algebraMap K F c) < 1

namespace level_seven_fiberwise_consequence

theorem lexicographic_comparison_iff {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ eta_100 a < eta_100 b ∨ (eta_100 a = eta_100 b ∧ sum_109 b ≤ sum_109 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem lt_iff_lex_order {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ eta_100 a < eta_100 b ∨ (eta_100 a = eta_100 b ∧ sum_109 b < sum_109 a) := by
  rw [← not_le, lexicographic_comparison_iff hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (eta_100 a) (eta_100 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem div_mem_bounded_indices {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a b : F}
    (ha : a ∈ L) (hb : b ∈ L) (h0 : b ≠ 0) : a / b ∈ bounded_multi_indices N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem coordinate_mem_relation_set_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u := by
  unfold w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem div_mem_valuation_locus {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b : Fin 4) : u a / u b ∈ valuation_locus D δ q u :=
  div_mem_bounded_indices (by norm_num) (List.mem_append_left _ (coordinate_mem_relation_set_1 D δ u a))
    (List.mem_append_left _ (coordinate_mem_relation_set_1 D δ u b)) (hu b)

theorem directional_strict_mono_1 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData p K F D) (d : S.Dir) {g h : F} (H : S.wei_121 g < S.wei_121 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [lt_iff_lex_order (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]; exact lt_irrefl _)

theorem valuation_comparison_at_center {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData p K F D) (d : S.Dir) {g h : F} (H : S.w d g ≤ S.w d h) : S.wei_121 g ≤ S.wei_121 h :=
  not_lt.1 fun c => absurd H (not_le.2 (directional_strict_mono_1 S d c))

theorem property_of_edge_closed {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem generic_relations_comp_perm_4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (s : w_arith.LevelSeven_1.Com_101 D u) (σ : Perm (Fin 4)) : w_arith.LevelSeven_1.Com_101 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  mat_109 := have ⟨i, j, h⟩ := s.mat_109; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem derivative_reciprocal_ratio_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (h : D (b / a) = 0) : D (a / b) = 0 := by
  rw [← inv_div, Derivation.leibniz_inv, h]; simp

theorem dyadic_generic_estimate (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (w : Valuation F Γ) (δ q : F → F) (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q)
    (hl : wit_100 D w δ q u) (σ : Perm (Fin 4))
    (hz : w_arith.LevelSeven_1.o153732 D w (u ∘ σ) < w_arith.LevelSeven_1.f670928 D w u) :
    w_arith.LevelSeven_1.o153732 D w (u ∘ σ) < scaled_from_cols_weight_le w (u ∘ σ) ^ 2 * w_arith.LevelSeven_1.f670928 D w (u ∘ σ) ∧
      (¬ SquareCornerBounds D w (u ∘ σ) → scaled_from_cols_weight_le w (u ∘ σ) < 1) := by
  have intermediate_field_valuation_condition_holds_3 := generic_relations_comp_perm_4 hme_100 σ
  have hep : w_arith.LevelSeven_1.f670928 D w (u ∘ σ) = w_arith.LevelSeven_1.f670928 D w u := by
    unfold w_arith.LevelSeven_1.f670928
    apply le_antisymm
    · refine Finset.sup_le fun c _ => ?_
      rw [pp_comp_perm_2]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
    · refine Finset.sup_le fun c _ => ?_
      have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w (u ∘ σ) c.1 c.2)
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa [pp_comp_perm_2] using h
  have hS := hG.1.2.1 K F D u hme_100 w δ q hw hap hq
  have hei_109 : w_arith.LevelSeven_1.wit_100 D w δ q (u ∘ σ) := fun σ' E h => by
    rw [hS.2.1 σ]
    exact hl (σ * σ') E h
  obtain ⟨h1, h2, -⟩ := hG.1.2.2.2.2.2 K F D (u ∘ σ) intermediate_field_valuation_condition_holds_3 w δ q hw hap hq hei_109 (by rw [hep]; exact hz)
  exact ⟨h1, fun hn => (h2 hn).1⟩

theorem dominant_pair_estimate (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D v) (w : Valuation F Γ)
    (hN : ¬ SquareCornerBounds D w v → scaled_from_cols_weight_le w v < 1) (h0 : w (v 0) = n746359 w v) (h1 : w (v 1) = n746359 w v) :
    ∃ c : K, w (v 0 / v 1 - algebraMap K F c) < 1 := by
  have hv1 : v 1 ≠ 0 := hme_100.ne 1
  have hA : n746359 w v ≠ 0 := by rw [← h1]; exact (Valuation.ne_zero_iff w).2 hv1
  have key : w (v 0 + v 1) < w (v 1) := by
    by_cases hn : SquareCornerBounds D w v
    · exact hn.2.1
    have hs := hN hn
    have hM : max (w (v 2)) (w (v 3)) < n746359 w v := by
      by_contra hc
      rw [not_lt] at hc
      apply (lt_irrefl (1 : Γ))
      have : scaled_from_cols_weight_le w v = 1 := by
        unfold scaled_from_cols_weight_le
        rw [h0, h1, max_self, min_eq_left hc, div_self hA]
      rwa [this] at hs
    have hsum : v 0 + v 1 = -(v 2 + v 3) := by
      have := hme_100.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    rw [hsum, Valuation.map_neg, h1]
    exact lt_of_le_of_lt (Valuation.map_add w _ _) hM
  refine ⟨-1, ?_⟩
  rw [map_neg, map_one, sub_neg_eq_add, div_add_one hv1, Valuation.map_div]
  have hw1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hv1
  rw [div_lt_one₀ (zero_lt_iff.2 hw1)]
  exact key

theorem eq_one_of_components_zero {a : Γ} (ha : a ≠ 0) (hl : eta_100 a = 0) (ho : sum_109 a = 0) :
    a = 1 := by
  have h1 : (1 : Γ) ≠ 0 := one_ne_zero
  have l1 : eta_100 (1 : Γ) = 0 := by
    rw [← WithZero.coe_one]; simp [eta_100] <;> rfl
  have def_101 : sum_109 (1 : Γ) = 0 := by
    rw [← WithZero.coe_one]; simp [sum_109] <;> rfl
  apply le_antisymm
  · rw [lexicographic_comparison_iff ha h1]; exact .inr ⟨by rw [hl, l1], by rw [ho, def_101]⟩
  · rw [lexicographic_comparison_iff h1 ha]; exact .inr ⟨by rw [hl, l1], by rw [ho, def_101]⟩

theorem directional_ratio_estimate_1 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {g h : F} (hh : h ≠ 0) (he : S.wei_121 g = S.wei_121 h)
    (hc : ∃ c : K, S.wei_121 (g / h - algebraMap K F c) < 1) (d : S.Dir) : S.w d g = S.w d h := by
  obtain ⟨c, hc⟩ := hc
  have log_height_linear_family : S.wei_121 h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  have hr : S.wei_121 (g / h) = 1 := by rw [Valuation.map_div, he, div_self log_height_linear_family]
  have hc1 : S.wei_121 (algebraMap K F c) = 1 := by
    have e : algebraMap K F c = g / h - (g / h - algebraMap K F c) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [hr]; exact hc), hr]
  have hcd : S.w d (algebraMap K F c) = 1 := by
    have eva_108 : algebraMap K F c ≠ 0 := by
      rw [← Valuation.ne_zero_iff S.wei_121, hc1]; exact one_ne_zero
    refine eq_one_of_components_zero ((Valuation.ne_zero_iff _).2 eva_108) ?_ (S.const d c)
    rw [S.size, hc1, ← WithZero.coe_one]; simp [eta_100] <;> rfl
  have module_condition_of_valuation_and_aut : S.w d (g / h - algebraMap K F c) < 1 := by
    have := directional_strict_mono_1 S d (g := g / h - algebraMap K F c) (h := 1)
      (by rw [map_one]; exact hc)
    rwa [map_one] at this
  have hrd : S.w d (g / h) = 1 := by
    have e : g / h = (g / h - algebraMap K F c) + algebraMap K F c := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hcd]; exact module_condition_of_valuation_and_aut), hcd]
  rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hh)] at hrd
  exact hrd

theorem ratio_estimate_of_local_bound {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {g h : F} (hh : h ≠ 0)
    (hc : S.wei_121 g = S.wei_121 h → ∃ c : K, S.wei_121 (g / h - algebraMap K F c) < 1)
    (H : S.wei_121 g ≤ S.wei_121 h) (d : S.Dir) : S.w d g ≤ S.w d h :=
  H.lt_or_eq.elim (fun l => (directional_strict_mono_1 S d l).le)
    (fun e => (directional_ratio_estimate_1 S hh e (hc e) d).le)

theorem ratio_comparison_of_local_bound {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {g h : F} (hh : h ≠ 0)
    (hc : S.wei_121 g = S.wei_121 h → ∃ c : K, S.wei_121 (g / h - algebraMap K F c) < 1)
    (H : S.wei_121 h ≤ S.wei_121 g) (d : S.Dir) : S.w d h ≤ S.w d g :=
  H.lt_or_eq.elim (fun l => (directional_strict_mono_1 S d l).le)
    (fun e => (directional_ratio_estimate_1 S hh e.symm (hc e.symm) d).ge)

theorem pair_comparison_along_edge {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) {B : Set F}
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (i j : Fin 4) (e e' : Σ x, (C.S x).Dir)
    (he : C.Edge e e') (H : (C.S e.1).w e.2 (u i) ≤ (C.S e.1).w e.2 (u j)) :
    (C.S e'.1).w e'.2 (u i) ≤ (C.S e'.1).w e'.2 (u j) := by
  have hm := div_mem_valuation_locus D ((C.S e.1).δ e.2) (C.q e.1 e.2) u hme_100.ne i j
  obtain ⟨-, -, len, -, hg⟩ := C.edge e e' he
  have key := (hg (u i / u j) hm).2.2
  have h0 : ∀ (v : Valuation F Γ), 0 < v (u j) := fun v =>
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hme_100.ne j))
  rw [Valuation.map_div, Valuation.map_div, div_le_one₀ (h0 _), div_le_one₀ (h0 _)] at key
  exact key.1 H

theorem pair_comparison_on_family (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (B : Set F) (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u)
    (a b : Fin 4)
    (hc : ∀ x, (C.S x).wei_121 (u a) = (C.S x).wei_121 (u b) →
      ∃ c : K, (C.S x).wei_121 (u a / u b - algebraMap K F c) < 1) :
    (∀ x d, (C.S x).w d (u a) ≤ (C.S x).w d (u b)) ∨ (∀ x d, (C.S x).w d (u b) ≤ (C.S x).w d (u a)) := by
  have hb : u b ≠ 0 := hme_100.ne b
  have ha : u a ≠ 0 := hme_100.ne a
  rcases le_total ((C.S C.root).wei_121 (u a)) ((C.S C.root).wei_121 (u b)) with h0 | h0
  · left
    have hP : ∀ x, (C.S x).wei_121 (u a) ≤ (C.S x).wei_121 (u b) := fun y =>
      property_of_edge_closed C (fun x => (C.S x).wei_121 (u a) ≤ (C.S x).wei_121 (u b))
        (fun e e' he hx => valuation_comparison_at_center (C.S e'.1) e'.2
          (pair_comparison_along_edge u hme_100 C a b e e' he
            (ratio_estimate_of_local_bound (C.S e.1) hb (hc e.1) hx e.2))) h0 y
    exact fun x d => ratio_estimate_of_local_bound (C.S x) hb (hc x) (hP x) d
  · right
    have hP : ∀ x, (C.S x).wei_121 (u b) ≤ (C.S x).wei_121 (u a) := fun y =>
      property_of_edge_closed C (fun x => (C.S x).wei_121 (u b) ≤ (C.S x).wei_121 (u a))
        (fun e e' he hx => valuation_comparison_at_center (C.S e'.1) e'.2
          (pair_comparison_along_edge u hme_100 C b a e e' he
            (ratio_comparison_of_local_bound (C.S e.1) hb (hc e.1) hx e.2))) h0 y
    exact fun x d => ratio_comparison_of_local_bound (C.S x) hb (hc x) (hP x) d

theorem deriv_div_pair_sum_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D v)
    (hei_103 : D (v 0 / v 1) = 0) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    D (v i / (v 0 + v 1)) = 0 := by
  have h1 : v 1 ≠ 0 := hme_100.ne 1
  have h_ne_zero_861 : v 0 + v 1 ≠ 0 := hme_100.off 0 1 (by decide)
  have hA : D ((v 0 + v 1) / v 1) = 0 := by
    rw [add_div, div_self h1, map_add, hei_103, Derivation.map_one_eq_zero, add_zero]
  have hA' : D (v 1 / (v 0 + v 1)) = 0 := derivative_reciprocal_ratio_zero D hA
  rcases hi with rfl | rfl
  · have e : v 0 / (v 0 + v 1) = v 0 / v 1 * (v 1 / (v 0 + v 1)) := by field_simp
    rw [e, Derivation.leibniz, hei_103, hA']
    simp
  · exact hA'

theorem pair_sum_mul_log_deriv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D v)
    (hei_103 : D (v 0 / v 1) = 0) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    (v 0 + v 1) * exists_integral_adjoint_separator D (v i / v 3) = -(v 2 * exists_integral_adjoint_separator D (v 2 / v 3)) ∧
      (v 0 + v 1) * exists_integral_adjoint_separator D (v i / v 2) = v 3 * exists_integral_adjoint_separator D (v 2 / v 3) := by
  have eva_108 := hme_100.ne
  have h_ne_zero_861 : v 0 + v 1 ≠ 0 := hme_100.off 0 1 (by decide)
  have h_loc_18471 : v i ≠ 0 := eva_108 i
  have h2 : v 2 ≠ 0 := eva_108 2
  have h3 : v 3 ≠ 0 := eva_108 3
  have hc := deriv_div_pair_sum_eq_zero D v hme_100 hei_103 i hi
  have hsum : v 0 + v 1 = -(v 2 + v 3) := by
    have := hme_100.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hD : ∀ j, v j ≠ 0 → D (v i / v j) = v i / (v 0 + v 1) * D ((v 0 + v 1) / v j) := by
    intro j hj
    have e : v i / v j = v i / (v 0 + v 1) * ((v 0 + v 1) / v j) := by field_simp
    rw [e, Derivation.leibniz, hc, smul_eq_mul, smul_eq_mul]
    ring
  have matrix_geometry_eq : D ((v 0 + v 1) / v 3) = -D (v 2 / v 3) := by
    have e : (v 0 + v 1) / v 3 = -(v 2 / v 3) - 1 := by
      rw [hsum]; field_simp; ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have analytic_norm_bound_eq : D ((v 0 + v 1) / v 2) = (v 3 / v 2) ^ 2 * D (v 2 / v 3) := by
    have e : (v 0 + v 1) / v 2 = -(v 2 / v 3)⁻¹ - 1 := by
      rw [hsum]; field_simp; ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_inv,
      smul_eq_mul, inv_div]
    ring
  unfold exists_integral_adjoint_separator
  constructor
  · rw [hD 3 h3, matrix_geometry_eq]
    field_simp
  · rw [hD 2 h2, analytic_norm_bound_eq]
    field_simp

theorem scaled_seventh_power_bound {s X Y Z O P A N : Γ} (hA : A ≠ 0) (hlo_102 : A * O = Z * P)
    (hs1 : s ≤ 1) (hs : s * X ≤ A) (int_109 : Z ≤ A) :
    s ^ 2 * (X * Y * O ^ 7 / N ^ 2) ≤ Y * Z * P ^ 7 / N ^ 2 := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have h7 : A ^ 7 ≠ 0 := pow_ne_zero 7 hA
  have h_le_866 : A ^ 7 * O ^ 7 = Z ^ 7 * P ^ 7 := by rw [← mul_pow, ← mul_pow, hlo_102]
  have h_loc_19396 : Z ^ 7 = Z ^ 6 * Z := pow_succ Z 6
  have h_le_5614 : A ^ 7 = A * A ^ 6 := pow_succ' A 6
  have e1 : s ^ 2 * (X * Y * O ^ 7) * A ^ 7 = s * (s * X) * Z ^ 6 * (Y * Z * P ^ 7) := by
    calc s ^ 2 * (X * Y * O ^ 7) * A ^ 7 = s ^ 2 * X * Y * (A ^ 7 * O ^ 7) := by ac_rfl
      _ = s ^ 2 * X * Y * (Z ^ 7 * P ^ 7) := by rw [h_le_866]
      _ = s * (s * X) * Z ^ 6 * (Y * Z * P ^ 7) := by rw [h_loc_19396, sq]; ac_rfl
  have hle : s * (s * X) * Z ^ 6 ≤ A ^ 7 := by
    rw [h_le_5614]
    calc s * (s * X) * Z ^ 6 ≤ 1 * A * A ^ 6 :=
          mul_le_mul' (mul_le_mul' hs1 hs) (pow_le_pow_left' int_109 6)
      _ = A * A ^ 6 := by rw [one_mul]
  have H : s ^ 2 * (X * Y * O ^ 7) * A ^ 7 ≤ Y * Z * P ^ 7 * A ^ 7 := by
    rw [e1, mul_comm (Y * Z * P ^ 7)]
    exact mul_le_mul_left hle _
  calc s ^ 2 * (X * Y * O ^ 7) = s ^ 2 * (X * Y * O ^ 7) * A ^ 7 * (A ^ 7)⁻¹ :=
        (mul_inv_cancel_right₀ h7 _).symm
    _ ≤ Y * Z * P ^ 7 * A ^ 7 * (A ^ 7)⁻¹ := mul_le_mul_left H _
    _ = Y * Z * P ^ 7 := mul_inv_cancel_right₀ h7 _

theorem pair_bound_of_small_last (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D v) (w : Valuation F Γ) (hei_103 : D (v 0 / v 1) = 0)
    (h3 : w (v 3) ≤ w (v 0 + v 1)) (i j : Fin 4) (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
    scaled_from_cols_weight_le w v ^ 2 * pp D w v i j ≤ pp D w v 2 3 := by
  have eva_108 := hme_100.ne
  have h_ne_zero_861 : v 0 + v 1 ≠ 0 := hme_100.off 0 1 (by decide)
  have h_lt_62 : w (v 0 + v 1) ≠ 0 := (map_ne_zero w).2 h_ne_zero_861
  have hsum : v 2 = -(v 0 + v 1) - v 3 := by
    have := hme_100.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have h2 : w (v 2) ≤ w (v 0 + v 1) := by
    rw [hsum]
    exact (Valuation.map_sub w _ _).trans (max_le (by rw [Valuation.map_neg]) h3)
  have hnA : ∀ k, w (v k) ≤ n746359 w v := fun k =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ k)
  have h_ne_zero_558 : n746359 w v ≠ 0 := fun h =>
    (map_ne_zero w).2 (eva_108 0) (le_antisymm (h ▸ hnA 0) zero_le)
  have aev_102 : scaled_from_cols_weight_le w v ≤ 1 ∧ scaled_from_cols_weight_le w v * w (v i) ≤ w (v 0 + v 1) := by
    unfold scaled_from_cols_weight_le
    have hm1 : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≤ n746359 w v :=
      (min_le_left _ _).trans (max_le (hnA 0) (hnA 1))
    have h_le_8298 : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≤ w (v 0 + v 1) :=
      (min_le_right _ _).trans (max_le h2 h3)
    constructor
    · rw [div_eq_mul_inv, ← mul_inv_cancel₀ h_ne_zero_558]
      exact mul_le_mul_left hm1 _
    · rw [div_eq_mul_inv, mul_assoc]
      calc _ ≤ min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) *
            (n746359 w v * (n746359 w v)⁻¹) := by
            rw [mul_comm (n746359 w v)⁻¹]
            exact mul_le_mul_right (mul_le_mul_left (hnA i) _) _
        _ ≤ w (v 0 + v 1) := by rw [mul_inv_cancel₀ h_ne_zero_558, mul_one]; exact h_le_8298
  obtain ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mul_106⟩ := pair_sum_mul_log_deriv D v hme_100 hei_103 i hi
  unfold pp
  simp only [map_mul, map_pow]
  rcases hj with rfl | rfl
  · exact scaled_seventh_power_bound h_lt_62 (by rw [← map_mul, ← map_mul, mul_106]) aev_102.1 aev_102.2 h3
  · rw [mul_comm (w (v 2)) (w (v 3))]
    exact scaled_seventh_power_bound h_lt_62 (by rw [← map_mul, ← map_mul, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, Valuation.map_neg])
      aev_102.1 aev_102.2 h2

theorem pair_value_comm_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    w_arith.LevelSeven_1.pp D w v j i = w_arith.LevelSeven_1.pp D w v i j := by
  unfold w_arith.LevelSeven_1.pp
  have h : v j / v i = (v i / v j)⁻¹ := (inv_div _ _).symm
  have hom : w_arith.LevelSeven_1.exists_integral_adjoint_separator D ((v i / v j)⁻¹) = - w_arith.LevelSeven_1.exists_integral_adjoint_separator D (v i / v j) := by
    unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator
    rw [Derivation.leibniz_inv, smul_eq_mul]
    by_cases hg : v i / v j = 0
    · simp [hg]
    · field_simp
  rw [h, hom, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (v j) (v i)]

theorem pair_weight_eq_zero_of_deriv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4)
    (h : D (v i / v j) = 0) : w_arith.LevelSeven_1.pp D w v i j = 0 := by
  unfold w_arith.LevelSeven_1.pp w_arith.LevelSeven_1.exists_integral_adjoint_separator
  simp [h]

theorem pair_bound_of_constant_ratio (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D v) (w : Valuation F Γ) (hei_103 : D (v 0 / v 1) = 0)
    (h_loc_4251 : w (v 3) ≤ w (v 0 + v 1) → ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      scaled_from_cols_weight_le w v ^ 2 * pp D w v i j ≤ pp D w v 2 3)
    (hz : w_arith.LevelSeven_1.o153732 D w v < scaled_from_cols_weight_le w v ^ 2 * w_arith.LevelSeven_1.f670928 D w v) :
    w (v 0 + v 1) < w (v 3) := by
  by_contra h
  push Not at h
  have hnA : ∀ i, w (v i) ≤ n746359 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have aev_102 : scaled_from_cols_weight_le w v ^ 2 ≤ 1 := by
    apply pow_le_one₀ zero_le
    unfold scaled_from_cols_weight_le
    have hpos : 0 < n746359 w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hme_100.ne 0)) (hnA 0)
    rw [div_le_one₀ hpos]
    exact le_trans (min_le_left _ _) (max_le (hnA 0) (hnA 1))
  have h23 : w_arith.LevelSeven_1.pp D w v 2 3 ≤ w_arith.LevelSeven_1.o153732 D w v := le_max_right _ _
  have int_109 : ∀ i j : Fin 4, (i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) →
      w_arith.LevelSeven_1.pp D w v i j = 0 := by
    intro i j hij
    apply pair_weight_eq_zero_of_deriv
    rcases hij with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [div_self (hme_100.ne _)]; exact D.map_one_eq_zero
    · exact hei_103
    · exact derivative_reciprocal_ratio_zero D hei_103
  have hC : ∀ i j : Fin 4, ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) ∨
      ((j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3)) →
      scaled_from_cols_weight_le w v ^ 2 * w_arith.LevelSeven_1.pp D w v i j ≤ w_arith.LevelSeven_1.o153732 D w v := by
    intro i j hij
    rcases hij with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact le_trans (h_loc_4251 h i j hi hj) h23
    · rw [pair_value_comm_4 D w v j i]
      exact le_trans (h_loc_4251 h j i hj hi) h23
  have hT : ∀ i j : Fin 4, (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) →
      scaled_from_cols_weight_le w v ^ 2 * w_arith.LevelSeven_1.pp D w v i j ≤ w_arith.LevelSeven_1.o153732 D w v := by
    intro i j hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_trans (mul_le_of_le_one_left zero_le aev_102) h23
    · rw [pair_value_comm_4 D w v 2 3]
      exact le_trans (mul_le_of_le_one_left zero_le aev_102) h23
  have key : ∀ i j : Fin 4, scaled_from_cols_weight_le w v ^ 2 * w_arith.LevelSeven_1.pp D w v i j ≤ w_arith.LevelSeven_1.o153732 D w v := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
        | (rw [int_109 _ _ (by decide)]; simp)
        | exact hC _ _ (by decide)
        | exact hT _ _ (by decide)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w v c.1 c.2)
  have hle : scaled_from_cols_weight_le w v ^ 2 * w_arith.LevelSeven_1.f670928 D w v ≤ w_arith.LevelSeven_1.o153732 D w v := by
    unfold w_arith.LevelSeven_1.f670928
    rw [hc]
    exact key _ _
  exact absurd hz (not_lt.2 hle)

theorem deriv_div_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : D x = 0) (hy : D y = 0) : D (x / y) = 0 := by
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hx, hy]; simp

theorem constant_ratios_of_perm (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (σ : Perm (Fin 4))
    (h1 : D (u (σ 0) / u (σ 1)) = 0) (h2 : D (u (σ 3) / (u (σ 0) + u (σ 1))) = 0) : False := by
  have eva_108 : ∀ k, u (σ k) ≠ 0 := fun k => hme_100.ne _
  have hoff : u (σ 0) + u (σ 1) ≠ 0 := hme_100.off _ _ (σ.injective.ne (by decide))
  have hn1 : u (σ 1) ≠ 0 := eva_108 1
  have hsum : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have := (Equiv.sum_comp σ u).trans hme_100.eq
    simpa [Fin.sum_univ_four] using this
  have c1 : D (u (σ 1) / u (σ 1)) = 0 := by rw [div_self (eva_108 1)]; exact D.map_one_eq_zero
  have spe_100 : u (σ 3) / u (σ 1) =
      (u (σ 3) / (u (σ 0) + u (σ 1))) * (u (σ 0) / u (σ 1) + 1) := by
    field_simp
  have curve_point_vanishing_of_fiber_hypotheses : D (u (σ 3) / u (σ 1)) = 0 := by
    rw [spe_100, Derivation.leibniz, map_add, h1, h2, D.map_one_eq_zero]; simp
  have e2 : u (σ 2) / u (σ 1) = -(u (σ 0) / u (σ 1) + 1 + u (σ 3) / u (σ 1)) := by
    have h : u (σ 2) = -(u (σ 0) + u (σ 1) + u (σ 3)) := by linear_combination hsum
    rw [h]; field_simp
  have c2 : D (u (σ 2) / u (σ 1)) = 0 := by
    rw [e2, map_neg, map_add, map_add, h1, curve_point_vanishing_of_fiber_hypotheses, D.map_one_eq_zero]; simp
  have call : ∀ m, D (u (σ m) / u (σ 1)) = 0 := by
    intro m; fin_cases m
    exacts [h1, c1, c2, curve_point_vanishing_of_fiber_hypotheses]
  have szp_100 : ∀ k, D (u k / u (σ 1)) = 0 := fun k => by simpa using call (σ.symm k)
  obtain ⟨i, j, hij⟩ := hme_100.mat_109
  apply hij
  rw [← div_div_div_cancel_right₀ (eva_108 1) (u i) (u j)]
  exact deriv_div_eq_zero D (szp_100 i) (szp_100 j)

end level_seven_fiberwise_consequence

theorem level_seven_fiberwise_consequence (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u)
    (hei_109 : ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u) :
    ∃ x, valuation_permutation_condition K (C.S x).wei_121 u σ := by
  by_contra hno
  have h_le_5983 : ∀ x, ¬ valuation_permutation_condition K (C.S x).wei_121 u σ := fun x hx => hno ⟨x, hx⟩
  have intermediate_field_valuation_condition_holds_3 := w_arith.LevelSeven_1.directional_estimate_of_finite_orbit_cover.level_seven_fiberwise_consequence.generic_relations_comp_perm_4 hme_100 σ
  have hT : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) <
        scaled_from_cols_weight_le (C.S x).wei_121 (u ∘ σ) ^ 2 * w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 (u ∘ σ) ∧
      (¬ SquareCornerBounds D (C.S x).wei_121 (u ∘ σ) → scaled_from_cols_weight_le (C.S x).wei_121 (u ∘ σ) < 1) := fun x => by
    obtain ⟨q0, hq, hl⟩ := hei_109 x
    exact w_arith.LevelSeven_1.directional_estimate_of_finite_orbit_cover.level_seven_fiberwise_consequence.dyadic_generic_estimate hG K F D u hme_100 (C.S x).wei_121
      (C.S x).δ0 q0 (by simpa using (C.S x).small) (C.S x).mul_vec_projection hq hl σ (hz x)
  have hc : ∀ x, (C.S x).wei_121 (u (σ 0)) = (C.S x).wei_121 (u (σ 1)) →
      ∃ c : K, (C.S x).wei_121 (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := fun x he => by
    by_cases htop : (C.S x).wei_121 (u (σ 0)) = n746359 (C.S x).wei_121 u
    · exact w_arith.LevelSeven_1.directional_estimate_of_finite_orbit_cover.level_seven_fiberwise_consequence.dominant_pair_estimate K F D (u ∘ σ) intermediate_field_valuation_condition_holds_3 (C.S x).wei_121
        (hT x).2 (by rw [valuation_norm_comp_perm]; exact htop) (by rw [valuation_norm_comp_perm]; exact he ▸ htop)
    · by_contra eva_108
      push_neg at eva_108
      refine h_le_5983 x ⟨he, lt_of_le_of_ne ?_ htop, fun c hc' => absurd hc' (not_lt.2 (eva_108 c))⟩
      exact Finset.le_sup (f := fun i => (C.S x).wei_121 (u i)) (Finset.mem_univ _)
  have hsub : ∀ i j : Fin 4, (∀ x d, (C.S x).w d (u i) ≤ (C.S x).w d (u j)) → D (u j / u i) = 0 :=
    fun i j h => by
      by_contra hD
      obtain ⟨x, d, hlt⟩ := C.full _ (hB (.inl ⟨j, rfl⟩)) _ (hB (.inl ⟨i, rfl⟩)) hD
      exact absurd (h x d) (not_le.2 hlt)
  have hei_103 : D (u (σ 0) / u (σ 1)) = 0 := by
    rcases w_arith.LevelSeven_1.directional_estimate_of_finite_orbit_cover.level_seven_fiberwise_consequence.pair_comparison_on_family K F D u hme_100 B C (σ 0) (σ 1) hc
      with h | h
    · exact w_arith.LevelSeven_1.directional_estimate_of_finite_orbit_cover.level_seven_fiberwise_consequence.derivative_reciprocal_ratio_zero D (hsub _ _ h)
    · exact hsub _ _ h
  have hlt : ∀ x, (C.S x).wei_121 (u (σ 0) + u (σ 1)) < (C.S x).wei_121 (u (σ 3)) := fun x =>
    w_arith.LevelSeven_1.directional_estimate_of_finite_orbit_cover.level_seven_fiberwise_consequence.pair_bound_of_constant_ratio K F D (u ∘ σ) intermediate_field_valuation_condition_holds_3 (C.S x).wei_121 hei_103
      (fun h3 i j hi hj =>
        w_arith.LevelSeven_1.directional_estimate_of_finite_orbit_cover.level_seven_fiberwise_consequence.pair_bound_of_small_last K F D (u ∘ σ) intermediate_field_valuation_condition_holds_3 (C.S x).wei_121 hei_103
          h3 i j hi hj) (hT x).1
  have h3 : D (u (σ 3) / (u (σ 0) + u (σ 1))) = 0 := by
    by_contra hD
    obtain ⟨x, d, hl⟩ := C.full _ (hB (.inl ⟨σ 3, rfl⟩)) _ (hB (.inr ⟨σ 0, σ 1, rfl⟩)) hD
    exact lt_asymm hl (w_arith.LevelSeven_1.directional_estimate_of_finite_orbit_cover.level_seven_fiberwise_consequence.directional_strict_mono_1 (C.S x) d (hlt x))
  exact w_arith.LevelSeven_1.directional_estimate_of_finite_orbit_cover.level_seven_fiberwise_consequence.constant_ratios_of_perm K F D u hme_100 σ hei_103 h3

theorem permuted_coordinates_maximal {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (hx : valuation_permutation_condition K w u σ) :
    w (u (σ 2)) = n746359 w u ∧ w (u (σ 3)) = n746359 w u ∧ w (u (σ 0) + u (σ 1)) = w (u (σ 0)) := by
  obtain ⟨hei_103, h_lt_1285, hnc⟩ := hx
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := hme_100.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hN : n746359 w u = w (u j) := hj
  have h_lt_321 : w (u (σ 1)) < n746359 w u := hei_103 ▸ h_lt_1285
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have h_lt_846 : ¬ (w (u (σ 2)) < n746359 w u ∧ w (u (σ 3)) < n746359 w u) := by
    rintro ⟨h2, h3⟩
    have szp_100 : ∀ i, w (u (σ i)) < n746359 w u := by
      intro i; fin_cases i
      · exact h_lt_1285
      · exact h_lt_321
      · exact h2
      · exact h3
    have := szp_100 (σ.symm j)
    rw [Equiv.apply_symm_apply, ← hN] at this
    exact lt_irrefl _ this
  have h2 : w (u (σ 2)) = n746359 w u := by
    refine le_antisymm (hle _) (not_lt.1 fun h2 => h_lt_846 ⟨h2, ?_⟩)
    have e : u (σ 3) = -(u (σ 0) + u (σ 1) + u (σ 2)) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ h_lt_1285 h_lt_321) h2
  have h3 : w (u (σ 3)) = n746359 w u := by
    refine le_antisymm (hle _) (not_lt.1 fun h3 => h_lt_846 ⟨?_, h3⟩)
    have e : u (σ 2) = -(u (σ 0) + u (σ 1) + u (σ 3)) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ h_lt_1285 h_lt_321) h3
  have hne1 : u (σ 1) ≠ 0 := hme_100.ne (σ 1)
  refine ⟨h2, h3, le_antisymm ?_ (not_lt.1 fun hlt => hnc (-1) ?_)⟩
  · exact (Valuation.map_add _ _ _).trans (max_le le_rfl hei_103.ge)
  · have e : u (σ 0) / u (σ 1) - algebraMap K F (-1) = (u (σ 0) + u (σ 1)) / u (σ 1) := by
      rw [map_neg (algebraMap K F), map_one (algebraMap K F)]; field_simp; ring
    rw [e, map_div₀, ← hei_103]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hme_100.ne (σ 0))))).2 hlt

theorem permuted_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (hx : valuation_permutation_condition K w u σ) (mem_level_three_of_related : K)
    (hka : w ((u (σ 0) + u (σ 1)) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - 1) < 1) :
    w (u (σ 0) / (algebraMap K F mem_level_three_of_related * u (σ 3))) = 1 ∧
      ∀ a : K, ¬ w (u (σ 0) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - algebraMap K F a) < 1 := by
  obtain ⟨h2, h3, hbe⟩ := permuted_coordinates_maximal D u hme_100 w σ hx
  obtain ⟨hei_103, h_lt_1285, hnc⟩ := hx
  have hu0 : u (σ 0) ≠ 0 := hme_100.ne (σ 0)
  have hu1 : u (σ 1) ≠ 0 := hme_100.ne (σ 1)
  have hw0 : w (u (σ 0)) ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have h_loc_7519 : u (σ 0) + u (σ 1) ≠ 0 := hme_100.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  have h_le_3732 : w ((u (σ 0) + u (σ 1)) / (algebraMap K F mem_level_three_of_related * u (σ 3))) = 1 := by
    have := Valuation.map_one_add_of_lt w hka
    rwa [add_sub_cancel] at this
  have hc0 : algebraMap K F mem_level_three_of_related * u (σ 3) ≠ 0 := by
    intro h0; rw [h0, div_zero, Valuation.map_zero] at h_le_3732; exact zero_ne_one h_le_3732
  have hwc : w (u (σ 0) + u (σ 1)) = w (algebraMap K F mem_level_three_of_related * u (σ 3)) := by
    rw [map_div₀] at h_le_3732; exact (div_eq_one_iff_eq ((Valuation.ne_zero_iff w).2 hc0)).1 h_le_3732
  refine ⟨by rw [map_div₀, ← hwc, hbe, div_self hw0], fun a ha => ?_⟩
  obtain ⟨r, h_arg_1849⟩ : ∃ r, r = u (σ 0) / (u (σ 0) + u (σ 1)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = algebraMap K F a := ⟨_, rfl⟩
  rw [← hA] at ha
  have hr : w r = 1 := by rw [h_arg_1849, map_div₀, hbe, div_self hw0]
  have hg : u (σ 0) / (algebraMap K F mem_level_three_of_related * u (σ 3)) =
      r * ((u (σ 0) + u (σ 1)) / (algebraMap K F mem_level_three_of_related * u (σ 3))) := by
    rw [h_arg_1849]; field_simp
  have hra : w (r - A) < 1 := by
    have e : r - A = (u (σ 0) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - A) +
        -(r * ((u (σ 0) + u (σ 1)) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - 1)) := by rw [hg]; ring
    rw [e]
    refine Valuation.map_add_lt _ ha ?_
    rw [Valuation.map_neg, Valuation.map_mul, hr, one_mul]
    exact hka
  have hr1 : w (1 - r) = 1 := by
    have e : 1 - r = u (σ 1) / (u (σ 0) + u (σ 1)) := by rw [h_arg_1849]; field_simp; ring
    rw [e, map_div₀, ← hei_103, hbe, div_self hw0]
  have h_lt_62 : w A = 1 := by
    have hsub : w (A - r) < w r := by rw [hr, ← neg_sub, Valuation.map_neg]; exact hra
    rw [Valuation.map_eq_of_sub_lt w hsub, hr]
  have h_le_5147 : w (1 - A) = 1 := by
    refine le_antisymm ((Valuation.map_sub _ _ _).trans (by rw [Valuation.map_one, h_lt_62,
      max_self])) (not_lt.1 fun hlt => ?_)
    have e : 1 - r = (1 - A) - (r - A) := by ring
    have : w (1 - r) < 1 := by
      rw [e, sub_eq_add_neg]
      exact Valuation.map_add_lt _ hlt (by rw [Valuation.map_neg]; exact hra)
    rw [hr1] at this; exact lt_irrefl _ this
  have hA1 : 1 - A ≠ 0 := fun h => by rw [h, Valuation.map_zero] at h_le_5147; exact zero_ne_one h_le_5147
  have h_le_6257 : 1 - r ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hr1; exact zero_ne_one hr1
  apply hnc (a / (1 - a))
  have e : u (σ 0) / u (σ 1) - algebraMap K F (a / (1 - a)) = (r - A) / ((1 - r) * (1 - A)) := by
    have valuation_aeval_eq_one_map : u (σ 0) / u (σ 1) = r / (1 - r) := by
      rw [div_eq_div_iff hu1 h_le_6257, h_arg_1849]; field_simp; ring
    rw [map_div₀, map_sub, map_one (algebraMap K F), ← hA, valuation_aeval_eq_one_map]
    field_simp
    ring
  rw [e, map_div₀, Valuation.map_mul, hr1, h_le_5147, mul_one, div_one]
  exact hra

namespace level_seven_fiberwise_relation

theorem weight_le_of_valuation_le {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ eta_100 a < eta_100 b ∨ (eta_100 a = eta_100 b ∧ sum_109 b ≤ sum_109 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem eq_of_coordinates_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : eta_100 a = eta_100 b) (h' : sum_109 a = sum_109 b) : a = b :=
  le_antisymm ((weight_le_of_valuation_le ha hb).2 (.inr ⟨h, h'.ge⟩)) ((weight_le_of_valuation_le hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem lt_iff_lex_of_ne_zero {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ eta_100 a < eta_100 b ∨ (eta_100 a = eta_100 b ∧ sum_109 b < sum_109 a) := by
  rw [← not_le, weight_le_of_valuation_le hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (eta_100 a) (eta_100 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem val_131 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, eta_100, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl

theorem mul_103 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, sum_109, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  exact neg_add _ _

theorem multiplier_one : eta_100 1 = 0 := by have := val_131 one_ne_zero one_ne_zero; simp at this; exact this
theorem order_one_of_is_big_o : sum_109 1 = 0 := by have := mul_103 one_ne_zero one_ne_zero; simp at this; exact this

theorem mem_generated_set_of_mem_list {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) :
    a ∈ bounded_multi_indices N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem quotient_mem_bounded_indices {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L)
    (hb : b ∈ L) (h0 : b ≠ 0) : a / b ∈ bounded_multi_indices N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem coordinate_mem_relation_space {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (u : Fin 4 → F) (i : Fin 4) : u i ∈ exists_finite_bihomogeneous_relations D δ u := by
  unfold exists_finite_bihomogeneous_relations
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem coordinate_ratio_mem_locus {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) (δ q : F → F) : u i / u j ∈ valuation_locus D δ q u := by
  unfold valuation_locus
  exact quotient_mem_bounded_indices (by norm_num) (List.mem_append_left _ (coordinate_mem_relation_space D δ u i))
    (List.mem_append_left _ (coordinate_mem_relation_space D δ u j)) (hu j)

theorem dir_102 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {p : ℕ}
    (S : DirectionalValuationData p K F D) (d : S.Dir) {g h : F} (H : S.wei_121 g < S.wei_121 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [lt_iff_lex_of_ne_zero (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]; exact lt_irrefl _)

theorem exists_uniform_bound_of_induction {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T) (g : F) (hg : ∀ δ q, g ∈ T δ q)
    (k : ℤ) (P : (Σ x, (C.S x).Dir) → Prop)
    (keep : ∀ e e', C.Edge e e' → C.height e'.1 < C.height e.1 → P e → ∀ d, P ⟨e'.1, d⟩)
    (level_seven_fiber_relations : ∀ e, P e → (∃ e', C.Edge e e') ∨ k ∣ sum_109 ((C.S e.1).w e.2 g)) (x : C.V) :
    ∀ d, d ∉ C.eventually_common_zero_condition x → P ⟨x, d⟩ → k ∣ sum_109 ((C.S x).w d g) := by
  induction' hn : C.height x using Nat.strong_induction_on with n ih generalizing x
  intro d hd hp
  refine (level_seven_fiber_relations _ hp).elim (fun ⟨⟨y, d'⟩, he⟩ => ?_) id
  obtain ⟨ex, lt⟩ := (C.side _ _ he).resolve_left hd
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ he
  have o : sum_109 ((C.S y).w d' g) = -sum_109 ((C.S x).w d g) := (t g (hg _ _)).1
  have fin : (Function.support fun a => sum_109 ((C.S y).w a g)).Finite := (C.S y).fin g
  have sum := (C.S y).sum g
  rw [finsum_eq_sum_of_support_subset _ (s := insert d' (fin.toFinset.erase d')) (fun a ha => by
    by_cases c : a = d' <;> simp_all), Finset.sum_insert (by simp), o, neg_add_eq_zero] at sum
  rw [sum]
  refine Finset.dvd_sum fun a ha => ih _ (hn ▸ lt) y rfl a ?_ (keep _ _ he lt hp a)
  rw [show C.eventually_common_zero_condition y = {d'} from ex]
  exact (Finset.mem_erase.1 ha).1

theorem ratio_sub_one_lt_one {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (h : F) (h0 : h ≠ 0) (hd : ∀ d, sum_109 (S.w d h) = 0) :
    ∃ mem_level_three_of_related : K, S.wei_121 (h / algebraMap K F mem_level_three_of_related - 1) < 1 := by
  obtain ⟨c, hc⟩ := S.scale h
  have hc0 : algebraMap K F c ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hc; exact h0 ((Valuation.zero_iff _).1 hc)
  have hw : S.wei_121 (h / algebraMap K F c) = 1 := by
    rw [map_div₀, hc, div_self ((Valuation.ne_zero_iff _).2 hc0)]
  have hle : ∀ d, S.w d (h / algebraMap K F c) ≤ 1 := by
    intro d
    have hn : S.w d (h / algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero h0 hc0)
    have hn1 : S.w d (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
    have finite_criterion_of_specialization : sum_109 (S.w d (h / algebraMap K F c)) = 0 := by
      have := hd d
      rw [show h = h / algebraMap K F c * algebraMap K F c from (div_mul_cancel₀ _ hc0).symm,
        Valuation.map_mul, mul_103 hn hn1, S.const] at this
      simpa using this
    have hlg : eta_100 (S.w d (h / algebraMap K F c)) = 0 := by rw [S.size, hw, multiplier_one]
    exact le_of_eq (eq_of_coordinates_eq hn one_ne_zero (by rw [hlg, multiplier_one]) (by rw [finite_criterion_of_specialization, order_one_of_is_big_o]))
  obtain ⟨c', hc'⟩ := S.regular _ hle
  have hw' : S.wei_121 (algebraMap K F c') = 1 := by
    have := Valuation.map_eq_of_sub_lt S.wei_121 (show S.wei_121 (algebraMap K F c' - h / algebraMap K F c) <
      S.wei_121 (h / algebraMap K F c) by rw [hw, ← Valuation.map_neg, neg_sub]; exact hc')
    rw [this, hw]
  have h_ne_zero_1184 : algebraMap K F c' ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hw'; exact zero_ne_one hw'
  refine ⟨c * c', ?_⟩
  have e : h / algebraMap K F (c * c') - 1 =
      (h / algebraMap K F c - algebraMap K F c') / algebraMap K F c' := by
    rw [map_mul]; field_simp
  rw [e, map_div₀, hw', div_one]; exact hc'

def rooted_direction_relation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T) (x : C.V) (d : (C.S x).Dir) :
    (Σ y, (C.S y).Dir) → Prop :=
  Relation.ReflTransGen (fun e f => ∃ e', C.Edge e e' ∧ C.height e'.1 < C.height e.1 ∧ f.1 = e'.1) ⟨x, d⟩

theorem generic_relations_reindex_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : w_arith.LevelSeven_1.Com_101 D u) (π : Perm (Fin 4)) :
    w_arith.LevelSeven_1.Com_101 D (u ∘ π) where
  eq := (Equiv.sum_comp π u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (π.injective.ne h)
  mat_109 := have ⟨i, j, h⟩ := s.mat_109; ⟨π.symm i, π.symm j, by simpa using h⟩

theorem height_reindex_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    w_arith.LevelSeven_1.f670928 D w (u ∘ π) = w_arith.LevelSeven_1.f670928 D w u := by
  unfold w_arith.LevelSeven_1.f670928
  simp only [pp_comp_perm_2]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (π c.1) (π c.2))
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa using h


theorem rooted_locus_comparison (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (B : Set F) (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u)
    (hei_109 : ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuation_permutation_condition K (C.S x).wei_121 u σ) (d : (C.S x).Dir) :
    sum_109 ((C.S x).w d (exists_integral_adjoint_separator D (u (σ 1) / u (σ 3)) ^ 7 * ((u (σ 0) + u (σ 1)) / u (σ 3)) ^ 2)) = 0 := by
  have hS : valuation_extension_hypothesis := hG.1.2.1
  have int_109 : box_parametrization_vanishing_condition := hG.2.2.2.2.1
  obtain ⟨q0, eq_zero_of_rat_mul_integral, hl⟩ := hei_109 x
  obtain ⟨t, hb, -⟩ := C.empty_set_condition x
  have h_loc_15124 := (hS K F D u hme_100 (C.S x).wei_121 (C.S x).δ0 q0 (C.S x).small (C.S x).mul_vec_projection eq_zero_of_rat_mul_integral).2.1
  have exists_norm_reduction : ∀ d', (C.S x).w d' 2 < 1 := fun d' => by
    have := dir_102 (C.S x) d' (show (C.S x).wei_121 2 < (C.S x).wei_121 1 by simpa using (C.S x).small)
    simpa using this
  have h_le_2504 : wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 (u ∘ σ) := by
    intro π E hE
    rw [h_loc_15124 σ]
    exact hl (σ * π) E hE
  have hnn : w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 (u ∘ σ) := by
    rw [height_reindex_2]; exact hz x
  have h_loc_8418 : Flat (u ∘ σ) (C.S x) := by
    intro d'
    have h1 := (hT.2 x).1 d'
    unfold finsum_over_fiber_eq_base_add_ite at h1 ⊢
    rw [(hS K F D u hme_100 ((C.S x).w d') ((C.S x).δ d') (C.q x d') (exists_norm_reduction d') ((C.S x).ap d')
      (C.frob x d')).2.1 σ]
    exact h1
  have H := int_109 K F D (u ∘ σ) (generic_relations_reindex_2 hme_100 σ) (C.S x) q0 (C.q x) ⟨t, hb⟩ eq_zero_of_rat_mul_integral
    (C.frob x) h_le_2504 hnn
  exact H.2 h_loc_8418 hx.1 (by rw [valuation_norm_comp_perm]; exact hx.2.1) hx.2.2 d

namespace level_seven_fiberwise_comparison

theorem eq_zero_of_finsum_nonpos {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i)
    (hs : ∑ᶠ i, f i ≤ 0) (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

theorem property_propagates_along_edges {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem edge_monotone_transfer {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T)
    (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (eta_100 (val ⟨x, d⟩)) →
      (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ eta_100 (val ⟨x, d'⟩) = eta_100 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ sum_109 (val ⟨x, d'⟩)) → ∀ d', sum_109 (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      eta_100 (val e') = eta_100 (val e) - l * sum_109 (val e))
    (h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ sum_109 (val e)) {e0} (n0 : val e0 ≠ 0) (exi_122 : b (eta_100 (val e0))) :
    ∃ Y, Y ≠ 0 ∧ sum_109 Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A : Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (eta_100 (val ⟨x, d⟩))}
  let m : C.V → ℝ := fun x => if h : x ∈ A then eta_100 (val ⟨x, h.choose⟩) else 0
  have hm : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (eta_100 (val ⟨x, d⟩)) → m x = eta_100 (val ⟨x, d⟩) := fun x d n c => by
    have h : x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, evr_100⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, exi_122⟩
  rw [hm x0 d0 n1 evr_100] at hx
  set M := eta_100 (val ⟨x0, d0⟩)
  have top : ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ eta_100 (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ eta_100 (val ⟨x, d⟩) = M ∧ sum_109 (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ evr_100)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have : (sum_109 (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < eta_100 (val e') := by rw [el, (p d').2, c]; nlinarith
      have map_polynomial_family_comp := hb _ _ evr_100 lt.le
      exact absurd (hm e'.1 e'.2 n' map_polynomial_family_comp ▸ hx e'.1 ⟨e'.2, n', map_polynomial_family_comp⟩) (not_le.2 lt)
    · exact h
  have all := property_propagates_along_edges C (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ eta_100 (val ⟨x, d⟩) = M) (fun e e' he h => by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show sum_109 (val e) = 0 from o, show eta_100 (val e) = M from c]; simp⟩)
    ⟨d0, n1, rfl⟩
  have zero_dependent_over_transport := (top _ (all x0) d0).2.2
  exact ⟨_, n1, zero_dependent_over_transport, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; eq_of_coordinates_eq n n1 c (o.trans zero_dependent_over_transport.symm)⟩

theorem adapted_family_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T) {u : Fin 4 → F} (s : w_arith.LevelSeven_1.Com_101 D u)
    (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B) (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.mat_109
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  property_propagates_along_edges C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem order_inv_eq_neg_1 {a : Γ} (ha : a ≠ 0) : eta_100 a⁻¹ = -eta_100 a := by
  have h := val_131 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, multiplier_one] at h; linarith

theorem order_inv_of_ne_zero {a : Γ} (ha : a ≠ 0) : sum_109 a⁻¹ = -sum_109 a := by
  have h := mul_103 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, order_one_of_is_big_o] at h; omega

theorem log_value_pow_2 {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero => simp [multiplier_one]
  | succ n ih => rw [pow_succ, val_131 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem neg_lex_second_pow_of_ne_zero {a : Γ} (ha : a ≠ 0) (n : ℕ) : sum_109 (a ^ n) = n * sum_109 a := by
  induction n with
  | zero => simp [order_one_of_is_big_o]
  | succ n ih => rw [pow_succ, mul_103 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem block_ratio_ne_zero_1 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0) :
    scaled_from_cols_weight_le w a ≠ 0 := by
  have h : ∀ k, w (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (ha k)
  have hA : n746359 w a ≠ 0 := by
    intro h0; apply h 0; apply le_antisymm _ zero_le'
    rw [← h0]; exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)
  unfold scaled_from_cols_weight_le
  refine div_ne_zero ?_ hA
  rcases min_choice (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with e | e <;> rw [e]
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 0)) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 2)) (le_max_left _ _))

theorem log_deriv_ratio_mem_locus {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (i j : Fin 4) (δ q : F → F) : exists_integral_adjoint_separator D (u i / u j) ∈ valuation_locus D δ q u := by
  unfold valuation_locus
  refine mem_generated_set_of_mem_list (by norm_num) (List.mem_append_left _ ?_)
  unfold w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

def ValuationOperatorBounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (a : Fin 4 → F) (i j : Fin 4) : Prop :=
  (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧ w (a 0) ≤ w (a i) ∧ w (a 1) ≤ w (a i) ∧ w (a 2) ≤ w (a j) ∧
    w (a 3) ≤ w (a j) ∧
    ∀ k l : Fin 4, w (a k * a l * exists_integral_adjoint_separator D (a k / a l) ^ 7) ≤ w (a i * a j * exists_integral_adjoint_separator D (a i / a j) ^ 7)

theorem height_eq_scaled_mul {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0) (i j : Fin 4) (h : ValuationOperatorBounds D w a i j) :
    w_arith.LevelSeven_1.f670928 D w a = scaled_from_cols_weight_le w a * w (exists_integral_adjoint_separator D (a i / a j)) ^ 7 := by
  obtain ⟨hi, hj, h0, h1, h2, h3, hc⟩ := h
  have hx : w (a i) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha i)
  have hei_103 : max (w (a 0)) (w (a 1)) = w (a i) := by
    refine le_antisymm (max_le h0 h1) ?_
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h23 : max (w (a 2)) (w (a 3)) = w (a j) := by
    refine le_antisymm (max_le h2 h3) ?_
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hA : n746359 w a = max (w (a i)) (w (a j)) := by
    unfold n746359
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (max_le ?_ ?_)
    · fin_cases k
      · exact le_trans h0 (le_max_left _ _)
      · exact le_trans h1 (le_max_left _ _)
      · exact le_trans h2 (le_max_right _ _)
      · exact le_trans h3 (le_max_right _ _)
    · exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
    · exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j)
  have hm : max (w (a i)) (w (a j)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) (le_max_left _ _))
  have hep : w_arith.LevelSeven_1.f670928 D w a = pp D w a i j := by
    unfold w_arith.LevelSeven_1.f670928
    refine le_antisymm (Finset.sup_le fun c _ => ?_)
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2) (Finset.mem_univ (i, j)))
    unfold pp
    simpa only [div_eq_mul_inv] using mul_le_mul_left (hc c.1 c.2) (n746359 w a ^ 2)⁻¹
  rw [hep]
  unfold pp scaled_from_cols_weight_le
  rw [hei_103, h23, hA, map_mul, map_mul, map_pow, ← min_mul_max (w (a i)) (w (a j)), eq_comm,
    div_mul_eq_mul_div, div_eq_div_iff hm (pow_ne_zero 2 hm), pow_two]
  ac_rfl

def bounded_field_combinations {F : Type} [Field F] (N : ℕ) (L : List F) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ t, |e t| ≤ N) ∧ (∀ t, e t ≠ 0 → L.get t ≠ 0) ∧
    g = ∏ t, L.get t ^ e t}

theorem generator_mem_bounded {F : Type} [Field F] {L : List F} {a : F} (ha : a ∈ L)
    (h0 : a ≠ 0) : a ∈ bounded_field_combinations 1 L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, fun t ht => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp
  · dsimp only at ht; split_ifs at ht with h
    · rw [h]; exact h0
    · exact absurd rfl ht
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem mul_mem_add_budget {F : Type} [Field F] {L : List F} {N M : ℕ} {g h : F}
    (hg : g ∈ bounded_field_combinations N L) (hh : h ∈ bounded_field_combinations M L) :
    g * h ∈ bounded_field_combinations (N + M) L := by
  obtain ⟨e, he, lie_weight_generator, rfl⟩ := hg
  obtain ⟨f, hf, finite_place_sum_of_projective_image, rfl⟩ := hh
  refine ⟨fun t => e t + f t, fun t => ?_, fun t ht => ?_, ?_⟩
  · have h1 := abs_le.1 (he t); have h2 := abs_le.1 (hf t)
    rw [abs_le]; push_cast; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · by_cases h : e t = 0
    · exact finite_place_sum_of_projective_image t (by simpa [h] using ht)
    · exact lie_weight_generator t h
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ha : L.get t = 0
    · have h1 : e t = 0 := by by_contra h; exact lie_weight_generator t h ha
      have h2 : f t = 0 := by by_contra h; exact finite_place_sum_of_projective_image t h ha
      simp [h1, h2]
    · exact (zpow_add₀ ha _ _).symm

theorem bounded_list_inv {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ bounded_field_combinations N L) : g⁻¹ ∈ bounded_field_combinations N L := by
  obtain ⟨e, he, lie_weight_generator, rfl⟩ := hg
  refine ⟨fun t => -e t, fun t => by simpa [abs_neg] using he t,
    fun t ht => lie_weight_generator t (by simpa using ht), ?_⟩
  simp [zpow_neg, Finset.prod_inv_distrib]

theorem pow_mem_scaled_filtration {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ bounded_field_combinations N L) (n : ℕ) :
    g ^ n ∈ bounded_field_combinations (n * N) L := by
  induction n with
  | zero => exact ⟨0, fun t => by simp, fun t ht => absurd rfl ht, by simp⟩
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_add_budget ih hg

theorem bounded_list_mem_indices {F : Type} [Field F] {L : List F} {N M : ℕ} {g : F}
    (hg : g ∈ bounded_field_combinations N L) (hNM : N ≤ M) : g ∈ bounded_multi_indices M L := by
  obtain ⟨e, he, -, rfl⟩ := hg
  exact ⟨e, fun t => (he t).trans (by exact_mod_cast hNM), rfl⟩

theorem log_deriv_cross_mul {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) (δ q : F → F) (i j k l : Fin 4)
    (hij : exists_integral_adjoint_separator D (u i / u j) ≠ 0) (exists_compatible_local_transform : exists_integral_adjoint_separator D (u k / u l) ≠ 0) :
    u k * u l * exists_integral_adjoint_separator D (u k / u l) ^ 7 / (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7) ∈ valuation_locus D δ q u := by
  unfold valuation_locus
  have mu : ∀ m, u m ∈ w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
        (fun σ => valuation_parameters D δ q (u ∘ σ)) :=
    fun m => List.mem_append_left _ (coordinate_mem_relation_space D δ u m)
  have local_congruence_of_intertwining : ∀ m n, exists_integral_adjoint_separator D (u m / u n) ∈ w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
        (fun σ => valuation_parameters D δ q (u ∘ σ)) := by
    intro m n
    refine List.mem_append_left _ ?_
    unfold w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨m, List.mem_finRange m, ?_⟩))
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨n, rfl⟩))
  rw [div_eq_mul_inv]
  refine bounded_list_mem_indices (mul_mem_add_budget
    (mul_mem_add_budget (mul_mem_add_budget
      (generator_mem_bounded (mu k) (hu k)) (generator_mem_bounded (mu l) (hu l)))
      (pow_mem_scaled_filtration (generator_mem_bounded (local_congruence_of_intertwining k l) exists_compatible_local_transform) 7))
    (bounded_list_inv (mul_mem_add_budget
      (mul_mem_add_budget (generator_mem_bounded (mu i) (hu i))
        (generator_mem_bounded (mu j) (hu j)))
      (pow_mem_scaled_filtration (generator_mem_bounded (local_congruence_of_intertwining i j) hij) 7)))) (by norm_num)

theorem valuation_le_iff_of_div {F : Type} [Field F] (w w' : Valuation F Γ) {a b : F}
    (hb : b ≠ 0) (h : w (a / b) ≤ 1 ↔ w' (a / b) ≤ 1) : w a ≤ w b ↔ w' a ≤ w' b := by
  have key : ∀ x y : Γ, y ≠ 0 → (x ≤ y ↔ x / y ≤ 1) := by
    intro x y hy
    constructor
    · intro hxy
      calc x / y = x * y⁻¹ := div_eq_mul_inv _ _
        _ ≤ y * y⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hy
    · intro hxy
      calc x = x / y * y := (div_mul_cancel₀ x hy).symm
        _ ≤ 1 * y := by gcongr
        _ = y := one_mul y
  rw [key _ _ ((Valuation.ne_zero_iff _).2 hb), key _ _ ((Valuation.ne_zero_iff _).2 hb),
    ← map_div₀, ← map_div₀]
  exact h

theorem edge_perm_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) {B : Set F} (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u)
    (σ : Perm (Fin 4)) {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') (i j : Fin 4)
    (h : ValuationOperatorBounds D ((C.S e.1).w e.2) (u ∘ σ) i j) (hom : exists_integral_adjoint_separator D (u (σ i) / u (σ j)) ≠ 0) :
    ValuationOperatorBounds D ((C.S e'.1).w e'.2) (u ∘ σ) i j := by
  obtain ⟨hi, hj, h0, h1, h2, h3, szp_100⟩ := h
  obtain ⟨-, -, len, -, hT⟩ := C.edge e e' he
  have tr : ∀ a b : F, b ≠ 0 → a / b ∈ valuation_locus D ((C.S e.1).δ e.2) (C.q e.1 e.2) u →
      ((C.S e.1).w e.2 a ≤ (C.S e.1).w e.2 b ↔ (C.S e'.1).w e'.2 a ≤ (C.S e'.1).w e'.2 b) :=
    fun a b hb hr => valuation_le_iff_of_div _ _ hb (hT _ hr).2.2
  have bound_of_valuation_tests : ∀ m n : Fin 4, (C.S e.1).w e.2 (u (σ m)) ≤ (C.S e.1).w e.2 (u (σ n)) →
      (C.S e'.1).w e'.2 (u (σ m)) ≤ (C.S e'.1).w e'.2 (u (σ n)) :=
    fun m n => (tr _ _ (hu _) (coordinate_ratio_mem_locus D u hu _ _ _ _)).1
  refine ⟨hi, hj, bound_of_valuation_tests _ _ h0, bound_of_valuation_tests _ _ h1, bound_of_valuation_tests _ _ h2, bound_of_valuation_tests _ _ h3, fun k l => ?_⟩
  show (C.S e'.1).w e'.2 (u (σ k) * u (σ l) * exists_integral_adjoint_separator D (u (σ k) / u (σ l)) ^ 7) ≤
    (C.S e'.1).w e'.2 (u (σ i) * u (σ j) * exists_integral_adjoint_separator D (u (σ i) / u (σ j)) ^ 7)
  by_cases exists_compatible_local_transform : exists_integral_adjoint_separator D (u (σ k) / u (σ l)) = 0
  · rw [exists_compatible_local_transform]; simp
  have hb : u (σ i) * u (σ j) * exists_integral_adjoint_separator D (u (σ i) / u (σ j)) ^ 7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hu _) (hu _)) (pow_ne_zero _ hom)
  exact (tr _ _ hb (log_deriv_cross_mul D u hu _ _ _ _ _ _ hom exists_compatible_local_transform)).1 (szp_100 k l)

theorem log_deriv_div_17 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem lt_of_scaled_seventh_power_lt {x y z t T c : Γ} (h : x * y * t ^ 7 < c * (x * z * T ^ 7))
    (hc : c * z ≤ y) : t < T := by
  have h1 : c * (x * z * T ^ 7) ≤ x * y * T ^ 7 := by
    calc c * (x * z * T ^ 7) = x * (c * z) * T ^ 7 := by ac_rfl
      _ ≤ x * y * T ^ 7 := mul_le_mul_left (mul_le_mul_right hc x) _
  have h3 : t ^ 7 < T ^ 7 := by
    by_contra hh
    exact absurd (lt_of_lt_of_le h h1) (not_lt.2 (mul_le_mul_right (not_lt.1 hh) _))
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h3

theorem lt_of_scaled_seventh_pow {s s' q T t : Γ} (hs : s < s') (hq : q ≠ 0) (hT : T ≠ 0)
    (h : s' * q * t ^ 7 ≤ s * q * T ^ 7) : t < T := by
  by_contra hh
  have hpos : 0 < q * T ^ 7 := zero_lt_iff.2 (mul_ne_zero hq (pow_ne_zero _ hT))
  have h1 : s * q * T ^ 7 < s' * q * T ^ 7 := by
    have := mul_lt_mul_of_pos_right hs hpos
    simpa only [mul_assoc] using this
  have h2 : s' * q * T ^ 7 ≤ s' * q * t ^ 7 :=
    mul_le_mul_right (pow_le_pow_left' (not_lt.1 hh) 7) _
  exact absurd (lt_of_lt_of_le h1 h2) (not_lt.2 h)

theorem fin_four_cases_lt_two {k : Fin 4} (h : k.val < 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp_all

theorem fin_four_cases_ge_two {k : Fin 4} (h : 2 ≤ k.val) : k = 2 ∨ k = 3 := by
  fin_cases k <;> simp_all

theorem fin_four_pair_exhaust {n x y : Fin 4} (hn : n.val < 2 ↔ x.val < 2)
    (hy : x.val < 2 ↔ y.val < 2) (hxy : x ≠ y) : n = x ∨ n = y := by
  rw [Ne, Fin.ext_iff] at hxy
  rw [Fin.ext_iff, Fin.ext_iff]
  have := n.isLt; have := x.isLt; have := y.isLt
  omega

theorem scaled_height_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (ht : w_arith.LevelSeven_1.o153732 D S.wei_121 a < scaled_from_cols_weight_le S.wei_121 a ^ 2 * w_arith.LevelSeven_1.f670928 D S.wei_121 a) :
    ∃ g : F, g ≠ 0 ∧ ∀ d, ∃ i j, ValuationOperatorBounds D (S.w d) a i j ∧ S.w d (exists_integral_adjoint_separator D (a i / a j)) = S.w d g := by
  have hs0 : ∀ k, S.wei_121 (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (ha k)
  have homogeneous_directional_derivative_smul_1 : ∀ k l, exists_integral_adjoint_separator D (a k / a l) = exists_integral_adjoint_separator D (a k) - exists_integral_adjoint_separator D (a l) := fun k l =>
    log_deriv_div_17 D (ha k) (ha l)
  obtain ⟨X, hX⟩ : ∃ X : Fin 4 → Fin 4 → Γ, ∀ k l, X k l =
      S.wei_121 (a k) * S.wei_121 (a l) * S.wei_121 (exists_integral_adjoint_separator D (a k) - exists_integral_adjoint_separator D (a l)) ^ 7 := ⟨_, fun _ _ => rfl⟩
  have h_loc_22217 : ∀ k l, X k l = X l k := by
    intro k l
    rw [hX, hX, Valuation.map_sub_swap S.wei_121 (exists_integral_adjoint_separator D (a k)) (exists_integral_adjoint_separator D (a l)), mul_comm (S.wei_121 (a k))]
  have h_loc_24386 : ∀ k, X k k = 0 := by intro k; rw [hX, sub_self, map_zero]; simp
  have hnA : n746359 S.wei_121 a ≠ 0 := by
    intro h0; apply hs0 0; apply le_antisymm _ zero_le
    rw [← h0]; exact Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ 0)
  have h_lt_995 : 0 < n746359 S.wei_121 a ^ 2 := zero_lt_iff.2 (pow_ne_zero _ hnA)
  have h_loc_14293 : ∀ k l, X k l = w_arith.LevelSeven_1.pp D S.wei_121 a k l * n746359 S.wei_121 a ^ 2 := by
    intro k l
    rw [w_arith.LevelSeven_1.pp, div_mul_cancel₀ _ (pow_ne_zero _ hnA), map_mul, map_mul, map_pow, homogeneous_directional_derivative_smul_1, hX]
  obtain ⟨c0, -, hc0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => w_arith.LevelSeven_1.pp D S.wei_121 a c.1 c.2)
  have hep : w_arith.LevelSeven_1.f670928 D S.wei_121 a = w_arith.LevelSeven_1.pp D S.wei_121 a c0.1 c0.2 := hc0
  obtain ⟨E, hE⟩ : ∃ E, E = X c0.1 c0.2 := ⟨_, rfl⟩
  have hmax : ∀ k l, X k l ≤ E := by
    intro k l
    rw [hE, h_loc_14293, h_loc_14293, ← hep]
    exact mul_le_mul_left
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D S.wei_121 a c.1 c.2)
        (Finset.mem_univ (k, l))) _
  have hlt : ∀ k l, w_arith.LevelSeven_1.pp D S.wei_121 a k l < scaled_from_cols_weight_le S.wei_121 a ^ 2 * w_arith.LevelSeven_1.f670928 D S.wei_121 a →
      X k l < scaled_from_cols_weight_le S.wei_121 a ^ 2 * E := by
    intro k l h
    rw [h_loc_14293, hE, h_loc_14293, ← mul_assoc, ← hep]
    exact mul_lt_mul_of_pos_right h h_lt_995
  have ht' : max (w_arith.LevelSeven_1.pp D S.wei_121 a 0 1) (w_arith.LevelSeven_1.pp D S.wei_121 a 2 3) <
      scaled_from_cols_weight_le S.wei_121 a ^ 2 * w_arith.LevelSeven_1.f670928 D S.wei_121 a := ht
  have hei_103 := hlt 0 1 (lt_of_le_of_lt (le_max_left _ _) ht')
  have h23 := hlt 2 3 (lt_of_le_of_lt (le_max_right _ _) ht')
  have h_loc_1940 : E ≠ 0 := by
    intro h0
    have h1 : w_arith.LevelSeven_1.f670928 D S.wei_121 a = 0 := by
      rw [hep]
      have h2 := h_loc_14293 c0.1 c0.2
      rw [← hE, h0] at h2
      rcases mul_eq_zero.1 h2.symm with h3 | h3
      · exact h3
      · exact absurd h3 (pow_ne_zero _ hnA)
    rw [h1, mul_zero] at ht'
    exact not_lt_zero ht'
  have hne_108 : scaled_from_cols_weight_le S.wei_121 a ≠ 0 := block_ratio_ne_zero_1 S.wei_121 a ha
  have h_le_630 : ∀ k, S.wei_121 (a k) ≤ n746359 S.wei_121 a := fun k =>
    Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ k)
  have h_loc_20578 : scaled_from_cols_weight_le S.wei_121 a ≤ 1 := by
    unfold scaled_from_cols_weight_le
    rw [div_le_one₀ (zero_lt_iff.2 hnA)]
    exact le_trans (min_le_left _ _) (max_le (h_le_630 0) (h_le_630 1))
  have h_loc_15877 : scaled_from_cols_weight_le S.wei_121 a * n746359 S.wei_121 a =
      min (max (S.wei_121 (a 0)) (S.wei_121 (a 1))) (max (S.wei_121 (a 2)) (S.wei_121 (a 3))) := by
    unfold scaled_from_cols_weight_le; exact div_mul_cancel₀ _ hnA
  have h_loc_4405 : ∀ q, scaled_from_cols_weight_le S.wei_121 a ^ 2 * S.wei_121 (a q) ≤
      min (max (S.wei_121 (a 0)) (S.wei_121 (a 1))) (max (S.wei_121 (a 2)) (S.wei_121 (a 3))) := by
    intro q
    rw [← h_loc_15877, sq, mul_assoc]
    exact mul_le_mul_right (le_trans (mul_le_of_le_one_left' h_loc_20578) (h_le_630 q)) _
  have hP : ∀ q, scaled_from_cols_weight_le S.wei_121 a ^ 2 * S.wei_121 (a q) ≤ max (S.wei_121 (a 0)) (S.wei_121 (a 1)) := fun q =>
    (h_loc_4405 q).trans (min_le_left _ _)
  have hQ : ∀ q, scaled_from_cols_weight_le S.wei_121 a ^ 2 * S.wei_121 (a q) ≤ max (S.wei_121 (a 2)) (S.wei_121 (a 3)) := fun q =>
    (h_loc_4405 q).trans (min_le_right _ _)
  have h_loc_3491 : 0 < scaled_from_cols_weight_le S.wei_121 a ^ 2 * E := zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ hne_108) h_loc_1940)
  have h_le_7545 : scaled_from_cols_weight_le S.wei_121 a ^ 2 * E ≤ E := mul_le_of_le_one_left' (pow_le_one' h_loc_20578 2)
  have combine_arithmetic_bounds : ∀ k l : Fin 4, (k.val < 2 ↔ l.val < 2) → X k l < scaled_from_cols_weight_le S.wei_121 a ^ 2 * E := by
    intro k l h
    rcases lt_or_ge k.val 2 with hk | hk
    · have hl : l.val < 2 := h.1 hk
      rcases fin_four_cases_lt_two hk with rfl | rfl <;>
        rcases fin_four_cases_lt_two hl with rfl | rfl
      · rw [h_loc_24386]; exact h_loc_3491
      · exact hei_103
      · rw [h_loc_22217]; exact hei_103
      · rw [h_loc_24386]; exact h_loc_3491
    · have hl : 2 ≤ l.val := by by_contra hl; exact absurd (h.2 (by omega)) (by omega)
      rcases fin_four_cases_ge_two             hk with rfl | rfl <;>
        rcases fin_four_cases_ge_two           hl with rfl | rfl
      · rw [h_loc_24386]; exact h_loc_3491
      · exact h23
      · rw [h_loc_22217]; exact h23
      · rw [h_loc_24386]; exact h_loc_3491
  obtain ⟨i0, eventually_eq_of_equal_invariants, mul_vec_mem_kernel, hj0, h_loc_24041⟩ : ∃ i0 eventually_eq_of_equal_invariants : Fin 4, i0.val < 2 ∧ 2 ≤ eventually_eq_of_equal_invariants.val ∧ X i0 eventually_eq_of_equal_invariants = E := by
    by_cases h1 : c0.1.val < 2
    · by_cases h2 : c0.2.val < 2
      · exact absurd (lt_of_lt_of_le (hE ▸ combine_arithmetic_bounds _ _ (iff_of_true h1 h2)) h_le_7545) (lt_irrefl _)
      · exact ⟨c0.1, c0.2, h1, by omega, hE.symm⟩
    · by_cases h2 : c0.2.val < 2
      · exact ⟨c0.2, c0.1, h2, by omega, by rw [h_loc_22217]; exact hE.symm⟩
      · exact absurd (lt_of_lt_of_le (hE ▸ combine_arithmetic_bounds _ _ (iff_of_false h1 h2)) h_le_7545) (lt_irrefl _)
  have hgen : ∀ p p' q : Fin 4, (p.val < 2 ↔ p'.val < 2) → X p q = E →
      (S.wei_121 (a p) < S.wei_121 (a p') → scaled_from_cols_weight_le S.wei_121 a ^ 2 * S.wei_121 (a q) ≤ S.wei_121 (a p')) →
      S.wei_121 (a p') ≤ S.wei_121 (a p) := by
    intro p p' q hpp' hpq hc
    by_contra h_loc_6654
    have hlt' := not_le.1 h_loc_6654
    have hT : S.wei_121 (exists_integral_adjoint_separator D (a p) - exists_integral_adjoint_separator D (a q)) ≠ 0 := by
      intro h0; apply h_loc_1940; rw [← hpq, hX, h0]; simp
    have h1 : S.wei_121 (exists_integral_adjoint_separator D (a p') - exists_integral_adjoint_separator D (a q)) < S.wei_121 (exists_integral_adjoint_separator D (a p) - exists_integral_adjoint_separator D (a q)) := by
      refine lt_of_scaled_seventh_pow hlt' (hs0 q) hT ?_
      rw [← hX, ← hX, hpq]; exact hmax p' q
    have h2 : S.wei_121 (exists_integral_adjoint_separator D (a p) - exists_integral_adjoint_separator D (a p')) = S.wei_121 (exists_integral_adjoint_separator D (a p) - exists_integral_adjoint_separator D (a q)) := by
      have e : exists_integral_adjoint_separator D (a p) - exists_integral_adjoint_separator D (a p') =
          (exists_integral_adjoint_separator D (a p) - exists_integral_adjoint_separator D (a q)) - (exists_integral_adjoint_separator D (a p') - exists_integral_adjoint_separator D (a q)) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left _ h1]
    have h3 := combine_arithmetic_bounds p p' hpp'
    rw [hX, h2, ← hpq, hX] at h3
    exact lt_irrefl _ (lt_of_scaled_seventh_power_lt h3 (hc hlt'))
  have h_loc_15676 : ∀ m k q : Fin 4, (m.val < 2 ↔ k.val < 2) → S.wei_121 (a k) < S.wei_121 (a m) →
      scaled_from_cols_weight_le S.wei_121 a ^ 2 * S.wei_121 (a q) ≤ S.wei_121 (a m) := by
    intro m k q uniform_intermediate_valuation_condition_1 hlt'
    have h_le_3028 : m ≠ k := fun h => by rw [h] at hlt'; exact lt_irrefl _ hlt'
    have hn : ∀ n : Fin 4, (n.val < 2 ↔ m.val < 2) → S.wei_121 (a n) ≤ S.wei_121 (a m) := by
      intro n hn
      rcases fin_four_pair_exhaust hn uniform_intermediate_valuation_condition_1 h_le_3028 with rfl | rfl
      · exact le_rfl
      · exact hlt'.le
    by_cases hm : m.val < 2
    · exact (hP q).trans (max_le (hn 0 (iff_of_true (by decide) hm))
        (hn 1 (iff_of_true (by decide) hm)))
    · exact (hQ q).trans (max_le (hn 2 (iff_of_false (by decide) hm))
        (hn 3 (iff_of_false (by decide) hm)))
  have hc1 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E →
      (∀ m : Fin 4, (m.val < 2 ↔ k.val < 2) → S.wei_121 (a m) ≤ S.wei_121 (a k)) ∧
      (∀ m : Fin 4, (m.val < 2 ↔ l.val < 2) → S.wei_121 (a m) ≤ S.wei_121 (a l)) := by
    intro k l hk hl exists_compatible_local_transform
    exact ⟨fun m hm => hgen k m l hm.symm exists_compatible_local_transform (h_loc_15676 m k l hm),
      fun m hm => hgen l m k hm.symm (by rw [h_loc_22217]; exact exists_compatible_local_transform) (h_loc_15676 m l k hm)⟩
  have nor_101 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E → ∀ m : Fin 4,
      ((m.val < 2 ↔ k.val < 2) → S.wei_121 (a m) = S.wei_121 (a k) →
        S.wei_121 (exists_integral_adjoint_separator D (a m) - exists_integral_adjoint_separator D (a k)) < S.wei_121 (exists_integral_adjoint_separator D (a k) - exists_integral_adjoint_separator D (a l))) ∧
      ((m.val < 2 ↔ l.val < 2) → S.wei_121 (a m) = S.wei_121 (a l) →
        S.wei_121 (exists_integral_adjoint_separator D (a m) - exists_integral_adjoint_separator D (a l)) < S.wei_121 (exists_integral_adjoint_separator D (a k) - exists_integral_adjoint_separator D (a l))) := by
    intro k l hk hl exists_compatible_local_transform m
    obtain ⟨val_151, level_ne_one⟩ := hc1 k l hk hl exists_compatible_local_transform
    refine ⟨fun hm eval2_smul_of_is_homogeneous => ?_, fun hm eval2_smul_of_is_homogeneous => ?_⟩
    · have h := combine_arithmetic_bounds m k hm
      rw [hX, eval2_smul_of_is_homogeneous, ← exists_compatible_local_transform, hX] at h
      exact lt_of_scaled_seventh_power_lt h ((hP l).trans (max_le (val_151 0 (iff_of_true (by decide) hk))
        (val_151 1 (iff_of_true (by decide) hk))))
    · have hl' : ¬ l.val < 2 := by omega
      have h := combine_arithmetic_bounds m l hm
      rw [hX, eval2_smul_of_is_homogeneous, ← exists_compatible_local_transform, hX, mul_comm (S.wei_121 (a k)) (S.wei_121 (a l))] at h
      exact lt_of_scaled_seventh_power_lt                 h ((hQ k).trans (max_le (level_ne_one 2 (iff_of_false (by decide) hl'))
        (level_ne_one 3 (iff_of_false (by decide) hl'))))
  have h_loc_18716 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → S.wei_121 (a k) = S.wei_121 (a i0) →
      S.wei_121 (a l) = S.wei_121 (a eventually_eq_of_equal_invariants) →
      S.wei_121 ((exists_integral_adjoint_separator D (a k) - exists_integral_adjoint_separator D (a i0)) - (exists_integral_adjoint_separator D (a l) - exists_integral_adjoint_separator D (a eventually_eq_of_equal_invariants))) <
        S.wei_121 (exists_integral_adjoint_separator D (a i0) - exists_integral_adjoint_separator D (a eventually_eq_of_equal_invariants)) := by
    intro k l hk hl galois_compatibility_of_surjective_hom hls
    have h1 := (nor_101 i0 eventually_eq_of_equal_invariants mul_vec_mem_kernel hj0 h_loc_24041 k).1 (iff_of_true hk mul_vec_mem_kernel) galois_compatibility_of_surjective_hom
    have h2 := (nor_101 i0 eventually_eq_of_equal_invariants mul_vec_mem_kernel hj0 h_loc_24041 l).2 (iff_of_false (by omega) (by omega)) hls
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  have hsplit : ∀ k l : Fin 4, exists_integral_adjoint_separator D (a k) - exists_integral_adjoint_separator D (a l) = (exists_integral_adjoint_separator D (a i0) - exists_integral_adjoint_separator D (a eventually_eq_of_equal_invariants)) +
      ((exists_integral_adjoint_separator D (a k) - exists_integral_adjoint_separator D (a i0)) - (exists_integral_adjoint_separator D (a l) - exists_integral_adjoint_separator D (a eventually_eq_of_equal_invariants))) := fun k l => by ring
  have adj_101 : exists_integral_adjoint_separator D (a i0) - exists_integral_adjoint_separator D (a eventually_eq_of_equal_invariants) ≠ 0 := by
    intro h0; apply h_loc_1940; rw [← h_loc_24041, hX, h0]; simp
  refine ⟨exists_integral_adjoint_separator D (a i0) - exists_integral_adjoint_separator D (a eventually_eq_of_equal_invariants), adj_101, fun d => ?_⟩
  have hlo_120 : ∀ x y : F, S.w d x ≤ S.w d y → S.wei_121 x ≤ S.wei_121 y := fun x y h =>
    not_lt.1 fun h' => not_le.2 (level_seven_fiberwise_relation.dir_102 S d h') h
  have h_loc_19329 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → S.wei_121 (a k) = S.wei_121 (a i0) →
      S.wei_121 (a l) = S.wei_121 (a eventually_eq_of_equal_invariants) →
      S.wei_121 (exists_integral_adjoint_separator D (a k) - exists_integral_adjoint_separator D (a l)) = S.wei_121 (exists_integral_adjoint_separator D (a i0) - exists_integral_adjoint_separator D (a eventually_eq_of_equal_invariants)) ∧
      S.w d (exists_integral_adjoint_separator D (a k) - exists_integral_adjoint_separator D (a l)) = S.w d (exists_integral_adjoint_separator D (a i0) - exists_integral_adjoint_separator D (a eventually_eq_of_equal_invariants)) := by
    intro k l hk hl galois_compatibility_of_surjective_hom hls
    have h := h_loc_18716 k l hk hl galois_compatibility_of_surjective_hom hls
    rw [hsplit k l]
    exact ⟨Valuation.map_add_eq_of_lt_left _ h,
      Valuation.map_add_eq_of_lt_left _ (level_seven_fiberwise_relation.dir_102 S d h)⟩
  obtain ⟨i, hi, h_mem_676, h_loc_1735, h_le_6694⟩ : ∃ i : Fin 4, i.val < 2 ∧ (i = 0 ∨ i = 1) ∧
      S.w d (a 0) ≤ S.w d (a i) ∧ S.w d (a 1) ≤ S.w d (a i) := by
    by_cases h : S.w d (a 1) ≤ S.w d (a 0)
    · exact ⟨0, by decide, .inl rfl, le_rfl, h⟩
    · exact ⟨1, by decide, .inr rfl, (not_le.1 h).le, le_rfl⟩
  obtain ⟨j, hj, h_arg_5074, h_loc_8785, h_arg_4648⟩ : ∃ j : Fin 4, 2 ≤ j.val ∧ (j = 2 ∨ j = 3) ∧
      S.w d (a 2) ≤ S.w d (a j) ∧ S.w d (a 3) ≤ S.w d (a j) := by
    by_cases h : S.w d (a 3) ≤ S.w d (a 2)
    · exact ⟨2, by decide, .inl rfl, le_rfl, h⟩
    · exact ⟨3, by decide, .inr rfl, (not_le.1 h).le, le_rfl⟩
  obtain ⟨hI1, hJ1⟩ := hc1 i0 eventually_eq_of_equal_invariants mul_vec_mem_kernel hj0 h_loc_24041
  have hsi : S.wei_121 (a i) = S.wei_121 (a i0) := by
    refine le_antisymm (hI1 i (iff_of_true hi mul_vec_mem_kernel)) ?_
    rcases fin_four_cases_lt_two mul_vec_mem_kernel with h | h <;> rw [h]
    · exact hlo_120 _ _ h_loc_1735
    · exact hlo_120 _ _ h_le_6694
  have hsj : S.wei_121 (a j) = S.wei_121 (a eventually_eq_of_equal_invariants) := by
    refine le_antisymm (hJ1 j (iff_of_false (by omega) (by omega))) ?_
    rcases fin_four_cases_ge_two hj0 with h | h <;> rw [h]
    · exact hlo_120 _ _ h_loc_8785
    · exact hlo_120 _ _ h_arg_4648
  obtain ⟨h_arg_11182, h_arg_5063⟩ := h_loc_19329 i j hi hj hsi hsj
  have h_loc_9786 : X i j = E := by rw [hX, hsi, hsj, h_arg_11182, ← hX, h_loc_24041]
  have htop : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E →
      S.w d (a k) * S.w d (a l) * S.w d (exists_integral_adjoint_separator D (a k) - exists_integral_adjoint_separator D (a l)) ^ 7 ≤
        S.w d (a i) * S.w d (a j) * S.w d (exists_integral_adjoint_separator D (a i) - exists_integral_adjoint_separator D (a j)) ^ 7 := by
    intro k l hk hl exists_compatible_local_transform
    have galois_compatibility_of_surjective_hom : S.wei_121 (a k) = S.wei_121 (a i0) :=
      le_antisymm (hI1 k (iff_of_true hk mul_vec_mem_kernel)) ((hc1 k l hk hl exists_compatible_local_transform).1 i0 (iff_of_true mul_vec_mem_kernel hk))
    have hls : S.wei_121 (a l) = S.wei_121 (a eventually_eq_of_equal_invariants) :=
      le_antisymm (hJ1 l (iff_of_false (by omega) (by omega)))
        ((hc1 k l hk hl exists_compatible_local_transform).2 eventually_eq_of_equal_invariants (iff_of_false (by omega) (by omega)))
    rw [(h_loc_19329 k l hk hl galois_compatibility_of_surjective_hom hls).2, h_arg_5063]
    refine mul_le_mul_left (mul_le_mul' ?_ ?_) _
    · rcases fin_four_cases_lt_two hk with h | h <;> rw [h]
      · exact h_loc_1735
      · exact h_le_6694
    · rcases fin_four_cases_ge_two hl with h | h <;> rw [h]
      · exact h_loc_8785
      · exact h_arg_4648
  refine ⟨i, j, ⟨h_mem_676, h_arg_5074, h_loc_1735, h_le_6694, h_loc_8785, h_arg_4648, fun k l => ?_⟩, by rw [homogeneous_directional_derivative_smul_1]; exact h_arg_5063⟩
  rw [map_mul, map_mul, map_pow, homogeneous_directional_derivative_smul_1, map_mul, map_mul, map_pow, homogeneous_directional_derivative_smul_1]
  rcases (hmax k l).lt_or_eq with exists_compatible_local_transform | exists_compatible_local_transform
  · have h : S.wei_121 (a k * a l * (exists_integral_adjoint_separator D (a k) - exists_integral_adjoint_separator D (a l)) ^ 7) <
        S.wei_121 (a i * a j * (exists_integral_adjoint_separator D (a i) - exists_integral_adjoint_separator D (a j)) ^ 7) := by
      rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, ← hX, ← hX, h_loc_9786]
      exact exists_compatible_local_transform
    have h' := level_seven_fiberwise_relation.dir_102 S d h
    rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow] at h'
    exact h'.le
  · by_cases hk : k.val < 2
    · by_cases hl : l.val < 2
      · exact absurd (lt_of_lt_of_le (exists_compatible_local_transform ▸ combine_arithmetic_bounds k l (iff_of_true hk hl)) h_le_7545) (lt_irrefl _)
      · exact htop k l hk (by omega) exists_compatible_local_transform
    · by_cases hl : l.val < 2
      · rw [Valuation.map_sub_swap (S.w d) (exists_integral_adjoint_separator D (a k)) (exists_integral_adjoint_separator D (a l)),
          mul_comm (S.w d (a k)) (S.w d (a l))]
        exact htop l k hl (by omega) (by rw [h_loc_22217]; exact exists_compatible_local_transform)
      · exact absurd (lt_of_lt_of_le (exists_compatible_local_transform ▸ combine_arithmetic_bounds k l (iff_of_false hk hl)) h_le_7545) (lt_irrefl _)

theorem generic_relations_permute {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : w_arith.LevelSeven_1.Com_101 D u) (σ : Perm (Fin 4)) :
    w_arith.LevelSeven_1.Com_101 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  mat_109 := have ⟨i, j, h⟩ := s.mat_109; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem height_permute {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    w_arith.LevelSeven_1.f670928 D w (u ∘ σ) = w_arith.LevelSeven_1.f670928 D w u := by
  unfold w_arith.LevelSeven_1.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pp_comp_perm_2]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [pp_comp_perm_2] using h

theorem dyadic_locus_bound (hG : IsFiniteOrbitCover) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (w : Valuation F Γ) (δ q : F → F) (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q)
    (hl : wit_100 D w δ q u) (σ : Perm (Fin 4)) (hz : w_arith.LevelSeven_1.o153732 D w (u ∘ σ) < w_arith.LevelSeven_1.f670928 D w u) :
    w_arith.LevelSeven_1.o153732 D w (u ∘ σ) < scaled_from_cols_weight_le w (u ∘ σ) ^ 2 * w_arith.LevelSeven_1.f670928 D w (u ∘ σ) := by
  have hs := generic_relations_permute hme_100 σ
  have hR : arithmetic_compatibility_of_three_comparisons D w δ (u ∘ σ) = arithmetic_compatibility_of_three_comparisons D w δ u := (hG.1.2.1 K F D u hme_100 w δ q hw hap hq).2.1 σ
  have hL : wit_100 D w δ q (u ∘ σ) := fun τ E hE => by
    rw [hR]
    exact hl (σ * τ) E hE
  have he := height_permute D w u σ
  exact (hG.1.2.2.2.2.2 K F D (u ∘ σ) hs w δ q hw hap hq hL (he ▸ hz)).1

theorem value_group_order_zero : sum_109 (0 : Γ) = 0 := by
  unfold sum_109; rw [dif_pos rfl]

theorem order_mul_zero {a b : Γ} (ha : sum_109 a = 0) (hb : sum_109 b = 0) :
    sum_109 (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul]; exact value_group_order_zero
  rcases eq_or_ne b 0 with rfl | analytic_polynomial_condition_of_special_linear
  · rw [mul_zero]; exact value_group_order_zero
  rw [mul_103 ha0 analytic_polynomial_condition_of_special_linear, ha, hb, add_zero]

theorem order_ratio_zero {a b : Γ} (ha : sum_109 a = 0) (hb : sum_109 b = 0) :
    sum_109 (a / b) = 0 := by
  rw [div_eq_mul_inv]
  refine order_mul_zero ha ?_
  rcases eq_or_ne b 0 with rfl | analytic_polynomial_condition_of_special_linear
  · rw [inv_zero]; exact value_group_order_zero
  rw [order_inv_of_ne_zero analytic_polynomial_condition_of_special_linear, hb, neg_zero]

theorem sum_compl_coordinates_pow_eq_zero_2 {a : Γ} (ha : sum_109 a = 0) (n : ℕ) : sum_109 (a ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact order_one_of_is_big_o
  | succ n ih => rw [pow_succ]; exact order_mul_zero ih ha

theorem secondary_max_eq_zero {a b : Γ} (ha : sum_109 a = 0) (hb : sum_109 b = 0) :
    sum_109 (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem order_min_eq_zero {a b : Γ} (ha : sum_109 a = 0) (hb : sum_109 b = 0) :
    sum_109 (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem sup_order_zero {ι : Type} (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, sum_109 (f i) = 0) :
    sum_109 (s.sup f) = 0 := by
  refine Finset.sup_induction (p := fun x => sum_109 x = 0) ?_
    (fun a ha b hb => secondary_max_eq_zero ha hb) (fun i _ => h i)
  show sum_109 (⊥ : Γ) = 0
  rw [show (⊥ : Γ) = 0 from le_antisymm bot_le zero_le']
  exact value_group_order_zero

theorem comparison_bound_order_zero_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (hw : ∀ g, sum_109 (w g) = 0) (δ : F → F)
    (u : Fin 4 → F) : sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u) = 0 := by
  have hA : ∀ v : Fin 4 → F, sum_109 (n746359 w v) = 0 := fun v =>
    sup_order_zero _ _ fun i => hw _
  have hp : ∀ (v : Fin 4 → F) i j, sum_109 (w_arith.LevelSeven_1.pp D w v i j) = 0 := fun v i j =>
    order_ratio_zero (hw _) (sum_compl_coordinates_pow_eq_zero_2 (hA v) 2)
  have he : ∀ v : Fin 4 → F, sum_109 (w_arith.LevelSeven_1.f670928 D w v) = 0 := fun v =>
    sup_order_zero _ _ fun c => hp v _ _
  have hn : ∀ v : Fin 4 → F, sum_109 (w_arith.LevelSeven_1.o153732 D w v) = 0 := fun v =>
    secondary_max_eq_zero (hp v _ _) (hp v _ _)
  have hs : ∀ v : Fin 4 → F, sum_109 (scaled_from_cols_weight_le w v) = 0 := fun v =>
    order_ratio_zero (order_min_eq_zero (secondary_max_eq_zero (hw _)
      (hw _)) (secondary_max_eq_zero (hw _) (hw _))) (hA v)
  have hk : ∀ v : Fin 4 → F, sum_109 (w_arith.LevelSeven_1.jacobian_matrix_identity D w δ v) = 0 := fun v =>
    order_ratio_zero (hw _) (sum_compl_coordinates_pow_eq_zero_2 (hA v) 4)
  have hj : ∀ v : Fin 4 → F, sum_109 (w_arith.LevelSeven_1.valuation_threshold_1 D w δ v) = 0 := by
    intro v
    unfold w_arith.LevelSeven_1.valuation_threshold_1
    split_ifs
    · exact order_mul_zero (hw _) (sum_compl_coordinates_pow_eq_zero_2 (hA v) 3)
    · exact hk v
    · exact hk _
  have hz : ∀ v : Fin 4 → F, sum_109 (w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ v) = 0 := by
    intro v
    unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
    refine secondary_max_eq_zero (secondary_max_eq_zero ?_ ?_)
      (secondary_max_eq_zero ?_ ?_)
    · exact sum_compl_coordinates_pow_eq_zero_2 (order_mul_zero (he v) (hn v)) 7
    · refine sum_compl_coordinates_pow_eq_zero_2 (order_ratio_zero
        (order_mul_zero ?_ (sum_compl_coordinates_pow_eq_zero_2 (he v) 2))
        (sum_compl_coordinates_pow_eq_zero_2 (hs v) 5)) 7
      exact sum_compl_coordinates_pow_eq_zero_2 (order_ratio_zero (hw _) (hA v)) 7
    · exact order_mul_zero (sum_compl_coordinates_pow_eq_zero_2
        (order_mul_zero (hs v) (he v)) 6) (sum_compl_coordinates_pow_eq_zero_2 (hj v) 8)
    · exact sum_compl_coordinates_pow_eq_zero_2 (hj v) 14
  unfold w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons
  split_ifs
  · exact hz _
  · exact sum_compl_coordinates_pow_eq_zero_2 (secondary_max_eq_zero (he u)
      (sup_order_zero _ _ fun k => hk _)) 14

theorem permuted_weight_eq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) (E : F) :
    exists_fixed_tripotent_of_idempotent w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold exists_fixed_tripotent_of_idempotent
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

theorem generic_relations_perm_apply {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : w_arith.LevelSeven_1.Com_101 D u) (σ : Perm (Fin 4)) :
    w_arith.LevelSeven_1.Com_101 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  mat_109 := have ⟨i, j, h⟩ := s.mat_109; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem rooted_family_perm_bound (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (B : Set F) (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) (x : C.V)
    (d : (C.S x).Dir) :
    wit_100 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u := by
  obtain ⟨t, ht, -⟩ := C.empty_set_condition x
  have eval2_smul_of_is_homogeneous : (C.S x).wei_121 2 < 1 := by simpa using (C.S x).small
  obtain ⟨q0, tan_101⟩ := hG.1.1.1 K F D u hme_100 (C.S x).wei_121 (C.S x).δ0 t eval2_smul_of_is_homogeneous (C.S x).mul_vec_projection ht.1
  have exists_norm_reduction : (C.S x).w d 2 < 1 := by
    have := dir_102 (C.S x) d (show (C.S x).wei_121 2 < (C.S x).wei_121 1 by rw [Valuation.map_one]; exact eval2_smul_of_is_homogeneous)
    rwa [Valuation.map_one] at this
  have hcont := hG.1.2.2.1 K F D u hme_100 (C.S x) q0 (C.q x) ⟨t, ht⟩ tan_101 (C.frob x) d
  have hsy := hG.1.2.1 K F D u hme_100 ((C.S x).w d) ((C.S x).δ d) (C.q x d) exists_norm_reduction ((C.S x).ap d)
    (C.frob x d)
  have h_loc_3143 := hG.1.2.1 K F D u hme_100 (C.S x).wei_121 (C.S x).δ0 q0 eval2_smul_of_is_homogeneous (C.S x).mul_vec_projection tan_101
  have exists_chain_preimage : sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S x).w d) ((C.S x).δ d) u) = 0 := (hT.2 x).1 d
  have h_loc_4634 : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S x).w d) ((C.S x).δ d) u =
      w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D (C.S x).wei_121 (C.S x).δ0 u :=
    eq_of_coordinates_eq hsy.1 h_loc_3143.1 hcont
      (by rw [exists_chain_preimage, comparison_bound_order_zero_1 D (C.S x).wei_121 (C.S x).sum_compl_eq_zero_1])
  intro σ E hE
  obtain ⟨Y, -, hY, h_loc_7534⟩ := ((hT.2 x).2 (σ 0) d).2 (by simp)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      valuation_constraint D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
  unfold integral_field_realization_norm_of_coords at hY
  rw [dif_pos hex] at hY
  obtain ⟨h_le_4907, hτ⟩ := hex.choose_spec
  set τ := hex.choose.1
  set E' := hex.choose.2
  have h_le_634 := (hG.1.2.2.2.1 K F D (u ∘ τ) (generic_relations_perm_apply hme_100 τ) ((C.S x).w d)
    ((C.S x).δ d) (C.q x d) exists_norm_reduction ((C.S x).ap d) (C.frob x d)).2 E' hτ
  have hcomp : (u ∘ τ) ∘ ⇑(τ.symm * σ) = u ∘ σ := by
    ext i; simp
  have hdiff := h_le_634.2 (τ.symm * σ) E (by rw [Perm.mul_apply, ← h_le_4907]; simp)
    (by rw [hcomp]; exact hE)
  rw [(hG.1.2.1 K F D u hme_100 ((C.S x).w d) ((C.S x).δ d) (C.q x d) exists_norm_reduction ((C.S x).ap d)
    (C.frob x d)).2.1 τ, h_loc_4634] at hdiff
  rw [h_loc_4634]
  set R := w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D (C.S x).wei_121 (C.S x).δ0 u
  have hlo_118 : R ≠ 0 := h_loc_3143.1
  set w := (C.S x).w d
  rw [permuted_weight_eq] at hY hdiff ⊢
  rw [h_le_4907] at hY hdiff
  set A := w ((∏ i, u i) ^ 2 / u (σ 0))
  have h_loc_12698 : w 2 ^ 49 * R < R := by
    have h1 : w 2 ^ 49 < 1 := pow_lt_one₀ zero_le' exists_norm_reduction (by norm_num)
    calc w 2 ^ 49 * R < 1 * R := mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hlo_118)
      _ = R := one_mul R
  have hmono : ∀ a b : Γ, a ≤ b → (A * a ^ 7) ^ 7 ≤ (A * b ^ 7) ^ 7 := fun a b h =>
    pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left' h 7) A) 7
  have number_field_polynomial_4 : w E ≤ max (w E') (w (E' - E)) := by
    have := Valuation.map_sub w E' (E' - E)
    rwa [sub_sub_cancel] at this
  calc (A * w E ^ 7) ^ 7 ≤ (A * max (w E') (w (E' - E)) ^ 7) ^ 7 := hmono _ _ number_field_polynomial_4
    _ = max ((A * w E' ^ 7) ^ 7) ((A * w (E' - E) ^ 7) ^ 7) := by
      rcases le_total (w E') (w (E' - E)) with h | h
      · rw [max_eq_right h, max_eq_right (hmono _ _ h)]
      · rw [max_eq_left h, max_eq_left (hmono _ _ h)]
    _ < R := max_lt (hY.trans_lt h_loc_7534) (hdiff.trans_lt h_loc_12698)

theorem directional_pair_value_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : DirectionalValuationData p K F D) (u : Fin 4 → F) (a b c e : Fin 4)
    (h : pp D S.wei_121 u a b < pp D S.wei_121 u c e) (d : S.Dir) :
    pp D (S.w d) u a b < w_arith.LevelSeven_1.f670928 D (S.w d) u := by
  have h0 : S.wei_121 (u a * u b * exists_integral_adjoint_separator D (u a / u b) ^ 7) < S.wei_121 (u c * u e * exists_integral_adjoint_separator D (u c / u e) ^ 7) := by
    by_contra hle
    rw [not_lt] at hle
    have hm := mul_le_mul_left hle (n746359 S.wei_121 u ^ 2)⁻¹
    simp only [pp] at h
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hm
    exact absurd h (not_lt.2 hm)
  have h1 := dir_102 S d h0
  have hN : n746359 (S.w d) u ≠ 0 := by
    intro hz
    have hc : S.w d (u c) ≤ 0 := Finset.sup_le_iff.1 (le_of_eq hz) c (Finset.mem_univ c)
    have hc0 : u c = 0 := (Valuation.zero_iff _).1 (le_antisymm hc zero_le')
    rw [hc0] at h1
    simp at h1
  have h2 : pp D (S.w d) u a b < pp D (S.w d) u c e := by
    by_contra hle
    rw [not_lt] at hle
    have hm := mul_le_mul_left hle (n746359 (S.w d) u ^ 2)
    simp only [pp] at hm
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN), div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at hm
    exact absurd h1 (not_lt.2 hm)
  exact lt_of_lt_of_le h2
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (c, e)))

theorem local_lt_height_of_perm {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : DirectionalValuationData p K F D) (u : Fin 4 → F) (σ : Perm (Fin 4))
    (hz : w_arith.LevelSeven_1.o153732 D S.wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D S.wei_121 u) (d : S.Dir) :
    w_arith.LevelSeven_1.o153732 D (S.w d) (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (S.w d) u := by
  unfold w_arith.LevelSeven_1.o153732 at hz ⊢
  rw [pp_comp_perm_2, pp_comp_perm_2] at hz ⊢
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.wei_121 u c.1 c.2)
  have hc' : w_arith.LevelSeven_1.f670928 D S.wei_121 u = pp D S.wei_121 u c.1 c.2 := hc
  rw [hc', max_lt_iff] at hz
  exact max_lt (directional_pair_value_lt S u _ _ _ _ hz.1 d)
    (directional_pair_value_lt S u _ _ _ _ hz.2 d)

theorem exists_block_swap_decomposition : ∀ σ : Perm (Fin 4), ∃ i : Fin 3, ∃ a b c : Bool,
    σ = swap 1 i.succ * ((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1)) := by
  decide

theorem pair_value_symm_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    pp D w a i j = pp D w a j i := by
  have h : exists_integral_adjoint_separator D (a j / a i) = -exists_integral_adjoint_separator D (a i / a j) := by
    rw [← inv_div]
    unfold exists_integral_adjoint_separator
    rw [Derivation.leibniz_inv, smul_eq_mul]
    rcases eq_or_ne (a i / a j) 0 with h0 | h0
    · simp [h0]
    · field_simp
  unfold pp
  rw [h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (a j) (a i)]

theorem invariant_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) :
    w_arith.LevelSeven_1.f670928 D w (a ∘ π) = w_arith.LevelSeven_1.f670928 D w a := by
  unfold w_arith.LevelSeven_1.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    show pp D w (a ∘ π) c.1 c.2 ≤ _
    rw [pp_comp_perm_2]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (a ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [pp_comp_perm_2] using h

theorem swap_preserves_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) :
    (scaled_from_cols_weight_le w (y ∘ swap 0 1) = scaled_from_cols_weight_le w y ∧ w_arith.LevelSeven_1.o153732 D w (y ∘ swap 0 1) = w_arith.LevelSeven_1.o153732 D w y) ∧
    (scaled_from_cols_weight_le w (y ∘ swap 2 3) = scaled_from_cols_weight_le w y ∧ w_arith.LevelSeven_1.o153732 D w (y ∘ swap 2 3) = w_arith.LevelSeven_1.o153732 D w y) ∧
    (scaled_from_cols_weight_le w (y ∘ ⇑(swap 0 2 * swap 1 3 : Perm (Fin 4))) = scaled_from_cols_weight_le w y ∧
      w_arith.LevelSeven_1.o153732 D w (y ∘ ⇑(swap 0 2 * swap 1 3 : Perm (Fin 4))) = w_arith.LevelSeven_1.o153732 D w y) := by
  have a0 : (swap (0 : Fin 4) 1) 0 = 1 := by decide
  have a1 : (swap (0 : Fin 4) 1) 1 = 0 := by decide
  have a2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have a3 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  have exi_122 : (swap (2 : Fin 4) 3) 0 = 0 := by decide
  have evr_100 : (swap (2 : Fin 4) 3) 1 = 1 := by decide
  have blm_100 : (swap (2 : Fin 4) 3) 2 = 3 := by decide
  have def_100 : (swap (2 : Fin 4) 3) 3 = 2 := by decide
  have c0 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have c1 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have c2 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have curve_point_vanishing_of_fiber_hypotheses : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold scaled_from_cols_weight_le
    rw [valuation_norm_comp_perm]
    simp only [Function.comp_apply, a0, a1, a2, a3]
    rw [max_comm (w (y 1))]
  · unfold w_arith.LevelSeven_1.o153732
    rw [pp_comp_perm_2, pp_comp_perm_2, a0, a1, a2, a3, pair_value_symm_1 D w y 1 0]
  · unfold scaled_from_cols_weight_le
    rw [valuation_norm_comp_perm]
    simp only [Function.comp_apply, exi_122, evr_100, blm_100, def_100]
    rw [max_comm (w (y 3))]
  · unfold w_arith.LevelSeven_1.o153732
    rw [pp_comp_perm_2, pp_comp_perm_2, exi_122, evr_100, blm_100, def_100, pair_value_symm_1 D w y 3 2]
  · unfold scaled_from_cols_weight_le
    rw [valuation_norm_comp_perm]
    simp only [Function.comp_apply, c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses]
    rw [min_comm]
  · unfold w_arith.LevelSeven_1.o153732
    rw [pp_comp_perm_2, pp_comp_perm_2, c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses, max_comm]

theorem block_swap_action {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) (a b c : Bool) :
    scaled_from_cols_weight_le w (y ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4))) = scaled_from_cols_weight_le w y ∧
    w_arith.LevelSeven_1.o153732 D w (y ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4))) = w_arith.LevelSeven_1.o153732 D w y := by
  have e : ∀ (g : Perm (Fin 4)) (t : Bool), (∀ z : Fin 4 → F, scaled_from_cols_weight_le w (z ∘ g) = scaled_from_cols_weight_le w z ∧
      w_arith.LevelSeven_1.o153732 D w (z ∘ g) = w_arith.LevelSeven_1.o153732 D w z) → ∀ z : Fin 4 → F,
      scaled_from_cols_weight_le w (z ∘ ⇑(if t then g else 1)) = scaled_from_cols_weight_le w z ∧
      w_arith.LevelSeven_1.o153732 D w (z ∘ ⇑(if t then g else 1)) = w_arith.LevelSeven_1.o153732 D w z := by
    intro g t h z
    cases t
    · simp
    · simpa using h z
  have g1 := e _ a fun z => (swap_preserves_derivative_bound D w z).1
  have g2 := e _ b fun z => (swap_preserves_derivative_bound D w z).2.1
  have lift_compatibility_of_intertwining := e _ c fun z => (swap_preserves_derivative_bound D w z).2.2
  rw [Perm.coe_mul, Perm.coe_mul, ← Function.comp_assoc, ← Function.comp_assoc]
  exact ⟨((lift_compatibility_of_intertwining _).1.trans (g2 _).1).trans (g1 _).1, ((lift_compatibility_of_intertwining _).2.trans (g2 _).2).trans (g1 _).2⟩

theorem generic_relations_comp {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (π : Perm (Fin 4)) :
    w_arith.LevelSeven_1.Com_101 D (u ∘ π) where
  eq := by rw [← hme_100.eq]; exact Equiv.sum_comp π u
  ne k := hme_100.ne (π k)
  off k l h := hme_100.off (π k) (π l) (π.injective.ne h)
  mat_109 := by
    obtain ⟨k, l, h⟩ := hme_100.mat_109
    exact ⟨π.symm k, π.symm l, by simpa using h⟩

theorem subspace_condition_of_bound_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F}
    (hl : wit_100 D w δ q u) (π : Perm (Fin 4)) (hR : arithmetic_compatibility_of_three_comparisons D w δ (u ∘ π) = arithmetic_compatibility_of_three_comparisons D w δ u) :
    wit_100 D w δ q (u ∘ π) := by
  intro σ E hE
  rw [hR]
  exact hl (π * σ) E hE

theorem mul_zpow_mem_bounded_multi_indices {F : Type} [Field F] {N : ℕ} {L : List F} {g a : F}
    (hg : g ∈ bounded_multi_indices N L) (ha : a ∈ L) (h0 : a ≠ 0) (n : ℤ) :
    g * a ^ n ∈ bounded_multi_indices (N + n.natAbs) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨t, rfl⟩ := List.get_of_mem ha
  refine ⟨(e + Pi.single t n : Fin L.length → ℤ), fun s => ?_, ?_⟩
  · have h1 := he s
    have h2 : |(Pi.single t n : Fin L.length → ℤ) s| ≤ |n| := by
      rw [Pi.single_apply]; split_ifs <;> simp
    rw [Pi.add_apply, Nat.cast_add, Int.natCast_natAbs]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have h3 : ∀ s, L.get s ^ ((e + Pi.single t n : Fin L.length → ℤ) s) =
        L.get s ^ e s * L.get s ^ (Pi.single t n : Fin L.length → ℤ) s := by
      intro s
      by_cases hs : s = t
      · subst hs; rw [Pi.add_apply, zpow_add₀ h0]
      · simp [hs]
    rw [Finset.prod_congr rfl fun s _ => h3 s, Finset.prod_mul_distrib,
      Finset.prod_eq_single (f := fun s => L.get s ^ (Pi.single t n : Fin L.length → ℤ) s) t
        (fun s _ hs => by simp [hs]) (by simp)]
    simp

theorem bounded_indices_weaken {F : Type} [Field F] {N M : ℕ} {L : List F} (h : N ≤ M)
    {g : F} (hg : g ∈ bounded_multi_indices N L) : g ∈ bounded_multi_indices M L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun s => (he s).trans (by exact_mod_cast h), rfl⟩

theorem order_div {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sum_109 (a / b) = sum_109 a - sum_109 b := by
  rw [div_eq_mul_inv, level_seven_fiberwise_relation.mul_103 ha (inv_ne_zero hb), order_inv_of_ne_zero hb]; ring

theorem local_lt_height_of_reindex {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) (w : Valuation F Γ) (δ q : F → F)
    (i : Fin 3)
    (hz : w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq i u) < w_arith.LevelSeven_1.f670928 D w (mul_eq_map_inv_of_inv_eq i u))
    (h_loc_21076 : arithmetic_compatibility_of_three_comparisons D w δ (mul_eq_map_inv_of_inv_eq i u) ≠ 0) (exists_chain_preimage : sum_109 (arithmetic_compatibility_of_three_comparisons D w δ (mul_eq_map_inv_of_inv_eq i u)) = 0)
    (hNN : ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i u) →
      arithmetic_compatibility_of_three_comparisons D w δ (mul_eq_map_inv_of_inv_eq i u) = (scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq i u) * w_arith.LevelSeven_1.f670928 D w (mul_eq_map_inv_of_inv_eq i u)) ^ 14)
    (h_loc_25078 : SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i u) →
      arithmetic_compatibility_of_three_comparisons D w δ (mul_eq_map_inv_of_inv_eq i u) = (scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq i u) * w_arith.LevelSeven_1.f670928 D w (mul_eq_map_inv_of_inv_eq i u)) ^ 6 *
        w_arith.LevelSeven_1.valuation_threshold_1 D w δ (mul_eq_map_inv_of_inv_eq i u) ^ 8 ∧
      w_arith.LevelSeven_1.valuation_threshold_1 D w δ (mul_eq_map_inv_of_inv_eq i u) < scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq i u) * w_arith.LevelSeven_1.f670928 D w (mul_eq_map_inv_of_inv_eq i u))
    (h_loc_20196 : (∃ R : Subalgebra K F, (∀ g ∈ w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u, g ∈ R ∧ g⁻¹ ∈ R) ∧
        ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R ∧ 0 ≤ sum_109 (w g)) ∨
      ∀ g ∈ valuation_locus D δ q u, g ≠ 0 → w g ≤ 1 → 0 ≤ sum_109 (w g)) :
    0 ≤ sum_109 (scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq i u) / w_arith.LevelSeven_1.f670928 D w (mul_eq_map_inv_of_inv_eq i u)) := by
  have hu' : ∀ k, mul_eq_map_inv_of_inv_eq i u k ≠ 0 := fun k => hu _
  have hw : ∀ k, w (mul_eq_map_inv_of_inv_eq i u k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (hu' k)
  have h_lt_475 : w_arith.LevelSeven_1.f670928 D w (mul_eq_map_inv_of_inv_eq i u) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hz)
  have hne_108 : scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq i u) ≠ 0 := block_ratio_ne_zero_1 w _ hu'
  have h_ne_zero_700 : scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq i u) * w_arith.LevelSeven_1.f670928 D w (mul_eq_map_inv_of_inv_eq i u) ≠ 0 := mul_ne_zero hne_108 h_lt_475
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun l => w (mul_eq_map_inv_of_inv_eq i u l))
  have hnA : n746359 w (mul_eq_map_inv_of_inv_eq i u) = w (mul_eq_map_inv_of_inv_eq i u k) := hk
  obtain ⟨p, hp⟩ : ∃ p, min (max (w (mul_eq_map_inv_of_inv_eq i u 0)) (w (mul_eq_map_inv_of_inv_eq i u 1)))
      (max (w (mul_eq_map_inv_of_inv_eq i u 2)) (w (mul_eq_map_inv_of_inv_eq i u 3))) = w (mul_eq_map_inv_of_inv_eq i u p) := by
    rcases min_choice (max (w (mul_eq_map_inv_of_inv_eq i u 0)) (w (mul_eq_map_inv_of_inv_eq i u 1)))
      (max (w (mul_eq_map_inv_of_inv_eq i u 2)) (w (mul_eq_map_inv_of_inv_eq i u 3))) with h | h <;> rw [h]
    · rcases max_choice (w (mul_eq_map_inv_of_inv_eq i u 0)) (w (mul_eq_map_inv_of_inv_eq i u 1)) with h' | h' <;> rw [h']
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    · rcases max_choice (w (mul_eq_map_inv_of_inv_eq i u 2)) (w (mul_eq_map_inv_of_inv_eq i u 3)) with h' | h' <;> rw [h']
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩]
  have h_loc_4782 : scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq i u) = w (mul_eq_map_inv_of_inv_eq i u p / mul_eq_map_inv_of_inv_eq i u k) := by
    rw [scaled_from_cols_weight_le, hp, hnA, map_div₀]
  have h_loc_22142 : w (mul_eq_map_inv_of_inv_eq i u p / mul_eq_map_inv_of_inv_eq i u k) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (hw k)), ← hnA]
    exact Finset.le_sup (f := fun l => w (mul_eq_map_inv_of_inv_eq i u l)) (Finset.mem_univ p)
  obtain ⟨⟨ist_101, derivation_coordinate_eq_sum⟩, -, hij⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w (mul_eq_map_inv_of_inv_eq i u) c.1 c.2)
  have h_loc_927 : w_arith.LevelSeven_1.f670928 D w (mul_eq_map_inv_of_inv_eq i u) = w (mul_eq_map_inv_of_inv_eq i u ist_101 * mul_eq_map_inv_of_inv_eq i u derivation_coordinate_eq_sum *
      exists_integral_adjoint_separator D (mul_eq_map_inv_of_inv_eq i u ist_101 / mul_eq_map_inv_of_inv_eq i u derivation_coordinate_eq_sum) ^ 7 / mul_eq_map_inv_of_inv_eq i u k ^ 2) := by
    have e : w_arith.LevelSeven_1.f670928 D w (mul_eq_map_inv_of_inv_eq i u) = pp D w (mul_eq_map_inv_of_inv_eq i u) ist_101 derivation_coordinate_eq_sum := hij
    rw [e, pp, hnA, map_div₀, map_pow]
  have hom : exists_integral_adjoint_separator D (mul_eq_map_inv_of_inv_eq i u ist_101 / mul_eq_map_inv_of_inv_eq i u derivation_coordinate_eq_sum) ≠ 0 := by
    intro h0; apply h_lt_475; rw [h_loc_927, h0]; simp
  have aev_102 : 0 ≤ sum_109 (scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq i u)) := by
    rw [h_loc_4782]
    rcases h_loc_20196 with ⟨R, hb, hc⟩ | hg
    · refine (hc _ ?_).2.2
      rw [div_eq_mul_inv]
      exact R.mul_mem (hb _ (Or.inl ⟨_, rfl⟩)).1 (hb _ (Or.inl ⟨_, rfl⟩)).2
    · exact hg _ (level_seven_fiberwise_relation.coordinate_ratio_mem_locus D u hu _ _ δ q) (div_ne_zero (hu' p) (hu' k)) h_loc_22142
  have lie_weight_generator : sum_109 (scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq i u) * w_arith.LevelSeven_1.f670928 D w (mul_eq_map_inv_of_inv_eq i u)) ≤ 0 := by
    by_cases hN : SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i u)
    · obtain ⟨hR, hlt⟩ := h_loc_25078 hN
      have h_ne_zero_1034 : w_arith.LevelSeven_1.valuation_threshold_1 D w δ (mul_eq_map_inv_of_inv_eq i u) ≠ 0 := by
        intro h0; apply h_loc_21076; rw [hR, h0]; simp
      rw [hR, level_seven_fiberwise_relation.mul_103 (pow_ne_zero _ h_ne_zero_700) (pow_ne_zero _ h_ne_zero_1034), neg_lex_second_pow_of_ne_zero h_ne_zero_700,
        neg_lex_second_pow_of_ne_zero h_ne_zero_1034] at exists_chain_preimage
      push_cast at exists_chain_preimage
      have h_loc_23740 : w_arith.LevelSeven_1.valuation_threshold_1 D w δ (mul_eq_map_inv_of_inv_eq i u) =
          w ((∏ l, mul_eq_map_inv_of_inv_eq i u l) * w_arith.LevelSeven_1.distinguished_field_element_5 D δ (mul_eq_map_inv_of_inv_eq i u) ^ 7 * mul_eq_map_inv_of_inv_eq i u k ^ 3) := by
        rw [w_arith.LevelSeven_1.valuation_threshold_1, if_pos hN, hnA, ← map_pow, ← Valuation.map_mul]
      have blo_104 : w_arith.LevelSeven_1.distinguished_field_element_5 D δ (mul_eq_map_inv_of_inv_eq i u) ≠ 0 := by
        intro h0; apply h_ne_zero_1034; rw [h_loc_23740, h0]; simp
      rcases h_loc_20196 with ⟨R, hb, hc⟩ | hg
      · have hU : ∀ l, mul_eq_map_inv_of_inv_eq i u l ∈ R ∧ (mul_eq_map_inv_of_inv_eq i u l)⁻¹ ∈ R := fun l => hb _ (Or.inl ⟨_, rfl⟩)
        have hS : mul_eq_map_inv_of_inv_eq i u 0 + mul_eq_map_inv_of_inv_eq i u 1 ∈ R ∧ (mul_eq_map_inv_of_inv_eq i u 0 + mul_eq_map_inv_of_inv_eq i u 1)⁻¹ ∈ R :=
          hb _ (Or.inr ⟨_, _, rfl⟩)
        have height_ratio_le : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb' => by
          rw [div_eq_mul_inv]; exact R.mul_mem ha hb'
        have h2 : (2 : F)⁻¹ ∈ R := by
          have := R.algebraMap_mem ((2 : K)⁻¹); rwa [map_inv₀, map_ofNat] at this
        have hg1 : mul_eq_map_inv_of_inv_eq i u 1 / mul_eq_map_inv_of_inv_eq i u 3 ∈ R := height_ratio_le _ _ (hU 1).1 (hU 3).2
        have h_loc_6483 : (mul_eq_map_inv_of_inv_eq i u 1 / mul_eq_map_inv_of_inv_eq i u 3)⁻¹ ∈ R := by
          rw [inv_div]; exact height_ratio_le _ _ (hU 3).1 (hU 1).2
        have h_le_3732 : (mul_eq_map_inv_of_inv_eq i u 0 + mul_eq_map_inv_of_inv_eq i u 1) / mul_eq_map_inv_of_inv_eq i u 3 ∈ R := height_ratio_le _ _ hS.1 (hU 3).2
        have h_loc_10906 : ((mul_eq_map_inv_of_inv_eq i u 0 + mul_eq_map_inv_of_inv_eq i u 1) / mul_eq_map_inv_of_inv_eq i u 3)⁻¹ ∈ R := by
          rw [inv_div]; exact height_ratio_le _ _ (hU 3).1 hS.2
        have h_loc_14141 : w_arith.LevelSeven_1.distinguished_field_element_5 D δ (mul_eq_map_inv_of_inv_eq i u) ∈ R := by
          unfold w_arith.LevelSeven_1.distinguished_field_element_5 w_arith.LevelSeven_1.sec_103 w_arith.PolyValuations.symbol
          refine height_ratio_le _ _ (R.mul_mem hS.1 (height_ratio_le _ _ (height_ratio_le _ _ (R.sub_mem
            (R.mul_mem (hc _ hg1).2.1 (hc _ h_le_3732).1) (R.mul_mem (hc _ h_le_3732).2.1 (hc _ hg1).1)) ?_)
            h2)) ?_
          · rw [mul_inv]; exact R.mul_mem h_loc_6483 h_loc_10906
          · rw [mul_inv]; exact R.mul_mem (hU 1).2 (hU 3).2
        have hj : 0 ≤ sum_109 (w_arith.LevelSeven_1.valuation_threshold_1 D w δ (mul_eq_map_inv_of_inv_eq i u)) := by
          rw [h_loc_23740]
          exact (hc _ (R.mul_mem (R.mul_mem (R.prod_mem fun l _ => (hU l).1) (R.pow_mem h_loc_14141 _))
            (R.pow_mem (hU k).1 _))).2.2
        omega
      · have hL : ∀ l, mul_eq_map_inv_of_inv_eq i u l ∈
            (w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => w_arith.LevelSeven_1.valuation_parameters D δ q (u ∘ σ)) :=
          fun l => List.mem_append_left _ (level_seven_fiberwise_relation.coordinate_mem_relation_space D δ u _)
        have h_loc_11438 : w_arith.LevelSeven_1.distinguished_field_element_5 D δ (mul_eq_map_inv_of_inv_eq i u) ∈
            (w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => w_arith.LevelSeven_1.valuation_parameters D δ q (u ∘ σ)) := by
          refine List.mem_append_left _ ?_
          unfold w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations
          exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)
        have h_mem_1949 : exists_integral_adjoint_separator D (mul_eq_map_inv_of_inv_eq i u ist_101 / mul_eq_map_inv_of_inv_eq i u derivation_coordinate_eq_sum) ∈
            (w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => w_arith.LevelSeven_1.valuation_parameters D δ q (u ∘ σ)) := by
          refine List.mem_append_left _ ?_
          unfold w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations
          refine List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.2 ⟨(swap 1 i.succ) ist_101, List.mem_finRange _, ?_⟩))
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_ofFn.2 ⟨(swap 1 i.succ) derivation_coordinate_eq_sum, rfl⟩))
        have h1 : (1 : F) ∈ bounded_multi_indices 0
            (w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => w_arith.LevelSeven_1.valuation_parameters D δ q (u ∘ σ)) :=
          ⟨0, fun s => by simp, by simp⟩
        have hm0 := mul_zpow_mem_bounded_multi_indices h1 (hL 0) (hu' 0) 1
        have hm1 := mul_zpow_mem_bounded_multi_indices hm0 (hL 1) (hu' 1) 1
        have par_101 := mul_zpow_mem_bounded_multi_indices hm1 (hL 2) (hu' 2) 1
        have thr_100 := mul_zpow_mem_bounded_multi_indices par_101 (hL 3) (hu' 3) 1
        have h_le_1907 := mul_zpow_mem_bounded_multi_indices thr_100 h_loc_11438 blo_104 7
        have h_loc_9908 := mul_zpow_mem_bounded_multi_indices h_le_1907 (hL k) (hu' k) 6
        have h_loc_20933 := mul_zpow_mem_bounded_multi_indices h_loc_9908 (hL p) (hu' p) (-1)
        have h_le_2842 := mul_zpow_mem_bounded_multi_indices h_loc_20933 (hL ist_101) (hu' ist_101) (-1)
        have h_loc_17294 := mul_zpow_mem_bounded_multi_indices h_le_2842 (hL derivation_coordinate_eq_sum) (hu' derivation_coordinate_eq_sum) (-1)
        have hm := mul_zpow_mem_bounded_multi_indices h_loc_17294 h_mem_1949 hom (-7)
        have h_le_1907 := bounded_indices_weaken (M := 400) (by norm_num) hm
        have heq : (1 : F) * mul_eq_map_inv_of_inv_eq i u 0 ^ (1 : ℤ) * mul_eq_map_inv_of_inv_eq i u 1 ^ (1 : ℤ) * mul_eq_map_inv_of_inv_eq i u 2 ^ (1 : ℤ) *
            mul_eq_map_inv_of_inv_eq i u 3 ^ (1 : ℤ) * w_arith.LevelSeven_1.distinguished_field_element_5 D δ (mul_eq_map_inv_of_inv_eq i u) ^ (7 : ℤ) *
            mul_eq_map_inv_of_inv_eq i u k ^ (6 : ℤ) * mul_eq_map_inv_of_inv_eq i u p ^ (-1 : ℤ) * mul_eq_map_inv_of_inv_eq i u ist_101 ^ (-1 : ℤ) *
            mul_eq_map_inv_of_inv_eq i u derivation_coordinate_eq_sum ^ (-1 : ℤ) * exists_integral_adjoint_separator D (mul_eq_map_inv_of_inv_eq i u ist_101 / mul_eq_map_inv_of_inv_eq i u derivation_coordinate_eq_sum) ^ (-7 : ℤ) =
            ((∏ l, mul_eq_map_inv_of_inv_eq i u l) * w_arith.LevelSeven_1.distinguished_field_element_5 D δ (mul_eq_map_inv_of_inv_eq i u) ^ 7 * mul_eq_map_inv_of_inv_eq i u k ^ 3) /
            (mul_eq_map_inv_of_inv_eq i u p / mul_eq_map_inv_of_inv_eq i u k * (mul_eq_map_inv_of_inv_eq i u ist_101 * mul_eq_map_inv_of_inv_eq i u derivation_coordinate_eq_sum *
              exists_integral_adjoint_separator D (mul_eq_map_inv_of_inv_eq i u ist_101 / mul_eq_map_inv_of_inv_eq i u derivation_coordinate_eq_sum) ^ 7 / mul_eq_map_inv_of_inv_eq i u k ^ 2)) := by
          rw [Fin.prod_univ_four]
          have := hu' 0; have := hu' 1; have := hu' 2; have := hu' 3; have := hu' k
          have := hu' p; have := hu' ist_101; have := hu' derivation_coordinate_eq_sum
          simp only [zpow_neg, zpow_ofNat]
          field_simp
        have h_loc_18451 : w (((∏ l, mul_eq_map_inv_of_inv_eq i u l) * w_arith.LevelSeven_1.distinguished_field_element_5 D δ (mul_eq_map_inv_of_inv_eq i u) ^ 7 * mul_eq_map_inv_of_inv_eq i u k ^ 3) /
            (mul_eq_map_inv_of_inv_eq i u p / mul_eq_map_inv_of_inv_eq i u k * (mul_eq_map_inv_of_inv_eq i u ist_101 * mul_eq_map_inv_of_inv_eq i u derivation_coordinate_eq_sum *
              exists_integral_adjoint_separator D (mul_eq_map_inv_of_inv_eq i u ist_101 / mul_eq_map_inv_of_inv_eq i u derivation_coordinate_eq_sum) ^ 7 / mul_eq_map_inv_of_inv_eq i u k ^ 2))) =
            w_arith.LevelSeven_1.valuation_threshold_1 D w δ (mul_eq_map_inv_of_inv_eq i u) / (scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq i u) * w_arith.LevelSeven_1.f670928 D w (mul_eq_map_inv_of_inv_eq i u)) := by
          rw [map_div₀, ← h_loc_23740, Valuation.map_mul, ← h_loc_4782, ← h_loc_927]
        have h_lt_299 := hlt
        rw [← div_lt_one₀ (zero_lt_iff.2 h_ne_zero_700), ← h_loc_18451] at h_lt_299
        have hg0 : ((∏ l, mul_eq_map_inv_of_inv_eq i u l) * w_arith.LevelSeven_1.distinguished_field_element_5 D δ (mul_eq_map_inv_of_inv_eq i u) ^ 7 * mul_eq_map_inv_of_inv_eq i u k ^ 3) /
            (mul_eq_map_inv_of_inv_eq i u p / mul_eq_map_inv_of_inv_eq i u k * (mul_eq_map_inv_of_inv_eq i u ist_101 * mul_eq_map_inv_of_inv_eq i u derivation_coordinate_eq_sum *
              exists_integral_adjoint_separator D (mul_eq_map_inv_of_inv_eq i u ist_101 / mul_eq_map_inv_of_inv_eq i u derivation_coordinate_eq_sum) ^ 7 / mul_eq_map_inv_of_inv_eq i u k ^ 2)) ≠ 0 := by
          intro h0; rw [h0, map_zero] at h_loc_18451; exact div_ne_zero h_ne_zero_1034 h_ne_zero_700 h_loc_18451.symm
        have finite_criterion_of_specialization := hg _ (by rw [← heq]; exact h_le_1907) hg0 h_lt_299.le
        rw [h_loc_18451, order_div h_ne_zero_1034 h_ne_zero_700] at finite_criterion_of_specialization
        omega
    · have hR := hNN hN
      rw [hR, neg_lex_second_pow_of_ne_zero h_ne_zero_700] at exists_chain_preimage
      push_cast at exists_chain_preimage
      omega
  rw [order_div hne_108 h_lt_475]
  rw [level_seven_fiberwise_relation.mul_103 hne_108 h_lt_475] at lie_weight_generator
  omega

theorem four_coordinate_local_estimate (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) (σ : Perm (Fin 4)) (x : C.V)
    (d : (C.S x).Dir) (hd : ¬ ∃ e', C.Edge ⟨x, d⟩ e')
    (hei_109 : wit_100 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u)
    (hz : w_arith.LevelSeven_1.o153732 D ((C.S x).w d) (u ∘ σ) < w_arith.LevelSeven_1.f670928 D ((C.S x).w d) u) :
    0 ≤ sum_109 (scaled_from_cols_weight_le ((C.S x).w d) (u ∘ σ) / w_arith.LevelSeven_1.f670928 D ((C.S x).w d) (u ∘ σ)) := by
  obtain ⟨-, h_loc_15387, -, -, -, h_loc_16795⟩ := hG.1
  have hu : ∀ k, u k ≠ 0 := hme_100.ne
  have exists_norm_reduction : (C.S x).w d 2 < 1 := by
    have h := level_seven_fiberwise_relation.dir_102 (C.S x) d (g := (2 : F)) (h := 1)
      (by simpa using (C.S x).small)
    simpa using h
  obtain ⟨i, a, b, c, hσ⟩ := exists_block_swap_decomposition σ
  obtain ⟨h_arg_7138, h_arg_10623⟩ := block_swap_action D ((C.S x).w d) (mul_eq_map_inv_of_inv_eq i u) a b c
  have hcomp : u ∘ ⇑σ = mul_eq_map_inv_of_inv_eq i u ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4)) := by
    rw [hσ, Perm.coe_mul]; rfl
  have hτ : mul_eq_map_inv_of_inv_eq i u = u ∘ ⇑(swap 1 i.succ : Perm (Fin 4)) := rfl
  have h_loc_10622 : w_arith.LevelSeven_1.Com_101 D (mul_eq_map_inv_of_inv_eq i u) := by
    rw [hτ]; exact generic_relations_comp hme_100 _
  have h_le_3187 : w_arith.LevelSeven_1.f670928 D ((C.S x).w d) (mul_eq_map_inv_of_inv_eq i u) = w_arith.LevelSeven_1.f670928 D ((C.S x).w d) u := by
    rw [hτ]; exact invariant_comp_perm D _ u _
  have hS := h_loc_15387 K F D u hme_100 ((C.S x).w d) ((C.S x).δ d) (C.q x d) exists_norm_reduction ((C.S x).ap d)
    (C.frob x d)
  have h_loc_4634 : arithmetic_compatibility_of_three_comparisons D ((C.S x).w d) ((C.S x).δ d) (mul_eq_map_inv_of_inv_eq i u) = arithmetic_compatibility_of_three_comparisons D ((C.S x).w d) ((C.S x).δ d) u := by
    rw [hτ]; exact hS.2.1 _
  have hz' : w_arith.LevelSeven_1.o153732 D ((C.S x).w d) (mul_eq_map_inv_of_inv_eq i u) <
      w_arith.LevelSeven_1.f670928 D ((C.S x).w d) (mul_eq_map_inv_of_inv_eq i u) := by
    rw [h_le_3187, ← h_arg_10623, ← hcomp]; exact hz
  have h_loc_3292 : wit_100 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (mul_eq_map_inv_of_inv_eq i u) :=
    subspace_condition_of_bound_eq hei_109 (swap 1 i.succ) (hS.2.1 _)
  obtain ⟨-, hNN, h_loc_25078⟩ := h_loc_16795 K F D (mul_eq_map_inv_of_inv_eq i u) h_loc_10622 _ _ _ exists_norm_reduction ((C.S x).ap d) (C.frob x d)
    h_loc_3292 hz'
  have exists_chain_preimage : sum_109 (arithmetic_compatibility_of_three_comparisons D ((C.S x).w d) ((C.S x).δ d) (mul_eq_map_inv_of_inv_eq i u)) = 0 := by
    rw [h_loc_4634]; exact (hT.2 x).1 d
  have h_loc_21076 : arithmetic_compatibility_of_three_comparisons D ((C.S x).w d) ((C.S x).δ d) (mul_eq_map_inv_of_inv_eq i u) ≠ 0 := by rw [h_loc_4634]; exact hS.1
  have h_loc_20196 : (∃ R : Subalgebra K F, (∀ g ∈ w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u, g ∈ R ∧ g⁻¹ ∈ R) ∧
        ∀ g ∈ R, D g ∈ R ∧ (C.S x).δ d g ∈ R ∧ 0 ≤ sum_109 ((C.S x).w d g)) ∨
      ∀ g ∈ valuation_locus D ((C.S x).δ d) (C.q x d) u, g ≠ 0 → (C.S x).w d g ≤ 1 →
        0 ≤ sum_109 ((C.S x).w d g) := by
    rcases C.kinds x d with hE | ⟨R, hb, hc⟩ | ⟨v, wed_100, -, -, -, h_loc_5629⟩
    · exact absurd hE hd
    · exact .inl ⟨R, fun g hg => hb g (hB hg),
        fun g hg => ⟨(hc g hg).1, (hc g hg).2.1, (hc g hg).2.2.2⟩⟩
    · refine .inr fun g hg hg0 hle => ?_
      obtain ⟨h1, h2⟩ := h_loc_5629 g hg
      have height_cons_one_le_sum : v g ≠ 0 := (Valuation.ne_zero_iff _).2 hg0
      have hv1 := h2 hle
      rw [h1]
      rw [level_seven_fiberwise_relation.weight_le_of_valuation_le height_cons_one_le_sum one_ne_zero] at hv1
      rcases hv1 with h | ⟨-, h⟩
      · rw [wed_100.1 g, level_seven_fiberwise_relation.multiplier_one] at h; exact absurd h (lt_irrefl _)
      · rwa [level_seven_fiberwise_relation.order_one_of_is_big_o] at h
  have h_loc_9143 := local_lt_height_of_reindex D u hu ((C.S x).w d) ((C.S x).δ d) (C.q x d) i hz'
    h_loc_21076 exists_chain_preimage (fun h => (hNN h).2) (fun h => ⟨(h_loc_25078 h).1, (h_loc_25078 h).2.1⟩) h_loc_20196
  rw [hcomp, h_arg_7138, invariant_comp_perm]
  exact h_loc_9143

theorem separator_sub_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g / h) = exists_integral_adjoint_separator D g - exists_integral_adjoint_separator D h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem log_deriv_difference_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (k l : Fin 4) :
    pp D v a k l = v (a k) * v (a l) * v (exists_integral_adjoint_separator D (a k) - exists_integral_adjoint_separator D (a l)) ^ 7 / n746359 v a ^ 2 := by
  unfold pp
  rw [separator_sub_bound D (ha k) (ha l), Valuation.map_mul, Valuation.map_mul,
    Valuation.map_pow]

theorem coordinate_max_eq_1 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) :
    n746359 v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)

theorem pair_deriv_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (h1 : v (exists_integral_adjoint_separator D (a 2) - exists_integral_adjoint_separator D (a 3)) < v (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 3)))
    (h2 : v (exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 1)) < v (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 3)))
    (h3 : v (a 0 * a 1 * (exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 1)) ^ 7) <
      v (a 1 * a 3 * (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 3)) ^ 7))
    (h4 : v (a 2 * a 3 * (exists_integral_adjoint_separator D (a 2) - exists_integral_adjoint_separator D (a 3)) ^ 7) <
      v (a 1 * a 3 * (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 3)) ^ 7)) :
    w_arith.LevelSeven_1.f670928 D v a = scaled_from_cols_weight_le v a * v (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 3)) ^ 7 := by
  obtain ⟨m, hm⟩ : ∃ m, v (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 3)) = m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, max (v (a 0)) (v (a 1)) = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, max (v (a 2)) (v (a 3)) = Q := ⟨_, rfl⟩
  have hN : n746359 v a = max P Q := by rw [coordinate_max_eq_1, hP, hQ]
  have h_ne_zero_368 : Q ≠ 0 := by
    rw [← hQ]
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (ha 2)))
      (le_max_left _ _))
  have first_period_eq : max P Q ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_ne_zero_368) (le_max_right _ _))
  have lie_103 : n746359 v a ≠ 0 := by rw [hN]; exact first_period_eq
  have hle_128 : v (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 2)) = m := by
    rw [show exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 2) = (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 3)) - (exists_integral_adjoint_separator D (a 2) - exists_integral_adjoint_separator D (a 3))
      by ring, Valuation.map_sub_eq_of_lt_left v h1, hm]
  have hlo_114 : v (exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 3)) = m := by
    rw [show exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 3) = (exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 1)) + (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 3))
      by ring, Valuation.map_add_eq_of_lt_right v h2, hm]
  have h_loc_1488 : v (exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 2)) = m := by
    rw [show exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 2) = (exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 1)) + (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 2))
      by ring, Valuation.map_add_eq_of_lt_right v (by rw [hle_128, ← hm]; exact h2), hle_128]
  have h_loc_21176 : v (exists_integral_adjoint_separator D (a 2) - exists_integral_adjoint_separator D (a 0)) = m := by rw [Valuation.map_sub_swap, h_loc_1488]
  have h_le_3418 : v (exists_integral_adjoint_separator D (a 3) - exists_integral_adjoint_separator D (a 0)) = m := by rw [Valuation.map_sub_swap, hlo_114]
  have h_loc_17239 : v (exists_integral_adjoint_separator D (a 2) - exists_integral_adjoint_separator D (a 1)) = m := by rw [Valuation.map_sub_swap, hle_128]
  have h_le_5410 : v (exists_integral_adjoint_separator D (a 3) - exists_integral_adjoint_separator D (a 1)) = m := by rw [Valuation.map_sub_swap, hm]
  have weighted_bounds_indicator : v (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 0)) = v (exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 1)) :=
    Valuation.map_sub_swap _ _ _
  have h_loc_19026 : v (exists_integral_adjoint_separator D (a 3) - exists_integral_adjoint_separator D (a 2)) = v (exists_integral_adjoint_separator D (a 2) - exists_integral_adjoint_separator D (a 3)) :=
    Valuation.map_sub_swap _ _ _
  simp only [Valuation.map_mul, Valuation.map_pow, hm] at h3 h4
  have p0 : v (a 0) ≤ P := hP ▸ le_max_left _ _
  have p1 : v (a 1) ≤ P := hP ▸ le_max_right _ _
  have definable_formula_exists_arrays : v (a 2) ≤ Q := hQ ▸ le_max_left _ _
  have eva_104 : v (a 3) ≤ Q := hQ ▸ le_max_right _ _
  have h13 : v (a 1) * v (a 3) * m ^ 7 ≤ P * Q * m ^ 7 := mul_le_mul' (mul_le_mul' p1 eva_104) le_rfl
  have hX : ∀ k l : Fin 4,
      v (a k) * v (a l) * v (exists_integral_adjoint_separator D (a k) - exists_integral_adjoint_separator D (a l)) ^ 7 ≤ P * Q * m ^ 7 := by
    intro k l
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    first
      | (rw [sub_self, Valuation.map_zero, zero_pow (by norm_num), mul_zero]; exact zero_le)
      | exact (h3.trans_le h13).le
      | (rw [weighted_bounds_indicator, mul_comm (v (a 1))]; exact (h3.trans_le h13).le)
      | exact (h4.trans_le h13).le
      | (rw [h_loc_19026, mul_comm (v (a 3))]; exact (h4.trans_le h13).le)
      | (rw [h_loc_1488]; exact mul_le_mul' (mul_le_mul' p0 definable_formula_exists_arrays) le_rfl)
      | (rw [hlo_114]; exact mul_le_mul' (mul_le_mul' p0 eva_104) le_rfl)
      | (rw [hle_128]; exact mul_le_mul' (mul_le_mul' p1 definable_formula_exists_arrays) le_rfl)
      | (rw [hm]; exact h13)
      | (rw [h_loc_21176, mul_comm (v (a 2))]; exact mul_le_mul' (mul_le_mul' p0 definable_formula_exists_arrays) le_rfl)
      | (rw [h_le_3418, mul_comm (v (a 3))]; exact mul_le_mul' (mul_le_mul' p0 eva_104) le_rfl)
      | (rw [h_loc_17239, mul_comm (v (a 2))]; exact mul_le_mul' (mul_le_mul' p1 definable_formula_exists_arrays) le_rfl)
      | (rw [h_le_5410, mul_comm (v (a 3))]; exact h13)
  have aev_102 : scaled_from_cols_weight_le v a * m ^ 7 = P * Q * m ^ 7 / n746359 v a ^ 2 := by
    unfold scaled_from_cols_weight_le
    rw [hP, hQ, hN, ← min_mul_max P Q]
    field_simp
  rw [hm, aev_102]
  unfold w_arith.LevelSeven_1.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [log_deriv_difference_estimate D v a ha]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 lie_103))).2 (hX c.1 c.2)
  · rcases max_choice (v (a 0)) (v (a 1)) with hi | hi <;> rw [hP] at hi <;>
    rcases max_choice (v (a 2)) (v (a 3)) with hj | hj <;> rw [hQ] at hj
    · refine Finset.le_sup_of_le (Finset.mem_univ ((0, 2) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 0 2
      rw [log_deriv_difference_estimate D v a ha, h_loc_1488, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((0, 3) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 0 3
      rw [log_deriv_difference_estimate D v a ha, hlo_114, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((1, 2) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 1 2
      rw [log_deriv_difference_estimate D v a ha, hle_128, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 1 3
      rw [log_deriv_difference_estimate D v a ha, hm, ← hi, ← hj]

theorem maximal_second_block_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (hei_103 : v (a 0) = v (a 1)) (h_lt_1285 : v (a 0) < n746359 v a) (h2 : v (a 2) = n746359 v a)
    (h3 : v (a 3) = n746359 v a)
    (ht : w_arith.LevelSeven_1.o153732 D v a < scaled_from_cols_weight_le v a ^ 2 * w_arith.LevelSeven_1.f670928 D v a) :
    v (exists_integral_adjoint_separator D (a 2) - exists_integral_adjoint_separator D (a 3)) < v (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 3)) ∧
    v (exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 1)) < v (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 3)) ∧
    v (a 0 * a 1 * (exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 1)) ^ 7) <
      v (a 1 * a 3 * (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 3)) ^ 7) ∧
    v (a 2 * a 3 * (exists_integral_adjoint_separator D (a 2) - exists_integral_adjoint_separator D (a 3)) ^ 7) <
      v (a 1 * a 3 * (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 3)) ^ 7) := by
  have hpp := log_deriv_difference_estimate D v a ha
  obtain ⟨N, hN⟩ : ∃ N, n746359 v a = N := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, v (a 0) = s := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, v (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 3)) = B := ⟨_, rfl⟩
  obtain ⟨decode_assignment, number_field_polynomial_4⟩ : ∃ E, v (exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 1)) = E := ⟨_, rfl⟩
  obtain ⟨E2, double_block_equiv_1⟩ : ∃ E, v (exists_integral_adjoint_separator D (a 2) - exists_integral_adjoint_separator D (a 3)) = E := ⟨_, rfl⟩
  rw [hN] at h_lt_1285 h2 h3 hpp
  rw [hs] at hei_103 h_lt_1285
  have lie_103 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff v).2 (ha 2)
  have hs0 : s ≠ 0 := by rw [← hs]; exact (Valuation.ne_zero_iff v).2 (ha 0)
  have h_lt_359 : 0 < N := zero_lt_iff.2 lie_103
  have aev_102 : scaled_from_cols_weight_le v a = s / N := by
    unfold scaled_from_cols_weight_le
    rw [hs, ← hei_103, h2, h3, max_self, max_self, min_eq_left h_lt_1285.le, hN]
  have hr1 : s / N ≤ 1 := (div_le_one₀ h_lt_359).2 h_lt_1285.le
  have prime_value_eq_inv : pp D v a 0 1 = (s / N) ^ 2 * decode_assignment ^ 7 := by
    rw [hpp, hs, ← hei_103, number_field_polynomial_4]; field_simp
  have h_loc_2733 : pp D v a 1 0 = pp D v a 0 1 := by
    rw [hpp, hpp, Valuation.map_sub_swap, mul_comm (v (a 1))]
  have h_le_8510 : pp D v a 2 3 = E2 ^ 7 := by
    rw [hpp, h2, h3, double_block_equiv_1]; field_simp
  have h_le_8720 : pp D v a 3 2 = pp D v a 2 3 := by
    rw [hpp, hpp, Valuation.map_sub_swap, mul_comm (v (a 3))]
  obtain ⟨μ, hμ⟩ : ∃ μ, max B (max decode_assignment E2) = μ := ⟨_, rfl⟩
  have add_le_of_power_bounds : B ≤ μ := hμ ▸ le_max_left _ _
  have h_le_1553 : decode_assignment ≤ μ := hμ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have h_le_1787 : E2 ≤ μ := hμ ▸ (le_max_right _ _).trans (le_max_right _ _)
  have h_le_4835 : v (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 2)) ≤ μ := by
    rw [show exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 2) = (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 3)) - (exists_integral_adjoint_separator D (a 2) - exists_integral_adjoint_separator D (a 3))
      by ring]
    exact (Valuation.map_sub v _ _).trans (max_le (hB ▸ add_le_of_power_bounds) (double_block_equiv_1 ▸ h_le_1787))
  have h_le_387 : v (exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 3)) ≤ μ := by
    rw [show exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 3) = (exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 1)) + (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 3))
      by ring]
    exact (Valuation.map_add v _ _).trans (max_le (number_field_polynomial_4 ▸ h_le_1553) (hB ▸ add_le_of_power_bounds))
  have h_le_4935 : v (exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 2)) ≤ μ := by
    rw [show exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 2) = (exists_integral_adjoint_separator D (a 0) - exists_integral_adjoint_separator D (a 1)) + (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 2))
      by ring]
    exact (Valuation.map_add v _ _).trans (max_le (number_field_polynomial_4 ▸ h_le_1553) h_le_4835)
  have h_le_5429 : v (exists_integral_adjoint_separator D (a 1) - exists_integral_adjoint_separator D (a 3)) ≤ μ := hB ▸ add_le_of_power_bounds
  have cr : ∀ k l : Fin 4, v (a k) * v (a l) = s * N →
      pp D v a k l = s / N * v (exists_integral_adjoint_separator D (a k) - exists_integral_adjoint_separator D (a l)) ^ 7 := by
    intro k l e
    rw [hpp, e]; field_simp
  have h_loc_1415 : ∀ k l : Fin 4, v (exists_integral_adjoint_separator D (a k) - exists_integral_adjoint_separator D (a l)) ≤ μ → v (a k) * v (a l) = s * N →
      pp D v a k l ≤ max (w_arith.LevelSeven_1.o153732 D v a) (s / N * μ ^ 7) := by
    intro k l z e
    rw [cr k l e]
    exact le_max_of_le_right (mul_le_mul' le_rfl (pow_le_pow_left' z 7))
  have h_loc_22288 : ∀ k l : Fin 4, v (exists_integral_adjoint_separator D (a l) - exists_integral_adjoint_separator D (a k)) ≤ μ → v (a l) * v (a k) = s * N →
      pp D v a k l ≤ max (w_arith.LevelSeven_1.o153732 D v a) (s / N * μ ^ 7) := by
    intro k l z e
    exact h_loc_1415 k l (by rw [Valuation.map_sub_swap]; exact z) (by rw [mul_comm]; exact e)
  have h_loc_7068 : v (a 0) * v (a 2) = s * N := by rw [hs, h2]
  have h_loc_24590 : v (a 0) * v (a 3) = s * N := by rw [hs, h3]
  have h_loc_20796 : v (a 1) * v (a 2) = s * N := by rw [← hei_103, h2]
  have h_loc_12645 : v (a 1) * v (a 3) = s * N := by rw [← hei_103, h3]
  have hep : w_arith.LevelSeven_1.f670928 D v a ≤ max (w_arith.LevelSeven_1.o153732 D v a) (s / N * μ ^ 7) := by
    unfold w_arith.LevelSeven_1.f670928
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨k, l⟩ := c
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    first
      | (rw [hpp, sub_self, Valuation.map_zero, zero_pow (by norm_num), mul_zero, zero_div]
         exact zero_le)
      | exact le_max_of_le_left (le_max_left _ _)
      | (rw [h_loc_2733]; exact le_max_of_le_left (le_max_left _ _))
      | exact le_max_of_le_left (le_max_right _ _)
      | (rw [h_le_8720]; exact le_max_of_le_left (le_max_right _ _))
      | exact h_loc_1415 0 2 h_le_4935 h_loc_7068
      | exact h_loc_1415 0 3 h_le_387 h_loc_24590
      | exact h_loc_1415 1 2 h_le_4835 h_loc_20796
      | exact h_loc_1415 1 3 h_le_5429 h_loc_12645
      | exact h_loc_22288 2 0 h_le_4935 h_loc_7068
      | exact h_loc_22288 3 0 h_le_387 h_loc_24590
      | exact h_loc_22288 2 1 h_le_4835 h_loc_20796
      | exact h_loc_22288 3 1 h_le_5429 h_loc_12645
  have hsq : (s / N) ^ 2 ≤ 1 := pow_le_one₀ zero_le hr1
  have h_lt_937 : w_arith.LevelSeven_1.o153732 D v a < w_arith.LevelSeven_1.f670928 D v a :=
    ht.trans_le (by rw [aev_102]; exact mul_le_of_le_one_left zero_le hsq)
  have h_lt_1344 : w_arith.LevelSeven_1.f670928 D v a ≤ s / N * μ ^ 7 := by
    rcases le_max_iff.1 hep with h | h
    · exact absurd (h_lt_937.trans_le h) (lt_irrefl _)
    · exact h
  have hnn : w_arith.LevelSeven_1.o153732 D v a < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    calc w_arith.LevelSeven_1.o153732 D v a < scaled_from_cols_weight_le v a ^ 2 * w_arith.LevelSeven_1.f670928 D v a := ht
      _ ≤ (s / N) ^ 2 * (s / N * μ ^ 7) := by rw [aev_102]; exact mul_le_mul' le_rfl h_lt_1344
  have h23 : E2 ^ 7 < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    rw [← h_le_8510]; exact (le_max_right _ _).trans_lt hnn
  have h_ne_zero_1021 : (s / N) ^ 2 * decode_assignment ^ 7 < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    rw [← prime_value_eq_inv]; exact (le_max_left _ _).trans_lt hnn
  have h_le_3760 : decode_assignment ^ 7 < s / N * μ ^ 7 := lt_of_mul_lt_mul_left' h_ne_zero_1021
  have h_le_5377 : E2 ^ 7 < s / N * μ ^ 7 :=
    h23.trans_le (mul_le_of_le_one_left zero_le hsq)
  have h_lt_397 : decode_assignment < μ :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (h_le_3760.trans_le (mul_le_of_le_one_left zero_le hr1))
  have h_lt_848 : E2 < μ :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (h_le_5377.trans_le (mul_le_of_le_one_left zero_le hr1))
  have hμB : μ = B := by
    rcases le_total B (max decode_assignment E2) with h | h
    · have hm : max decode_assignment E2 < μ := max_lt h_lt_397 h_lt_848
      rw [← hμ, max_eq_right h] at hm
      exact absurd hm (lt_irrefl _)
    · rw [← hμ, max_eq_left h]
  rw [hμB] at h_lt_397 h_lt_848 h_le_5377
  refine ⟨by rw [double_block_equiv_1, hB]; exact h_lt_848, by rw [number_field_polynomial_4, hB]; exact h_lt_397, ?_, ?_⟩
  · simp only [Valuation.map_mul, Valuation.map_pow]
    rw [hs, ← hei_103, number_field_polynomial_4, h3, hB]
    calc s * s * decode_assignment ^ 7 < s * s * B ^ 7 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h_lt_397 zero_le (by norm_num))
            (zero_lt_iff.2 (mul_ne_zero hs0 hs0))
      _ ≤ s * N * B ^ 7 := mul_le_mul' (mul_le_mul' le_rfl h_lt_1285.le) le_rfl
  · simp only [Valuation.map_mul, Valuation.map_pow]
    rw [double_block_equiv_1, h2, h3, ← hei_103, hB]
    calc N * N * E2 ^ 7 < N * N * (s / N * B ^ 7) :=
          mul_lt_mul_of_pos_left h_le_5377 (zero_lt_iff.2 (mul_ne_zero lie_103 lie_103))
      _ = s * N * B ^ 7 := by field_simp

theorem center_local_perm_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (σ : Perm (Fin 4))
    (ht : w_arith.LevelSeven_1.o153732 D S.wei_121 (u ∘ σ) < scaled_from_cols_weight_le S.wei_121 (u ∘ σ) ^ 2 * w_arith.LevelSeven_1.f670928 D S.wei_121 (u ∘ σ))
    (hx : valuation_permutation_condition K S.wei_121 u σ) (d : S.Dir) :
    w_arith.LevelSeven_1.f670928 D (S.w d) (u ∘ σ) = scaled_from_cols_weight_le (S.w d) (u ∘ σ) * S.w d (exists_integral_adjoint_separator D (u (σ 1) / u (σ 3))) ^ 7 := by
  have ha : ∀ k, (u ∘ σ) k ≠ 0 := fun k => hme_100.ne (σ k)
  obtain ⟨h2, h3, -⟩ := permuted_coordinates_maximal D u hme_100 S.wei_121 σ hx
  obtain ⟨hei_103, h_lt_1285, -⟩ := hx
  have hn : n746359 S.wei_121 (u ∘ σ) = n746359 S.wei_121 u := valuation_norm_comp_perm S.wei_121 u σ
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := maximal_second_block_estimate D S.wei_121 (u ∘ σ) ha hei_103
    (by rw [hn]; exact h_lt_1285) (by rw [hn]; exact h2) (by rw [hn]; exact h3) ht
  rw [separator_sub_bound D (hme_100.ne (σ 1)) (hme_100.ne (σ 3))]
  exact pair_deriv_difference_bound D (S.w d) (u ∘ σ) ha (dir_102 S d c1) (dir_102 S d c2)
    (dir_102 S d curve_point_vanishing_of_fiber_hypotheses) (dir_102 S d integer_ring_criterion_of_saturation)

end level_seven_fiberwise_comparison


theorem level_seven_fiberwise_comparison (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u)
    (hei_109 : ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuation_permutation_condition K (C.S x).wei_121 u σ) :
    ∀ d, sum_109 ((C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3))) = 0 := by
  have hu : ∀ k, u k ≠ 0 := hme_100.ne
  have ha : ∀ k, (u ∘ σ) k ≠ 0 := fun k => hme_100.ne (σ k)
  have ht : ∀ y : C.V, w_arith.LevelSeven_1.o153732 D (C.S y).wei_121 (u ∘ σ) <
      scaled_from_cols_weight_le (C.S y).wei_121 (u ∘ σ) ^ 2 * w_arith.LevelSeven_1.f670928 D (C.S y).wei_121 (u ∘ σ) := fun y => by
    obtain ⟨q0, hq, hl⟩ := hei_109 y
    exact level_seven_fiberwise_comparison.dyadic_locus_bound hG u hme_100 (C.S y).wei_121 (C.S y).δ0 q0
      (by simpa using (C.S y).small) (C.S y).mul_vec_projection hq hl σ (hz y)
  choose g hg0 mem_bot_of_is_algebraic using fun y => level_seven_fiberwise_comparison.scaled_height_product_bound (C.S y) (u ∘ σ) ha (ht y)
  have key : ∀ (w : Valuation F Γ) (i j : Fin 4), level_seven_fiberwise_comparison.ValuationOperatorBounds D w (u ∘ σ) i j →
      scaled_from_cols_weight_le w (u ∘ σ) / w_arith.LevelSeven_1.f670928 D w (u ∘ σ) = w ((exists_integral_adjoint_separator D ((u ∘ σ) i / (u ∘ σ) j) ^ 7)⁻¹) := by
    intro w i j h
    rw [level_seven_fiberwise_comparison.height_eq_scaled_mul D w (u ∘ σ) ha i j h, map_inv₀, map_pow,
      div_mul_eq_div_div, div_self (level_seven_fiberwise_comparison.block_ratio_ne_zero_1 w _ ha), one_div]
  let val : (Σ y, (C.S y).Dir) → Γ := fun e =>
    scaled_from_cols_weight_le ((C.S e.1).w e.2) (u ∘ σ) / w_arith.LevelSeven_1.f670928 D ((C.S e.1).w e.2) (u ∘ σ)
  have hne_106 : ∀ y, (g y ^ 7)⁻¹ ≠ 0 := fun y => inv_ne_zero (pow_ne_zero _ (hg0 y))
  have com_102 : ∀ y d, val ⟨y, d⟩ = (C.S y).w d ((g y ^ 7)⁻¹) := by
    intro y d
    obtain ⟨i, j, hc, he⟩ := mem_bot_of_is_algebraic y d
    show scaled_from_cols_weight_le ((C.S y).w d) (u ∘ σ) / w_arith.LevelSeven_1.f670928 D ((C.S y).w d) (u ∘ σ) = _
    rw [key _ i j hc, map_inv₀, map_pow, he, map_inv₀, map_pow]
  have h1 : ∀ y d, val ⟨y, d⟩ ≠ 0 → (fun _ : ℝ => True) (eta_100 (val ⟨y, d⟩)) →
      (∀ d', val ⟨y, d'⟩ ≠ 0 ∧ eta_100 (val ⟨y, d'⟩) = eta_100 (val ⟨y, d⟩)) ∧
      ((∀ d', 0 ≤ sum_109 (val ⟨y, d'⟩)) → ∀ d', sum_109 (val ⟨y, d'⟩) = 0) := by
    intro y d _ _
    refine ⟨fun d' => ⟨?_, ?_⟩, fun hpos d' => ?_⟩
    · rw [com_102]; exact (Valuation.ne_zero_iff _).2 (hne_106 y)
    · rw [com_102, com_102, (C.S y).size, (C.S y).size]
    · rw [com_102]
      exact level_seven_fiberwise_comparison.eq_zero_of_finsum_nonpos (f := fun d'' => sum_109 ((C.S y).w d'' ((g y ^ 7)⁻¹)))
        ((C.S y).fin _) (fun d'' => by have := hpos d''; rwa [com_102] at this)
        (le_of_eq ((C.S y).sum _)) d'
  have h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      eta_100 (val e') = eta_100 (val e) - l * sum_109 (val e) := by
    intro e e' he _
    obtain ⟨i, j, hc, he1⟩ := mem_bot_of_is_algebraic e.1 e.2
    have hom : exists_integral_adjoint_separator D (u (σ i) / u (σ j)) ≠ 0 := by
      intro h0
      apply hg0 e.1
      rw [← Valuation.zero_iff ((C.S e.1).w e.2), ← he1]
      show (C.S e.1).w e.2 (exists_integral_adjoint_separator D (u (σ i) / u (σ j))) = 0
      rw [h0, Valuation.map_zero]
    have hc' := level_seven_fiberwise_comparison.edge_perm_comparison u hu C σ he i j hc hom
    have definable_eq : val e = (C.S e.1).w e.2 ((exists_integral_adjoint_separator D (u (σ i) / u (σ j)) ^ 7)⁻¹) := key _ i j hc
    have ve' : val e' = (C.S e'.1).w e'.2 ((exists_integral_adjoint_separator D (u (σ i) / u (σ j)) ^ 7)⁻¹) := key _ i j hc'
    obtain ⟨-, -, l, hl, hT'⟩ := C.edge e e' he
    have hlg := (hT' _ (level_seven_fiberwise_comparison.log_deriv_ratio_mem_locus D u (σ i) (σ j) _ _)).2.1
    have n1 : (C.S e.1).w e.2 (exists_integral_adjoint_separator D (u (σ i) / u (σ j))) ≠ 0 := (Valuation.ne_zero_iff _).2 hom
    have power_growth_estimate_of_le_pow : (C.S e'.1).w e'.2 (exists_integral_adjoint_separator D (u (σ i) / u (σ j))) ≠ 0 := (Valuation.ne_zero_iff _).2 hom
    refine ⟨by rw [ve']; exact (Valuation.ne_zero_iff _).2 (inv_ne_zero (pow_ne_zero _ hom)), l, hl, ?_⟩
    rw [definable_eq, ve', map_inv₀, map_inv₀, map_pow, map_pow, level_seven_fiberwise_comparison.order_inv_eq_neg_1 (pow_ne_zero _ n1),
      level_seven_fiberwise_comparison.order_inv_eq_neg_1 (pow_ne_zero _ power_growth_estimate_of_le_pow), level_seven_fiberwise_comparison.order_inv_of_ne_zero (pow_ne_zero _ n1),
      level_seven_fiberwise_comparison.log_value_pow_2 n1, level_seven_fiberwise_comparison.log_value_pow_2 power_growth_estimate_of_le_pow, level_seven_fiberwise_comparison.neg_lex_second_pow_of_ne_zero n1, hlg]
    push_cast; ring
  have h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ sum_109 (val e) := by
    intro e
    by_cases hE : ∃ e', C.Edge e e'
    · exact .inl hE
    · exact .inr (level_seven_fiberwise_comparison.four_coordinate_local_estimate hG K F D u hme_100 mat_106 B hB C hT σ e.1 e.2 hE
        (level_seven_fiberwise_comparison.rooted_family_perm_bound hG K F D u hme_100 B C hT e.1 e.2)
        (level_seven_fiberwise_comparison.local_lt_height_of_perm (C.S e.1) u σ (hz e.1) e.2))
  obtain ⟨d0⟩ := level_seven_fiberwise_comparison.adapted_family_estimate C hme_100 hB x
  obtain ⟨Y, h_mem_1528, h_arg_10316, hY⟩ := level_seven_fiberwise_comparison.edge_monotone_transfer C val (fun _ => True) (fun _ _ _ _ => trivial)
    h1 h2 h3 (e0 := ⟨x, d0⟩) (by rw [com_102]; exact (Valuation.ne_zero_iff _).2 (hne_106 x)) trivial
  intro d
  have hH := level_seven_fiberwise_comparison.center_local_perm_lt (C.S x) u hme_100 σ (ht x) hx d
  have h_loc_15804 : val ⟨x, d⟩ = ((C.S x).w d (exists_integral_adjoint_separator D (u (σ 1) / u (σ 3))) ^ 7)⁻¹ := by
    show scaled_from_cols_weight_le ((C.S x).w d) (u ∘ σ) / w_arith.LevelSeven_1.f670928 D ((C.S x).w d) (u ∘ σ) = _
    rw [hH, div_mul_eq_div_div, div_self (level_seven_fiberwise_comparison.block_ratio_ne_zero_1 _ _ ha), one_div]
  have h_le_924 := hY ⟨x, d⟩
  rw [h_loc_15804] at h_le_924
  have ho : (C.S x).w d (exists_integral_adjoint_separator D (u (σ 1) / u (σ 3))) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num), inv_zero] at h_le_924; exact h_mem_1528 h_le_924.symm
  have finite_criterion_of_specialization : sum_109 ((C.S x).w d (exists_integral_adjoint_separator D (u (σ 1) / u (σ 3)))) = 0 := by
    have := congrArg sum_109 h_le_924
    rw [h_arg_10316, level_seven_fiberwise_comparison.order_inv_of_ne_zero (pow_ne_zero _ ho), level_seven_fiberwise_comparison.neg_lex_second_pow_of_ne_zero ho] at this
    omega
  have hne_101 : (C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hme_100.off _ _ (σ.injective.ne (by decide))) (hme_100.ne _))
  have hA := rooted_locus_comparison hG K F D u hme_100 B C hT σ hz hei_109 x hx d
  rw [Valuation.map_mul, map_pow, map_pow, mul_103 (pow_ne_zero _ ho) (pow_ne_zero _ hne_101),
    level_seven_fiberwise_comparison.neg_lex_second_pow_of_ne_zero ho, level_seven_fiberwise_comparison.neg_lex_second_pow_of_ne_zero hne_101, finite_criterion_of_specialization] at hA
  omega

theorem direction_scalar_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) (σ : Perm (Fin 4))
    (hx : valuation_permutation_condition K S.wei_121 u σ) (mem_level_three_of_related : K)
    (hka : S.wei_121 ((u (σ 0) + u (σ 1)) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - 1) < 1) (d : S.Dir) :
    sum_109 (S.w d (u (σ 0) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - 1)) = sum_109 (S.w d (u (σ 1) / u (σ 3))) := by
  obtain ⟨hg1, -⟩ := permuted_ratio_estimate D u hme_100 S.wei_121 σ hx mem_level_three_of_related hka
  have h_ne_zero_1073 : mem_level_three_of_related ≠ 0 := by
    rintro rfl
    rw [RingHom.map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg,
      Valuation.map_one] at hka
    exact lt_irrefl _ hka
  have matrix_comparison_of_local_data : algebraMap K F mem_level_three_of_related ≠ 0 := (_root_.map_ne_zero _).2 h_ne_zero_1073
  have hu3 : u (σ 3) ≠ 0 := hme_100.ne (σ 3)
  have hu0 : u (σ 0) ≠ 0 := hme_100.ne (σ 0)
  have hu1 : u (σ 1) ≠ 0 := hme_100.ne (σ 1)
  have h1 : S.wei_121 (u (σ 1) / (algebraMap K F mem_level_three_of_related * u (σ 3))) = 1 := by
    rw [map_div₀] at hg1 ⊢; rw [← hx.1]; exact hg1
  have e : u (σ 0) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - 1 =
      -(u (σ 1) / (algebraMap K F mem_level_three_of_related * u (σ 3))) +
        ((u (σ 0) + u (σ 1)) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - 1) := by
    field_simp; ring
  have hlt : S.w d ((u (σ 0) + u (σ 1)) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - 1) <
      S.w d (-(u (σ 1) / (algebraMap K F mem_level_three_of_related * u (σ 3)))) := by
    refine dir_102 S d ?_
    rw [Valuation.map_neg, h1]; exact hka
  have e2 : u (σ 1) / (algebraMap K F mem_level_three_of_related * u (σ 3)) =
      u (σ 1) / u (σ 3) * algebraMap K F mem_level_three_of_related⁻¹ := by
    rw [map_inv₀]; field_simp
  have hn1 : S.w d (u (σ 1) / u (σ 3)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero hu1 hu3)
  have hn2 : S.w d (algebraMap K F mem_level_three_of_related⁻¹) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (inv_ne_zero h_ne_zero_1073))
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_neg, e2, Valuation.map_mul,
    mul_103 hn1 hn2, S.const, add_zero]

theorem direction_perm_order {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) (σ : Perm (Fin 4))
    (hx : valuation_permutation_condition K S.wei_121 u σ) (d : S.Dir) :
    sum_109 (S.w d (u (σ 0) / u (σ 2))) = sum_109 (S.w d (u (σ 0) / u (σ 3))) := by
  obtain ⟨h2, h3, hei_103⟩ := permuted_coordinates_maximal D u hme_100 S.wei_121 σ hx
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := hme_100.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  have power_growth_estimate_of_le_pow : u (σ 2) ≠ 0 := hme_100.ne _
  have polynomial_bound_by_sixth_power : u (σ 3) ≠ 0 := hme_100.ne _
  have e : u (σ 2) / u (σ 3) = -1 + -((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    field_simp
    linear_combination hs
  have h_loc_6654 : S.wei_121 (-((u (σ 0) + u (σ 1)) / u (σ 3))) < S.wei_121 (-1) := by
    rw [Valuation.map_neg, Valuation.map_neg, Valuation.map_one, map_div₀, hei_103, h3]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 polynomial_bound_by_sixth_power) |>.trans_eq h3)).2 hx.2.1
  have hw : S.w d (u (σ 2) / u (σ 3)) = 1 := by
    rw [e, Valuation.map_add_eq_of_lt_left _ (dir_102 S d h_loc_6654), Valuation.map_neg,
      Valuation.map_one]
  have e2 : u (σ 0) / u (σ 2) = u (σ 0) / u (σ 3) / (u (σ 2) / u (σ 3)) := by
    field_simp
  rw [e2, map_div₀, hw, div_one]

theorem permuted_sum_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) (σ : Perm (Fin 4)) (mem_level_three_of_related : K)
    (hka : S.wei_121 ((u (σ 0) + u (σ 1)) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - 1) < 1) (d : S.Dir) :
    sum_109 (S.w d (u (σ 0) / (algebraMap K F mem_level_three_of_related * u (σ 3)))) = sum_109 (S.w d (u (σ 0) / u (σ 3))) := by
  have h_ne_zero_1073 : mem_level_three_of_related ≠ 0 := by
    rintro rfl
    rw [(algebraMap K F).map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg,
      Valuation.map_one] at hka
    exact lt_irrefl _ hka
  have hk : algebraMap K F mem_level_three_of_related ≠ 0 := (_root_.map_ne_zero _).2 h_ne_zero_1073
  by_cases h0 : u (σ 0) = 0
  · simp [h0]
  by_cases h3 : u (σ 3) = 0
  · simp [h3]
  have e : u (σ 0) / u (σ 3) = u (σ 0) / (algebraMap K F mem_level_three_of_related * u (σ 3)) * algebraMap K F mem_level_three_of_related := by
    field_simp
  rw [e, Valuation.map_mul, mul_103, S.const d mem_level_three_of_related, add_zero]
  · exact (Valuation.ne_zero_iff _).2 (div_ne_zero h0 (mul_ne_zero hk h3))
  · exact (Valuation.ne_zero_iff _).2 hk

theorem order_div_5 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : sum_109 (w (a / b)) = sum_109 (w a) - sum_109 (w b) := by
  have h := mul_103 ((Valuation.ne_zero_iff w).2 (div_ne_zero ha hb))
    ((Valuation.ne_zero_iff w).2 hb)
  rw [← Valuation.map_mul, div_mul_cancel₀ _ hb] at h
  omega

theorem sum_permuted_coordinates_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (σ : Perm (Fin 4)) :
    u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
  have h := hme_100.eq
  rw [← Equiv.sum_comp σ] at h
  simpa [Fin.sum_univ_four] using h

theorem generic_relations_transport {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (σ : Perm (Fin 4)) : w_arith.LevelSeven_1.Com_101 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hme_100.eq
  ne i := hme_100.ne (σ i)
  off i j h := hme_100.off (σ i) (σ j) (σ.injective.ne h)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hme_100.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem height_le_permuted_height {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    w_arith.LevelSeven_1.f670928 D w u ≤ w_arith.LevelSeven_1.f670928 D w (u ∘ σ) := by
  unfold w_arith.LevelSeven_1.f670928
  refine Finset.sup_le fun c _ => ?_
  have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
    (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
  simpa [pp_comp_perm_2] using h

theorem directional_estimate_of_finite_cover (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (S : DirectionalValuationData 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hl : wit_100 D S.wei_121 S.δ0 q0 u) (hz : w_arith.LevelSeven_1.o153732 D S.wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D S.wei_121 u)
    (hei_103 : S.wei_121 (u (σ 0)) ≤ S.wei_121 (u (σ 1)))
    (hs : S.wei_121 (u (σ 0) + u (σ 1)) = S.wei_121 (u (σ 1))) :
    S.wei_121 (u (σ 0) + u (σ 1)) < S.wei_121 (u (σ 3)) := by
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have h_le_5022 := generic_relations_transport hme_100 σ
  have hR := (hG.1.2.1 K F D u hme_100 S.wei_121 S.δ0 q0 h2 S.mul_vec_projection hf).2.1 σ
  have h_loc_9039 : wit_100 D S.wei_121 S.δ0 q0 (u ∘ σ) := by
    intro τ E hE
    rw [hR]
    exact hl (σ * τ) E hE
  have hT := hG.1.2.2.2.2.2 K F D (u ∘ σ) h_le_5022 S.wei_121 S.δ0 q0 h2 S.mul_vec_projection hf h_loc_9039
    (lt_of_lt_of_le hz (height_le_permuted_height D S.wei_121 u σ))
  have h_loc_19040 : ¬ SquareCornerBounds D S.wei_121 (u ∘ σ) := fun h => by
    have h' := h.2.1
    simp only [Function.comp_apply] at h'
    rw [hs] at h'
    exact lt_irrefl _ h'
  have aev_102 := (hT.2.1 h_loc_19040).1
  unfold w_arith.PolyValuations.scaled_from_cols_weight_le at aev_102
  simp only [Function.comp_apply, valuation_norm_comp_perm] at aev_102
  have hN : 0 < n746359 S.wei_121 u := lt_of_lt_of_le ((Valuation.pos_iff _).2 (hme_100.ne (σ 1)))
    (Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ _))
  rw [div_lt_one₀ hN] at aev_102
  have hsum := sum_permuted_coordinates_eq_zero hme_100 σ
  have e2 : u (σ 2) = -(u (σ 0) + u (σ 1)) - u (σ 3) := by linear_combination hsum
  have h_mem_1088 : u (σ 2) + u (σ 3) = -(u (σ 0) + u (σ 1)) := by linear_combination hsum
  by_contra has_independent_restrictions
  push_neg at has_independent_restrictions
  have a3 : S.wei_121 (u (σ 3)) ≤ S.wei_121 (u (σ 1)) := hs ▸ has_independent_restrictions
  have a2 : S.wei_121 (u (σ 2)) ≤ S.wei_121 (u (σ 1)) := by
    rw [e2]
    exact Valuation.map_sub_le _ (by rw [Valuation.map_neg, hs]) a3
  have szp_100 : ∀ j, S.wei_121 (u (σ j)) ≤ S.wei_121 (u (σ 1)) := by
    intro j
    fin_cases j
    · exact hei_103
    · exact le_rfl
    · exact a2
    · exact a3
  have h_le_6503 : n746359 S.wei_121 u ≤ S.wei_121 (u (σ 1)) := Finset.sup_le fun i _ => by
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact szp_100 j
  rw [max_eq_right hei_103, min_lt_iff] at aev_102
  rcases aev_102 with h | h
  · exact lt_irrefl _ (lt_of_lt_of_le h h_le_6503)
  · have h' : S.wei_121 (u (σ 2) + u (σ 3)) < S.wei_121 (u (σ 1)) :=
      lt_of_le_of_lt (Valuation.map_add _ _ _) (lt_of_lt_of_le h h_le_6503)
    rw [h_mem_1088, Valuation.map_neg, hs] at h'
    exact lt_irrefl _ h'

theorem directional_perm_estimate (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (S : DirectionalValuationData 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hl : wit_100 D S.wei_121 S.δ0 q0 u) (hz : w_arith.LevelSeven_1.o153732 D S.wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D S.wei_121 u)
    (h : S.wei_121 (u (σ 0)) < S.wei_121 (u (σ 1))) (d : S.Dir) :
    S.w d (u (σ 0)) < S.w d (u (σ 1)) ∧ S.w d (u (σ 0) + u (σ 1)) < S.w d (u (σ 3)) :=
  ⟨dir_102 S d h, dir_102 S d (directional_estimate_of_finite_cover hG K F D u hme_100 S σ q0 hf hl hz h.le
    (Valuation.map_add_eq_of_lt_right _ h))⟩

theorem directional_perm_comparison (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (S : DirectionalValuationData 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hl : wit_100 D S.wei_121 S.δ0 q0 u) (hz : w_arith.LevelSeven_1.o153732 D S.wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D S.wei_121 u)
    (heq : S.wei_121 (u (σ 0)) = S.wei_121 (u (σ 1))) (e : S.Dir)
    (he : S.w e (u (σ 0)) < S.w e (u (σ 1))) : valuation_permutation_condition K S.wei_121 u σ := by
  have h1 := hme_100.ne (σ 1)
  have hg1 : S.wei_121 (u (σ 0) / u (σ 1)) = 1 := by
    rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 h1)]
  have has_independent_restrictions : S.w e (u (σ 0) / u (σ 1)) < 1 := by
    rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 h1)]
    exact he
  have hnc : ∀ c : K, ¬ S.wei_121 (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
    intro c hc
    have h_loc_3511 : S.wei_121 (algebraMap K F c) = 1 := by
      have h' := Valuation.map_eq_of_sub_lt S.wei_121 (show S.wei_121 (algebraMap K F c - u (σ 0) / u (σ 1)) <
        S.wei_121 (u (σ 0) / u (σ 1)) by rw [Valuation.map_sub_swap, hg1]; exact hc)
      rw [h', hg1]
    have hc0 : algebraMap K F c ≠ 0 := fun z => by
      rw [z, Valuation.map_zero] at h_loc_3511
      exact zero_ne_one h_loc_3511
    have normalized_weight_parameter_eq : S.w e (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
      have h' := dir_102 S e (show S.wei_121 (u (σ 0) / u (σ 1) - algebraMap K F c) < S.wei_121 1 by
        rw [Valuation.map_one]; exact hc)
      rwa [Valuation.map_one] at h'
    have hlt : S.w e (algebraMap K F c) < 1 := by
      have h' : algebraMap K F c = u (σ 0) / u (σ 1) - (u (σ 0) / u (σ 1) - algebraMap K F c) := by
        ring
      rw [h']
      exact Valuation.map_sub_lt _ has_independent_restrictions normalized_weight_parameter_eq
    have bounded_field_representation_one : S.w e (algebraMap K F c) = 1 :=
      eq_of_coordinates_eq ((Valuation.ne_zero_iff _).2 hc0) one_ne_zero
      (by rw [S.size, h_loc_3511]) (by rw [S.const, order_one_of_is_big_o])
    exact ne_of_lt hlt bounded_field_representation_one
  have hsum : S.wei_121 (u (σ 0) + u (σ 1)) = S.wei_121 (u (σ 1)) := by
    have e1 : u (σ 0) + u (σ 1) = (u (σ 0) / u (σ 1) + 1) * u (σ 1) := by field_simp
    rw [e1, Valuation.map_mul]
    have h' : S.wei_121 (u (σ 0) / u (σ 1) + 1) = 1 := by
      apply le_antisymm
      · exact Valuation.map_add_le _ hg1.le (by rw [Valuation.map_one])
      · by_contra hlt
        push_neg at hlt
        apply hnc (-1)
        simpa [sub_eq_add_neg] using hlt
    rw [h', one_mul]
  have hlt := directional_estimate_of_finite_cover hG K F D u hme_100 S σ q0 hf hl hz heq.le hsum
  refine ⟨heq, ?_, hnc⟩
  rw [heq, ← hsum]
  exact lt_of_lt_of_le hlt (Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ _))

theorem multiplicity_local_bound (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u)
    (hei_109 : ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuation_permutation_condition K (C.S x).wei_121 u σ) (d : (C.S x).Dir)
    (hpos : 0 < sum_109 ((C.S x).w d (u (σ 0) / u (σ 3)))) :
    (C.S x).w d (u (σ 0)) < (C.S x).w d (u (σ 1)) ∧
      (C.S x).w d (u (σ 0) + u (σ 1)) < (C.S x).w d (u (σ 3)) := by
  obtain ⟨-, h_loc_12458, hbe⟩ := permuted_coordinates_maximal D u hme_100 (C.S x).wei_121 σ hx
  have h_le_6850 := level_seven_fiberwise_comparison hG K F D u hme_100 mat_106 B hB C hT σ hz hei_109 x hx d
  have h3 := hme_100.ne (σ 3)
  have hs0 : u (σ 0) + u (σ 1) ≠ 0 := hme_100.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  refine ⟨?_, dir_102 (C.S x) d (by rw [hbe, h_loc_12458]; exact hx.2.1)⟩
  have hw0 : (C.S x).wei_121 (u (σ 0) / u (σ 3)) = (C.S x).wei_121 ((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    rw [map_div₀, map_div₀, hbe]
  have hab : (C.S x).w d (u (σ 0) / u (σ 3)) < (C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    rw [lt_iff_lex_of_ne_zero ((Valuation.ne_zero_iff _).2 (div_ne_zero (hme_100.ne _) h3))
      ((Valuation.ne_zero_iff _).2 (div_ne_zero hs0 h3))]
    exact Or.inr ⟨by rw [(C.S x).size, (C.S x).size, hw0], by rw [h_le_6850]; exact hpos⟩
  rw [map_div₀, map_div₀, div_lt_div_iff_of_pos_right ((Valuation.pos_iff _).2 h3)] at hab
  have e1 : (C.S x).w d (u (σ 1)) = (C.S x).w d (u (σ 0) + u (σ 1)) := by
    have h' := Valuation.map_sub_eq_of_lt_left _ hab
    rwa [add_sub_cancel_left] at h'
  rw [e1]
  exact hab

theorem rooted_directional_bound (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (B : Set F) (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (σ : Perm (Fin 4))
    (hz : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u)
    (hei_109 : ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u)
    (x : C.V) (stable_subspace_of_commuting_span : ∀ y, valuation_permutation_condition K (C.S y).wei_121 u σ → C.height x ≤ C.height y) (y z : C.V)
    (f : (C.S y).Dir) (e' : (C.S z).Dir) (hE : C.Edge ⟨y, f⟩ ⟨z, e'⟩)
    (hzy : C.height z < C.height y) (hyx : C.height y ≤ C.height x)
    (h1 : (C.S y).w f (u (σ 0)) < (C.S y).w f (u (σ 1))) :
    (C.S z).wei_121 (u (σ 0)) < (C.S z).wei_121 (u (σ 1)) := by
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ hE
  have ht := (t _ (coordinate_ratio_mem_locus D u hme_100.ne (σ 1) (σ 0) ((C.S y).δ f) (C.q y f))).2.2
  have p0 := hme_100.ne (σ 0)
  have coordinate_height_bound_one : (C.S z).w e' (u (σ 0)) < (C.S z).w e' (u (σ 1)) := by
    by_contra hn
    push_neg at hn
    have h' : (C.S z).w e' (u (σ 1) / u (σ 0)) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 p0)]
      exact hn
    have h'' := ht.2 h'
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 p0)] at h''
    exact absurd h1 (not_lt.2 h'')
  rcases lt_trichotomy ((C.S z).wei_121 (u (σ 0))) ((C.S z).wei_121 (u (σ 1))) with h | h | h
  · exact h
  · exfalso
    obtain ⟨q0, hf, hl⟩ := hei_109 z
    have hb := directional_perm_comparison hG K F D u hme_100 (C.S z) σ q0 hf hl (hz z) h e' coordinate_height_bound_one
    have := stable_subspace_of_commuting_span z hb
    omega
  · exact absurd coordinate_height_bound_one (not_lt.2 (dir_102 (C.S z) e' h).le)

theorem adapted_rooted_family {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (B : Set F) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (k : Fin 4 → ℕ) (height_ratio_le : is_metric_interpolant u C k) (σ : Perm (Fin 4))
    (y : C.V) (f : (C.S y).Dir) (h1 : (C.S y).w f (u (σ 0)) < (C.S y).w f (u (σ 1)))
    (h2 : (C.S y).w f (u (σ 0) + u (σ 1)) < (C.S y).w f (u (σ 3)))
    (product_index_transfer : ¬ ∃ e', C.Edge ⟨y, f⟩ e') :
    (k (σ 0) : ℤ) ∣ sum_109 ((C.S y).w f (u (σ 0) / u (σ 3))) := by
  rw [order_div_5 _ (hme_100.ne _) (hme_100.ne _)]
  rcases (C.kinds y f).resolve_left product_index_transfer with hF | hE
  · obtain ⟨R, hR, hR'⟩ := hF
    have h0 : ∀ i, sum_109 ((C.S y).w f (u i)) = 0 := by
      intro i
      have hm : u i ∈ B := hB (Or.inl ⟨i, rfl⟩)
      have a := (hR' _ (hR _ hm).1).2.2.2
      have b := (hR' _ (hR _ hm).2).2.2.2
      have c := mul_103 ((Valuation.ne_zero_iff ((C.S y).w f)).2 (hme_100.ne i))
        ((Valuation.ne_zero_iff ((C.S y).w f)).2 (inv_ne_zero (hme_100.ne i)))
      rw [← Valuation.map_mul, mul_inv_cancel₀ (hme_100.ne i), Valuation.map_one, order_one_of_is_big_o] at c
      omega
    rw [h0, h0]
    simp
  · have hd := height_ratio_le y f hE (σ 0)
    have e1 : (C.S y).w f (u (σ 0) + u (σ 1)) = (C.S y).w f (u (σ 1)) :=
      Valuation.map_add_eq_of_lt_right _ h1
    have a1 : (C.S y).w f (u (σ 1)) < (C.S y).w f (u (σ 3)) := lt_of_eq_of_lt e1.symm h2
    have a2 : (C.S y).w f (u (σ 2)) ≤ (C.S y).w f (u (σ 3)) := by
      rw [show u (σ 2) = -(u (σ 0) + u (σ 1)) - u (σ 3) by
        linear_combination sum_permuted_coordinates_eq_zero hme_100 σ]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h2.le) le_rfl
    have szp_100 : ∀ j, (C.S y).w f (u (σ j)) ≤ (C.S y).w f (u (σ 3)) := by
      intro j
      fin_cases j
      · exact (h1.trans a1).le
      · exact a1.le
      · exact a2
      · exact le_rfl
    have hN : n746359 ((C.S y).w f) u = (C.S y).w f (u (σ 3)) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_)
        (Finset.le_sup (f := fun i => (C.S y).w f (u i)) (Finset.mem_univ _))
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact szp_100 j
    unfold w_arith.LevelSeven_1.valuation_pow_degree_le_of_total_degree_le at hd
    rw [hN] at hd
    exact hd

theorem level_seven_of_integer_conditions (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (height_ratio_le : is_metric_interpolant u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u)
    (hei_109 : ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuation_permutation_condition K (C.S x).wei_121 u σ)
    (stable_subspace_of_commuting_span : ∀ y, valuation_permutation_condition K (C.S y).wei_121 u σ → C.height x ≤ C.height y) (mem_level_three_of_related : K)
    (hka : (C.S x).wei_121 ((u (σ 0) + u (σ 1)) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.eventually_common_zero_condition x)
    (hpos : 0 < sum_109 ((C.S x).w d (u (σ 0) / u (σ 3)))) (e : Σ y, (C.S y).Dir) (he : rooted_direction_relation C x d e)
    (product_index_transfer : ¬ ∃ e', C.Edge e e') :
    (k (σ 0) : ℤ) ∣ sum_109 ((C.S e.1).w e.2 (u (σ 0) / u (σ 3))) := by
  have key : ∀ e, rooted_direction_relation C x d e → ((C.S e.1).w e.2 (u (σ 0)) < (C.S e.1).w e.2 (u (σ 1)) ∧
      (C.S e.1).w e.2 (u (σ 0) + u (σ 1)) < (C.S e.1).w e.2 (u (σ 3))) ∧
      C.height e.1 ≤ C.height x := by
    intro e he
    induction he with
    | refl =>
      exact ⟨multiplicity_local_bound hG K F D u hme_100 mat_106 B hB C hT σ hz hei_109 x hx d hpos, le_rfl⟩
    | @tail b c _ hr ih =>
      obtain ⟨⟨z, e'⟩, hE, hlt, hc⟩ := hr
      obtain ⟨y, f⟩ := b
      obtain ⟨z', g⟩ := c
      obtain rfl : z = z' := hc.symm
      obtain ⟨⟨h1, -⟩, hyx⟩ := ih
      have wed_100 := rooted_directional_bound hG K F D u hme_100 B C σ hz hei_109 x stable_subspace_of_commuting_span y z f e' hE hlt hyx h1
      obtain ⟨q0, hf, hl⟩ := hei_109 z
      exact ⟨directional_perm_estimate hG K F D u hme_100 (C.S z) σ q0 hf hl (hz z) wed_100 g,
        (lt_of_lt_of_le hlt hyx).le⟩
  obtain ⟨⟨h1, h2⟩, -⟩ := key e he
  obtain ⟨y, f⟩ := e
  exact adapted_rooted_family D u hme_100 B hB C k height_ratio_le σ y f h1 h2 product_index_transfer

theorem log_deriv_inv_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : exists_integral_adjoint_separator D g⁻¹ = -exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem pair_weight_comm_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div],
    log_deriv_inv_1 D _ (div_ne_zero (hu i) (hu j)),
    show u j * u i * (-exists_integral_adjoint_separator D (u i / u j)) ^ 7 = -(u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7) by ring,
    Valuation.map_neg]

theorem local_swap_first_pair {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) :
    w_arith.LevelSeven_1.o153732 D w (u ∘ ((σ * swap 0 1 : Perm (Fin 4)) : Fin 4 → Fin 4)) =
      w_arith.LevelSeven_1.o153732 D w (u ∘ σ) := by
  unfold w_arith.LevelSeven_1.o153732
  rw [pp_comp_perm_2, pp_comp_perm_2, pp_comp_perm_2, pp_comp_perm_2]
  have h0 : (swap (0 : Fin 4) 1) 0 = 1 := by decide
  have h1 : (swap (0 : Fin 4) 1) 1 = 0 := by decide
  have h2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have h3 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  simp only [Perm.coe_mul, Function.comp_apply, h0, h1, h2, h3]
  rw [pair_weight_comm_3 D w u hu (σ 1) (σ 0)]

theorem permutation_condition_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hx : valuation_permutation_condition K w u σ) :
    valuation_permutation_condition K w u (σ * swap 0 1) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have e0 : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
  have e1 : (σ * swap 0 1 : Perm (Fin 4)) 1 = σ 0 := by simp [Perm.mul_apply]
  refine ⟨by rw [e0, e1, h1], by rw [e0, ← h1]; exact h2, fun c hc => ?_⟩
  rw [e0, e1] at hc
  have n1 : u (σ 1) ≠ 0 := fun z => h3 0 (by simp [z])
  have n0 : u (σ 0) ≠ 0 := fun z => h3 0 (by simp [z])
  have hr : w (u (σ 0) / u (σ 1)) = 1 := by
    rw [map_div₀, h1, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have hr' : w (u (σ 1) / u (σ 0)) = 1 := by
    rw [map_div₀, h1, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have h_loc_8932 : w (algebraMap K F c) = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := u (σ 1) / u (σ 0)) (by
      rw [Valuation.map_sub_swap, hr']; exact hc), hr']
  have ac : algebraMap K F c ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at h_loc_8932; exact zero_ne_one h_loc_8932
  apply h3 c⁻¹
  have key : u (σ 0) / u (σ 1) - algebraMap K F c⁻¹ =
      -(u (σ 0) / u (σ 1) * (algebraMap K F c)⁻¹ *
        (u (σ 1) / u (σ 0) - algebraMap K F c)) := by
    rw [map_inv₀]; field_simp; ring
  rw [key, Valuation.map_neg, map_mul, map_mul, hr, map_inv₀, h_loc_8932]
  simpa using hc

theorem multiplicity_direction_bound (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (height_ratio_le : is_metric_interpolant u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u)
    (hei_109 : ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuation_permutation_condition K (C.S x).wei_121 u σ)
    (stable_subspace_of_commuting_span : ∀ y, valuation_permutation_condition K (C.S y).wei_121 u σ → C.height x ≤ C.height y) (mem_level_three_of_related : K)
    (hka : (C.S x).wei_121 ((u (σ 0) + u (σ 1)) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.eventually_common_zero_condition x)
    (hpos : 0 < sum_109 ((C.S x).w d (u (σ 1) / u (σ 3)))) (e : Σ y, (C.S y).Dir) (he : rooted_direction_relation C x d e)
    (product_index_transfer : ¬ ∃ e', C.Edge e e') :
    (k (σ 1) : ℤ) ∣ sum_109 ((C.S e.1).w e.2 (u (σ 1) / u (σ 3))) := by
  have hu : ∀ i, u i ≠ 0 := hme_100.ne
  have e0 : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
  have e1 : (σ * swap 0 1 : Perm (Fin 4)) 1 = σ 0 := by simp [Perm.mul_apply]
  have spe_100 : (σ * swap 0 1 : Perm (Fin 4)) 3 = σ 3 := by
    simp only [Perm.mul_apply]; rw [show (swap (0 : Fin 4) 1) 3 = 3 by decide]
  have h := level_seven_of_integer_conditions hG K F D u hme_100 mat_106 B hB C hT k hodd height_ratio_le (σ * swap 0 1)
    (fun y => by rw [local_swap_first_pair D _ u hu σ]; exact hz y) hei_109 x
    (permutation_condition_swap _ u σ hx)
    (fun y hy => stable_subspace_of_commuting_span y (by
      have := permutation_condition_swap _ u _ hy
      rwa [mul_assoc, swap_mul_self, mul_one] at this)) mem_level_three_of_related
    (by rw [e0, e1, spe_100, add_comm]; exact hka) d hd (by rw [e0, spe_100]; exact hpos) e he product_index_transfer
  rw [e0, spe_100] at h
  exact h

theorem coordinate_sum_div {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : sum_109 (w (a / b)) = sum_109 (w a) - sum_109 (w b) := by
  have hab : w (a / b) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero ha hb)
  have hb' : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have h := mul_103 hab hb'
  rw [← Valuation.map_mul, div_mul_cancel₀ a hb] at h
  omega

theorem direction_bound_of_component {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D)
    (σ : Perm (Fin 4)) (hx : valuation_permutation_condition K S.wei_121 u σ) (d : S.Dir)
    (hb : sum_109 (S.w d ((u (σ 0) + u (σ 1)) / u (σ 3))) = 0)
    (hneg : sum_109 (S.w d (u (σ 0) / u (σ 3))) < 0) : S.w d (u (σ 0)) = S.w d (u (σ 1)) := by
  obtain ⟨-, -, hbe⟩ := permuted_coordinates_maximal D u hme_100 S.wei_121 σ hx
  have h0 := hme_100.ne (σ 0)
  have h3 := hme_100.ne (σ 3)
  have hs := hme_100.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  have hr0 : (u (σ 0) + u (σ 1)) / u (σ 0) ≠ 0 := div_ne_zero hs h0
  have hlg : eta_100 (S.w d ((u (σ 0) + u (σ 1)) / u (σ 0))) = 0 := by
    rw [S.size, map_div₀, hbe, div_self ((Valuation.ne_zero_iff _).2 h0), multiplier_one]
  have finite_criterion_of_specialization : 0 < sum_109 (S.w d ((u (σ 0) + u (σ 1)) / u (σ 0))) := by
    have e : (u (σ 0) + u (σ 1)) / u (σ 0) =
        ((u (σ 0) + u (σ 1)) / u (σ 3)) / (u (σ 0) / u (σ 3)) := by
      field_simp
    rw [e, coordinate_sum_div _ (div_ne_zero hs h3) (div_ne_zero h0 h3), hb]
    omega
  have hlt : S.w d ((u (σ 0) + u (σ 1)) / u (σ 0)) < 1 := by
    rw [lt_iff_lex_of_ne_zero ((Valuation.ne_zero_iff _).2 hr0) one_ne_zero, multiplier_one, order_one_of_is_big_o]
    exact .inr ⟨hlg, finite_criterion_of_specialization⟩
  have e1 : u (σ 1) / u (σ 0) = -(1 + -((u (σ 0) + u (σ 1)) / u (σ 0))) := by
    field_simp; ring
  have hw : S.w d (u (σ 1) / u (σ 0)) = 1 := by
    rw [e1, Valuation.map_neg]
    exact Valuation.map_one_add_of_lt _ (by rw [Valuation.map_neg]; exact hlt)
  rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 h0)] at hw
  exact hw.symm

theorem direction_ratio_of_close_scalar {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : S.wei_121 a = S.wei_121 b) (c : K) (hc : S.wei_121 (a / b - algebraMap K F c) < 1) (d : S.Dir) :
    S.w d a = S.w d b := by
  have hwb : S.wei_121 b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  have h1 : S.wei_121 (a / b) = 1 := by rw [map_div₀, hab, div_self hwb]
  have h_loc_8932 : S.wei_121 (algebraMap K F c) = 1 := by
    have hsub : S.wei_121 (algebraMap K F c - a / b) < S.wei_121 (a / b) := by
      rw [h1, ← Valuation.map_neg, neg_sub]; exact hc
    rw [Valuation.map_eq_of_sub_lt _ hsub, h1]
  have hc0 : algebraMap K F c ≠ 0 := fun z => by
    rw [z, Valuation.map_zero] at h_loc_8932; exact zero_ne_one h_loc_8932
  have hcd : S.w d (algebraMap K F c) = 1 := by
    refine eq_of_coordinates_eq ((Valuation.ne_zero_iff _).2 hc0) one_ne_zero ?_ ?_
    · rw [S.size, h_loc_8932]
    · rw [S.const, order_one_of_is_big_o]
  have hlt : S.w d (a / b - algebraMap K F c) < 1 := by
    have := dir_102 S d (show S.wei_121 (a / b - algebraMap K F c) < S.wei_121 1 by rwa [Valuation.map_one])
    rwa [Valuation.map_one] at this
  have hq : S.w d (a / b) = 1 := by
    have hsub : S.w d (a / b - algebraMap K F c) < S.w d (algebraMap K F c) := by
      rw [hcd]; exact hlt
    have := Valuation.map_eq_of_sub_lt _ hsub
    rwa [hcd] at this
  rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hb)] at hq
  exact hq

theorem four_height_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    w_arith.LevelSeven_1.f670928 D w (u ∘ π) = w_arith.LevelSeven_1.f670928 D w u := by
  unfold w_arith.LevelSeven_1.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [directional_estimate_of_finite_orbit_cover.pp_comp_perm_2]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [directional_estimate_of_finite_orbit_cover.pp_comp_perm_2] using h

theorem directional_perm_of_zero (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (S : DirectionalValuationData 2 K F D) (σ : Perm (Fin 4))
    (hz : w_arith.LevelSeven_1.o153732 D S.wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D S.wei_121 u) (q0 : F → F)
    (hfr : QuadraticValuationEstimates S.wei_121 S.δ0 q0) (hei_109 : wit_100 D S.wei_121 S.δ0 q0 u) (hnb : ¬ valuation_permutation_condition K S.wei_121 u σ)
    (heq : S.wei_121 (u (σ 0)) = S.wei_121 (u (σ 1))) :
    ∃ c : K, S.wei_121 (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
  by_contra hno
  have hnc : ∀ c : K, ¬ S.wei_121 (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := fun c h => hno ⟨c, h⟩
  have hu := hme_100.ne
  have hle : ∀ i, S.wei_121 (u i) ≤ n746359 S.wei_121 u := fun i =>
    Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ i)
  have h0 : S.wei_121 (u (σ 0)) = n746359 S.wei_121 u :=
    le_antisymm (hle _) (not_lt.1 fun h => hnb ⟨heq, h, hnc⟩)
  have hlo_102 : ¬ S.wei_121 (u (σ 0) + u (σ 1)) < S.wei_121 (u (σ 1)) := fun h => by
    apply hnc (-1)
    have e : u (σ 0) / u (σ 1) - algebraMap K F (-1) = (u (σ 0) + u (σ 1)) / u (σ 1) := by
      rw [map_neg (algebraMap K F), map_one (algebraMap K F)]; have := hu (σ 1); field_simp; ring
    rw [e, map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hu _)))).2 h
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := hme_100.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  by_cases hA : max (S.wei_121 (u (σ 2))) (S.wei_121 (u (σ 3))) < n746359 S.wei_121 u
  · apply hlo_102
    have e : u (σ 0) + u (σ 1) = -(u (σ 2) + u (σ 3)) := by linear_combination hs
    rw [e, Valuation.map_neg, ← heq, h0]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) hA
  · have hB' : max (S.wei_121 (u (σ 2))) (S.wei_121 (u (σ 3))) = n746359 S.wei_121 u :=
      le_antisymm (max_le (hle _) (hle _)) (not_lt.1 hA)
    have lie_103 : n746359 S.wei_121 u ≠ 0 := by
      rw [← h0]; exact (Valuation.ne_zero_iff _).2 (hu _)
    have aev_102 : scaled_from_cols_weight_le S.wei_121 (u ∘ σ) = 1 := by
      unfold scaled_from_cols_weight_le
      rw [directional_estimate_of_finite_orbit_cover.valuation_norm_comp_perm]
      simp only [Function.comp_apply]
      rw [hB', ← heq, max_self, h0, min_self, div_self lie_103]
    have h_loc_553 : w_arith.LevelSeven_1.Com_101 D (u ∘ σ) :=
      { eq := (Equiv.sum_comp σ u).trans hme_100.eq
        ne := fun _ => hme_100.ne _
        off := fun _ _ h => hme_100.off _ _ (σ.injective.ne h)
        mat_109 := have ⟨i, j, h⟩ := hme_100.mat_109; ⟨σ.symm i, σ.symm j, by simpa using h⟩ }
    have eval2_smul_of_is_homogeneous : S.wei_121 2 < 1 := by simpa using S.small
    have h_loc_4634 := (hG.1.2.1 K F D u hme_100 S.wei_121 S.δ0 q0 eval2_smul_of_is_homogeneous S.mul_vec_projection hfr).2.1 σ
    have h_loc_13503 : wit_100 D S.wei_121 S.δ0 q0 (u ∘ σ) := by
      intro σ' E hE
      rw [h_loc_4634]
      exact hei_109 (σ * σ') E hE
    have h_lt_376 : w_arith.LevelSeven_1.o153732 D S.wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D S.wei_121 (u ∘ σ) := by
      rw [four_height_perm]; exact hz
    obtain ⟨-, hnN, hN⟩ := hG.1.2.2.2.2.2 K F D (u ∘ σ) h_loc_553 S.wei_121 S.δ0 q0 eval2_smul_of_is_homogeneous S.mul_vec_projection hfr h_loc_13503 h_lt_376
    by_cases hn : SquareCornerBounds D S.wei_121 (u ∘ σ)
    · exact hlo_102 hn.2.1
    · have := (hnN hn).1
      rw [aev_102] at this
      exact lt_irrefl _ this

theorem sum_compl_coordinates_pow_1 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : sum_109 (γ ^ n) = n * sum_109 γ := by
  induction n with
  | zero => simp [order_one_of_is_big_o]
  | succ n ih => rw [pow_succ, mul_103 (pow_ne_zero _ h) h, ih]; push_cast; ring

namespace level_seven_of_fiberwise_relations

theorem rooted_family_global_bound (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (B : Set F)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅)
    (hei_109 : ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir) :
    w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S y).w d) ((C.S y).δ d) u = w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D (C.S y).wei_121 (C.S y).δ0 u := by
  have h2 : (C.S y).w d 2 < 1 := by
    have h := dir_102 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have h_le_6587 : (C.S y).wei_121 2 < 1 := by simpa using (C.S y).small
  obtain ⟨q0, h_loc_25222, -⟩ := hei_109 y
  have form_nonneg_of_mem := (hG.1.2.1 K F D u hme_100 _ _ _ h_le_6587 (C.S y).mul_vec_projection h_loc_25222).1
  have hnd := (hG.1.2.1 K F D u hme_100 _ _ _ h2 ((C.S y).ap d) (C.frob y d)).1
  obtain ⟨t, ht, -⟩ := C.empty_set_condition y
  have hlg := hG.1.2.2.1 K F D u hme_100 (C.S y) q0 (C.q y) ⟨t, ht⟩ h_loc_25222 (C.frob y) d
  obtain ⟨g, -, hg, -⟩ := (hG.2.2.2.2.2.2.2.2.2 K F D u hme_100 (C.S y).wei_121 (C.S y).wei_121
    (C.S y).δ0 q0).1 (fun _ _ => Iff.rfl)
  have exists_chain_preimage : sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S y).w d) ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  refine eq_of_coordinates_eq hnd form_nonneg_of_mem hlg ?_
  rw [exists_chain_preimage, hg, (C.S y).sum_compl_eq_zero_1]

theorem comparison_function_mono {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    {E E' : F} (h : w E ≤ w E') : exists_fixed_tripotent_of_idempotent w v E ≤ exists_fixed_tripotent_of_idempotent w v E' := by
  unfold exists_fixed_tripotent_of_idempotent
  refine pow_le_pow_left' ?_ 7
  simp only [map_div₀, map_mul, map_pow, div_eq_mul_inv]
  exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) le_rfl

theorem weight_eq_of_first_eq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {π π' : Perm (Fin 4)} (h : π 0 = π' 0) (E : F) : exists_fixed_tripotent_of_idempotent w (u ∘ π) E = exists_fixed_tripotent_of_idempotent w (u ∘ π') E := by
  have hp : ∀ ρ : Perm (Fin 4), ∏ i, (u ∘ ρ) i = ∏ i, u i := fun ρ => Equiv.prod_comp ρ u
  unfold exists_fixed_tripotent_of_idempotent
  rw [hp π, hp π', Function.comp_apply, Function.comp_apply, h]

theorem rooted_family_of_finite_cover (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (B : Set F)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅)
    (hei_109 : ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir) :
    wit_100 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u := by
  intro σ E hE
  have h2 : (C.S y).w d 2 < 1 := by
    have h := dir_102 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  obtain ⟨h_ne_zero_1222, h_arg_10895, -⟩ := hG.1.2.1 K F D u hme_100 _ _ _ h2 hap hfr
  have hA := rooted_family_global_bound hG K F D u hme_100 B C hT hei_109 y d
  obtain ⟨Y, -, hY, h_loc_7534⟩ := ((hT.2 y).2 (σ 0) d).2 (Set.notMem_empty _)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      valuation_constraint D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
  unfold integral_field_realization_norm_of_coords at hY
  rw [dif_pos hex] at hY
  have hc := hex.choose_spec
  generalize hex.choose = ch at hY hc
  have h_loc_11842 : w_arith.LevelSeven_1.Com_101 D (u ∘ ch.1) :=
    { eq := (Equiv.sum_comp ch.1 u).trans hme_100.eq
      ne := fun _ => hme_100.ne _
      off := fun _ _ h => hme_100.off _ _ (ch.1.injective.ne h)
      mat_109 := have ⟨i, j, h⟩ := hme_100.mat_109
        ⟨ch.1.symm i, ch.1.symm j, by simpa using h⟩ }
  have h_loc_4797 := (hG.1.2.2.2.1 K F D (u ∘ ch.1) h_loc_11842 _ _ _ h2 hap hfr).2 _ hc.2
  have hdiff := h_loc_4797.2 (ch.1⁻¹ * σ) E
    (by rw [Perm.mul_apply, ← hc.1]; simp)
    (by
      have e : (u ∘ ch.1) ∘ (ch.1⁻¹ * σ) = u ∘ σ := by
        funext i; simp [Perm.mul_apply]
      rw [e]; exact hE)
  rw [h_arg_10895] at hdiff
  rw [weight_eq_of_first_eq _ u hc.1] at hY hdiff
  have h_le_923 : (C.S y).w d E ≤ max ((C.S y).w d ch.2) ((C.S y).w d (ch.2 - E)) := by
    have := Valuation.map_sub ((C.S y).w d) ch.2 (ch.2 - E)
    rwa [sub_sub_cancel] at this
  have hlo_118 : (0 : Γ) < w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S y).w d) ((C.S y).δ d) u := zero_lt_iff.2 h_ne_zero_1222
  have eval2_smul_of_is_homogeneous : (C.S y).w d 2 ^ 49 * w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S y).w d) ((C.S y).δ d) u <
      w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S y).w d) ((C.S y).δ d) u :=
    mul_lt_of_lt_one_left hlo_118 (pow_lt_one' h2 (by norm_num))
  rcases le_total ((C.S y).w d ch.2) ((C.S y).w d (ch.2 - E)) with hm | hm
  · rw [max_eq_right hm] at h_le_923
    exact lt_of_le_of_lt (comparison_function_mono _ _ h_le_923) (lt_of_le_of_lt hdiff eval2_smul_of_is_homogeneous)
  · rw [max_eq_left hm] at h_le_923
    exact lt_of_le_of_lt (comparison_function_mono _ _ h_le_923) (lt_of_le_of_lt hY (hA ▸ h_loc_7534))

theorem pair_value_lt_iff {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : u 0 ≠ 0) (i j k l : Fin 4) :
    w_arith.LevelSeven_1.pp D w u i j < w_arith.LevelSeven_1.pp D w u k l ↔
      w (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7) < w (u k * u l * exists_integral_adjoint_separator D (u k / u l) ^ 7) := by
  have h0 : 0 < n746359 w u := lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
  unfold w_arith.LevelSeven_1.pp
  exact div_lt_div_iff_of_pos_right (pow_pos h0 2)

theorem directional_invariant_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : u 0 ≠ 0) (S : DirectionalValuationData 2 K F D) (i j : Fin 4)
    (h : w_arith.LevelSeven_1.pp D S.wei_121 u i j < w_arith.LevelSeven_1.f670928 D S.wei_121 u) (d : S.Dir) :
    w_arith.LevelSeven_1.pp D (S.w d) u i j < w_arith.LevelSeven_1.f670928 D (S.w d) u := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D S.wei_121 u c.1 c.2
  have h1 : w_arith.LevelSeven_1.pp D S.wei_121 u i j < w_arith.LevelSeven_1.pp D S.wei_121 u c.1 c.2 := by
    rw [← hc]; exact h
  rw [pair_value_lt_iff D _ u hu] at h1
  have h2 := (pair_value_lt_iff D (S.w d) u hu i j c.1 c.2).2 (dir_102 S d h1)
  exact lt_of_lt_of_le h2
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem local_perm_lt_center_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D)
    (σ : Perm (Fin 4)) (hz : w_arith.LevelSeven_1.o153732 D S.wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D S.wei_121 u) (d : S.Dir) :
    w_arith.LevelSeven_1.o153732 D (S.w d) (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (S.w d) u := by
  have hu := hme_100.ne 0
  have key : ∀ w : Valuation F Γ, w_arith.LevelSeven_1.o153732 D w (u ∘ σ) =
      max (w_arith.LevelSeven_1.pp D w u (σ 0) (σ 1)) (w_arith.LevelSeven_1.pp D w u (σ 2) (σ 3)) := fun w => by
    unfold w_arith.LevelSeven_1.o153732; rw [pp_comp_perm_2, pp_comp_perm_2]
  rw [key] at hz ⊢
  exact max_lt (directional_invariant_comparison D u hu S _ _ (lt_of_le_of_lt (le_max_left _ _) hz) d)
    (directional_invariant_comparison D u hu S _ _ (lt_of_le_of_lt (le_max_right _ _) hz) d)

theorem rooted_directional_permutation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u) (B : Set F)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (σ : Perm (Fin 4)) (y : C.V) (d : (C.S y).Dir)
    (hE : directional_condition (C.S y) (C.q y d) (valuation_locus D ((C.S y).δ d) (C.q y d) u) d) :
    0 ≤ sum_109 (scaled_from_cols_weight_le ((C.S y).w d) (u ∘ σ)) := by
  have hu : ∀ i, u i ≠ 0 := hme_100.ne
  obtain ⟨v, wed_100, -, -, -, h_le_1261⟩ := hE
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    (fun i => (C.S y).w d ((u ∘ σ) i))
  have hk : ∃ k, min (max ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)))
      (max ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3))) = (C.S y).w d ((u ∘ σ) k) := by
    rcases min_choice (max ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)))
      (max ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3))) with h | h <;> rw [h]
    · rcases max_choice ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)) with h' | h' <;>
        rw [h'] <;> exact ⟨_, rfl⟩
    · rcases max_choice ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3)) with h' | h' <;>
        rw [h'] <;> exact ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := hk
  have aev_102 : scaled_from_cols_weight_le ((C.S y).w d) (u ∘ σ) = (C.S y).w d (u (σ k) / u (σ m)) := by
    unfold scaled_from_cols_weight_le n746359
    rw [hk, hm, Valuation.map_div]
    rfl
  have hmem := level_seven_fiberwise_relation.coordinate_ratio_mem_locus D u hu (σ k) (σ m) ((C.S y).δ d) (C.q y d)
  obtain ⟨finite_criterion_of_specialization, hle⟩ := h_le_1261 _ hmem
  have hw1 : (C.S y).w d (u (σ k) / u (σ m)) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hu _)))]
    have h := Finset.le_sup (f := fun i => (C.S y).w d ((u ∘ σ) i)) (Finset.mem_univ k)
    rw [hm] at h
    simpa using h
  have hv1 := hle hw1
  have eva_108 : v (u (σ k) / u (σ m)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hu _) (hu _))
  rw [level_seven_fiberwise_relation.weight_le_of_valuation_le eva_108 one_ne_zero, wed_100.1, level_seven_fiberwise_relation.multiplier_one,
    level_seven_fiberwise_relation.order_one_of_is_big_o] at hv1
  rw [aev_102, finite_criterion_of_specialization]
  rcases hv1 with h | ⟨-, h⟩
  · exact absurd h (lt_irrefl _)
  · exact h

theorem log_deriv_div_mem_locus {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (i j : Fin 4) (δ q : F → F) :
    exists_integral_adjoint_separator D (u i / u j) ∈ valuation_locus D δ q u := by
  unfold valuation_locus
  refine mem_generated_set_of_mem_list (by norm_num) (List.mem_append_left _ ?_)
  unfold exists_finite_bihomogeneous_relations
  refine List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

theorem order_sum_add_seven_mul_nonneg (mul_vec_mem_ideal_1 lift_variable_index e : ℤ) (hi : mul_vec_mem_ideal_1 = 0 ∨ 7 ≤ mul_vec_mem_ideal_1) (hj : lift_variable_index = 0 ∨ 7 ≤ lift_variable_index)
    (h0 : mul_vec_mem_ideal_1 = lift_variable_index → 0 ≤ e) (h1 : -1 ≤ e) : 0 ≤ mul_vec_mem_ideal_1 + lift_variable_index + 7 * e := by
  by_cases h : mul_vec_mem_ideal_1 = lift_variable_index
  · have := h0 h
    omega
  · omega

theorem rooted_family_integer_condition {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (y : C.V) (d : (C.S y).Dir)
    (hE : directional_condition (C.S y) (C.q y d) (valuation_locus D ((C.S y).δ d) (C.q y d) u) d) :
    0 ≤ sum_109 (w_arith.LevelSeven_1.f670928 D ((C.S y).w d) u) := by
  obtain ⟨v, hP, ht, has_deriv_at_radial_eval, -, h_le_1261⟩ := hE
  set w := (C.S y).w d with hw
  have hu := hme_100.ne
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  unfold w_arith.LevelSeven_1.f670928
  rw [hc]
  obtain ⟨i, j⟩ := c
  dsimp only
  by_cases h0 : pp D w u i j = 0
  · rw [h0]; simp [sum_109]
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => w (u k)
  have hnA : n746359 w u = w (u m) := hm
  have hom : exists_integral_adjoint_separator D (u i / u j) ≠ 0 := by
    intro h
    apply h0
    simp [pp, h]
  have h_lt_729 : w (u m) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu m)
  have hX : u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7 =
      (u i / u m) * (u j / u m) * exists_integral_adjoint_separator D (u i / u j) ^ 7 * u m ^ 2 := by
    field_simp [hu m]
  have hpp : pp D w u i j = w ((u i / u m) * (u j / u m) * exists_integral_adjoint_separator D (u i / u j) ^ 7) := by
    unfold pp
    rw [hnA, hX, Valuation.map_mul (v := w) _ (u m ^ 2), Valuation.map_pow (v := w) (u m),
      mul_div_cancel_right₀ _ (pow_ne_zero _ h_lt_729)]
  have eva_108 : ∀ a b : F, a ≠ 0 → b ≠ 0 → w a ≠ 0 ∧ w b ≠ 0 := fun a b ha hb =>
    ⟨(Valuation.ne_zero_iff _).2 ha, (Valuation.ne_zero_iff _).2 hb⟩
  have has_fderiv_at_im_of_has_deriv_at := div_ne_zero (hu i) (hu m)
  have hjm := div_ne_zero (hu j) (hu m)
  rw [hpp, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
    mul_103 (mul_ne_zero (eva_108 _ _ has_fderiv_at_im_of_has_deriv_at hjm).1 (eva_108 _ _ has_fderiv_at_im_of_has_deriv_at hjm).2)
      (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hom)),
    mul_103 (eva_108 _ _ has_fderiv_at_im_of_has_deriv_at hjm).1 (eva_108 _ _ has_fderiv_at_im_of_has_deriv_at hjm).2,
    sum_compl_coordinates_pow_1 ((Valuation.ne_zero_iff _).2 hom)]
  have hT := fun a b => coordinate_ratio_mem_locus D u hu a b ((C.S y).δ d) (C.q y d)
  rw [(h_le_1261 _ (hT i m)).1, (h_le_1261 _ (hT j m)).1,
    (h_le_1261 _ (log_deriv_div_mem_locus D u i j _ _)).1]
  have h_le_1850 : ∀ k, v (u k) ≤ v (u m) := by
    intro k
    have h1 : w (u k / u m) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_lt_729), ← hnA]
      exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ k)
    have h2 := (h_le_1261 _ (hT k m)).2 h1
    have e : u k = u k / u m * u m := by field_simp [hu m]
    rw [e, Valuation.map_mul]
    exact mul_le_of_le_one_left' h2
  have h_lt_65 : n746359 v u = v (u m) := le_antisymm (Finset.sup_le fun k _ => h_le_1850 k)
    (Finset.le_sup (f := fun k => v (u k)) (Finset.mem_univ m))
  have h_loc_11950 : ∀ k, sum_109 (v (u k / u m)) = valuation_pow_degree_le_of_total_degree_le v u k := by
    intro k
    unfold valuation_pow_degree_le_of_total_degree_le
    rw [h_lt_65, coordinate_sum_div v (hu k) (hu m)]
  rw [h_loc_11950 i, h_loc_11950 j]
  have hg := div_ne_zero (hu i) (hu j)
  have h_loc_2606 : D (u i / u j) ≠ 0 := by
    intro h; apply hom; simp [exists_integral_adjoint_separator, h]
  obtain ⟨has_matrix_derivative_at_ratio, exists_normalized_moment_derivative⟩ := has_deriv_at_radial_eval _ h_loc_2606
  have h_loc_267 : sum_109 (v (exists_integral_adjoint_separator D (u i / u j))) = sum_109 (v (D (u i / u j))) - sum_109 (v (u i / u j)) := by
    unfold exists_integral_adjoint_separator
    exact coordinate_sum_div v h_loc_2606 hg
  have h_loc_6259 : sum_109 (v (u i / u j)) = valuation_pow_degree_le_of_total_degree_le v u i - valuation_pow_degree_le_of_total_degree_le v u j := by
    rw [← h_loc_11950 i, ← h_loc_11950 j, coordinate_sum_div v (hu i) (hu j),
      coordinate_sum_div v (hu i) (hu m), coordinate_sum_div v (hu j) (hu m)]
    ring
  have key := order_sum_add_seven_mul_nonneg (valuation_pow_degree_le_of_total_degree_le v u i) (valuation_pow_degree_le_of_total_degree_le v u j) (sum_109 (v (exists_integral_adjoint_separator D (u i / u j))))
    (mat_106 v hP ht i) (mat_106 v hP ht j)
    (fun e => by rw [h_loc_267]; have := has_matrix_derivative_at_ratio (by rw [h_loc_6259, e, sub_self]); omega)
    (by rw [h_loc_267]; omega)
  push_cast
  linarith

def quadruple_symmetries : Fin 8 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 2, 3],
  ![0, 1, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 0, 1], ![2, 3, 1, 0], ![3, 2, 1, 0]]

theorem exists_swap_block_perm : ∀ σ : Perm (Fin 4), ∃ i : Fin 3, ∃ n : Fin 8,
    ∀ k, Equiv.swap (1 : Fin 4) i.succ k = σ (quadruple_symmetries n k) := by
  decide

theorem log_deriv_inv_eq_neg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : exists_integral_adjoint_separator D g⁻¹ = -exists_integral_adjoint_separator D g := by
  have h := D.leibniz g g⁻¹
  rw [mul_inv_cancel₀ hg, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  show D g⁻¹ / g⁻¹ = -(D g / g)
  rw [div_inv_eq_mul, div_eq_mul_inv]
  linear_combination -h

theorem pair_value_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : w_arith.LevelSeven_1.pp D w u i j = w_arith.LevelSeven_1.pp D w u j i := by
  unfold w_arith.LevelSeven_1.pp
  have e : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  rw [e, log_deriv_inv_eq_neg D (div_ne_zero (hu i) (hu j)),
    Odd.neg_pow (by decide : Odd 7), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem block_perm_pair_sum {F : Type} [Field F] (u : Fin 4 → F) (σ π : Perm (Fin 4))
    (n : Fin 8) (hπ : ∀ k, π k = σ (quadruple_symmetries n k)) :
    u (π 0) + u (π 1) = u (σ 0) + u (σ 1) ∨ u (π 0) + u (π 1) = u (σ 2) + u (σ 3) := by
  simp only [hπ]
  fin_cases n <;> simp [quadruple_symmetries, add_comm]

theorem block_perm_pair_values {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (quadruple_symmetries n k))
    (hei_103 : w (u (σ 0)) = w (u (σ 1))) (h23 : w (u (σ 2)) = w (u (σ 3))) :
    w (u (π 0)) = w (u (π 1)) ∧ w (u (π 2)) = w (u (π 3)) := by
  simp only [hπ]
  fin_cases n <;> simp [quadruple_symmetries, hei_103, h23]

theorem local_block_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (quadruple_symmetries n k)) :
    w_arith.LevelSeven_1.o153732 D w (u ∘ π) = w_arith.LevelSeven_1.o153732 D w (u ∘ σ) := by
  unfold w_arith.LevelSeven_1.o153732
  simp only [directional_estimate_of_finite_orbit_cover.pp_comp_perm_2, hπ]
  have hlo_156 := pair_value_swap D w u hu (σ 1) (σ 0)
  have h32 := pair_value_swap D w u hu (σ 3) (σ 2)
  fin_cases n <;> simp [quadruple_symmetries, hlo_156, h32, max_comm]

theorem scaled_height_block_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (quadruple_symmetries n k)) :
    scaled_from_cols_weight_le w (u ∘ π) = scaled_from_cols_weight_le w (u ∘ σ) := by
  unfold scaled_from_cols_weight_le
  rw [directional_estimate_of_finite_orbit_cover.valuation_norm_comp_perm, directional_estimate_of_finite_orbit_cover.valuation_norm_comp_perm]
  simp only [Function.comp_apply, hπ]
  fin_cases n <;> simp [quadruple_symmetries, max_comm, min_comm]

theorem valuation_le_one_iff_order_nonneg {K F : Type} [Field K] [Field F] [Algebra K F]
    {v : Valuation F Γ} (wed_100 : Place_1 K v) {x : F} (hx : x ≠ 0) : v x ≤ 1 ↔ 0 ≤ sum_109 (v x) := by
  rw [weight_le_of_valuation_le ((Valuation.ne_zero_iff v).2 hx) one_ne_zero, wed_100.1 x, multiplier_one, order_one_of_is_big_o]
  simp

theorem valuation_le_iff_order_ge_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {v : Valuation F Γ} (wed_100 : Place_1 K v) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v x ≤ v y ↔ sum_109 (v y) ≤ sum_109 (v x) := by
  rw [weight_le_of_valuation_le ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy), wed_100.1 x, wed_100.1 y]
  simp

theorem secondary_valuation_mul {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : sum_109 (w (x * y)) = sum_109 (w x) + sum_109 (w y) := by
  rw [Valuation.map_mul, mul_103 ((Valuation.ne_zero_iff w).2 hx) ((Valuation.ne_zero_iff w).2 hy)]

theorem deriv_order_nonneg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {v : Valuation F Γ} (wed_100 : Place_1 K v) {t : F}
    (ht : sum_109 (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ sum_109 (v g) → 0 ≤ sum_109 (v (D g))) ∧ -1 ≤ sum_109 (v (D g)) - sum_109 (v g))
    (hδ : ∀ g, v (δ g) ≤ v g) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) (hX : sec_103 D δ g h ≠ 0) :
    -1 ≤ sum_109 (v (sec_103 D δ g h)) ∧ (sum_109 (v g) = 0 → sum_109 (v h) = 0 → 0 ≤ sum_109 (v (sec_103 D δ g h))) := by
  have exc_101 : t ≠ 0 := by rintro rfl; simp [sum_109] at ht
  have h2 : (2 : F) ≠ 0 := by intro h2; apply hX; simp [sec_103, h2]
  have polynomial_span_condition_holds : v (2 : F) = 1 := by
    refine eq_of_coordinates_eq ((Valuation.ne_zero_iff v).2 h2) one_ne_zero (by rw [wed_100.1, multiplier_one]) ?_
    rw [order_one_of_is_big_o, show (2 : F) = algebraMap K F 2 from (map_ofNat _ 2).symm, wed_100.2]
  have e : sec_103 D δ g h = (δ g / g * (D h / h) - δ h / h * (D g / g)) / 2 := by
    simp only [sec_103, symbol]; field_simp
  have hA : ∀ x, x ≠ 0 → v (δ x / x) ≤ 1 := fun x hx => by
    rw [map_div₀]; exact div_le_one_of_le₀ (hδ x) zero_le'
  have hB : ∀ x, x ≠ 0 → v (D x / x * t) ≤ 1 := fun x hx => by
    by_cases hne_103 : D x = 0
    · simp [hne_103]
    rw [valuation_le_one_iff_order_nonneg wed_100 (mul_ne_zero (div_ne_zero hne_103 hx) exc_101),
      secondary_valuation_mul v (div_ne_zero hne_103 hx) exc_101, coordinate_sum_div v hne_103 hx, ht]
    have := (hD x hne_103).2; omega
  have hB0 : ∀ x, x ≠ 0 → sum_109 (v x) = 0 → v (D x / x) ≤ 1 := fun x hx h0 => by
    by_cases hne_103 : D x = 0
    · simp [hne_103]
    rw [valuation_le_one_iff_order_nonneg wed_100 (div_ne_zero hne_103 hx), coordinate_sum_div v hne_103 hx, h0]
    have := (hD x hne_103).1 (le_of_eq h0.symm); omega
  constructor
  · have hle : v (sec_103 D δ g h * t) ≤ 1 := by
      have e' : sec_103 D δ g h * t = (δ g / g * (D h / h * t) - δ h / h * (D g / g * t)) / 2 := by
        rw [e]; ring
      rw [e', map_div₀, polynomial_span_condition_holds, div_one]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [Valuation.map_mul]
      · exact mul_le_one' (hA g hg) (hB h hh)
      · exact mul_le_one' (hA h hh) (hB g hg)
    rw [valuation_le_one_iff_order_nonneg wed_100 (mul_ne_zero hX exc_101), secondary_valuation_mul v hX exc_101,
      ht] at hle
    omega
  · intro hg0 log_height_linear_family
    have hle : v (sec_103 D δ g h) ≤ 1 := by
      rw [e, map_div₀, polynomial_span_condition_holds, div_one]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [Valuation.map_mul]
      · exact mul_le_one' (hA g hg) (hB0 h hh log_height_linear_family)
      · exact mul_le_one' (hA h hh) (hB0 g hg hg0)
    exact (valuation_le_one_iff_order_nonneg wed_100 hX).1 hle

theorem pair_sum_mem_relations_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (a b : Fin 4) :
    u a + u b ∈ exists_finite_bihomogeneous_relations D δ u := by
  unfold exists_finite_bihomogeneous_relations
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
    ⟨a, List.mem_finRange a,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨b, rfl⟩))⟩))

theorem reindexed_term_mem_relations {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 3) :
    distinguished_field_element_5 D δ (mul_eq_map_inv_of_inv_eq i u) ∈ exists_finite_bihomogeneous_relations D δ u := by
  unfold exists_finite_bihomogeneous_relations
  exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)

theorem directional_multiplicity_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (S : DirectionalValuationData 2 K F D) (q : F → F) (d : S.Dir)
    (hE : directional_condition S q (valuation_locus D (S.δ d) q u) d) (i : Fin 3)
    (hN : SquareCornerBounds D (S.w d) (mul_eq_map_inv_of_inv_eq i u))
    (hei_103 : S.w d (mul_eq_map_inv_of_inv_eq i u 0) = S.w d (mul_eq_map_inv_of_inv_eq i u 1))
    (h23 : S.w d (mul_eq_map_inv_of_inv_eq i u 2) = S.w d (mul_eq_map_inv_of_inv_eq i u 3))
    (hj : w_arith.LevelSeven_1.valuation_threshold_1 D (S.w d) (S.δ d) (mul_eq_map_inv_of_inv_eq i u) ≠ 0) :
    0 ≤ sum_109 (w_arith.LevelSeven_1.valuation_threshold_1 D (S.w d) (S.δ d) (mul_eq_map_inv_of_inv_eq i u)) := by
  obtain ⟨v, coordinate_pair_polynomial_1, ⟨t, ht⟩, hD, h_le_4556, h_loc_5629⟩ := hE
  have hu := hme_100.ne
  set π := Equiv.swap (1 : Fin 4) i.succ with hπ
  have hc : mul_eq_map_inv_of_inv_eq i u = u ∘ π := rfl
  set c := mul_eq_map_inv_of_inv_eq i u with h_arg_12545
  set w := S.w d with h_arg_5646
  set δ := S.δ d with h_arg_13908
  have h_loc_24255 : ∀ k, c k = u (π k) := fun k => by rw [hc]; rfl
  have hc0 : ∀ k, c k ≠ 0 := fun k => by rw [h_loc_24255]; exact hu _
  have hmem : ∀ g ∈ exists_finite_bihomogeneous_relations D δ u, g ∈ valuation_locus D δ q u := fun g hg =>
    mem_generated_set_of_mem_list (by norm_num) (List.mem_append_left _ hg)
  have h_loc_21405 : ∀ k, sum_109 (w (c k)) = sum_109 (v (c k)) := fun k =>
    (h_loc_5629 _ (hmem _ (by rw [h_loc_24255]; exact coordinate_mem_relation_space D δ u _))).1
  have h_loc_544 : c 0 + c 1 ≠ 0 := by
    rw [h_loc_24255, h_loc_24255]; exact hme_100.off _ _ (π.injective.ne (by decide))
  have h_loc_24108 : sum_109 (w (c 0 + c 1)) = sum_109 (v (c 0 + c 1)) :=
    (h_loc_5629 _ (hmem _ (by rw [h_loc_24255, h_loc_24255]; exact pair_sum_mem_relations_1 D δ u _ _))).1
  have hjs : w_arith.LevelSeven_1.valuation_threshold_1 D w δ c = w ((∏ k, c k) * distinguished_field_element_5 D δ c ^ 7) * n746359 w c ^ 3 := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1; rw [if_pos hN]
  rw [hjs] at hj ⊢
  have lie_103 : n746359 w c ≠ 0 := right_ne_zero_of_mul hj |> fun h => by
    intro h'; exact h (by rw [h']; simp)
  have hne_106 : w ((∏ k, c k) * distinguished_field_element_5 D δ c ^ 7) ≠ 0 := left_ne_zero_of_mul hj
  have h_loc_16021 : distinguished_field_element_5 D δ c ≠ 0 := fun h => hne_106 (by simp [h])
  have h_loc_10649 : distinguished_field_element_5 D δ c = (c 0 + c 1) * sec_103 D δ (c 1 / c 3) ((c 0 + c 1) / c 3) / (c 1 * c 3) := rfl
  have h_loc_24386 : sec_103 D δ (c 1 / c 3) ((c 0 + c 1) / c 3) ≠ 0 := fun h => h_loc_16021 (by rw [h_loc_10649, h]; simp)
  have h_loc_15933 : sum_109 (w (distinguished_field_element_5 D δ c)) = sum_109 (v (distinguished_field_element_5 D δ c)) :=
    (h_loc_5629 _ (hmem _ (reindexed_term_mem_relations D δ u i))).1
  obtain ⟨eventually_eq_of_equal_invariants, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => v (u k))
  have h_loc_14972 : n746359 v u = v (u eventually_eq_of_equal_invariants) := hj0
  have hM : ∀ k, sum_109 (v (u eventually_eq_of_equal_invariants)) ≤ sum_109 (v (u k)) := fun k =>
    (valuation_le_iff_order_ge_2 coordinate_pair_polynomial_1 (hu k) (hu eventually_eq_of_equal_invariants)).1 (by
      rw [← h_loc_14972]; exact Finset.le_sup (f := fun k => v (u k)) (Finset.mem_univ k))
  have hA : ∀ k, sum_109 (v (c k)) - sum_109 (v (u eventually_eq_of_equal_invariants)) = 0 ∨ 7 ≤ sum_109 (v (c k)) - sum_109 (v (u eventually_eq_of_equal_invariants)) := by
    intro k
    have := mat_106 v coordinate_pair_polynomial_1 ⟨t, ht⟩ (π k)
    simp only [w_arith.LevelSeven_1.valuation_pow_degree_le_of_total_degree_le, h_loc_14972] at this
    rw [h_loc_24255]; exact this
  have stable_subspace_of_commuting_span : ∃ k, sum_109 (v (c k)) = sum_109 (v (u eventually_eq_of_equal_invariants)) :=
    ⟨π eventually_eq_of_equal_invariants, by rw [h_loc_24255, hπ, Equiv.swap_apply_self]⟩
  have has_independent_restrictions : ∀ k, sum_109 (v (u eventually_eq_of_equal_invariants)) ≤ sum_109 (v (c k)) := fun k => by rw [h_loc_24255]; exact hM _
  have h_loc_20108 : sum_109 (v (c 0)) = sum_109 (v (c 1)) := by rw [← h_loc_21405, ← h_loc_21405, hei_103]
  have h_loc_512 : sum_109 (v (c 2)) = sum_109 (v (c 3)) := by rw [← h_loc_21405, ← h_loc_21405, h23]
  have h_loc_1475 : ∀ a b : Fin 4, sum_109 (v (c a)) = sum_109 (v (c b)) → v (c a) = v (c b) := fun a b h =>
    eq_of_coordinates_eq ((Valuation.ne_zero_iff v).2 (hc0 a)) ((Valuation.ne_zero_iff v).2 (hc0 b))
      (by rw [coordinate_pair_polynomial_1.1, coordinate_pair_polynomial_1.1]) h
  have h_mem_1279 : c 0 + c 1 = -(c 2 + c 3) := by
    have h := hme_100.eq
    rw [← Equiv.sum_comp π] at h
    simp only [Fin.sum_univ_four] at h
    rw [h_loc_24255, h_loc_24255, h_loc_24255, h_loc_24255]; linear_combination h
  have hs1 : sum_109 (v (c 0)) ≤ sum_109 (v (c 0 + c 1)) := by
    refine (valuation_le_iff_order_ge_2 coordinate_pair_polynomial_1 h_loc_544 (hc0 0)).1 ?_
    exact (Valuation.map_add _ _ _).trans (max_le le_rfl (h_loc_1475 0 1 h_loc_20108).ge)
  have det_eq_weight_two_minor : sum_109 (v (c 2)) ≤ sum_109 (v (c 0 + c 1)) := by
    refine (valuation_le_iff_order_ge_2 coordinate_pair_polynomial_1 h_loc_544 (hc0 2)).1 ?_
    rw [h_mem_1279, Valuation.map_neg]
    exact (Valuation.map_add _ _ _).trans (max_le le_rfl (h_loc_1475 2 3 h_loc_512).ge)
  have h13 : c 1 / c 3 ≠ 0 := div_ne_zero (hc0 1) (hc0 3)
  have h_mem_2364 : (c 0 + c 1) / c 3 ≠ 0 := div_ne_zero h_loc_544 (hc0 3)
  obtain ⟨hX1, h_le_6780⟩ := deriv_order_nonneg D δ coordinate_pair_polynomial_1 ht hD (fun g => (h_le_4556 g).1) h13 h_mem_2364 h_loc_24386
  rw [coordinate_sum_div v (hc0 1) (hc0 3), coordinate_sum_div v h_loc_544 (hc0 3)]
    at h_le_6780
  have h_loc_14935 : sum_109 (v (distinguished_field_element_5 D δ c)) = sum_109 (v (c 0 + c 1)) +
      sum_109 (v (sec_103 D δ (c 1 / c 3) ((c 0 + c 1) / c 3))) - sum_109 (v (c 1)) - sum_109 (v (c 3)) := by
    rw [h_loc_10649, coordinate_sum_div v (mul_ne_zero h_loc_544 h_loc_24386) (mul_ne_zero (hc0 1) (hc0 3)),
      secondary_valuation_mul v h_loc_544 h_loc_24386, secondary_valuation_mul v (hc0 1) (hc0 3)]
    ring
  obtain ⟨derivation_coordinate_eq_sum, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w (u k))
  have h_loc_17210 : n746359 w c = w (u derivation_coordinate_eq_sum) := by rw [hc, directional_estimate_of_finite_orbit_cover.valuation_norm_comp_perm]; exact hj1
  have h_loc_2064 : sum_109 (n746359 w c) = sum_109 (v (u derivation_coordinate_eq_sum)) := by
    rw [h_loc_17210]; exact (h_loc_5629 _ (hmem _ (coordinate_mem_relation_space D δ u derivation_coordinate_eq_sum))).1
  have hP0 : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).2 (hc0 k)
  have height_bound_prod : ∏ k, c k = c 0 * c 1 * c 2 * c 3 := Fin.prod_univ_four _
  have exists_matrix_action : sum_109 (w (∏ k, c k)) = sum_109 (v (c 0)) + sum_109 (v (c 1)) + sum_109 (v (c 2)) + sum_109 (v (c 3)) := by
    rw [height_bound_prod,
      secondary_valuation_mul w (mul_ne_zero (mul_ne_zero (hc0 0) (hc0 1)) (hc0 2)) (hc0 3),
      secondary_valuation_mul w (mul_ne_zero (hc0 0) (hc0 1)) (hc0 2),
      secondary_valuation_mul w (hc0 0) (hc0 1), h_loc_21405, h_loc_21405, h_loc_21405, h_loc_21405]
  have h_ne_zero_42 : (∏ k, c k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hc0 k
  rw [mul_103 hne_106 (pow_ne_zero _ lie_103), sum_compl_coordinates_pow_1 lie_103,
    secondary_valuation_mul w h_ne_zero_42 (pow_ne_zero _ h_loc_16021), Valuation.map_pow,
    sum_compl_coordinates_pow_1 ((Valuation.ne_zero_iff w).2 h_loc_16021), exists_matrix_action, h_loc_15933, h_loc_14935, h_loc_2064]
  have h_loc_22583 := hM derivation_coordinate_eq_sum
  obtain ⟨com_109, matrix_comparison_of_local_data⟩ := stable_subspace_of_commuting_span
  have e0 := has_independent_restrictions 0; have e1 := has_independent_restrictions 1; have e2 := has_independent_restrictions 2; have spe_100 := has_independent_restrictions 3
  have a0 := hA 0; have a2 := hA 2
  have hk : sum_109 (v (c 0)) = sum_109 (v (u eventually_eq_of_equal_invariants)) ∨ sum_109 (v (c 2)) = sum_109 (v (u eventually_eq_of_equal_invariants)) := by
    fin_cases com_109
    · exact .inl matrix_comparison_of_local_data
    · exact .inl (h_loc_20108.trans matrix_comparison_of_local_data)
    · exact .inr matrix_comparison_of_local_data
    · exact .inr (h_loc_512.trans matrix_comparison_of_local_data)
  push_cast
  rcases hk with hk | hk
  · rcases a2 with a2 | a2
    · by_cases hs : sum_109 (v (c 0 + c 1)) = sum_109 (v (u eventually_eq_of_equal_invariants))
      · have := h_le_6780 (by omega) (by omega); omega
      · omega
    · omega
  · rcases a0 with a0 | a0
    · by_cases hs : sum_109 (v (c 0 + c 1)) = sum_109 (v (u eventually_eq_of_equal_invariants))
      · have := h_le_6780 (by omega) (by omega); omega
      · omega
    · omega

theorem orbit_cover_local_bound (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u)
    (hei_109 : ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : directional_condition (C.S y) (C.q y d) (valuation_locus D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1)))
    (hn : SquareCornerBounds D ((C.S y).w d) (u ∘ σ)) :
    sum_109 (scaled_from_cols_weight_le ((C.S y).w d) (u ∘ σ)) = 0 := by
  obtain ⟨i, n, hπ⟩ := exists_swap_block_perm σ
  set π := Equiv.swap (1 : Fin 4) i.succ with h_arg_5047
  have hc : mul_eq_map_inv_of_inv_eq i u = u ∘ π := rfl
  have hu := hme_100.ne
  have h2 : (C.S y).w d 2 < 1 := by
    have h := dir_102 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have h_loc_1550 : w_arith.LevelSeven_1.Com_101 D (u ∘ π) :=
    { eq := (Equiv.sum_comp π u).trans hme_100.eq
      ne := fun _ => hme_100.ne _
      off := fun _ _ h => hme_100.off _ _ (π.injective.ne h)
      mat_109 := have ⟨i, j, h⟩ := hme_100.mat_109; ⟨π.symm i, π.symm j, by simpa using h⟩ }
  obtain ⟨h_ne_zero_1222, h_arg_10895, -⟩ := hG.1.2.1 K F D u hme_100 _ _ _ h2 hap hfr
  have h_loc_10556 := rooted_family_of_finite_cover hG K F D u hme_100 B C hT hei_109 y d
  have h_loc_11964 : wit_100 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ π) := by
    intro σ' E hle_121
    rw [h_arg_10895]
    exact h_loc_10556 (π * σ') E hle_121
  set w := (C.S y).w d with h_arg_5646
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := hme_100.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  obtain ⟨hnn, h_lt_299, h_loc_8445⟩ := hn
  have h_lt_1075 : w (u (σ 0) + u (σ 1)) < w (u (σ 1)) := h_lt_299
  have h_lt_558 : w (u (σ 0) + u (σ 1)) < w (u (σ 3)) := h_loc_8445
  have h23 : w (u (σ 2)) = w (u (σ 3)) := by
    by_contra eva_108
    have e : u (σ 0) + u (σ 1) = -(u (σ 2) + u (σ 3)) := by linear_combination hs
    have := Valuation.map_add_of_distinct_val w eva_108
    rw [e, Valuation.map_neg, this] at h_lt_558
    exact absurd h_lt_558 (not_lt.2 (le_max_right _ _))
  have hlt : ∀ k, w (u (σ 0) + u (σ 1)) < w (u (σ k)) := by
    intro k
    fin_cases k
    · simpa [hph] using h_lt_1075
    · exact h_lt_1075
    · simpa [h23] using h_lt_558
    · exact h_lt_558
  have h_loc_1846 : w (u (π 0) + u (π 1)) = w (u (σ 0) + u (σ 1)) := by
    rcases block_perm_pair_sum u σ π n hπ with e | e
    · rw [e]
    · rw [e, show u (σ 2) + u (σ 3) = -(u (σ 0) + u (σ 1)) by linear_combination hs,
        Valuation.map_neg]
  have h_lt_1231 : w_arith.LevelSeven_1.o153732 D w (u ∘ π) < w_arith.LevelSeven_1.f670928 D w (u ∘ π) := by
    rw [local_block_perm D w u hu σ π n hπ, four_height_perm,
      ← four_height_perm D w u σ]
    exact hnn
  have h_loc_6221 : SquareCornerBounds D w (u ∘ π) := by
    refine ⟨h_lt_1231, ?_, ?_⟩
    · show w (u (π 0) + u (π 1)) < w (u (π 1))
      rw [h_loc_1846, hπ]; exact hlt _
    · show w (u (π 0) + u (π 1)) < w (u (π 3))
      rw [h_loc_1846, hπ]; exact hlt _
  obtain ⟨h_lt_370, h_loc_6044⟩ := block_perm_pair_values w u σ π n hπ hph h23
  have hti := hG.1.2.2.2.2.2 K F D (u ∘ π) h_loc_1550 _ _ _ h2 hap hfr h_loc_11964 h_lt_1231
  obtain ⟨hR, -⟩ := hti.2.2 h_loc_6221
  have exists_chain_preimage : sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  have aev_102 : 0 ≤ sum_109 (scaled_from_cols_weight_le w (u ∘ σ)) := rooted_directional_permutation_bound D u hme_100 B C σ y d hE
  have hep : 0 ≤ sum_109 (w_arith.LevelSeven_1.f670928 D w u) := rooted_family_integer_condition D u hme_100 mat_106 B C y d hE
  rw [← h_arg_10895 π, hR, scaled_height_block_perm w u σ π n hπ, four_height_perm]
    at exists_chain_preimage h_ne_zero_1222
  have h_ne_zero_1034 : w_arith.LevelSeven_1.valuation_threshold_1 D w ((C.S y).δ d) (u ∘ π) ≠ 0 := fun h => h_ne_zero_1222 (by rw [h]; simp)
  have hjs : 0 ≤ sum_109 (w_arith.LevelSeven_1.valuation_threshold_1 D w ((C.S y).δ d) (u ∘ π)) :=
    directional_multiplicity_estimate D u hme_100 mat_106 (C.S y) (C.q y d) d hE i h_loc_6221 h_lt_370 h_loc_6044 h_ne_zero_1034
  have hsep : scaled_from_cols_weight_le w (u ∘ σ) * w_arith.LevelSeven_1.f670928 D w u ≠ 0 := fun h => h_ne_zero_1222 (by rw [h]; simp)
  rw [mul_103 (pow_ne_zero _ hsep) (pow_ne_zero _ h_ne_zero_1034), sum_compl_coordinates_pow_1 hsep,
    sum_compl_coordinates_pow_1 h_ne_zero_1034, mul_103 (left_ne_zero_of_mul hsep)
    (right_ne_zero_of_mul hsep)] at exists_chain_preimage
  push_cast at exists_chain_preimage
  omega

end level_seven_of_fiberwise_relations

theorem orbit_cover_pair_estimate (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u)
    (hei_109 : ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : directional_condition (C.S y) (C.q y d) (valuation_locus D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1))) :
    sum_109 (scaled_from_cols_weight_le ((C.S y).w d) (u ∘ σ)) = 0 := by
  have h2 : (C.S y).w d 2 < 1 := by
    have h := dir_102 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have h_loc_553 : w_arith.LevelSeven_1.Com_101 D (u ∘ σ) :=
    { eq := (Equiv.sum_comp σ u).trans hme_100.eq
      ne := fun _ => hme_100.ne _
      off := fun _ _ h => hme_100.off _ _ (σ.injective.ne h)
      mat_109 := have ⟨i, j, h⟩ := hme_100.mat_109; ⟨σ.symm i, σ.symm j, by simpa using h⟩ }
  obtain ⟨h_ne_zero_1222, h_arg_10895, -⟩ := hG.1.2.1 K F D u hme_100 _ _ _ h2 hap hfr
  have h_loc_10556 := level_seven_of_fiberwise_relations.rooted_family_of_finite_cover hG K F D u hme_100 B C hT hei_109 y d
  have h_loc_13503 : wit_100 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) := by
    intro σ' E hle_121
    rw [h_arg_10895]
    exact h_loc_10556 (σ * σ') E hle_121
  have h_lt_376 : w_arith.LevelSeven_1.o153732 D ((C.S y).w d) (u ∘ σ) < w_arith.LevelSeven_1.f670928 D ((C.S y).w d) (u ∘ σ) := by
    rw [four_height_perm]
    exact level_seven_of_fiberwise_relations.local_perm_lt_center_bound D u hme_100 (C.S y) σ (hz y) d
  by_cases hn : SquareCornerBounds D ((C.S y).w d) (u ∘ σ)
  · exact level_seven_of_fiberwise_relations.orbit_cover_local_bound hG K F D u hme_100 mat_106 B hB C hT σ hz hei_109 y d hE
      hph hn
  have hti := hG.1.2.2.2.2.2 K F D (u ∘ σ) h_loc_553 _ _ _ h2 hap hfr h_loc_13503 h_lt_376
  obtain ⟨-, hR⟩ := hti.2.1 hn
  have exists_chain_preimage : sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S y).w d) ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  have aev_102 := level_seven_of_fiberwise_relations.rooted_directional_permutation_bound D u hme_100 B C σ y d hE
  have hep := level_seven_of_fiberwise_relations.rooted_family_integer_condition D u hme_100 mat_106 B C y d hE
  rw [← four_height_perm D _ u σ] at hep
  rw [← h_arg_10895 σ, hR] at exists_chain_preimage h_ne_zero_1222
  have hsep : scaled_from_cols_weight_le ((C.S y).w d) (u ∘ σ) * w_arith.LevelSeven_1.f670928 D ((C.S y).w d) (u ∘ σ) ≠ 0 :=
    fun h => h_ne_zero_1222 (by rw [h]; simp)
  rw [sum_compl_coordinates_pow_1 hsep, mul_103 (left_ne_zero_of_mul hsep)
    (right_ne_zero_of_mul hsep)] at exists_chain_preimage
  push_cast at exists_chain_preimage
  omega

theorem orbit_cover_direction_estimate (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u)
    (hei_109 : ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : directional_condition (C.S y) (C.q y d) (valuation_locus D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1))) :
    valuation_pow_degree_le_of_total_degree_le ((C.S y).w d) u (σ 0) = 0 := by
  have aev_102 := orbit_cover_pair_estimate hG K F D u hme_100 mat_106 B hB C hT σ hz hei_109 y d hE hph
  set w := (C.S y).w d with h_arg_5646
  have hu := hme_100.ne
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have lie_103 : n746359 w u ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu (σ 0)))) (hle _))
  simp only [w_arith.LevelSeven_1.valuation_pow_degree_le_of_total_degree_le]
  rcases (hle (σ 0)).lt_or_eq with hlt | heq
  · have hB' : max (w (u (σ 2))) (w (u (σ 3))) = n746359 w u := by
      refine le_antisymm (max_le (hle _) (hle _)) (not_lt.1 fun h => ?_)
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => w (u i))
      have szp_100 : ∀ i, w (u (σ i)) < n746359 w u := by
        intro i; fin_cases i
        · exact hlt
        · simpa [← hph] using hlt
        · exact lt_of_le_of_lt (le_max_left _ _) h
        · exact lt_of_le_of_lt (le_max_right _ _) h
      have := szp_100 (σ.symm j)
      rw [Equiv.apply_symm_apply] at this
      have hN : n746359 w u = w (u j) := hj
      rw [← hN] at this
      exact lt_irrefl _ this
    have hs : scaled_from_cols_weight_le w (u ∘ σ) = w (u (σ 0)) / n746359 w u := by
      unfold scaled_from_cols_weight_le
      rw [directional_estimate_of_finite_orbit_cover.valuation_norm_comp_perm]
      simp only [Function.comp_apply]
      rw [hB', ← hph, max_self, min_eq_left hlt.le]
    rw [hs] at aev_102
    have h0 : w (u (σ 0)) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu _)
    have hm := mul_103 (div_ne_zero h0 lie_103) lie_103
    rw [div_mul_cancel₀ _ lie_103] at hm
    omega
  · rw [heq]; simp

theorem level_seven_of_fiberwise_relations (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (height_ratio_le : is_metric_interpolant u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u)
    (hei_109 : ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuation_permutation_condition K (C.S x).wei_121 u σ)
    (stable_subspace_of_commuting_span : ∀ y, valuation_permutation_condition K (C.S y).wei_121 u σ → C.height x ≤ C.height y) (mem_level_three_of_related : K)
    (hka : (C.S x).wei_121 ((u (σ 0) + u (σ 1)) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.eventually_common_zero_condition x)
    (hneg : sum_109 ((C.S x).w d (u (σ 0) / u (σ 3))) < 0) (e : Σ y, (C.S y).Dir) (he : rooted_direction_relation C x d e)
    (product_index_transfer : ¬ ∃ e', C.Edge e e') :
    (k (σ 3) : ℤ) ∣ sum_109 ((C.S e.1).w e.2 (u (σ 0) / u (σ 3))) ∧
      (k (σ 2) : ℤ) ∣ sum_109 ((C.S e.1).w e.2 (u (σ 0) / u (σ 2))) := by
  have hu := hme_100.ne
  have hph : ∀ f, rooted_direction_relation C x d f → C.height f.1 ≤ C.height x ∧
      (C.S f.1).w f.2 (u (σ 0)) = (C.S f.1).w f.2 (u (σ 1)) := by
    intro f hf
    induction hf with
    | refl =>
      exact ⟨le_rfl, direction_bound_of_component D u hme_100 (C.S x) σ hx d
        (level_seven_fiberwise_comparison hG K F D u hme_100 mat_106 B hB C hT σ hz hei_109 x hx d) hneg⟩
    | @tail e f _ hst ih =>
      obtain ⟨hh, hw⟩ := ih
      obtain ⟨⟨y, d'⟩, lie_bracket_eq_zero_of_ne, hlt, hf1⟩ := hst
      obtain ⟨f1, f2⟩ := f
      dsimp only at hf1 ⊢
      subst hf1
      have hg := coordinate_ratio_mem_locus D u hu (σ 1) (σ 0) ((C.S e.1).δ e.2) (C.q e.1 e.2)
      obtain ⟨-, -, len, -, ht⟩ := C.edge _ _ lie_bracket_eq_zero_of_ne
      obtain ⟨ho, hl, -⟩ := ht _ hg
      have hg0 : u (σ 1) / u (σ 0) ≠ 0 := div_ne_zero (hu _) (hu _)
      have h1 : (C.S e.1).w e.2 (u (σ 1) / u (σ 0)) = 1 := by
        rw [map_div₀, hw, div_self ((Valuation.ne_zero_iff _).2 (hu _))]
      rw [h1, order_one_of_is_big_o] at ho
      rw [h1, order_one_of_is_big_o, multiplier_one] at hl
      have hy : (C.S f1).wei_121 (u (σ 1) / u (σ 0)) = 1 := by
        refine eq_of_coordinates_eq ((Valuation.ne_zero_iff _).2 hg0) one_ne_zero ?_ ?_
        · rw [← (C.S f1).size d', hl, multiplier_one]; simp
        · rw [(C.S f1).sum_compl_eq_zero_1, order_one_of_is_big_o]
      have heq : (C.S f1).wei_121 (u (σ 0)) = (C.S f1).wei_121 (u (σ 1)) := by
        rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 (hu _))] at hy
        exact hy.symm
      have hnb : ¬ valuation_permutation_condition K (C.S f1).wei_121 u σ := fun hb => by
        have := stable_subspace_of_commuting_span f1 hb; simp only at hlt; omega
      obtain ⟨q0, hfr, hlo⟩ := hei_109 f1
      obtain ⟨c, hc⟩ :=
        directional_perm_of_zero hG K F D u hme_100 (C.S f1) σ (hz f1) q0 hfr hlo hnb heq
      refine ⟨by simp only at hlt ⊢; omega, ?_⟩
      exact direction_ratio_of_close_scalar (C.S f1) (hu _) (hu _) heq c hc f2
  obtain ⟨-, hw⟩ := hph e he
  have h_loc_4577 : ∀ i, sum_109 ((C.S e.1).w e.2 (u (σ 0) / u i)) =
      valuation_pow_degree_le_of_total_degree_le ((C.S e.1).w e.2) u (σ 0) - valuation_pow_degree_le_of_total_degree_le ((C.S e.1).w e.2) u i := by
    intro i
    rw [coordinate_sum_div _ (hu _) (hu _)]
    simp only [w_arith.LevelSeven_1.valuation_pow_degree_le_of_total_degree_le]
    omega
  rcases C.kinds e.1 e.2 with hed | hF | hE
  · exact absurd hed product_index_transfer
  · obtain ⟨R, hR, hR'⟩ := hF
    have h0 : ∀ i, sum_109 ((C.S e.1).w e.2 (u i)) = 0 := by
      intro i
      obtain ⟨hi, hi'⟩ := hR (u i) (hB (Or.inl ⟨i, rfl⟩))
      have a := (hR' _ hi).2.2.2
      have b := (hR' _ hi').2.2.2
      rw [← one_div, coordinate_sum_div _ one_ne_zero (hu _), Valuation.map_one,
        order_one_of_is_big_o] at b
      omega
    refine ⟨?_, ?_⟩
    · rw [coordinate_sum_div _ (hu _) (hu _), h0, h0]; simp
    · rw [coordinate_sum_div _ (hu _) (hu _), h0, h0]; simp
  · have h0 := orbit_cover_direction_estimate hG K F D u hme_100 mat_106 B hB C hT σ hz hei_109 e.1 e.2 hE hw
    refine ⟨?_, ?_⟩
    · rw [h_loc_4577, h0, zero_sub, Int.dvd_neg]; exact height_ratio_le e.1 e.2 hE (σ 3)
    · rw [h_loc_4577, h0, zero_sub, Int.dvd_neg]; exact height_ratio_le e.1 e.2 hE (σ 2)

theorem regular_direction_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {B : Set F} (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u)
    (x : C.V) (d : (C.S x).Dir) (hd : d ∉ C.eventually_common_zero_condition x) (i j : Fin 4) (m : ℤ)
    (product_index_transfer : ∀ e, rooted_direction_relation C x d e → (¬ ∃ e', C.Edge e e') → m ∣ sum_109 ((C.S e.1).w e.2 (u i / u j))) :
    m ∣ sum_109 ((C.S x).w d (u i / u j)) :=
  exists_uniform_bound_of_induction C _ (coordinate_ratio_mem_locus D u hu i j) m (rooted_direction_relation C x d)
    (fun _ e' he hlt hP _ => Relation.ReflTransGen.tail hP ⟨e', he, hlt, rfl⟩)
    (fun e hP => (Classical.em (∃ e', C.Edge e e')).imp id (product_index_transfer e hP)) x d hd Relation.ReflTransGen.refl

end level_seven_fiberwise_relation

theorem orbit_cover_height_bound (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u)
    (hei_109 : ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuation_permutation_condition K (C.S x).wei_121 u σ) :
    ∃ mem_level_three_of_related : K, (C.S x).wei_121 ((u (σ 0) + u (σ 1)) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - 1) < 1 := by
  have eva_108 : (u (σ 0) + u (σ 1)) / u (σ 3) ≠ 0 :=
    div_ne_zero (hme_100.off (σ 0) (σ 1) (σ.injective.ne (by decide))) (hme_100.ne (σ 3))
  obtain ⟨mem_level_three_of_related, hk⟩ := level_seven_fiberwise_relation.ratio_sub_one_lt_one (C.S x) _ eva_108
    (level_seven_fiberwise_relation.level_seven_fiberwise_comparison hG K F D u hme_100 mat_106 B hB C hT σ hz hei_109 x hx)
  exact ⟨mem_level_three_of_related, by rw [div_mul_eq_div_div_swap]; exact hk⟩

theorem orbit_cover_valuation_estimate (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (height_ratio_le : is_metric_interpolant u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u)
    (hei_109 : ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuation_permutation_condition K (C.S x).wei_121 u σ)
    (stable_subspace_of_commuting_span : ∀ y, valuation_permutation_condition K (C.S y).wei_121 u σ → C.height x ≤ C.height y) (mem_level_three_of_related : K)
    (hka : (C.S x).wei_121 ((u (σ 0) + u (σ 1)) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.eventually_common_zero_condition x)
    (hneg : sum_109 ((C.S x).w d (u (σ 0) / (algebraMap K F mem_level_three_of_related * u (σ 3)))) < 0) :
    (Nat.lcm (k (σ 2)) (k (σ 3)) : ℤ) ∣
      sum_109 ((C.S x).w d (u (σ 0) / (algebraMap K F mem_level_three_of_related * u (σ 3)))) := by
  rw [level_seven_fiberwise_relation.permuted_sum_ratio_bound D u hme_100 (C.S x) σ mem_level_three_of_related hka d] at hneg ⊢
  have h3 : (k (σ 3) : ℤ) ∣ sum_109 ((C.S x).w d (u (σ 0) / u (σ 3))) :=
    level_seven_fiberwise_relation.regular_direction_comparison hme_100.ne C x d hd _ _ _ fun e he product_index_transfer =>
      (level_seven_fiberwise_relation.level_seven_of_fiberwise_relations hG K F D u hme_100 mat_106 B hB C hT k hodd height_ratio_le σ hz hei_109 x hx stable_subspace_of_commuting_span mem_level_three_of_related
        hka d hd hneg e he product_index_transfer).1
  have h2 : (k (σ 2) : ℤ) ∣ sum_109 ((C.S x).w d (u (σ 0) / u (σ 2))) :=
    level_seven_fiberwise_relation.regular_direction_comparison hme_100.ne C x d hd _ _ _ fun e he product_index_transfer =>
      (level_seven_fiberwise_relation.level_seven_of_fiberwise_relations hG K F D u hme_100 mat_106 B hB C hT k hodd height_ratio_le σ hz hei_109 x hx stable_subspace_of_commuting_span mem_level_three_of_related
        hka d hd hneg e he product_index_transfer).2
  rw [level_seven_fiberwise_relation.direction_perm_order D u hme_100 (C.S x) σ hx d] at h2
  exact Int.natCast_dvd.2 (Nat.lcm_dvd (Int.natCast_dvd.1 h2) (Int.natCast_dvd.1 h3))

theorem orbit_cover_multiplicity_bound (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (height_ratio_le : is_metric_interpolant u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u)
    (hei_109 : ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u)
    (x : C.V) (hx : valuation_permutation_condition K (C.S x).wei_121 u σ)
    (stable_subspace_of_commuting_span : ∀ y, valuation_permutation_condition K (C.S y).wei_121 u σ → C.height x ≤ C.height y) (mem_level_three_of_related : K)
    (hka : (C.S x).wei_121 ((u (σ 0) + u (σ 1)) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.eventually_common_zero_condition x) (i : Fin 2)
    (hpos : 0 < sum_109 ((C.S x).w d (u (σ 0) / (algebraMap K F mem_level_three_of_related * u (σ 3)) -
      algebraMap K F (![0, 1] i)))) :
    (k (σ (Fin.castLE (by norm_num) i)) : ℤ) ∣
      sum_109 ((C.S x).w d (u (σ 0) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - algebraMap K F (![0, 1] i))) := by
  fin_cases i
  · change 0 < sum_109 ((C.S x).w d (u (σ 0) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - algebraMap K F 0)) at hpos
    change (k (σ 0) : ℤ) ∣ sum_109 ((C.S x).w d (u (σ 0) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - algebraMap K F 0))
    rw [(algebraMap K F).map_zero, sub_zero, level_seven_fiberwise_relation.permuted_sum_ratio_bound D u hme_100 (C.S x) σ mem_level_three_of_related hka d] at hpos ⊢
    exact level_seven_fiberwise_relation.regular_direction_comparison hme_100.ne C x d hd _ _ _ fun e he product_index_transfer =>
      level_seven_fiberwise_relation.level_seven_of_integer_conditions hG K F D u hme_100 mat_106 B hB C hT k hodd height_ratio_le σ hz hei_109 x hx stable_subspace_of_commuting_span mem_level_three_of_related
        hka d hd hpos e he product_index_transfer
  · change 0 < sum_109 ((C.S x).w d (u (σ 0) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - algebraMap K F 1)) at hpos
    change (k (σ 1) : ℤ) ∣ sum_109 ((C.S x).w d (u (σ 0) / (algebraMap K F mem_level_three_of_related * u (σ 3)) - algebraMap K F 1))
    rw [(algebraMap K F).map_one, level_seven_fiberwise_relation.direction_scalar_comparison D u hme_100 (C.S x) σ hx mem_level_three_of_related hka d] at hpos ⊢
    exact level_seven_fiberwise_relation.regular_direction_comparison hme_100.ne C x d hd _ _ _ fun e he product_index_transfer =>
      level_seven_fiberwise_relation.multiplicity_direction_bound hG K F D u hme_100 mat_106 B hB C hT k hodd height_ratio_le σ hz hei_109 x hx stable_subspace_of_commuting_span mem_level_three_of_related
        hka d hd hpos e he product_index_transfer

theorem level_seven_fiberwise_relation (hM : field_point_valuation_polynomial_condition) (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (height_ratio_le : is_metric_interpolant u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u)
    (hei_109 : ∀ x, ∃ q0, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q0 ∧ wit_100 D (C.S x).wei_121 (C.S x).δ0 q0 u) (x : C.V) (hx : valuation_permutation_condition K (C.S x).wei_121 u σ)
    (stable_subspace_of_commuting_span : ∀ y, valuation_permutation_condition K (C.S y).wei_121 u σ → C.height x ≤ C.height y) :
    (1 : ℚ) ≤ 1 / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) := by
  obtain ⟨mem_level_three_of_related, hka⟩ := orbit_cover_height_bound hG K F D u hme_100 mat_106 B hB C hT σ hz hei_109 x hx
  obtain ⟨hg1, mem_bot_of_is_algebraic⟩ := permuted_ratio_estimate D u hme_100 (C.S x).wei_121 σ hx mem_level_three_of_related hka
  have hl : Odd (Nat.lcm (k (σ 2)) (k (σ 3))) :=
    Odd.of_dvd_nat ((hodd _).mul (hodd _)) (Nat.lcm_dvd_mul _ _)
  have hc : ∀ i : Fin 2, (C.S x).wei_121 (algebraMap K F (![(0 : K), 1] i)) ≤ 1 ∧ ∀ j, i ≠ j →
      (C.S x).wei_121 (algebraMap K F (![(0 : K), 1] i - ![(0 : K), 1] j)) = 1 := by
    intro i
    fin_cases i
    · refine ⟨by simp, fun j hj => ?_⟩
      fin_cases j
      · exact absurd rfl hj
      · simp
    · refine ⟨by simp, fun j hj => ?_⟩
      fin_cases j
      · simp
      · exact absurd rfl hj
  have hk : ∀ i, Odd (![k (σ 0), k (σ 1)] i) := by
    intro i; fin_cases i <;> simp [hodd]
  have key := hM K F D u hme_100 (C.S x) (C.eventually_common_zero_condition x) (u (σ 0) / (algebraMap K F mem_level_three_of_related * u (σ 3))) 2
    ![0, 1] ![k (σ 0), k (σ 1)] (Nat.lcm (k (σ 2)) (k (σ 3))) (C.empty_set_condition x) hg1 mem_bot_of_is_algebraic hk hl hc
    (by norm_num) (fun d hd => ⟨fun hneg => orbit_cover_valuation_estimate hG K F D u hme_100 mat_106 B hB C hT k
      hodd height_ratio_le σ hz hei_109 x hx stable_subspace_of_commuting_span mem_level_three_of_related hka d hd hneg, fun i hpos => by
        have := orbit_cover_multiplicity_bound hG K F D u hme_100 mat_106 B hB C hT k hodd height_ratio_le σ hz hei_109 x hx stable_subspace_of_commuting_span
          mem_level_three_of_related hka d hd i hpos
        fin_cases i <;> simpa using this⟩)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  push_cast at key ⊢
  linarith

theorem max_101 (hM : field_point_valuation_polynomial_condition) (hG : IsFiniteOrbitCover) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D u)
    (mat_106 : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (hT : relation_action_condition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (height_ratio_le : is_metric_interpolant u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u) :
    (1 : ℚ) ≤ 1 / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) := by
  have hei_109 := four_coordinate_order_bound hG K F D u hme_100 mat_106 B hB C hT
  obtain ⟨x0, hx0⟩ := level_seven_fiberwise_consequence hG K F D u hme_100 mat_106 B hB C hT σ hz hei_109
  have hex : ∃ n, ∃ x, valuation_permutation_condition K (C.S x).wei_121 u σ ∧ C.height x = n := ⟨_, x0, hx0, rfl⟩
  obtain ⟨x, hx, hxn⟩ := Nat.find_spec hex
  exact level_seven_fiberwise_relation hM hG K F D u hme_100 mat_106 B hB C hT k hodd height_ratio_le σ hz hei_109 x hx
    (fun y hy => hxn ▸ Nat.find_min' hex ⟨y, hy, rfl⟩)

end directional_estimate_of_finite_orbit_cover

open directional_estimate_of_finite_orbit_cover in
theorem directional_estimate_of_finite_orbit_cover : directional_estimate_condition := by
  intro hG hM K F _ _ _ _ _ D u hme_100 mat_106 B hB C hT int_109 k hk height_ratio_le
  obtain ⟨i, hi⟩ := disjoint_valuation_loci K F D u hme_100 B C
    (fun w i j => permuted_local_bound K F D u hme_100 w i j) int_109
  have coordinate_height_bound_one : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 (u ∘ (swap 1 i.succ : Perm (Fin 4))) <
      w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u := hi
  have hz2 : ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121
      (u ∘ (((swap 1 i.succ : Perm (Fin 4)) * four_coordinate_perm : Perm (Fin 4)) : Fin 4 → Fin 4)) <
      w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u :=
    fun x => by rw [height_comp_block_perm]; exact coordinate_height_bound_one x
  have h1 := max_101 hM hG K F D u hme_100 mat_106 B hB C hT k hk.1 height_ratio_le _ coordinate_height_bound_one
  have h2 := max_101 hM hG K F D u hme_100 mat_106 B hB C hT k hk.1 height_ratio_le _ hz2
  simp only [Perm.coe_mul, Function.comp_apply, four_coordinate_perm_zero, four_coordinate_perm_one, four_coordinate_perm_two, four_coordinate_perm_three] at h2
  rcases hk.2.2 (swap 1 i.succ) with h | h <;> linarith

end w_arith.LevelSeven_1
