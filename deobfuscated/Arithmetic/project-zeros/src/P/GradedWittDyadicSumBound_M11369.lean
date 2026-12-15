module
public import P.RelMapLeOfSubgroupBound_M38503

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field.NumberFieldPrimeSets
open Ari_102 Ari_102.weighted_atlas_transform

variable {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem linear_polynomial_row_eq_monomial (u : ℤ) (P N : ℕ) :
    int_polynomial_coefficient_matrix (weighted_root_polynomial u P 1) 1 N = complexity_select_option ℤ (fun _ : Fin 1 => ()) * binary_monomial_row ((u, 1) : ℤ × ℤ) N := by
  ext r i
  have hb : weighted_root_polynomial u P 1 = Polynomial.X - Polynomial.C u := by
    simp [weighted_root_polynomial]
  have hr : (r : ℕ) = 0 := by omega
  simp only [int_polynomial_coefficient_matrix, hb]
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hr, Polynomial.coeff_C_zero, Polynomial.eval_pow,
    Polynomial.eval_X]
  simp [Matrix.mul_apply, complexity_select_option, binary_monomial_row]

theorem pow_fin_one_eq_map (n : T.Sub Unit) : n.pow (Fin 1) = n.map (complexity_select_option ℤ (fun _ : Fin 1 => ())) := by
  have hEF : complexity_select_option ℤ (fun _ : Fin 1 => ()) * complexity_select_option ℤ (fun _ : Unit => (0 : Fin 1)) = (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, complexity_select_option]
  have hFE : complexity_select_option ℤ (fun _ : Unit => (0 : Fin 1)) * complexity_select_option ℤ (fun _ : Fin 1 => ()) = (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, complexity_select_option]
  rw [int_102.Sub.map_eq_comap_of_inverse_2 hEF hFE, int_102.Sub.weighted_pow_eq_aeval]
  simp

theorem local_lift_two_le {P : ℕ} (hP : 0 < P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o) (G : GradedWittAction M) {N : ℕ} (hN : 1 ≤ N) (u : ℤ) :
    local_component_lifting b n E G N u 2 ≤ 2 * G.dg := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have h_loc_874 := graded_degree_defect_bound b hE hn hon h_loc_10796 G u hP 1 k (s := 2) (by norm_num)
  have hC : n ∈ T.C Unit := T.matrix_card_le Unit hn
  have hFE : complexity_select_option ℤ (fun _ : Unit => (0 : Fin 1)) * complexity_select_option ℤ (fun _ : Fin 1 => ()) = (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, complexity_select_option]
  have homogeneous_pred : lam b n E G (k + 1) u 2 =
      (T.rel ((mat_100 b n E (G.S (k + 1))).map (int_polynomial_coefficient_matrix (weighted_root_polynomial u P 1) 1 (k + 1)))
        (T.exists_uniform_valuation_bound_of_is_algebraic 2 (n.pow (Fin 1)))).toReal := by
    rw [linear_polynomial_row_eq_monomial, ← int_102.Sub.ring_map_comp_compatible, pow_fin_one_eq_map, Closed_1.map_end_pow_apply 2 _ hC,
      mapped_relation_eq_base _ _ hFE]
    rfl
  unfold local_component_lifting
  rw [homogeneous_pred]
  push_cast at h_loc_874
  linarith

theorem sum_range_mul_eq_sum_blocks (f : ℕ → ℝ) (a J : ℕ) :
    ∑ j ∈ Finset.range (a * J), f j = ∑ m ∈ Finset.range a, ∑ r : Fin J, f (m * J + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun r => f (a * J + r)) J]

theorem dyadic_local_lift_bound {P : ℕ} (hP : P.Prime) (h_loc_14065 : T.matrix_measure_condition P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o) (G : GradedWittAction M) (v : ℤ) {K N i : ℕ}
    (hi : 1 ≤ i) (h_loc_21171 : i ≤ K) (hN : 2 ^ (K - 1) ≤ N) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)),
      (local_component_lifting b n E G N (v + P * j) (2 ^ (i + 1)) - local_component_lifting b n E G N (v + P * j) (2 ^ i)) ≤ 2 ^ K * G.dg := by
  obtain ⟨J, blo_104⟩ : ∃ J, J = 2 ^ (i - 1) := ⟨_, rfl⟩
  have hsplit : 2 ^ (K - 1) = 2 ^ (K - i) * J := by
    rw [blo_104, ← pow_add]; congr 1; omega
  have h_le_3282 : J ≤ N := blo_104 ▸ le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hN
  have h_le_5821 : 2 * J = 2 ^ i := by
    rw [blo_104, ← pow_succ']; congr 1; omega
  have hw : (padicValNat P (pow_mul_factorial_pred P J) : ℝ) ≤ (2 : ℝ) ^ i := by
    have h1 := (padic_val_le_twice_and_one hP J).1
    have h2 : padicValNat P (pow_mul_factorial_pred P J) ≤ 2 ^ i := h_le_5821 ▸ h1
    exact_mod_cast h2
  rw [hsplit, sum_range_mul_eq_sum_blocks]
  have h_loc_3813 : ∀ m : ℕ, ∑ r : Fin J,
      (local_component_lifting b n E G N (v + P * ((m * J + (r : ℕ) : ℕ) : ℤ)) (2 ^ (i + 1)) -
        local_component_lifting b n E G N (v + P * ((m * J + (r : ℕ) : ℕ) : ℤ)) (2 ^ i)) ≤ 2 ^ i * G.dg := by
    intro m
    have h := local_lift_of_valuation_bound b hP h_loc_14065 hE hn hon h_loc_10796 G (v + P * ((m * J : ℕ) : ℤ)) J (N - J) hw
    rw [Nat.sub_add_cancel h_le_3282] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun r _ => ?_) h
    have exists_ad_nilpotent_eigenvector_of_row_pairings : v + (P : ℤ) * ((m * J + (r : ℕ) : ℕ) : ℤ) = v + P * ((m * J : ℕ) : ℤ) + P * ((r : ℕ) : ℤ) := by
      push_cast; ring
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings, pow_succ']
  calc _ ≤ ∑ m ∈ Finset.range (2 ^ (K - i)), (2 : ℝ) ^ i * G.dg := Finset.sum_le_sum fun m _ => h_loc_3813 m
    _ = 2 ^ K * G.dg := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h_loc_21171]

theorem graded_witt_dyadic_sum_bound {P : ℕ} (hP : P.Prime) (h_loc_14065 : T.matrix_measure_condition P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o) (G : GradedWittAction M) (v : ℤ) {K N : ℕ}
    (hK : 1 ≤ K) (hN : 2 ^ (K - 1) ≤ N) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), local_component_lifting b n E G N (v + P * j) (2 ^ (K + 1)) ≤
      2 ^ (K - 1) * (2 * (K + 1) * G.dg) := by
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have key : ∀ m, m ≤ K → ∑ j ∈ Finset.range (2 ^ (K - 1)), local_component_lifting b n E G N (v + P * j) (2 ^ (m + 1)) ≤
      2 ^ (K - 1) * (2 * G.dg) + m * (2 ^ K * G.dg) := by
    intro m
    induction m with
    | zero =>
      intro _
      calc _ ≤ ∑ j ∈ Finset.range (2 ^ (K - 1)), 2 * G.dg :=
            Finset.sum_le_sum fun j _ => by
              simpa using local_lift_two_le b hP.pos hE hn hon h_loc_10796 G hN1 (v + P * j)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
    | succ m ih =>
      intro hm
      have hs := dyadic_local_lift_bound b hP h_loc_14065 hE hn hon h_loc_10796 G v (i := m + 1) (by omega) hm hN
      have hsum : ∑ j ∈ Finset.range (2 ^ (K - 1)), local_component_lifting b n E G N (v + P * j) (2 ^ (m + 1 + 1)) =
          ∑ j ∈ Finset.range (2 ^ (K - 1)), local_component_lifting b n E G N (v + P * j) (2 ^ (m + 1)) +
          ∑ j ∈ Finset.range (2 ^ (K - 1)),
            (local_component_lifting b n E G N (v + P * j) (2 ^ (m + 1 + 1)) - local_component_lifting b n E G N (v + P * j) (2 ^ (m + 1))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      have := ih (by omega)
      push_cast
      linarith
  have hK2 : (2 : ℝ) ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  have := key K le_rfl
  rw [hK2] at this
  linarith

end com_125.Field.NumberFieldPrimeSets
