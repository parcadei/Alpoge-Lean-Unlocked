import P.ValuedDerivationCondition_M73788

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations
open Classical w_arith.BaseValGeom Equiv

namespace valued_derivation_condition_holds

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem adjoint_order_div {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : exists_integral_adjoint_separator D (a / b) = exists_integral_adjoint_separator D a - exists_integral_adjoint_separator D b := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  try ring

theorem directional_log_deriv_eq {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) :
    u 0 * exists_integral_adjoint_separator D (u 0) + u 1 * exists_integral_adjoint_separator D (u 1) + u 2 * exists_integral_adjoint_separator D (u 2) + u 3 * exists_integral_adjoint_separator D (u 3) = 0 := by
  have e : ∀ i, u i * exists_integral_adjoint_separator D (u i) = D (u i) := fun i => by
    unfold exists_integral_adjoint_separator
    field_simp [hu.ne i]
  simp only [e]
  have h := congrArg D hu.eq
  rw [map_sum, Fin.sum_univ_four, map_zero] at h
  exact h

theorem pairing_diagonal_zero (w : Valuation F Γ) {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold pp
  rw [adjoint_order_div D (hu.ne i) (hu.ne i), sub_self]
  simp

theorem pair_value_symmetric (w : Valuation F Γ) {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [adjoint_order_div D (hu.ne i) (hu.ne j), adjoint_order_div D (hu.ne j) (hu.ne i)]
  have : exists_integral_adjoint_separator D (u j) - exists_integral_adjoint_separator D (u i) = -(exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j)) := by ring
  rw [this]
  simp only [Valuation.map_mul, Valuation.map_pow, Valuation.map_neg]
  rw [mul_comm (w (u i)) (w (u j))]

theorem pair_weight_comparison (w : Valuation F Γ) {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u)
    (h_loc_5483 : pp D w u 0 3 ≤ w_arith.LevelSeven_1.o153732 D w u) (h13 : pp D w u 1 3 ≤ w_arith.LevelSeven_1.o153732 D w u)
    (h_ne_143 : pp D w u 0 2 ≤ w_arith.LevelSeven_1.o153732 D w u) (h12 : pp D w u 1 2 ≤ w_arith.LevelSeven_1.o153732 D w u) :
    w_arith.LevelSeven_1.f670928 D w u ≤ w_arith.LevelSeven_1.o153732 D w u := by
  have hei_103 : pp D w u 0 1 ≤ w_arith.LevelSeven_1.o153732 D w u := le_max_left _ _
  have h23 : pp D w u 2 3 ≤ w_arith.LevelSeven_1.o153732 D w u := le_max_right _ _
  have szp_100 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key : ∀ i j, pp D w u i j ≤ w_arith.LevelSeven_1.o153732 D w u := by
    intro i j
    rcases szp_100 i with rfl | rfl | rfl | rfl <;> rcases szp_100 j with rfl | rfl | rfl | rfl <;>
      first
      | assumption
      | (rw [pairing_diagonal_zero D w hu]; exact zero_le')
      | rwa [pair_value_symmetric D w hu]
  unfold w_arith.LevelSeven_1.f670928
  exact Finset.sup_le fun c _ => key c.1 c.2

theorem exists_quartic_duplication_matrix {N P Q R S X Y Z : Γ} (hN : N ≠ 0) (hP : P ≤ N) (hQ : Q ≤ N) (hR : R ≤ N)
    (hS : S ≤ N) (h : N * X ≤ max (Q * Y) (R * Z)) :
    P * S * X ^ 7 / N ^ 2 ≤ max (P * Q * Y ^ 7 / N ^ 2) (R * S * Z ^ 7 / N ^ 2) := by
  have polynomial_data_11 : (0 : Γ) < N ^ 7 := pow_pos (zero_lt_iff.2 hN) 7
  have h_loc_3471 : P * S * X ^ 7 ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) := by
    rw [← mul_le_mul_iff_right₀ polynomial_data_11]
    rcases le_total (R * Z) (Q * Y) with hc | hc
    · rw [max_eq_left hc] at h
      have analytic_differentiability_3 : S * Q ^ 6 ≤ N ^ 7 := by
        calc S * Q ^ 6 ≤ N * N ^ 6 := mul_le_mul' hS (pow_le_pow_left' hQ 6)
          _ = N ^ 7 := (pow_succ' N 6).symm
      have hA : N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := by
        rw [mul_pow]; simp only [mul_assoc, mul_left_comm]
      calc N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := hA
        _ ≤ P * S * (Q * Y) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
        _ = (P * Q * Y ^ 7) * (S * Q ^ 6) := by
          rw [mul_pow, show Q ^ 7 = Q * Q ^ 6 from pow_succ' Q 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        _ ≤ (P * Q * Y ^ 7) * N ^ 7 := mul_le_mul' le_rfl analytic_differentiability_3
        _ ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' (le_max_left _ _) le_rfl
        _ = N ^ 7 * max (P * Q * Y ^ 7) (R * S * Z ^ 7) := mul_comm _ _
    · rw [max_eq_right hc] at h
      have hPR : P * R ^ 6 ≤ N ^ 7 := by
        calc P * R ^ 6 ≤ N * N ^ 6 := mul_le_mul' hP (pow_le_pow_left' hR 6)
          _ = N ^ 7 := (pow_succ' N 6).symm
      have hA : N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := by
        rw [mul_pow]; simp only [mul_assoc, mul_left_comm]
      calc N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := hA
        _ ≤ P * S * (R * Z) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
        _ = (R * S * Z ^ 7) * (P * R ^ 6) := by
          rw [mul_pow, show R ^ 7 = R * R ^ 6 from pow_succ' R 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        _ ≤ (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' le_rfl hPR
        _ ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' (le_max_right _ _) le_rfl
        _ = N ^ 7 * max (P * Q * Y ^ 7) (R * S * Z ^ 7) := mul_comm _ _
  rcases le_max_iff.1 h_loc_3471 with hm | hm
  · exact le_max_of_le_left (div_le_div_of_nonneg_right hm zero_le')
  · exact le_max_of_le_right (div_le_div_of_nonneg_right hm zero_le')

end valued_derivation_condition_holds

theorem valued_derivation_condition_holds : valued_derivation_condition := by
  intro K F _ _ _ _ _ D u hu w hn
  have hx : ∀ i j, exists_integral_adjoint_separator D (u i / u j) = exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j) :=
    fun i j => valued_derivation_condition_holds.adjoint_order_div D (hu.ne i) (hu.ne j)
  have e1 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have e2 := valued_derivation_condition_holds.directional_log_deriv_eq D hu
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : n746359 w u ≠ 0 := fun h0 =>
    (Valuation.ne_zero_iff w).2 (hu.ne 0) (le_antisymm (h0 ▸ hle 0) zero_le')
  constructor
  · by_contra hlt
    have hs : w (u 0 + u 1) = n746359 w u :=
      le_antisymm ((Valuation.map_add w _ _).trans (max_le (hle 0) (hle 1))) (not_lt.1 hlt)
    have exists_uniform_lattice_bound_1 : ∀ {x a b : F}, (u 0 + u 1) * x = a - b → n746359 w u * w x ≤ max (w a) (w b) := by
      intro x a b h
      rw [← hs, ← Valuation.map_mul, h]
      exact Valuation.map_sub w a b
    have h_lt_1017 := exists_uniform_lattice_bound_1 (x := exists_integral_adjoint_separator D (u 0 / u 3)) (a := u 1 * exists_integral_adjoint_separator D (u 0 / u 1))
      (b := u 2 * exists_integral_adjoint_separator D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - exists_integral_adjoint_separator D (u 3) * e1)
    have index_matrix := exists_uniform_lattice_bound_1 (x := exists_integral_adjoint_separator D (u 1 / u 3)) (a := u 0 * -exists_integral_adjoint_separator D (u 0 / u 1))
      (b := u 2 * exists_integral_adjoint_separator D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - exists_integral_adjoint_separator D (u 3) * e1)
    have h_lt_1223 := exists_uniform_lattice_bound_1 (x := exists_integral_adjoint_separator D (u 0 / u 2)) (a := u 1 * exists_integral_adjoint_separator D (u 0 / u 1))
      (b := u 3 * -exists_integral_adjoint_separator D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - exists_integral_adjoint_separator D (u 2) * e1)
    have ad_mul_vec_eq_zero_2 := exists_uniform_lattice_bound_1 (x := exists_integral_adjoint_separator D (u 1 / u 2)) (a := u 0 * -exists_integral_adjoint_separator D (u 0 / u 1))
      (b := u 3 * -exists_integral_adjoint_separator D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - exists_integral_adjoint_separator D (u 2) * e1)
    simp only [Valuation.map_mul, Valuation.map_neg] at h_lt_1017 index_matrix h_lt_1223 ad_mul_vec_eq_zero_2
    have translated_term_eq_add_sub : pp D w u 0 3 ≤ w_arith.LevelSeven_1.o153732 D w u := by
      have := valued_derivation_condition_holds.exists_quartic_duplication_matrix hN (hle 0) (hle 1) (hle 2) (hle 3) h_lt_1017
      unfold w_arith.LevelSeven_1.o153732
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have h_loc_5370 : pp D w u 1 3 ≤ w_arith.LevelSeven_1.o153732 D w u := by
      have := valued_derivation_condition_holds.exists_quartic_duplication_matrix hN (hle 1) (hle 0) (hle 2) (hle 3) index_matrix
      rw [mul_comm (w (u 1)) (w (u 0))] at this
      unfold w_arith.LevelSeven_1.o153732
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have h_le_2707 : pp D w u 0 2 ≤ w_arith.LevelSeven_1.o153732 D w u := by
      have := valued_derivation_condition_holds.exists_quartic_duplication_matrix hN (hle 0) (hle 1) (hle 3) (hle 2) h_lt_1223
      rw [mul_comm (w (u 3)) (w (u 2))] at this
      unfold w_arith.LevelSeven_1.o153732
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have inf_preserves_matrix_invariants : pp D w u 1 2 ≤ w_arith.LevelSeven_1.o153732 D w u := by
      have := valued_derivation_condition_holds.exists_quartic_duplication_matrix hN (hle 1) (hle 0) (hle 3) (hle 2) ad_mul_vec_eq_zero_2
      rw [mul_comm (w (u 1)) (w (u 0)), mul_comm (w (u 3)) (w (u 2))] at this
      unfold w_arith.LevelSeven_1.o153732
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    exact absurd (valued_derivation_condition_holds.pair_weight_comparison D w hu translated_term_eq_add_sub h_loc_5370 h_le_2707 inf_preserves_matrix_invariants) (not_le.2 hn)
  · intro szp_100
    by_contra hlt
    rw [not_lt] at hlt
    have mono : ∀ i j k l, w (u i) = w (u k) → w (u j) = w (u l) →
        w (exists_integral_adjoint_separator D (u i / u j)) ≤ w (exists_integral_adjoint_separator D (u k / u l)) → pp D w u i j ≤ pp D w u k l := by
      intro i j k l hik hjl h
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      rw [hik, hjl]
      exact div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) zero_le'
    have hei_103 : pp D w u 0 1 ≤ w_arith.LevelSeven_1.o153732 D w u := le_max_left _ _
    have h23 : pp D w u 2 3 ≤ w_arith.LevelSeven_1.o153732 D w u := le_max_right _ _
    have hw : ∀ i j, w (u i) = w (u j) := fun i j => (szp_100 i).trans (szp_100 j).symm
    have pow_mul_pow_le : w (exists_integral_adjoint_separator D (u 1 / u 3)) ≤ w (exists_integral_adjoint_separator D (u 0 / u 1)) := by
      have : exists_integral_adjoint_separator D (u 1 / u 3) = exists_integral_adjoint_separator D (u 0 / u 3) - exists_integral_adjoint_separator D (u 0 / u 1) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le hlt le_rfl)
    have h_le_4719 : w (exists_integral_adjoint_separator D (u 0 / u 2)) ≤ max (w (exists_integral_adjoint_separator D (u 0 / u 1))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) := by
      have : exists_integral_adjoint_separator D (u 0 / u 2) = exists_integral_adjoint_separator D (u 0 / u 3) - exists_integral_adjoint_separator D (u 2 / u 3) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le_max hlt le_rfl)
    have weighted_card_sum_le_volume : w (exists_integral_adjoint_separator D (u 1 / u 2)) ≤ max (w (exists_integral_adjoint_separator D (u 0 / u 1))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) := by
      have : exists_integral_adjoint_separator D (u 1 / u 2) = exists_integral_adjoint_separator D (u 1 / u 3) - exists_integral_adjoint_separator D (u 2 / u 3) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le_max pow_mul_pow_le le_rfl)
    have pick : ∀ i j, w (exists_integral_adjoint_separator D (u i / u j)) ≤ max (w (exists_integral_adjoint_separator D (u 0 / u 1))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) →
        pp D w u i j ≤ w_arith.LevelSeven_1.o153732 D w u := by
      intro i j h
      rcases le_max_iff.1 h with h | h
      · exact (mono i j 0 1 (hw i 0) (hw j 1) h).trans hei_103
      · exact (mono i j 2 3 (hw i 2) (hw j 3) h).trans h23
    exact absurd (valued_derivation_condition_holds.pair_weight_comparison D w hu (pick 0 3 (le_max_of_le_left hlt))
      (pick 1 3 (le_max_of_le_left pow_mul_pow_le)) (pick 0 2 h_le_4719) (pick 1 2 weighted_card_sum_le_volume)) (not_le.2 hn)

end w_arith.LevelSeven_1
