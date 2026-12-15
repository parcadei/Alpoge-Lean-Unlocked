import P.Value_M61093
import P.EvalTranslatedPolynomial_M70304
import P.DifferentialHeightData_M79497
import P.HtNonneg_M03556
import P.NumberFieldRootBound_M38769
import P.ExistsHomogeneousExtension_M06486

noncomputable section
namespace ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12
open w_arith
open D Polynomial

variable {F : Type} [Field F]

section number_field_zeta_condition
variable [NumberField F]

private theorem ht_nonneg (x : F) : 0 ≤ AbcStatement_1.ht x := by
  unfold AbcStatement_1.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem ht_one_eq_zero : AbcStatement_1.ht (1 : F) = 0 := by
  unfold AbcStatement_1.ht; rw [Height.logHeight₁_one, zero_div]

private theorem ht_zero : AbcStatement_1.ht (0 : F) = 0 := by
  unfold AbcStatement_1.ht; rw [Height.logHeight₁_zero, zero_div]

private theorem ht_add_le_add_log_two (x y : F) : AbcStatement_1.ht (x + y) ≤
    Real.log 2 + AbcStatement_1.ht x + AbcStatement_1.ht y := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [show ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F by
    exact_mod_cast NumberField.totalWeight_eq_finrank F] at h
  unfold AbcStatement_1.ht
  rw [show Real.log 2 = Module.finrank ℚ F * Real.log 2 / Module.finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private theorem height_mul_le_add (x y : F) : AbcStatement_1.ht (x * y) ≤ AbcStatement_1.ht x + AbcStatement_1.ht y := by
  unfold AbcStatement_1.ht
  rw [← add_div]
  gcongr
  exact Height.logHeight₁_mul_le x y

private theorem ht_inv (x : F) : AbcStatement_1.ht x⁻¹ = AbcStatement_1.ht x := by
  unfold AbcStatement_1.ht; rw [Height.logHeight₁_inv]

private theorem height_div_le_1 (x y : F) : AbcStatement_1.ht (x / y) ≤ AbcStatement_1.ht x + AbcStatement_1.ht y := by
  rw [div_eq_mul_inv]
  have h := height_mul_le_add x y⁻¹
  rwa [ht_inv] at h

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private theorem height_nat_cast_1 {n N : ℕ} (hn : n ≤ N) : AbcStatement_1.ht (n : F) ≤ N := by
  have h : AbcStatement_1.ht (n : F) ≤ n * Real.log 2 := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, ht_zero, le_refl]
    | succ n ih =>
      push_cast
      have h := ht_add_le_add_log_two (n : F) 1
      rw [ht_one_eq_zero] at h
      have := ih (by omega)
      linarith
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
  have h2 := log_two_le_one
  have h0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

private theorem bivariate_coefficient_height_nonneg_2 (H : (OrthogonalTripotentDecomposition F)[X]) : 0 ≤ bivariate_coefficient_height H := by
  unfold bivariate_coefficient_height hP_1
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg _

private theorem height_bound_of_pairwise_bounds {P c : Fin 3 → F} {a : F} (hP : ∀ k, P k = a * c k) (ha : a ≠ 0)
    {i j : Fin 3} (hi : P i ≠ 0) {B : Fin 3 → ℝ} (hB : ∀ k, AbcStatement_1.ht (c k) ≤ B k) {M : ℝ}
    (hM : 0 ≤ M)
    (h_loc_7251 : ∀ k l, k ≠ l → B k + B l ≤ M) : AbcStatement_1.ht (P j / P i) ≤ M := by
  have hci : c i ≠ 0 := by
    intro h; apply hi; rw [hP i, h, mul_zero]
  rw [hP j, hP i, mul_div_mul_left _ _ ha]
  by_cases hij : j = i
  · subst hij; rw [div_self hci, ht_one_eq_zero]; exact hM
  · exact (height_div_le_1 _ _).trans ((add_le_add (hB j) (hB i)).trans (h_loc_7251 j i hij))

end number_field_zeta_condition

private theorem eval_binary_form_smul {N : ℕ} {G : MvPolynomial (Fin 3) F}
    (hH : G.IsHomogeneous N)
    (a : F) (c : Fin 3 → F) : MvPolynomial.eval (fun k => a * c k) G =
        a ^ N * MvPolynomial.eval c G := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have exists_weighted_homogeneous_monic_relation := hH.degree_eq_sum_deg_support hm
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← exists_weighted_homogeneous_monic_relation]
  ring

private theorem lift_self_1 (H : (OrthogonalTripotentDecomposition F)[X]) : lift F H = H := by
  have e : (MvPolynomial.map (algebraMap F F) : OrthogonalTripotentDecomposition F →+* OrthogonalTripotentDecomposition F) = RingHom.id _ :=
    RingHom.ext fun p => by rw [Algebra.algebraMap_self, MvPolynomial.map_id]; rfl
  simp only [lift, e, Polynomial.map_id]
theorem ternary_zero_height_bound [NumberField F] {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    {u v : ℕ}
    (hu : u ≤ N) (wed_100 : v ≤ N) (hc : MvPolynomial.eval ![(u : F), 1, (v : F)] G ≠ 0) {P : Fin 3 → F}
    (hPG : MvPolynomial.eval P G = 0) {i j : Fin 3} (hi : P i ≠ 0) :
    AbcStatement_1.ht (P j / P i) ≤ 2 * bivariate_coefficient_height (exists_full_root_presentation G u v) + 3 * (N + 1) ^ 2 ∨
      ∃ s t : F, value_1 (exists_full_root_presentation G u v) 1 s t = 0 ∧
        AbcStatement_1.ht (P j / P i) ≤ 2 * bivariate_coefficient_height (exists_full_root_presentation G u v) + 3 * (N + 1) ^ 3 * (1 + AbcStatement_1.ht t) := by
  have hF : CommonFormallyEtaleHypersurfaceChart 1 N (exists_full_root_presentation G (u : F) (v : F)) := etale_chart_of_eval_ne_zero hH hc
  have h_le_7775 : 0 ≤ bivariate_coefficient_height (exists_full_root_presentation G (u : F) (v : F)) := bivariate_coefficient_height_nonneg_2 _
  have hu' : AbcStatement_1.ht (u : F) ≤ N := height_nat_cast_1 hu
  have hv' : AbcStatement_1.ht (v : F) ≤ N := height_nat_cast_1 wed_100
  have exh_100 := log_two_le_one
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have com_102 : ∀ a b d : F, value_1 (exists_full_root_presentation G (u : F) (v : F)) a b d =
      (MvPolynomial.eval ![(u : F), 1, (v : F)] G)⁻¹ * MvPolynomial.eval
          ![a + u * b, b, d + v * b] G := by
    intro a b d
    have h := eval_normalized_translation F G (u : F) (v : F) a b d
    simp only [lift_self_1, Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  obtain ⟨x, hx0⟩ : ∃ x : F, P 0 = x + u * P 1 := ⟨P 0 - u * P 1, by ring⟩
  obtain ⟨z, hz2⟩ : ∃ z : F, P 2 = z + v * P 1 := ⟨P 2 - v * P 1, by ring⟩
  have h_loc_24176 : ![x + u * P 1, P 1, z + v * P 1] = P := by
    ext k; fin_cases k <;> simp [hx0, hz2]
  by_cases hx : x = 0
  ·
    subst hx
    left
    have hM : (0 : ℝ) ≤ 2 * bivariate_coefficient_height (exists_full_root_presentation G (u : F) (v : F)) + 3 * (N + 1) ^ 2 := by positivity
    by_cases hy : P 1 = 0
    · have hP0 : P 0 = 0 := by rw [hx0, hy, mul_zero, add_zero]
      have ha : P 2 ≠ 0 := by
        intro h2; apply hi; fin_cases i <;> simp [hP0, hy, h2]
      refine height_bound_of_pairwise_bounds (c         := ![0, 0, 1]) (a := P 2) (B := fun _ => 0) ?_ ha hi ?_ hM ?_
      · intro k; fin_cases k <;> simp [hP0, hy]
      · intro k; fin_cases k <;> simp [ht_zero, ht_one_eq_zero]
      · intro k l _
        show (0 : ℝ) + 0 ≤ _
        linarith
    · have h_loc_3417 : value_1 (exists_full_root_presentation G (u : F) (v : F)) 0 (P 1) z = 0 := by
        rw [com_102, h_loc_24176, hPG, mul_zero]
      have hzy : AbcStatement_1.ht (z / P 1) ≤ bivariate_coefficient_height (exists_full_root_presentation G (u : F) (v : F)) + (N + 1) ^ 2 := by
        by_cases hz : z = 0
        · rw [hz, zero_div, ht_zero]; positivity
        · rw [← inv_div, ht_inv]
          exact height_ratio_of_vanishing hF hz h_loc_3417
      have h2 : AbcStatement_1.ht (z / P 1 + v) ≤ 1 + (bivariate_coefficient_height (exists_full_root_presentation G (u : F) (v : F)) + (N + 1) ^ 2) + N := by
        have := ht_add_le_add_log_two (z / P 1) (v : F)
        linarith
      refine height_bound_of_pairwise_bounds (c := ![(u : F), 1, z / P 1 + v]) (a := P 1)
        (B := ![(N : ℝ), 0, 1 + (bivariate_coefficient_height (exists_full_root_presentation G (u : F) (v : F)) + (N + 1) ^ 2) + N]) ?_ hy hi ?_ hM ?_
      · intro k; fin_cases k
        · simp [hx0, mul_comm]
        · simp
        · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2]
          field_simp
      · intro k; fin_cases k
        · simpa using hu'
        · simp [ht_one_eq_zero]
        · simpa using h2
      · have hsq : 2 * (N : ℝ) + 1 ≤ (N + 1) ^ 2 := by nlinarith
        intro k l exists_compatible_local_transform
        fin_cases k <;> fin_cases l <;> simp at exists_compatible_local_transform ⊢ <;> nlinarith
  ·
    right
    have hN : N ≠ 0 := by
      rintro rfl
      have h0 : G.totalDegree = 0 := Nat.le_zero.mp hH.totalDegree_le
      have hC : G = MvPolynomial.C (G.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      apply hc
      rw [hC, MvPolynomial.eval_C]
      rw [hC, MvPolynomial.eval_C] at hPG
      exact hPG
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    set s := P 1 / x with hs
    set t := z / x with ht
    have hPc : ∀ k, P k = x * ![1 + u * s, s, t + v * s] k := by
      intro k; fin_cases k
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, hx0, hs]
        field_simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hs]
        field_simp
      · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2, hs, ht]
        field_simp
    have hst : value_1 (exists_full_root_presentation G (u : F) (v : F)) 1 s t = 0 := by
      rw [com_102]
      have h := eval_binary_form_smul hH x ![1 + u * s, s, t + v * s]
      rw [show (fun k => x * ![1 + u * s, s, t + v * s] k) = P from (funext hPc).symm, hPG] at h
      have h' : MvPolynomial.eval ![1 + u * s, s, t + v * s] G = 0 := by
        rcases mul_eq_zero.mp h.symm with h1 | h1
        · exact absurd (pow_eq_zero_iff hN |>.mp h1) hx
        · exact h1
      rw [h', mul_zero]
    refine ⟨s, t, hst, ?_⟩
    have qua_113 := root_height_le hF hst
    have height_comparison_of_auxiliary_hypotheses := ht_nonneg t
    have hsn := ht_nonneg s
    have h0 : AbcStatement_1.ht (1 + u * s) ≤ 1 + N + AbcStatement_1.ht s := by
      have h1 := ht_add_le_add_log_two (1 : F) (u * s)
      have h2 := height_mul_le_add (u : F) s
      rw [ht_one_eq_zero] at h1
      linarith
    have h2 : AbcStatement_1.ht (t + v * s) ≤ 1 + N + AbcStatement_1.ht t + AbcStatement_1.ht s := by
      have h1 := ht_add_le_add_log_two t (v * s)
      have h2 := height_mul_le_add (v : F) s
      linarith
    have thr_100 : (1 : ℝ) ≤ (N + 1) ^ 3 := by nlinarith
    have h_loc_14487 : 2 * ((N : ℝ) + 1) + 2 * (N + 1) ^ 2 ≤ 3 * (N + 1) ^ 3 := by nlinarith
    have hmt : AbcStatement_1.ht t ≤ (N + 1) ^ 3 * AbcStatement_1.ht t := by nlinarith
    have hM : (0 : ℝ) ≤ 2 * bivariate_coefficient_height (exists_full_root_presentation G (u : F) (v : F)) + 3 * (N + 1) ^ 3 * (1 + AbcStatement_1.ht t) := by
      have : (0 : ℝ) ≤ 3 * (N + 1) ^ 3 * (1 + AbcStatement_1.ht t) :=
          mul_nonneg (by positivity) (by linarith)
      linarith
    refine height_bound_of_pairwise_bounds hPc hx hi
      (B := ![1 + N + AbcStatement_1.ht s, AbcStatement_1.ht s, 1 + N + AbcStatement_1.ht t + AbcStatement_1.ht s]) ?_ hM ?_
    · intro k; fin_cases k
      · simpa using h0
      · exact le_rfl
      · simpa using h2
    · intro k l exists_compatible_local_transform
      fin_cases k <;> fin_cases l <;> simp at exists_compatible_local_transform ⊢ <;> nlinarith

end ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12
