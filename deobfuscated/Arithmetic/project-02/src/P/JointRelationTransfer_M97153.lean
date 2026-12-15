import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

variable {E : Type} [Field E] {v : AbsoluteValue E ℝ} {g : ℕ} {C : FixedPairDecomposition E g}

private lemma laurent_coeff_zero {j : ℕ} (h : laurent_series_condition j (C.f j)) : C.c j 0 = 1 := by
  simpa [FixedPairDecomposition.c] using h.1

private lemma abs_coeff_two_genus_le_one (hN : C.RelatedMatrixImages) (w : ℕ) : v (C.c (2 * g) w) ≤ 1 := by
  simp only [FixedPairDecomposition.c, hN.1, HahnSeries.coeff_single]
  split_ifs <;> simp

private lemma laurent_coeff_le_one (height_bound_scaled_monomial : ∀ p ∈ standard_monomials g, v (C.c p.1 p.2) ≤ 1) {j : ℕ}
    (hj : j ∈ Set.Icc (2 * g) (4 * g + 1)) (hm : laurent_series_condition j (C.f j)) {w : ℕ}
    (hw : w ≤ (4 * g + 2) ^ 2) : v (C.c j w) ≤ 1 := by
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · rw [Nat.cast_zero, laurent_coeff_zero hm, map_one]
  · apply height_bound_scaled_monomial (j, (w : ℤ))
    simp only [standard_monomials, Finset.mem_product, Finset.mem_Icc]
    exact ⟨hj, by exact_mod_cast hw0, by exact_mod_cast hw⟩

variable [CharZero E]

private lemma joint_relation_transfer (h_arg_1597 : absolute_polynomial_bound) (lattice_period_condition_holds : polynomial_absolute_value_bound) (h_loc_6447 : laurent_coeff_absolute_value_bounds) (hg : 0 < g)
    (hC : C.theta_value_entry_nonvanishing) (height_bound_scaled_monomial : ∀ p ∈ standard_monomials g, v (C.c p.1 p.2) ≤ 1) {k : ℕ}
    (hk : 2 * g + k + 1 ≤ 4 * g + 1) {B : ℝ} (hB : 1 ≤ B)
    (hy : ∀ w : ℕ, v (C.c (2 * g + k) w) ≤ B ^ w) (w : ℕ) :
    (1 ≤ v ((2 * g + k : ℕ) : E) → v (C.c (2 * g + k + 1) w) ≤
        (B * 2 ^ 2 ^ ((2 * g + k) * (2 * g + k + 1) + 5)) ^ w) ∧
      (IsNonarchimedean v → v (C.c (2 * g + k + 1) w) * v ((2 * g + k : ℕ) : E) ^ (2 * w) ≤ B ^ w) := by
  have hmono := (h_arg_1597 E g C hC).2.1
  have h_loc_12911 : laurent_series_condition (2 * g + k) (C.f (2 * g + k)) := hmono _ (by omega)
  have h_le_8158 : laurent_series_condition (2 * g + k + 1) (C.f (2 * g + k + 1)) := hmono _ (by omega)
  have hmem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hcop : (2 * g + k).Coprime (2 * g + k + 1) := by simp
  obtain ⟨F, hF⟩ := (lattice_period_condition_holds E _ _ _ _ (by omega) (by omega) hcop h_loc_12911 h_le_8158).2.2.2 g C inferInstance hC
    (hmem _) (hmem _)
  have hab : (2 * g + k) * (2 * g + k + 1) ≤ (4 * g + 2) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  exact h_loc_6447 E v _ _ _ _ F B (by omega) (by omega) hcop h_loc_12911 h_le_8158 hF (by linarith) hy
    (fun w hw => (laurent_coeff_le_one height_bound_scaled_monomial ⟨by omega, by omega⟩ h_le_8158 (hw.trans hab)).trans (one_le_pow₀ hB)) w

private lemma partial_product_archimedean_bound (h_arg_1597 : absolute_polynomial_bound) (lattice_period_condition_holds : polynomial_absolute_value_bound) (h_loc_6447 : laurent_coeff_absolute_value_bounds) (hg : 0 < g)
    (hC : C.theta_value_entry_nonvanishing) (hN : C.RelatedMatrixImages) (height_bound_scaled_monomial : ∀ p ∈ standard_monomials g, v (C.c p.1 p.2) ≤ 1)
    (h_loc_1904 : ∀ a : ℕ, 0 < a → 1 ≤ v a) (k : ℕ) (hk : k ≤ 2 * g + 1) (w : ℕ) :
    v (C.c (2 * g + k) w) ≤ (((2 : ℝ) ^ 2 ^ (4 * g * (4 * g + 1) + 5)) ^ k) ^ w := by
  induction k generalizing w with
  | zero => simpa using abs_coeff_two_genus_le_one hN w
  | succ k ih =>
    have hD : (1 : ℝ) ≤ 2 ^ 2 ^ (4 * g * (4 * g + 1) + 5) := one_le_pow₀ (by norm_num)
    have h := (joint_relation_transfer h_arg_1597 lattice_period_condition_holds h_loc_6447 hg hC height_bound_scaled_monomial (by omega) (one_le_pow₀ hD)
      (ih (by omega)) w).1 (h_loc_1904 _ (by omega))
    refine h.trans (pow_le_pow_left₀ (by positivity) ?_ w)
    have hab : (2 * g + k) * (2 * g + k + 1) ≤ 4 * g * (4 * g + 1) := Nat.mul_le_mul (by omega) (by omega)
    rw [pow_succ _ k]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))) (by positivity)

private def reverse_partial_product (g k : ℕ) : ℕ := ∏ i ∈ Finset.Ico (2 * g) (2 * g + k), i

private lemma reverse_partial_product_ne_zero (hg : 0 < g) (k : ℕ) : reverse_partial_product g k ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  simp only [Finset.mem_Ico] at hi
  omega

private lemma reverse_partial_product_dvd (hg : 0 < g) {k : ℕ} (hk : k ≤ 2 * g + 1) : reverse_partial_product g k ∣ small g := by
  have h1 : reverse_partial_product g k ∣ (2 * g + k).factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun i hi => ?_
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  refine h1.trans (Nat.factorial_dvd_factorial ?_)
  calc 2 * g + k ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

private lemma partial_product_nonarchimedean_bound (h_arg_1597 : absolute_polynomial_bound) (lattice_period_condition_holds : polynomial_absolute_value_bound) (h_loc_6447 : laurent_coeff_absolute_value_bounds) (hg : 0 < g)
    (hC : C.theta_value_entry_nonvanishing) (hN : C.RelatedMatrixImages) (height_bound_scaled_monomial : ∀ p ∈ standard_monomials g, v (C.c p.1 p.2) ≤ 1)
    (hna : IsNonarchimedean v) (k : ℕ) (hk : k ≤ 2 * g + 1) (w : ℕ) :
    v (C.c (2 * g + k) w) ≤ ((v (reverse_partial_product g k : E) ^ 2)⁻¹) ^ w := by
  have hle : ∀ n : ℕ, v (n : E) ≤ 1 := fun n =>
    IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have hpos : ∀ n : ℕ, n ≠ 0 → 0 < v (n : E) := fun n hn => v.pos (Nat.cast_ne_zero.mpr hn)
  induction k generalizing w with
  | zero => simpa [reverse_partial_product] using abs_coeff_two_genus_le_one hN w
  | succ k ih =>
    have hP := hpos _ (reverse_partial_product_ne_zero hg k)
    have hB : (1 : ℝ) ≤ (v (reverse_partial_product g k : E) ^ 2)⁻¹ :=
      one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ (v.nonneg _) (hle _))
    have h := (joint_relation_transfer h_arg_1597 lattice_period_condition_holds h_loc_6447 hg hC height_bound_scaled_monomial (by omega) hB (ih (by omega)) w).2 hna
    have ha := hpos (2 * g + k) (by omega)
    have hsucc : reverse_partial_product g (k + 1) = reverse_partial_product g k * (2 * g + k) := by
      rw [reverse_partial_product, ← add_assoc, Finset.prod_Ico_succ_top (by omega)]; rfl
    have key : (v (reverse_partial_product g (k + 1) : E) ^ 2)⁻¹ ^ w =
        (v (reverse_partial_product g k : E) ^ 2)⁻¹ ^ w * (v ((2 * g + k : ℕ) : E) ^ (2 * w))⁻¹ := by
      rw [hsucc, Nat.cast_mul, map_mul, pow_mul]
      ring
    rw [← add_assoc, key, le_mul_inv_iff₀ (by positivity)]
    exact h

theorem finite_absolute_value_bound_4 : height_bound_hypothesis := by
  intro h_arg_1597 lattice_period_condition_holds h_loc_6447 E _ _ v g C hg hC hN height_bound_scaled_monomial j hj w
  obtain ⟨k, rfl⟩ : ∃ k, j = 2 * g + k := ⟨j - 2 * g, by have := hj.1; omega⟩
  have hk : k ≤ 2 * g + 1 := by have := hj.2; omega
  refine ⟨fun h_loc_1904 => ?_, fun hna => ?_⟩
  · refine (partial_product_archimedean_bound h_arg_1597 lattice_period_condition_holds h_loc_6447 hg hC hN height_bound_scaled_monomial h_loc_1904 k hk w).trans
      (pow_le_pow_left₀ (by positivity) ?_ w)
    have hN2 : 2 ^ (4 * g * (4 * g + 1) + 5) * k ≤ 2 ^ (4 * g + 4) ^ 2 :=
      calc 2 ^ (4 * g * (4 * g + 1) + 5) * k ≤ 2 ^ (4 * g * (4 * g + 1) + 5) * 2 ^ (2 * g + 1) :=
            Nat.mul_le_mul_left _ (hk.trans Nat.lt_two_pow_self.le)
        _ = 2 ^ (4 * g * (4 * g + 1) + 5 + (2 * g + 1)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (4 * g + 4) ^ 2 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hN2
  · have h := partial_product_nonarchimedean_bound h_arg_1597 lattice_period_condition_holds h_loc_6447 hg hC hN height_bound_scaled_monomial hna k hk w
    have hP := v.pos (Nat.cast_ne_zero.mpr (reverse_partial_product_ne_zero hg k) : (reverse_partial_product g k : E) ≠ 0)
    have h_loc_18716 : v (small g : E) ≤ v (reverse_partial_product g k : E) := by
      obtain ⟨m, hm⟩ := reverse_partial_product_dvd hg hk
      rw [hm, Nat.cast_mul, map_mul]
      exact mul_le_of_le_one_right (v.nonneg _)
        (IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna)
    rw [inv_pow, ← pow_mul] at h
    calc v (C.c (2 * g + k) w) * v (small g : E) ^ (2 * w)
        ≤ (v (reverse_partial_product g k : E) ^ (2 * w))⁻¹ * v (reverse_partial_product g k : E) ^ (2 * w) :=
          mul_le_mul h (pow_le_pow_left₀ (v.nonneg _) h_loc_18716 _) (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
