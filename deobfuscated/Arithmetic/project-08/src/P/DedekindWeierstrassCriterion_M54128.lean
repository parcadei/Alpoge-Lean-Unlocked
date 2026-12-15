module
public import P.WeierstrassCurveOfJParameter_M49856

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve Polynomial
open scoped Classical

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma left_eq_one_of_mul_eq_one {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] {a b : Γ}
    (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma valuation_int_cast_le_one_7 (n : ℤ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private lemma valuation_small_numerals_and_prime {p : ℕ} (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L 6 = 1 ∧ w.valuation L 12 = 1 ∧
      w.valuation L (p : L) = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by simpa using valuation_int_cast_le_one_7 w 2
  have h3 : w.valuation L 3 ≤ 1 := by simpa using valuation_int_cast_le_one_7 w 3
  have hp : w.valuation L (p : L) ≤ 1 := by simpa using valuation_int_cast_le_one_7 w p
  have abv_100 : w.valuation L 6 = w.valuation L 2 * w.valuation L 3 := by
    rw [← map_mul]; norm_num
  rw [map_mul, abv_100] at h
  have h23 : w.valuation L 2 * w.valuation L 3 = 1 :=
    left_eq_one_of_mul_eq_one (mul_le_one' h2 h3) hp h
  have e2 := left_eq_one_of_mul_eq_one h2 h3 h23
  have spe_100 := left_eq_one_of_mul_eq_one h3 h2 (by rw [mul_comm]; exact h23)
  have f670928 := left_eq_one_of_mul_eq_one hp (mul_le_one' h2 h3) (by rw [mul_comm]; exact h)
  refine ⟨e2, spe_100, by rw [abv_100, e2, spe_100, one_mul], ?_, f670928⟩
  rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, e2, spe_100, one_mul, one_mul]

omit [NumberField L] in
private lemma point_eq_some_of_ne_zero {W : WeierstrassCurve L} (P : W.toAffine.Point) (hP : P ≠ 0) :
    ∃ (x y : L) (h : W.toAffine.Nonsingular x y), P = Affine.Point.some x y h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨x, y, h, rfl⟩

omit [NumberField L] in
private lemma eq_or_eq_neg_of_x_eq {W : WeierstrassCurve L} {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  obtain ⟨x₁, y₁, h₁, rfl⟩ := point_eq_some_of_ne_zero P hP
  obtain ⟨x₂, y₂, h₂, rfl⟩ := point_eq_some_of_ne_zero Q hQ
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  simp only [Affine.Point.xRep_some] at h ⊢
  simp only [Matrix.cons_val_zero] at h
  rw [h]

private lemma short_curve_valuation_estimate (hI : elliptic_discriminant_condition_3) {W : WeierstrassCurve L}
    (h_ne_zero_829 : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1) (hc : w.valuation L (W.c₄ ^ 3) ≤ 1)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) {p : ℕ} (hp : p.Prime)
    (h_loc_6545 : w.valuation L (6 * p : L) = 1) {x y : L} (h : W.toAffine.Nonsingular x y)
    (hP : p • (Affine.Point.some x y h : W.toAffine.Point) = 0) :
    w.valuation L x ≤ 1 ∧ w.valuation L y ≤ 1 := by
  obtain ⟨h2, -, -, h12, -⟩ := valuation_small_numerals_and_prime w h_loc_6545
  have hb₂ : W.b₂ = 0 := by simp [WeierstrassCurve.b₂, ha₁, ha₂]
  obtain ⟨hx, hy⟩ := hI L W w p x y h h_ne_zero_829 hp h_loc_6545 (hc.trans hΔ.ge) hP
  rw [hb₂, add_zero, hΔ, map_pow, pow_le_one_iff (by norm_num), map_mul, h12, one_mul] at hx
  rw [ha₁, ha₃, zero_mul, add_zero, add_zero, hΔ, map_pow, pow_le_one_iff (by norm_num), map_mul,
    h2, one_mul] at hy
  exact ⟨hx, hy⟩

private lemma short_curve_local_estimate (hI : elliptic_discriminant_condition_3) (blo_104 : weierstrass_condition)
    {W : WeierstrassCurve L} (h_ne_zero_829 : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1)
    (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (h_loc_8915 : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime) (h_loc_6545 : w.valuation L (6 * p : L) = 1)
    {x₁ y₁ x₂ y₂ : L} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hP : p • (Affine.Point.some x₁ y₁ h₁ : W.toAffine.Point) = 0)
    (hQ : p • (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0)
    (hQP : (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) ≠ Affine.Point.some x₁ y₁ h₁)
    (h_arg_10782 : (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) ≠ -Affine.Point.some x₁ y₁ h₁) :
    w.valuation L (x₁ - x₂) = 1 := by
  obtain ⟨h2, -, -, h12, -⟩ := valuation_small_numerals_and_prime w h_loc_6545
  obtain ⟨hx₁, hy₁⟩ := short_curve_valuation_estimate w hI h_ne_zero_829 hΔ hc ha₁ ha₂ ha₃ hp h_loc_6545 h₁ hP
  obtain ⟨hx₂, hy₂⟩ := short_curve_valuation_estimate w hI h_ne_zero_829 hΔ hc ha₁ ha₂ ha₃ hp h_loc_6545 h₂ hQ
  refine le_antisymm ((w.valuation L).map_sub_le hx₁ hx₂) (not_lt.1 fun hlt => ?_)
  have e₁ := (Affine.equation_iff ..).1 h₁.1
  have e₂ := (Affine.equation_iff ..).1 h₂.1
  have key : (y₁ - y₂) * (y₁ + y₂) = (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) := by
    simp only [ha₁, ha₂, ha₃] at e₁ e₂
    linear_combination e₁ - e₂
  have h_mem_588 : w.valuation L (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) ≤ 1 := by
    have s1 : w.valuation L (x₁ ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx₁ 2
    have s2 : w.valuation L (x₁ * x₂) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx₁ hx₂
    have mul_vec_eq_zero_of_det_ne_zero : w.valuation L (x₂ ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx₂ 2
    exact (w.valuation L).map_add_le ((w.valuation L).map_add_le
      ((w.valuation L).map_add_le s1 s2) mul_vec_eq_zero_of_det_ne_zero) h_loc_8915
  have h_loc_18716 : w.valuation L (y₁ - y₂) * w.valuation L (y₁ + y₂) < 1 := by
    rw [← map_mul, key, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h_mem_588) hlt
  have hx12 : w.valuation L ((12 * (x₁ - x₂)) ^ 6) < w.valuation L W.Δ := by
    rw [hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h12, one_mul]; exact hlt
  by_cases hd : w.valuation L (y₁ - y₂) < 1
  · obtain ⟨rfl, rfl⟩ := blo_104 L W w p x₁ y₁ x₂ y₂ h₁ h₂ h_ne_zero_829 hp h_loc_6545 (hc.trans hΔ.ge) hP hQ hx12
      (by rw [ha₁, zero_mul, add_zero, hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h2,
        one_mul]; exact hd)
    exact hQP rfl
  · have exists_normalized_moment_derivative : w.valuation L (y₁ - y₂) = 1 :=
      le_antisymm ((w.valuation L).map_sub_le hy₁ hy₂) (not_lt.1 hd)
    rw [exists_normalized_moment_derivative, one_mul] at h_loc_18716
    have hneg : W.toAffine.negY x₂ y₂ = -y₂ := by simp [Affine.negY, ha₁, ha₃]
    have h_le_2579 : p • (-Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0 := by
      rw [smul_neg, hQ, neg_zero]
    rw [Affine.Point.neg_some] at h_le_2579
    obtain ⟨rfl, hy⟩ := blo_104 L W w p x₁ y₁ x₂ (W.toAffine.negY x₂ y₂) h₁ _ h_ne_zero_829 hp h_loc_6545
      (hc.trans hΔ.ge) hP h_le_2579 hx12
      (by rw [ha₁, zero_mul, add_zero, hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h2,
        one_mul, hneg, sub_neg_eq_add]; exact h_loc_18716)
    have hPQ : (Affine.Point.some x₁ y₁ h₁ : W.toAffine.Point) = -Affine.Point.some x₁ y₂ h₂ := by
      rw [Affine.Point.neg_some]
      subst hy
      rfl
    exact h_arg_10782 (by rw [hPQ, neg_neg])


private lemma short_model_valuation_bound (hI : elliptic_discriminant_condition_3) (blo_104 : weierstrass_condition)
    {W : WeierstrassCurve L} (h_ne_zero_829 : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1)
    (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (h_loc_8915 : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime) (h_loc_6545 : w.valuation L (6 * p : L) = 1)
    {P Q : W.toAffine.Point} (hP0 : P ≠ 0) (h_ne_zero_368 : Q ≠ 0) (hP : p • P = 0) (hQ : p • Q = 0)
    (hQP : Q ≠ P) (h_arg_10782 : Q ≠ -P) : w.valuation L (P.xRep 0 - Q.xRep 0) = 1 := by
  obtain ⟨x₁, y₁, h₁, rfl⟩ := point_eq_some_of_ne_zero P hP0
  obtain ⟨x₂, y₂, h₂, rfl⟩ := point_eq_some_of_ne_zero Q h_ne_zero_368
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
  exact short_curve_local_estimate w hI blo_104 h_ne_zero_829 hΔ hc ha₁ ha₂ ha₃ h_loc_8915 hp h_loc_6545 h₁ h₂ hP hQ hQP h_arg_10782

private lemma short_curve_reduction_estimate (hI : elliptic_discriminant_condition_3) (blo_104 : weierstrass_condition)
    (hR : odd_torsion_iff_pre_psi_vanishes) {W : WeierstrassCurve L} (h_ne_zero_829 : W.Δ ≠ 0)
    (hΔ : w.valuation L W.Δ = 1) (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0)
    (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (h_loc_8915 : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime)
    (h_loc_6545 : w.valuation L (6 * p : L) = 1) (h5 : 5 ≤ p) (s : Finset W.toAffine.Point)
    (hs : s.card = p ^ 2) (commuting_matrix_polynomial_relation : ∀ Q ∈ s, p • Q = 0) {P : W.toAffine.Point} (hP0 : P ≠ 0)
    (hP : p • P = 0) : w.valuation L ((W.preΨ p).derivative.eval (P.xRep 0)) = 1 := by
  obtain ⟨-, -, -, -, h_loc_17970⟩ := valuation_small_numerals_and_prime w h_loc_6545
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpL : ((p : ℤ) : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_loc_23360 : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_loc_5896 : ¬ Even (p : ℤ) := Int.not_even_iff_odd.2 ((Int.odd_coe_nat p).2 hodd)
  have scaled_root_bound : ∀ Q : W.toAffine.Point, Q ≠ 0 → p • Q = 0 → (W.preΨ p).IsRoot (Q.xRep 0) :=
    fun Q h_ne_zero_368 hQ => (hR L W Q p h_ne_zero_829 hodd h_loc_23360 h_ne_zero_368).1 hQ
  have eq_zero_of_rat_mul_integral : W.preΨ p ≠ 0 := W.preΨ_ne_zero hpL
  have exists_weighted_homogeneous_monic_relation : (W.preΨ p).natDegree = (p ^ 2 - 1) / 2 := by
    rw [W.natDegree_preΨ hpL]
    simp [h_loc_5896]
  have hlc : (W.preΨ p).leadingCoeff = p := by
    rw [W.leadingCoeff_preΨ hpL]
    simp [h_loc_5896]
  set t := s.erase 0 with ht
  set xs := t.image (fun Q => Q.xRep 0) with hxs
  have hmem : ∀ a ∈ xs, ∃ Q ∈ t, Q ≠ 0 ∧ p • Q = 0 ∧ Q.xRep 0 = a := by
    intro a ha
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨Q, hQ, Finset.ne_of_mem_erase hQ, commuting_matrix_polynomial_relation Q (Finset.mem_of_mem_erase hQ), rfl⟩
  have hsub : xs.val ≤ (W.preΨ p).roots := by
    refine (Multiset.le_iff_subset xs.nodup).2 fun a ha => ?_
    obtain ⟨Q, -, h_ne_zero_368, hQ, rfl⟩ := hmem a ha
    exact (mem_roots eq_zero_of_rat_mul_integral).2 (scaled_root_bound Q h_ne_zero_368 hQ)
  have hlo_133 : ∀ b ∈ xs, (t.filter fun Q => Q.xRep 0 = b).card ≤ 2 := by
    intro b hb
    obtain ⟨Q₀, -, h_ne_zero_814, -, rfl⟩ := hmem b hb
    calc (t.filter fun Q => Q.xRep 0 = Q₀.xRep 0).card ≤ ({Q₀, -Q₀} : Finset _).card := by
          refine Finset.card_le_card fun Q hQ => ?_
          rw [Finset.mem_filter] at hQ
          rcases eq_or_eq_neg_of_x_eq (Finset.ne_of_mem_erase hQ.1) h_ne_zero_814 hQ.2 with h | h <;>
            simp [h]
      _ ≤ 2 := Finset.card_le_two
  have hcard : t.card ≤ 2 * xs.card := Finset.card_le_mul_card_image t 2 hlo_133
  have mem_base_of_mem_dvr_localizations : s.card - 1 ≤ t.card := Finset.pred_card_le_card_erase
  have hle : xs.card ≤ (W.preΨ p).natDegree :=
    (Multiset.card_le_card hsub).trans (card_roots' _)
  have h_loc_19920 : xs.card = (W.preΨ p).natDegree := by omega
  have heq : (W.preΨ p).roots = xs.val :=
    (Multiset.eq_of_le_of_card_le hsub (by
      change Multiset.card (W.preΨ p).roots ≤ xs.card
      exact (card_roots' _).trans h_loc_19920.ge)).symm
  have height_bound_prod : W.preΨ p = C (p : L) * ∏ b ∈ xs, (X - C b) := by
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := W.preΨ p)
      (by rw [heq]; exact h_loc_19920)
    rw [heq, hlc] at h
    rw [Finset.prod_eq_multiset_prod]
    exact h.symm
  have ha : P.xRep 0 ∈ xs := by
    rw [← Finset.mem_val, ← heq]
    exact (mem_roots eq_zero_of_rat_mul_integral).2 (scaled_root_bound P hP0 hP)
  have hderiv : (W.preΨ p).derivative.eval (P.xRep 0) =
      p * ∏ b ∈ xs.erase (P.xRep 0), (P.xRep 0 - b) := by
    rw [height_bound_prod, ← Finset.mul_prod_erase xs (fun b => X - C b) ha]
    simp [derivative_mul, eval_prod]
  rw [hderiv, map_mul, h_loc_17970, one_mul, map_prod]
  refine Finset.prod_eq_one fun b hb => ?_
  obtain ⟨hba, hb⟩ := Finset.mem_erase.1 hb
  obtain ⟨Q, -, h_ne_zero_368, hQ, rfl⟩ := hmem b hb
  exact short_model_valuation_bound w hI blo_104 h_ne_zero_829 hΔ hc ha₁ ha₂ ha₃ h_loc_8915 hp h_loc_6545 hP0 h_ne_zero_368 hP hQ
    (fun h => hba (by rw [h])) (fun h => hba (by rw [h, Affine.Point.xRep_neg]))

omit [NumberField L] in
private lemma curve_parameter_constant_coeffs (j₀ : ℤ) :
    (weierstrass_curve_of_j_parameter j₀ (0 : L)).a₁ = 0 ∧ (weierstrass_curve_of_j_parameter j₀ (0 : L)).a₂ = 0 ∧
      (weierstrass_curve_of_j_parameter j₀ (0 : L)).a₃ = 0 ∧
      ((weierstrass_curve_of_j_parameter j₀ (0 : L)).a₄ = -27 ∨ (weierstrass_curve_of_j_parameter j₀ (0 : L)).a₄ = 0) ∧
      ((weierstrass_curve_of_j_parameter j₀ (0 : L)).Δ = 6 ^ 6 * 3 ^ 3 ∨ (weierstrass_curve_of_j_parameter j₀ (0 : L)).Δ = -(6 ^ 6 * 3 ^ 3)) ∧
      ((weierstrass_curve_of_j_parameter j₀ (0 : L)).c₄ = 1296 ∨ (weierstrass_curve_of_j_parameter j₀ (0 : L)).c₄ = 0) := by
  unfold weierstrass_curve_of_j_parameter
  split_ifs
  · refine ⟨rfl, rfl, rfl, .inl rfl, .inl ?_, .inl ?_⟩ <;>
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.c₄]
  · refine ⟨rfl, rfl, rfl, .inr (by simp), .inr ?_, .inr ?_⟩ <;>
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.c₄]

theorem dedekind_weierstrass_criterion_1 : weierstrass_local_hypothesis_3 := by
  intro hI blo_104 hR L _ _ w j₀ p s _ hp h5 h_loc_6545 hs commuting_matrix_polynomial_relation P Q hP hQ hP0
  obtain ⟨ha₁, ha₂, ha₃, h_loc_8915, hΔ, hc₄⟩ := curve_parameter_constant_coeffs (L := L) j₀
  obtain ⟨-, h3, abv_100, -, -⟩ := valuation_small_numerals_and_prime w h_loc_6545
  have h_ne_zero_829 : (weierstrass_curve_of_j_parameter j₀ (0 : L)).Δ ≠ 0 := by rcases hΔ with h | h <;> rw [h] <;> norm_num
  have h_loc_17584 : w.valuation L (weierstrass_curve_of_j_parameter j₀ (0 : L)).Δ = 1 := by
    rcases hΔ with h | h <;> simp [h, map_mul, map_pow, abv_100, h3]
  have h_le_1258 : w.valuation L ((weierstrass_curve_of_j_parameter j₀ (0 : L)).c₄ ^ 3) ≤ 1 := by
    rcases hc₄ with h | h <;> rw [h]
    · rw [map_pow]; exact pow_le_one' (by simpa using valuation_int_cast_le_one_7 w 1296) 3
    · simp
  have h_loc_23126 : w.valuation L (weierstrass_curve_of_j_parameter j₀ (0 : L)).a₄ ≤ 1 := by
    rcases h_loc_8915 with h | h <;> rw [h]
    · rw [Valuation.map_neg]; simpa using valuation_int_cast_le_one_7 w 27
    · simp
  refine ⟨?_, short_curve_reduction_estimate w hI blo_104 hR h_ne_zero_829 h_loc_17584 h_le_1258 ha₁ ha₂ ha₃ h_loc_23126 hp h_loc_6545 h5 s hs commuting_matrix_polynomial_relation hP0 hP,
    fun h_ne_zero_368 hQP h_arg_10782 => short_model_valuation_bound w hI blo_104 h_ne_zero_829 h_loc_17584 h_le_1258 ha₁ ha₂ ha₃ h_loc_23126 hp h_loc_6545 hP0 h_ne_zero_368 hP hQ
      hQP h_arg_10782⟩
  obtain ⟨x, y, h, rfl⟩ := point_eq_some_of_ne_zero P hP0
  simpa using (short_curve_valuation_estimate w hI h_ne_zero_829 h_loc_17584 h_le_1258 ha₁ ha₂ ha₃ hp h_loc_6545 h hP).1

end Corollaries_1
