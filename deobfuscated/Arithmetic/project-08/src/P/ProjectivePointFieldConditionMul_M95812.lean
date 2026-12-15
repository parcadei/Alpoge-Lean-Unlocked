module
public import P.ValuationSubMulLtOfClose_M26579
public import P.ExistsGaussianPrimeWithCongruence_M41892
public import P.AffinePointMapBaseChange_M73729
public import P.AbsoluteValueOfNaturalBounded_M66338
public import P.RightEqOneOfMulEqOne_M53705

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

open DedekindWeierstrass_1

section Main

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

private lemma square_corner_bounds_add {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a < r)
    (hb : w.valuation L b < r) : w.valuation L (a + b) < r :=
  Valuation.map_add_lt _ ha hb

private lemma valuation_product_congruence {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a ≤ 1)
    (hb : w.valuation L b < r) : w.valuation L (a * b) < r := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

private lemma projective_point_field_condition_mul {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a < 1)
    (hb : w.valuation L b ≤ r) (hr : r ≠ 0) : w.valuation L (a * b) < r := by
  rw [map_mul]
  calc w.valuation L a * w.valuation L b ≤ w.valuation L a * r := by gcongr
    _ < 1 * r := mul_lt_mul_of_pos_right ha (zero_lt_iff.2 hr)
    _ = r := one_mul r

private lemma valuation_le_one_of_close {a c : L} (h : w.valuation L (a - c) < 1) (hc : w.valuation L c ≤ 1) :
    w.valuation L a ≤ 1 := by
  have e : a = (a - c) + c := by ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le h.le hc)

omit [NumberField L] in
private lemma x_rep_eq_of_eval_eq {E : WeierstrassCurve L} {P Q : E.toAffine.Point} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P.xRep = Q.xRep := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h₁ =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x' y' h₂ =>
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
      rw [h]

end Main

section Final

private lemma galois_point_x_rep {F L : Type} [Field F] [Field L] [Algebra F L] (W : WeierstrassCurve F)
    (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (galois_point_hom W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    change (galois_point_hom W σ 0).xRep 0 = σ ((0 : (W.baseChange L).toAffine.Point).xRep 0)
    rw [map_zero, Affine.Point.xRep_zero]; simp
  | some x y h => rfl

private lemma primitive_twelfth_root_cube_sq {L : Type} [Field L] {ξ : L} (hξ : IsPrimitiveRoot ξ 12) :
    (ξ ^ 3) ^ 2 + 1 = 0 := by
  have h12 : ξ ^ 12 = 1 := hξ.pow_eq_one
  have abv_100 : ξ ^ 6 ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have : (ξ ^ 6 - 1) * (ξ ^ 6 + 1) = 0 := by linear_combination h12
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) abv_100
  · linear_combination h

private lemma not_dvd_small_positive {p : ℕ} (five_le_prime_1 : 5 ≤ p) {c : ℤ} (hc0 : 0 < c) (hc : c ≤ 3)
    (h : (p : ℤ) ∣ c) : False := by
  have := Int.le_of_dvd hc0 h
  omega

theorem residue_lifting_theorem : curve_torsion_condition := by
  intro hI blo_104 F L _ _ _ _ W p T w ξ hΔ hp five_le_prime_1 hT hξ h_exists_154
  obtain ⟨abv_100, hc', σ, hσ, h_loc_23734, S, hS, h_le_2334⟩ := h_exists_154
  have h_loc_17728 : (W.baseChange L).Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap F L).injective).2 hΔ
  have h_ne_zero_829 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using h_loc_17728
  have hc : w.valuation L ((W.baseChange L).c₄ ^ 3) ≤ w.valuation L (W.baseChange L).Δ := by
    have e1 : algebraMap F L (W.c₄ ^ 3 / W.Δ) =
        (W.baseChange L).c₄ ^ 3 / (W.baseChange L).Δ := by
      simp [WeierstrassCurve.baseChange]
    rw [e1, map_div₀] at hc'
    calc w.valuation L ((W.baseChange L).c₄ ^ 3)
        = w.valuation L ((W.baseChange L).c₄ ^ 3) / w.valuation L (W.baseChange L).Δ *
          w.valuation L (W.baseChange L).Δ := (div_mul_cancel₀ _ h_ne_zero_829).symm
      _ ≤ 1 * w.valuation L (W.baseChange L).Δ := by gcongr
      _ = _ := one_mul _
  have hG : LocalFieldTower w (W.baseChange L) p := ⟨h_loc_17728, hp, five_le_prime_1, abv_100, hc⟩
  obtain ⟨v2, v3, -⟩ := valuation_units_of_six_unit w p abv_100
  have h12 : w.valuation L 12 = 1 := by
    rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, v2, v3]; simp
  have h_mem_1527 : galois_point_hom W σ T ∈ AddSubgroup.zmultiples T := h_loc_23734
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h_mem_1527
  have hpT : p • T = 0 := by rw [← hT]; exact addOrderOf_nsmul_eq_zero T
  have adj_101 : T ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at hT; exact hp.one_lt.ne hT
  obtain ⟨k, hk, h_le_5730⟩ := exists_local_torsion_index hI blo_104 hG T hT
  set P₀ := k • T with h_arg_3693
  have hcop : Nat.Coprime p k := by
    rcases hk with rfl | rfl
    · exact Nat.coprime_one_right p
    · exact (Nat.coprime_primes hp Nat.prime_two).2 (by omega)
  have h_loc_15653 : addOrderOf P₀ = p := by
    have nor_101 : (addOrderOf T).Coprime k := by rw [hT]; exact hcop
    rw [h_arg_3693, nor_101.addOrderOf_nsmul, hT]
  have h_loc_13670 : ∀ m : ℤ, p • (m • P₀) = 0 := by
    intro m; rw [smul_comm, h_arg_3693, smul_comm p k T, hpT, smul_zero, smul_zero]
  have hdvd : ∀ m : ℤ, m • P₀ = 0 → (p : ℤ) ∣ m := by
    intro m hm; rw [← h_loc_15653]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hm
  have hP₀ : p • P₀ = 0 := by simpa using h_loc_13670 1
  have h_ne_zero_807 : P₀ ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at h_loc_15653; exact hp.one_lt.ne h_loc_15653
  have h_loc_18364 : galois_point_hom W σ P₀ = n • P₀ := by
    rw [h_arg_3693, map_nsmul, ← hn, smul_comm]
  have h_loc_10632 : ∀ m : ℤ, galois_point_hom W σ (m • P₀) = (m * n) • P₀ := by
    intro m; rw [map_zsmul, h_loc_18364, smul_smul]
  have h_mem_2286 := torsion_y_derivative_fourth_pow_valuation hI blo_104 hG P₀ hP₀ h_ne_zero_807
  have h_ne_zero_246 : w.valuation L (normalized_x_coordinate_1 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at h_le_5730; exact h_ne_zero_829 h_le_5730.symm
  have hlt_103 : w.valuation L (weierstrass_y_derivative _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at h_mem_2286; exact h_ne_zero_829 h_mem_2286.symm
  have h_ne_zero_915 : normalized_x_coordinate_1 _ P₀ ≠ 0 := by simpa using h_ne_zero_246
  have h_ne_zero_1032 : weierstrass_y_derivative _ P₀ ≠ 0 := by simpa using hlt_103
  have h_le_8419 : ∀ P : (W.baseChange L).toAffine.Point, p • P = 0 →
      w.valuation L (normalized_x_coordinate_1 _ P) ≤ w.valuation L (normalized_x_coordinate_1 _ P₀) := by
    intro P hP
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le ?_
    rw [h_le_5730]; exact (coordinate_valuations_le_discriminant hI hG P hP).1
  have h_loc_11882 : ∀ P Q : (W.baseChange L).toAffine.Point, p • P = 0 → p • Q = 0 → P ≠ 0 → Q ≠ 0 →
      w.valuation L (normalized_x_coordinate_1 _ P - normalized_x_coordinate_1 _ Q) < w.valuation L (normalized_x_coordinate_1 _ P₀) →
      w.valuation L (weierstrass_y_derivative _ P - weierstrass_y_derivative _ Q) < w.valuation L (weierstrass_y_derivative _ P₀) → P = Q := by
    intro P Q hP hQ hP0 h_ne_zero_368 hx hy
    refine weierstrass_coordinate_proximity blo_104 hG P Q hP hQ hP0 h_ne_zero_368 ?_ ?_
    · rw [← h_le_5730]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [← h_mem_2286]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  obtain ⟨α, h_loc_19945⟩ : ∃ α, α = normalized_x_coordinate_1 _ (galois_point_hom W σ P₀) / normalized_x_coordinate_1 _ P₀ := ⟨_, rfl⟩
  obtain ⟨χ, h_loc_20582⟩ : ∃ χ, χ = weierstrass_y_derivative _ (galois_point_hom W σ P₀) / weierstrass_y_derivative _ P₀ := ⟨_, rfl⟩
  have decode_assignment : ∀ P, p • P = 0 →
      w.valuation L (normalized_x_coordinate_1 _ (galois_point_hom W σ P) - α * normalized_x_coordinate_1 _ P) <
        w.valuation L (normalized_x_coordinate_1 _ P₀) := by
    intro P hP; rw [h_loc_19945]; exact normalized_x_valuation_comparison hI hG hσ P₀ h_le_5730 P hP
  have E2 : ∀ P, p • P = 0 →
      w.valuation L (weierstrass_y_derivative _ (galois_point_hom W σ P) - χ * weierstrass_y_derivative _ P) <
        w.valuation L (weierstrass_y_derivative _ P₀) := by
    intro P hP; rw [h_loc_20582]; exact torsion_point_relation hI blo_104 hG hσ P₀ hP₀ h_ne_zero_807 P hP
  have hX1 : normalized_x_coordinate_1 _ (galois_point_hom W σ P₀) = α * normalized_x_coordinate_1 _ P₀ := by rw [h_loc_19945, div_mul_cancel₀ _ h_ne_zero_915]
  have h_le_6454 : weierstrass_y_derivative _ (galois_point_hom W σ P₀) = χ * weierstrass_y_derivative _ P₀ := by rw [h_loc_20582, div_mul_cancel₀ _ h_ne_zero_1032]
  have hP1 : galois_point_hom W σ P₀ = n • P₀ := h_loc_18364
  have hP2 : galois_point_hom W σ (galois_point_hom W σ P₀) = (n * n) • P₀ := by rw [hP1, h_loc_10632]
  have h_loc_4302 : galois_point_hom W σ (galois_point_hom W σ (galois_point_hom W σ P₀)) = (n * n * n) • P₀ := by rw [hP2, h_loc_10632]
  have t1 : p • galois_point_hom W σ P₀ = 0 := by rw [hP1]; exact h_loc_13670 n
  have t2 : p • galois_point_hom W σ (galois_point_hom W σ P₀) = 0 := by rw [hP2]; exact h_loc_13670 _
  have h_loc_25094 := decode_assignment T hpT
  have h_loc_6446 : T.xRep 0 = 1 → (p : ℤ) ∣ n - 1 ∨ (p : ℤ) ∣ n + 1 := by
    intro h1
    have hx : (galois_point_hom W σ T).xRep = T.xRep := by
      refine x_rep_eq_of_eval_eq (galois_point_hom_ne_zero W σ adj_101) adj_101 ?_
      rw [galois_point_x_rep, h1, map_one]
    have hd : ∀ c : ℤ, c • T = 0 → (p : ℤ) ∣ c := by
      intro c hc; rw [← hT]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hc
    rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hx with h | h
    · left; apply hd; rw [sub_smul, hn, h, one_smul, sub_self]
    · right; apply hd; rw [add_smul, hn, h, one_smul, neg_add_cancel]
  have h_loc_16012 : ∀ c : L, w.valuation L c < 1 → ∀ P, p • P = 0 →
      w.valuation L (c * normalized_x_coordinate_1 _ P) < w.valuation L (normalized_x_coordinate_1 _ P₀) :=
    fun c hc P hP => projective_point_field_condition_mul hc (h_le_8419 P hP) h_ne_zero_246
  have hv1 : ∀ c : L, w.valuation L c ≤ 1 → w.valuation L (c - 1) ≤ 1 := fun c hc =>
    le_trans (Valuation.map_sub _ _ _) (max_le hc (by simp))
  rcases local_torsion_stabilizer_estimate hI blo_104 hG hσ P₀ hP₀ h_ne_zero_807 h_le_5730 S hS h_le_2334 ξ hξ with
    ⟨hα, hχ, hlo_110, hj⟩ | ⟨θ, hθ, hα, hχ, h_loc_21023, hj⟩
  ·
    rw [← h_loc_19945] at hα
    rw [← h_loc_20582] at hχ
    have hα1 : w.valuation L α ≤ 1 :=
      valuation_le_one_of_close (c := -1) (by rwa [sub_neg_eq_add]) (by simp)
    have h2 : galois_point_hom W σ (galois_point_hom W σ P₀) = -P₀ := by
      refine h_loc_11882 _ _ t2 (by rw [smul_neg, hP₀, neg_zero])
        (galois_point_hom_ne_zero W σ (galois_point_hom_ne_zero W σ h_ne_zero_807))
        (neg_ne_zero.2 h_ne_zero_807) ?_ ?_
      · rw [(weierstrass_coordinates_neg _ P₀).1]
        have e : normalized_x_coordinate_1 _ (galois_point_hom W σ (galois_point_hom W σ P₀)) - normalized_x_coordinate_1 _ P₀ =
            (normalized_x_coordinate_1 _ (galois_point_hom W σ (galois_point_hom W σ P₀)) - α * normalized_x_coordinate_1 _ (galois_point_hom W σ P₀)) +
              (α + 1) * ((α - 1) * normalized_x_coordinate_1 _ P₀) := by rw [hX1]; ring
        rw [e]
        refine square_corner_bounds_add (decode_assignment _ t1) (projective_point_field_condition_mul hα ?_ h_ne_zero_246)
        rw [map_mul]; exact mul_le_of_le_one_left' (hv1 α hα1)
      · rw [(weierstrass_coordinates_neg _ P₀).2]
        have e : weierstrass_y_derivative _ (galois_point_hom W σ (galois_point_hom W σ P₀)) - -weierstrass_y_derivative _ P₀ =
            (weierstrass_y_derivative _ (galois_point_hom W σ (galois_point_hom W σ P₀)) - χ * weierstrass_y_derivative _ (galois_point_hom W σ P₀)) +
              (χ ^ 2 + 1) * weierstrass_y_derivative _ P₀ := by rw [h_le_6454]; ring
        rw [e]
        exact square_corner_bounds_add (E2 _ t1) (projective_point_field_condition_mul hχ le_rfl hlt_103)
    have hdn : (p : ℤ) ∣ n * n + 1 := by
      apply hdvd; rw [add_smul, ← hP2, h2, one_smul, neg_add_cancel]
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = n % p :=
      ⟨(n % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))⟩
    have h_loc_4601 : l • T = galois_point_hom W σ T := by
      rw [← natCast_zsmul, hl, ← hn]
      have := mod_addOrderOf_zsmul T n
      rwa [hT] at this
    have h_lt_165 : (l : ℤ) ≡ n [ZMOD p] := by rw [hl]; exact Int.mod_modEq n p
    have hdl : (p : ℤ) ∣ (l : ℤ) ^ 2 + 1 := by
      refine Int.modEq_zero_iff_dvd.1 (((h_lt_165.pow 2).add_right 1).trans ?_)
      refine Int.modEq_zero_iff_dvd.2 ?_
      rw [sq]; exact hdn
    obtain ⟨a, b, hab, h_le_8367⟩ := exists_gaussian_prime_with_congruence p hp l hdl
    have h_ne_zero_849 : l • T ≠ 0 := by rw [h_loc_4601]; exact galois_point_hom_ne_zero W σ adj_101
    have h_ne_147 : T.xRep 0 ≠ 1 := by
      intro h1
      rcases h_loc_6446 h1 with h | h
      · have := dvd_sub hdn (dvd_mul_of_dvd_left h (n + 1))
        rw [show n * n + 1 - (n - 1) * (n + 1) = 2 by ring] at this
        exact not_dvd_small_positive five_le_prime_1 (by norm_num) (by norm_num) this
      · have := dvd_sub hdn (dvd_mul_of_dvd_left h (n - 1))
        rw [show n * n + 1 - (n + 1) * (n - 1) = 2 by ring] at this
        exact not_dvd_small_positive five_le_prime_1 (by norm_num) (by norm_num) this
    have int_109 : w.valuation L (12 * ((l • T).xRep 0 - (-1) * T.xRep 0) +
        (1 - (-1)) * (W.baseChange L).b₂) ^ 6 < w.valuation L (W.baseChange L).Δ := by
      have e : 12 * ((l • T).xRep 0 - (-1) * T.xRep 0) + (1 - (-1)) * (W.baseChange L).b₂ =
          (normalized_x_coordinate_1 _ (galois_point_hom W σ T) - α * normalized_x_coordinate_1 _ T) + (α + 1) * normalized_x_coordinate_1 _ T := by
        rw [← h_loc_4601, normalized_x_formula _ _ h_ne_zero_849, normalized_x_formula _ _ adj_101]; ring
      rw [e, ← h_le_5730]
      exact pow_lt_pow_left₀ (square_corner_bounds_add h_loc_25094 (h_loc_16012 _ hα T hpT)) zero_le (by norm_num)
    refine ⟨1728, a, b, l, ξ ^ 3, ⟨Or.inl ⟨rfl, primitive_twelfth_root_cube_sq hξ, hab, hdl⟩, h_le_8367⟩,
      by push_cast; exact hj, ?_⟩
    intro L' _ _ _ w' e t₀ C ε T' he wed_100 _
    exact exceptional_j_valuation_case (W.baseChange L) w T l 1728 (ξ ^ 3) (-1)
      (Or.inl ⟨rfl, rfl, hlo_110⟩) h12 adj_101 h_ne_147 h_ne_zero_849 int_109 L' w' e t₀ C ε T' he wed_100
  ·
    rw [← h_loc_19945] at hα
    rw [← h_loc_20582] at hχ
    have h_loc_7856 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have h_loc_10231 : w.valuation L θ = 1 := by
      refine (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 ?_
      rw [← map_pow, h_loc_7856, map_one, one_pow]
    have hα1 : w.valuation L α ≤ 1 := valuation_le_one_of_close hα h_loc_10231.le
    obtain ⟨s, hs, hχs⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ w.valuation L (χ - s) < 1 := by
      rcases hχ with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa [sub_neg_eq_add] using h⟩
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hvs : w.valuation L (s : L) ≤ 1 := by rcases hs with rfl | rfl <;> simp
    have h_loc_9316 : w.valuation L χ ≤ 1 := valuation_le_one_of_close hχs hvs
    have hsP : ∀ P : (W.baseChange L).toAffine.Point,
        normalized_x_coordinate_1 _ (s • P) = normalized_x_coordinate_1 _ P ∧ weierstrass_y_derivative _ (s • P) = s * weierstrass_y_derivative _ P := by
      intro P
      rcases hs with rfl | rfl
      · simp
      · refine ⟨by rw [neg_smul, one_smul, (weierstrass_coordinates_neg _ P).1], ?_⟩
        rw [neg_smul, one_smul, (weierstrass_coordinates_neg _ P).2]; push_cast; ring
    have hα3 : w.valuation L (α ^ 3 - 1) < 1 := by
      have e : α ^ 3 - 1 = (α ^ 2 + α * θ + θ ^ 2) * (α - θ) := by linear_combination h_loc_7856
      rw [e]
      refine valuation_product_congruence ?_ hα
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow]; exact pow_le_one₀ zero_le hα1
      · rw [map_mul, h_loc_10231, mul_one]; exact hα1
      · rw [map_pow, h_loc_10231, one_pow]
    have h_lt_597 : w.valuation L (χ ^ 3 - s) < 1 := by
      have e : χ ^ 3 - s = (χ ^ 2 + s * χ + s * s) * (χ - s) := by
        linear_combination (s : L) * (by exact_mod_cast hss : ((s : L) * s = 1))
      rw [e]
      refine valuation_product_congruence ?_ hχs
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow]; exact pow_le_one₀ zero_le h_loc_9316
      · rw [map_mul]; exact mul_le_one' hvs h_loc_9316
      · rw [map_mul]; exact mul_le_one' hvs hvs
    have h3 : galois_point_hom W σ (galois_point_hom W σ (galois_point_hom W σ P₀)) = s • P₀ := by
      refine h_loc_11882 _ _ (by rw [h_loc_4302]; exact h_loc_13670 _) (by rw [smul_comm, hP₀, smul_zero])
        (galois_point_hom_ne_zero W σ (galois_point_hom_ne_zero W σ (galois_point_hom_ne_zero W σ h_ne_zero_807))) ?_ ?_ ?_
      · intro h0
        have := congrArg (normalized_x_coordinate_1 _) h0
        rw [(hsP P₀).1] at this
        exact h_ne_zero_915 this
      · rw [(hsP P₀).1]
        have e : normalized_x_coordinate_1 _ (galois_point_hom W σ (galois_point_hom W σ (galois_point_hom W σ P₀))) - normalized_x_coordinate_1 _ P₀ =
            (normalized_x_coordinate_1 _ (galois_point_hom W σ (galois_point_hom W σ (galois_point_hom W σ P₀))) -
              α * normalized_x_coordinate_1 _ (galois_point_hom W σ (galois_point_hom W σ P₀))) +
              α * (normalized_x_coordinate_1 _ (galois_point_hom W σ (galois_point_hom W σ P₀)) - α * normalized_x_coordinate_1 _ (galois_point_hom W σ P₀)) +
              (α ^ 3 - 1) * normalized_x_coordinate_1 _ P₀ := by rw [hX1]; ring
        rw [e]
        exact square_corner_bounds_add (square_corner_bounds_add (decode_assignment _ t2) (valuation_product_congruence hα1 (decode_assignment _ t1))) (projective_point_field_condition_mul hα3 le_rfl h_ne_zero_246)
      · rw [(hsP P₀).2]
        have e : weierstrass_y_derivative _ (galois_point_hom W σ (galois_point_hom W σ (galois_point_hom W σ P₀))) - s * weierstrass_y_derivative _ P₀ =
            (weierstrass_y_derivative _ (galois_point_hom W σ (galois_point_hom W σ (galois_point_hom W σ P₀))) -
              χ * weierstrass_y_derivative _ (galois_point_hom W σ (galois_point_hom W σ P₀))) +
              χ * (weierstrass_y_derivative _ (galois_point_hom W σ (galois_point_hom W σ P₀)) - χ * weierstrass_y_derivative _ (galois_point_hom W σ P₀)) +
              (χ ^ 3 - s) * weierstrass_y_derivative _ P₀ := by rw [h_le_6454]; ring
        rw [e]
        exact square_corner_bounds_add (square_corner_bounds_add (E2 _ t2) (valuation_product_congruence h_loc_9316 (E2 _ t1))) (projective_point_field_condition_mul h_lt_597 le_rfl hlt_103)
    have h_loc_20657 : (p : ℤ) ∣ n * n * n - s := by
      apply hdvd; rw [sub_smul, ← h_loc_4302, h3, sub_self]
    have hns : ¬ (p : ℤ) ∣ n - s := by
      intro h
      have h0 : (n - s) • P₀ = 0 := addOrderOf_dvd_iff_zsmul_eq_zero.1 (by rw [h_loc_15653]; exact h)
      rw [sub_smul, sub_eq_zero, ← hP1] at h0
      have hx := congrArg (normalized_x_coordinate_1 _) h0
      rw [(hsP P₀).1, hX1] at hx
      have hα' : α = 1 := by
        have := mul_right_cancel₀ h_ne_zero_915 (hx.trans (one_mul _).symm); exact this
      rw [hα'] at hα
      have e : (3 : L) = (2 + θ) * (1 - θ) := by linear_combination hθ
      have : w.valuation L (3 : L) < 1 := by
        rw [e]; refine valuation_product_congruence ?_ hα
        refine le_trans (Valuation.map_add _ _ _) (max_le ?_ h_loc_10231.le)
        have := v2; simp [this]
      rw [v3] at this; exact lt_irrefl _ this
    have h_loc_13741 : (p : ℤ) ∣ n * n + s * n + 1 := by
      have e : n * n * n - s = (n - s) * (n * n + s * n + 1) := by linear_combination n * hss
      rw [e] at h_loc_20657
      rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h_loc_20657 with h | h
      · exact absurd h hns
      · exact h
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = s * n % p :=
      ⟨(s * n % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))⟩
    have h_loc_4601 : l • T = s • galois_point_hom W σ T := by
      rw [← natCast_zsmul, hl, ← hn, smul_smul]
      have := mod_addOrderOf_zsmul T (s * n)
      rwa [hT] at this
    have h_lt_165 : (l : ℤ) ≡ s * n [ZMOD p] := by rw [hl]; exact Int.mod_modEq _ p
    have hdl : (p : ℤ) ∣ (l : ℤ) ^ 2 + l + 1 := by
      refine Int.modEq_zero_iff_dvd.1 ((((h_lt_165.pow 2).add h_lt_165).add_right 1).trans ?_)
      refine Int.modEq_zero_iff_dvd.2 ?_
      have e : (s * n) ^ 2 + s * n + 1 = n * n + s * n + 1 := by linear_combination (n * n) * hss
      rw [e]; exact h_loc_13741
    obtain ⟨a, b, hab, h_le_8367⟩ := exists_eisenstein_prime_with_congruence p hp five_le_prime_1 l hdl
    have h_ne_zero_849 : l • T ≠ 0 := by
      rw [h_loc_4601]; intro h0
      rcases hs with rfl | rfl
      · rw [one_smul] at h0; exact galois_point_hom_ne_zero W σ adj_101 h0
      · rw [neg_smul, one_smul, neg_eq_zero] at h0; exact galois_point_hom_ne_zero W σ adj_101 h0
    have h_ne_147 : T.xRep 0 ≠ 1 := by
      intro h1
      rcases h_loc_6446 h1 with h | h
      · have := dvd_sub h_loc_13741 (dvd_mul_of_dvd_left h (n + 1 + s))
        rw [show n * n + s * n + 1 - (n - 1) * (n + 1 + s) = 2 + s by ring] at this
        rcases hs with rfl | rfl
        · exact not_dvd_small_positive five_le_prime_1 (by norm_num) (by norm_num) this
        · exact not_dvd_small_positive five_le_prime_1 (by norm_num) (by norm_num) this
      · have := dvd_sub h_loc_13741 (dvd_mul_of_dvd_left h (n - 1 + s))
        rw [show n * n + s * n + 1 - (n + 1) * (n - 1 + s) = 2 - s by ring] at this
        rcases hs with rfl | rfl
        · exact not_dvd_small_positive five_le_prime_1 (by norm_num) (by norm_num) this
        · exact not_dvd_small_positive five_le_prime_1 (by norm_num) (by norm_num) this
    have int_109 : w.valuation L (12 * ((l • T).xRep 0 - θ * T.xRep 0) +
        (1 - θ) * (W.baseChange L).b₂) ^ 6 < w.valuation L (W.baseChange L).Δ := by
      have e : 12 * ((l • T).xRep 0 - θ * T.xRep 0) + (1 - θ) * (W.baseChange L).b₂ =
          (normalized_x_coordinate_1 _ (galois_point_hom W σ T) - α * normalized_x_coordinate_1 _ T) + (α - θ) * normalized_x_coordinate_1 _ T := by
        rw [← (hsP (galois_point_hom W σ T)).1, ← h_loc_4601, normalized_x_formula _ _ h_ne_zero_849, normalized_x_formula _ _ adj_101]; ring
      rw [e, ← h_le_5730]
      exact pow_lt_pow_left₀ (square_corner_bounds_add h_loc_25094 (h_loc_16012 _ hα T hpT)) zero_le (by norm_num)
    refine ⟨0, a, b, l, θ, ⟨Or.inr ⟨rfl, hθ, hab, hdl⟩, h_le_8367⟩, by push_cast; simpa using hj, ?_⟩
    intro L' _ _ _ w' e t₀ C ε T' he wed_100 _
    exact exceptional_j_valuation_case (W.baseChange L) w T l 0 θ θ
      (Or.inr ⟨rfl, rfl, h_loc_21023⟩) h12 adj_101 h_ne_147 h_ne_zero_849 int_109 L' w' e t₀ C ε T' he wed_100

theorem weierstrass_arithmetic_condition_24 : local_curve_valuation_condition :=
  residue_lifting_theorem elliptic_coordinate_valuation_le_discriminant weierstrass_criterion

end Final

end Corollaries_1
