module

public import P.EllipticDiscriminantCondition_M56960

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve
open scoped NNReal

section Algebra

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L] (W : WeierstrassCurve L)

private noncomputable def normalized_x_coordinate_1 (R : W.toAffine.Point) : L :=
  12 * R.xRep 0 + W.b₂ * R.xRep 1

private noncomputable def affine_point_value (R : W.toAffine.Point) : L :=
  R.xRep 1 / normalized_x_coordinate_1 W R

private def first_coordinate_transform (s t u : L) : L :=
  s ^ 2 + 6 * W.c₄ * s * u + 8 * W.c₆ * t * u + 9 * W.c₄ ^ 2 * u ^ 2

private def second_coordinate_transform (s t u : L) : L :=
  2 * t * s - 6 * W.c₄ * t * u - 8 * W.c₆ * u ^ 2

private def weierstrass_ternary_term (s t u : L) : L :=
  t ^ 2 - 4 * s * u

private lemma normalized_coordinate_addition_identity (P Q : W.toAffine.Point) : ∃ μ : L, μ ≠ 0 ∧
    μ * (normalized_x_coordinate_1 W (P + Q) * normalized_x_coordinate_1 W (P - Q)) =
      first_coordinate_transform W (normalized_x_coordinate_1 W P * normalized_x_coordinate_1 W Q)
        (normalized_x_coordinate_1 W P * Q.xRep 1 + P.xRep 1 * normalized_x_coordinate_1 W Q) (P.xRep 1 * Q.xRep 1) ∧
    μ * (normalized_x_coordinate_1 W (P + Q) * (P - Q).xRep 1 + (P + Q).xRep 1 * normalized_x_coordinate_1 W (P - Q)) =
      second_coordinate_transform W (normalized_x_coordinate_1 W P * normalized_x_coordinate_1 W Q)
        (normalized_x_coordinate_1 W P * Q.xRep 1 + P.xRep 1 * normalized_x_coordinate_1 W Q) (P.xRep 1 * Q.xRep 1) ∧
    μ * ((P + Q).xRep 1 * (P - Q).xRep 1) =
      weierstrass_ternary_term (normalized_x_coordinate_1 W P * normalized_x_coordinate_1 W Q)
        (normalized_x_coordinate_1 W P * Q.xRep 1 + P.xRep 1 * normalized_x_coordinate_1 W Q) (P.xRep 1 * Q.xRep 1) := by
  obtain ⟨τ, hτ, h⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Affine.Point.sym2x_eq, addSubMap, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, map_sub,
    map_pow, MvPolynomial.eval_X, map_mul, MvPolynomial.eval_C, Matrix.cons_val,
    Matrix.cons_val_one, map_add] at h0 h1 h2
  refine ⟨144 * τ, mul_ne_zero (by norm_num) hτ, ?_, ?_, ?_⟩
  · simp only [normalized_x_coordinate_1, first_coordinate_transform, c₄, c₆]
    linear_combination 144 * (144 * h0 + 12 * W.b₂ * h1 + W.b₂ ^ 2 * h2) -
      5184 * (P.xRep 1 * Q.xRep 1) ^ 2 * W.b_relation
  · simp only [normalized_x_coordinate_1, second_coordinate_transform, c₄, c₆]
    linear_combination 144 * (12 * h1 + 2 * W.b₂ * h2)
  · simp only [normalized_x_coordinate_1, weierstrass_ternary_term]
    linear_combination 144 * h2

end Algebra

section MatrixReductionDomain

variable {L : Type*} [Field L] {W : WeierstrassCurve L} {f : AbsoluteValue L ℝ}

private lemma nonarchimedean_add_le_1 (hf : IsNonarchimedean f) {a b : L} {c : ℝ} (ha : f a ≤ c)
    (hb : f b ≤ c) : f (a + b) ≤ c :=
  (hf a b).trans (max_le ha hb)

private lemma nonarchimedean_sub_le_of_le_of_le_1 (hf : IsNonarchimedean f) {a b : L} {c : ℝ} (ha : f a ≤ c)
    (hb : f b ≤ c) : f (a - b) ≤ c := by
  rw [sub_eq_add_neg]
  exact nonarchimedean_add_le_1 hf ha (by rwa [map_neg_eq_map])

private lemma absolute_value_of_natural_bounded (hf : IsNonarchimedean f) (n : ℕ) : f n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact nonarchimedean_add_le_1 hf ih (by simp)

private lemma nonarchimedean_of_nat_le_one (hf : IsNonarchimedean f) (n : ℕ) [n.AtLeastTwo] :
    f (OfNat.ofNat n : L) ≤ 1 := by
  exact absolute_value_of_natural_bounded hf n

private lemma normalized_coordinate_sum_estimate [CharZero L] [DecidableEq L] (hf : IsNonarchimedean f) {ρ e : ℝ}
    (hρ : 0 < ρ)
    (h4 : f W.c₄ ≤ ρ ^ 4) (abv_100 : f W.c₆ ≤ ρ ^ 6) (he : ρ ^ 2 * e < 1)
    {R Q : W.toAffine.Point} (hR : normalized_x_coordinate_1 W R ≠ 0) (hQ : normalized_x_coordinate_1 W Q ≠ 0)
    (h_loc_23339 : f (affine_point_value W R) ≤ e) (hQe : f (affine_point_value W Q) ≤ e) :
    normalized_x_coordinate_1 W (R + Q) ≠ 0 ∧ normalized_x_coordinate_1 W (R - Q) ≠ 0 ∧
      f (affine_point_value W (R + Q) + affine_point_value W (R - Q) -
        2 * (affine_point_value W R + affine_point_value W Q)) ≤ ρ ^ 4 * e ^ 3 := by
  obtain ⟨μ, hμ, h0, h1, -⟩ := normalized_coordinate_addition_identity W R Q
  have h_loc_15028 : R.xRep 1 = affine_point_value W R * normalized_x_coordinate_1 W R := (div_mul_cancel₀ _ hR).symm
  have hQx : Q.xRep 1 = affine_point_value W Q * normalized_x_coordinate_1 W Q := (div_mul_cancel₀ _ hQ).symm
  rw [h_loc_15028, hQx] at h0 h1
  set a := normalized_x_coordinate_1 W R
  set b := normalized_x_coordinate_1 W Q
  set h_loc_24325 := affine_point_value W R
  set h_loc_11832 := affine_point_value W Q
  set S := h_loc_24325 + h_loc_11832 with hS
  set T := h_loc_24325 * h_loc_11832 with hT
  set symmetric_shear_conjugation := 1 + 6 * W.c₄ * T + 8 * W.c₆ * S * T + 9 * W.c₄ ^ 2 * T ^ 2 with hg0
  set g1 := 2 * S - 6 * W.c₄ * S * T - 8 * W.c₆ * T ^ 2 with hg1
  have e0 : μ * (normalized_x_coordinate_1 W (R + Q) * normalized_x_coordinate_1 W (R - Q)) = (a * b) ^ 2 * symmetric_shear_conjugation := by
    rw [h0]; simp only [first_coordinate_transform, hg0, hS, hT]; ring
  have e1 : μ * (normalized_x_coordinate_1 W (R + Q) * (R - Q).xRep 1 + (R + Q).xRep 1 * normalized_x_coordinate_1 W (R - Q)) =
      (a * b) ^ 2 * g1 := by
    rw [h1]; simp only [second_coordinate_transform, hg1, hS, hT]; ring
  have he0 : 0 ≤ e := (AbsoluteValue.nonneg _ _).trans h_loc_23339
  have hr0 : 0 ≤ ρ ^ 2 * e := by positivity
  have complexity_functional_splitting : f S ≤ e := nonarchimedean_add_le_1 hf h_loc_23339 hQe
  have rational_box_approximation_of_coordinates : f T ≤ e ^ 2 := by
    rw [map_mul, sq]
    exact mul_le_mul h_loc_23339 hQe (AbsoluteValue.nonneg _ _) he0
  have lie_bracket_matrix_intertwine := AbsoluteValue.nonneg f W.c₄
  have bracket_map_of_fixed_vector := AbsoluteValue.nonneg f W.c₆
  have h_loc_14000 := AbsoluteValue.nonneg f S
  have local_adjoint_relation := AbsoluteValue.nonneg f T
  have hr1 : ρ ^ 2 * e ≤ 1 := he.le
  have t1 : f (6 * W.c₄ * T) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul]
    calc f 6 * f W.c₄ * f T ≤ 1 * ρ ^ 4 * e ^ 2 := by
          gcongr
          exact nonarchimedean_of_nat_le_one hf 6
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr
      _ = ρ ^ 2 * e := mul_one _
  have t2 : f (8 * W.c₆ * S * T) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul, map_mul]
    calc f 8 * f W.c₆ * f S * f T ≤ 1 * ρ ^ 6 * e * e ^ 2 := by
          gcongr
          exact nonarchimedean_of_nat_le_one hf 8
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) ^ 2 := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 2 * e := mul_one _
  have matrix_submodule_bound_combined : f (9 * W.c₄ ^ 2 * T ^ 2) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul, map_pow, map_pow]
    calc f 9 * f W.c₄ ^ 2 * f T ^ 2 ≤ 1 * (ρ ^ 4) ^ 2 * (e ^ 2) ^ 2 := by
          gcongr
          exact nonarchimedean_of_nat_le_one hf 9
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) ^ 3 := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 2 * e := mul_one _
  have h_le_5566 : f (symmetric_shear_conjugation - 1) ≤ ρ ^ 2 * e := by
    have : symmetric_shear_conjugation - 1 = 6 * W.c₄ * T + 8 * W.c₆ * S * T + 9 * W.c₄ ^ 2 * T ^ 2 := by
      rw [hg0]; ring
    rw [this]
    exact nonarchimedean_add_le_1 hf (nonarchimedean_add_le_1 hf t1 t2) matrix_submodule_bound_combined
  have h_le_3663 : 1 ≤ f symmetric_shear_conjugation := by
    by_contra hlt
    rw [not_le] at hlt
    have : f (symmetric_shear_conjugation - (symmetric_shear_conjugation - 1)) ≤ max (f symmetric_shear_conjugation) (ρ ^ 2 * e) :=
      nonarchimedean_sub_le_of_le_of_le_1 hf (le_max_left _ _) (h_le_5566.trans (le_max_right _ _))
    rw [sub_sub_cancel, map_one] at this
    exact absurd this (not_le.mpr (max_lt hlt he))
  have h_ne_zero_540 : symmetric_shear_conjugation ≠ 0 := by
    intro h
    rw [h, map_zero] at h_le_3663
    linarith
  have hab : (a * b) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero hR hQ)
  have height_bound_prod : normalized_x_coordinate_1 W (R + Q) * normalized_x_coordinate_1 W (R - Q) ≠ 0 := by
    intro h
    rw [h, mul_zero] at e0
    exact mul_ne_zero hab h_ne_zero_540 e0.symm
  have h_loc_544 := left_ne_zero_of_mul height_bound_prod
  have h_le_6123 := right_ne_zero_of_mul height_bound_prod
  refine ⟨h_loc_544, h_le_6123, ?_⟩
  have hlo_102 : (affine_point_value W (R + Q) + affine_point_value W (R - Q)) * symmetric_shear_conjugation = g1 := by
    have h' : (affine_point_value W (R + Q) + affine_point_value W (R - Q)) * ((a * b) ^ 2 * symmetric_shear_conjugation) =
        (a * b) ^ 2 * g1 := by
      rw [← e0, ← e1]
      simp only [affine_point_value]
      field_simp
      ring
    have h'' : (a * b) ^ 2 * ((affine_point_value W (R + Q) + affine_point_value W (R - Q)) * symmetric_shear_conjugation) =
        (a * b) ^ 2 * g1 := by
      rw [← h']; ring
    exact mul_left_cancel₀ hab h''
  have hdiff : affine_point_value W (R + Q) + affine_point_value W (R - Q) - 2 * (h_loc_24325 + h_loc_11832) =
      (g1 - 2 * S * symmetric_shear_conjugation) / symmetric_shear_conjugation := by
    rw [eq_div_iff h_ne_zero_540, sub_mul, hlo_102]
  have hnum : g1 - 2 * S * symmetric_shear_conjugation = -(18 * W.c₄ * S * T) - 8 * W.c₆ * T ^ 2 -
      16 * W.c₆ * S ^ 2 * T - 18 * W.c₄ ^ 2 * S * T ^ 2 := by
    rw [hg0, hg1]; ring
  have u1 : f (18 * W.c₄ * S * T) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul]
    calc f 18 * f W.c₄ * f S * f T ≤ 1 * ρ ^ 4 * e * e ^ 2 := by
          gcongr
          exact nonarchimedean_of_nat_le_one hf 18
      _ = ρ ^ 4 * e ^ 3 := by ring
  have mem_subfield_of_algebraic_sequence : f (8 * W.c₆ * T ^ 2) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_pow]
    calc f 8 * f W.c₆ * f T ^ 2 ≤ 1 * ρ ^ 6 * (e ^ 2) ^ 2 := by
          gcongr
          exact nonarchimedean_of_nat_le_one hf 8
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have triple_sub_one_mul_eq_zero : f (16 * W.c₆ * S ^ 2 * T) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul, map_pow]
    calc f 16 * f W.c₆ * f S ^ 2 * f T ≤ 1 * ρ ^ 6 * e ^ 2 * e ^ 2 := by
          gcongr
          exact nonarchimedean_of_nat_le_one hf 16
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have u4 : f (18 * W.c₄ ^ 2 * S * T ^ 2) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul, map_pow, map_pow]
    calc f 18 * f W.c₄ ^ 2 * f S * f T ^ 2 ≤ 1 * (ρ ^ 4) ^ 2 * e * (e ^ 2) ^ 2 := by
          gcongr
          exact nonarchimedean_of_nat_le_one hf 18
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) ^ 2 := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have h_le_2704 : f (g1 - 2 * S * symmetric_shear_conjugation) ≤ ρ ^ 4 * e ^ 3 := by
    rw [hnum]
    refine nonarchimedean_sub_le_of_le_of_le_1 hf (nonarchimedean_sub_le_of_le_of_le_1 hf (nonarchimedean_sub_le_of_le_of_le_1 hf ?_ mem_subfield_of_algebraic_sequence) triple_sub_one_mul_eq_zero) u4
    rwa [map_neg_eq_map]
  rw [hdiff, map_div₀]
  calc f (g1 - 2 * S * symmetric_shear_conjugation) / f symmetric_shear_conjugation ≤ f (g1 - 2 * S * symmetric_shear_conjugation) / 1 := by
        gcongr
    _ ≤ ρ ^ 4 * e ^ 3 := by rw [div_one]; exact h_le_2704

end MatrixReductionDomain

section h_arg_7092

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L] {W : WeierstrassCurve L}
  {f : AbsoluteValue L ℝ}

private lemma normalized_coordinate_nsmul_estimate (hf : IsNonarchimedean f) {ρ : ℝ} (hρ : 0 < ρ)
    (h4 : f W.c₄ ≤ ρ ^ 4) (abv_100 : f W.c₆ ≤ ρ ^ 6) {P : W.toAffine.Point}
    (hP : normalized_x_coordinate_1 W P ≠ 0) (hPs : ρ ^ 2 * f (affine_point_value W P) < 1) (n : ℕ) :
    normalized_x_coordinate_1 W (n • P) ≠ 0 ∧
      f (affine_point_value W (n • P) - (n : L) ^ 2 * affine_point_value W P) ≤
        ρ ^ 4 * f (affine_point_value W P) ^ 3 := by
  set e := f (affine_point_value W P) with he
  have he0 : 0 ≤ e := AbsoluteValue.nonneg _ _
  have hr0 : 0 ≤ ρ ^ 2 * e := by positivity
  have small : ∀ (R : W.toAffine.Point) (k : ℕ),
      f (affine_point_value W R - (k : L) ^ 2 * affine_point_value W P) ≤ ρ ^ 4 * e ^ 3 →
        f (affine_point_value W R) ≤ e := by
    intro R k hR
    have hsplit : affine_point_value W R = (affine_point_value W R - (k : L) ^ 2 * affine_point_value W P) +
        (k : L) ^ 2 * affine_point_value W P := by ring
    rw [hsplit]
    refine nonarchimedean_add_le_1 hf (hR.trans ?_) ?_
    · calc ρ ^ 4 * e ^ 3 = e * (ρ ^ 2 * e) ^ 2 := by ring
        _ ≤ e * 1 := by gcongr; exact pow_le_one₀ hr0 hPs.le
        _ = e := mul_one e
    · rw [map_mul, map_pow, ← he]
      calc f (k : L) ^ 2 * e ≤ 1 * e := by
            gcongr
            exact pow_le_one₀ (AbsoluteValue.nonneg _ _) (absolute_value_of_natural_bounded hf k)
        _ = e := one_mul e
  have pair : ∀ k : ℕ, (normalized_x_coordinate_1 W (k • P) ≠ 0 ∧
      f (affine_point_value W (k • P) - (k : L) ^ 2 * affine_point_value W P) ≤ ρ ^ 4 * e ^ 3) ∧
      (normalized_x_coordinate_1 W ((k + 1) • P) ≠ 0 ∧
      f (affine_point_value W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * affine_point_value W P) ≤
        ρ ^ 4 * e ^ 3) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp [normalized_x_coordinate_1]
      · have h0 : affine_point_value W ((0 : ℕ) • P) - ((0 : ℕ) : L) ^ 2 * affine_point_value W P = 0 := by
          simp [affine_point_value]
        rw [h0, map_zero]
        positivity
      · simpa using hP
      · have h1 : affine_point_value W ((0 + 1 : ℕ) • P) - ((0 + 1 : ℕ) : L) ^ 2 * affine_point_value W P =
            0 := by
          simp
        rw [h1, map_zero]
        positivity
    | succ k ih =>
      obtain ⟨⟨-, hk⟩, ⟨h_loc_10401, val_151⟩⟩ := ih
      refine ⟨⟨h_loc_10401, val_151⟩, ?_⟩
      obtain ⟨h_loc_544, -, hE⟩ :=
        normalized_coordinate_sum_estimate hf hρ h4 abv_100 hPs (R := (k + 1) • P) (Q := P) h_loc_10401 hP
        (small _ _ val_151) le_rfl
      have e1 : (k + 1) • P + P = (k + 1 + 1) • P := (succ_nsmul P (k + 1)).symm
      have e2 : (k + 1) • P - P = k • P := by rw [succ_nsmul, add_sub_cancel_right]
      rw [e1, e2] at hE
      rw [e1] at h_loc_544
      refine ⟨h_loc_544, ?_⟩
      have hsplit :
          affine_point_value W ((k + 1 + 1) • P) - ((k + 1 + 1 : ℕ) : L) ^ 2 * affine_point_value W P =
          (affine_point_value W ((k + 1 + 1) • P) + affine_point_value W (k • P) -
            2 * (affine_point_value W ((k + 1) • P) + affine_point_value W P)) -
          (affine_point_value W (k • P) - (k : L) ^ 2 * affine_point_value W P) +
          2 * (affine_point_value W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * affine_point_value W P) := by
        push_cast
        ring
      rw [hsplit]
      refine nonarchimedean_add_le_1 hf (nonarchimedean_sub_le_of_le_of_le_1 hf hE hk) ?_
      rw [map_mul]
      calc f 2 * f (affine_point_value W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * affine_point_value W P) ≤
            1 * (ρ ^ 4 * e ^ 3) := by
            gcongr
            exact nonarchimedean_of_nat_le_one hf 2
        _ = ρ ^ 4 * e ^ 3 := one_mul _
  exact (pair n).1

end h_arg_7092

section Place_1

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private noncomputable def extension_absolute_value : AbsoluteValue L ℝ :=
  w.adicAbv (show (1 : ℝ≥0) < 2 by norm_num)

private lemma adic_absolute_value_nonarchimedean : IsNonarchimedean (extension_absolute_value w) :=
  w.isNonarchimedean_adicAbv _

private lemma valuation_le_iff_div_mem (a b : L) :
    w.valuation L a ≤ w.valuation L b ↔ extension_absolute_value w a ≤ extension_absolute_value w b := by
  change _ ↔ (w.adicAbvDef _ a : ℝ) ≤ (w.adicAbvDef _ b : ℝ)
  rw [NNReal.coe_le_coe, HeightOneSpectrum.adicAbvDef, HeightOneSpectrum.adicAbvDef]
  exact ((WithZeroMulInt.toNNReal_strictMono (show (1 : ℝ≥0) < 2 by norm_num)).le_iff_le).symm

private lemma adic_absolute_value_of_unit {a : L} (ha : w.valuation L a = 1) : extension_absolute_value w a = 1 := by
  apply le_antisymm
  · rw [← map_one (extension_absolute_value w), ← valuation_le_iff_div_mem, ha, map_one]
  · rw [← map_one (extension_absolute_value w), ← valuation_le_iff_div_mem, ha, map_one]

end Place_1

theorem elliptic_coordinate_valuation_le_discriminant : elliptic_discriminant_condition_3 := by
  intro L _ _ W w p x y h hΔ hp h_loc_6545 h4 hpP
  classical
  set f := extension_absolute_value w with h_arg_5757
  have hf : IsNonarchimedean f := adic_absolute_value_nonarchimedean w
  have key := valuation_le_iff_div_mem w
  have h_loc_18358 : f (2 * 3 * p) = 1 := by
    have := adic_absolute_value_of_unit w h_loc_6545
    rwa [show (6 : L) = 2 * 3 by norm_num] at this
  rw [map_mul, map_mul] at h_loc_18358
  have h_loc_3173 := nonarchimedean_of_nat_le_one hf (f := f) 2
  have h_loc_3647 := nonarchimedean_of_nat_le_one hf (f := f) 3
  have mat_106 := absolute_value_of_natural_bounded hf (f := f) p
  have h_le_6587 := AbsoluteValue.nonneg f (2 : L)
  have h_le_6153 := AbsoluteValue.nonneg f (3 : L)
  have hp0 := AbsoluteValue.nonneg f (p : L)
  have h2 : f 2 = 1 := by nlinarith [mul_le_mul h_loc_3647 mat_106 hp0 zero_le_one]
  have h3 : f 3 = 1 := by nlinarith [mul_le_mul h_loc_3173 mat_106 hp0 zero_le_one]
  have hpf : f p = 1 := by nlinarith [mul_le_mul h_loc_3173 h_loc_3647 h_le_6153 zero_le_one]
  have h_lt_1169 : 0 < f W.Δ := AbsoluteValue.pos _ hΔ
  set ρ := f W.Δ ^ ((12 : ℕ) : ℝ)⁻¹ with h_loc_19799
  have hρ : 0 < ρ := Real.rpow_pos_of_pos h_lt_1169 _
  have h_lt_884 : ρ ^ 12 = f W.Δ := Real.rpow_inv_natCast_pow h_lt_1169.le (by norm_num)
  have hlo_110 : f W.c₄ ≤ ρ ^ 4 := by
    have h_loc_2751 := (key _ _).1 h4
    rw [map_pow, ← h_lt_884] at h_loc_2751
    exact le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) (by
      rw [← pow_mul]; exact h_loc_2751)
  have h_loc_21023 : f W.c₆ ≤ ρ ^ 6 := by
    have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    have hle : f (W.c₆ ^ 2) ≤ ρ ^ 12 := by
      rw [hrel]
      refine nonarchimedean_sub_le_of_le_of_le_1 hf ?_ ?_
      · rw [map_pow]
        calc f W.c₄ ^ 3 ≤ (ρ ^ 4) ^ 3 := by gcongr
          _ = ρ ^ 12 := by ring
      · rw [map_mul, h_lt_884]
        calc f 1728 * f W.Δ ≤ 1 * f W.Δ := by gcongr; exact nonarchimedean_of_nat_le_one hf 1728
          _ = f W.Δ := one_mul _
    rw [map_pow] at hle
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (by
      rw [← pow_mul]; exact hle)
  have hX : f (12 * x + W.b₂) ≤ ρ ^ 2 := by
    by_contra hlt
    rw [not_le] at hlt
    have h_loc_19477 : normalized_x_coordinate_1 W (Affine.Point.some x y h) = 12 * x + W.b₂ := by
      simp [normalized_x_coordinate_1]
    have h_loc_24386 : 12 * x + W.b₂ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hlt
      have : 0 < ρ ^ 2 := by positivity
      linarith
    have hinv : affine_point_value W (Affine.Point.some x y h) = (12 * x + W.b₂)⁻¹ := by
      simp [affine_point_value, h_loc_19477]
    have hPs : ρ ^ 2 * f (affine_point_value W (Affine.Point.some x y h)) < 1 := by
      rw [hinv, map_inv₀, ← div_eq_mul_inv, div_lt_one (AbsoluteValue.pos _ h_loc_24386)]
      exact hlt
    obtain ⟨-, hbound⟩ := normalized_coordinate_nsmul_estimate hf hρ hlo_110 h_loc_21023 (h_loc_19477 ▸ h_loc_24386) hPs p
    rw [hpP, hinv] at hbound
    have house_zero_2 : affine_point_value W (0 : W.toAffine.Point) = 0 := by simp [affine_point_value]
    rw [house_zero_2, zero_sub, map_neg_eq_map, map_mul, map_pow, hpf, one_pow, one_mul] at hbound
    have he : 0 < f (12 * x + W.b₂)⁻¹ := AbsoluteValue.pos _ (inv_ne_zero h_loc_24386)
    have h_loc_18716 : ρ ^ 2 * f (12 * x + W.b₂)⁻¹ < 1 := hinv ▸ hPs
    have : ρ ^ 4 * f (12 * x + W.b₂)⁻¹ ^ 3 < f (12 * x + W.b₂)⁻¹ := by
      calc ρ ^ 4 * f (12 * x + W.b₂)⁻¹ ^ 3 =
            f (12 * x + W.b₂)⁻¹ * (ρ ^ 2 * f (12 * x + W.b₂)⁻¹) ^ 2 := by ring
        _ < f (12 * x + W.b₂)⁻¹ * 1 := by
          gcongr
          exact pow_lt_one₀ (by positivity) h_loc_18716 (by norm_num)
        _ = f (12 * x + W.b₂)⁻¹ := mul_one _
    linarith
  have h_loc_24386 := AbsoluteValue.nonneg f (12 * x + W.b₂)
  refine ⟨?_, ?_⟩
  · rw [key, map_pow, ← h_lt_884]
    calc f (12 * x + W.b₂) ^ 6 ≤ (ρ ^ 2) ^ 6 := by gcongr
      _ = ρ ^ 12 := by ring
  · have heq := (W.toAffine.equation_iff x y).mp h.1
    have hY : (432 : L) * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
        (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
      simp only [c₄, c₆, b₂, b₄, b₆]
      linear_combination 1728 * heq
    have h_loc_4548 : f 432 = 1 := by
      rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
      norm_num
    have h_le_5311 : f (2 * y + W.a₁ * x + W.a₃) ^ 2 ≤ ρ ^ 6 := by
      have := congrArg f hY
      rw [map_mul, h_loc_4548, one_mul, map_pow] at this
      rw [this]
      refine nonarchimedean_sub_le_of_le_of_le_1 hf (nonarchimedean_sub_le_of_le_of_le_1 hf ?_ ?_) ?_
      · rw [map_pow]
        calc f (12 * x + W.b₂) ^ 3 ≤ (ρ ^ 2) ^ 3 := by gcongr
          _ = ρ ^ 6 := by ring
      · rw [map_mul, map_mul]
        calc f 3 * f W.c₄ * f (12 * x + W.b₂) ≤ 1 * ρ ^ 4 * ρ ^ 2 := by
              gcongr
          _ = ρ ^ 6 := by ring
      · rw [map_mul]
        calc f 2 * f W.c₆ ≤ 1 * ρ ^ 6 := by gcongr
          _ = ρ ^ 6 := one_mul _
    rw [key, map_pow, ← h_lt_884]
    calc f (2 * y + W.a₁ * x + W.a₃) ^ 4 = (f (2 * y + W.a₁ * x + W.a₃) ^ 2) ^ 2 := by ring
      _ ≤ (ρ ^ 6) ^ 2 := by gcongr
      _ = ρ ^ 12 := by ring

end Corollaries_1
