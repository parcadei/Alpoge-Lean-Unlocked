module
public import P.RatfuncPoleExpansion_M92800
public import P.PolynomialFieldCondition_M80805

@[expose] public section

namespace Corollaries_1

open Polynomial WeierstrassCurve
open scoped Classical

private noncomputable def point_x {L : Type} [Field L] {V : WeierstrassCurve L} :
    V.toAffine.Point → L
  | .zero => 0
  | .some a _ _ => a

private noncomputable def point_ordinate {L : Type} [Field L] {V : WeierstrassCurve L} :
    V.toAffine.Point → L
  | .zero => 0
  | .some _ b _ => b

private lemma paired_translation_x_sum {L : Type} [Field L] (A B a b e s : L) (hb : b ^ 2 = a ^ 3 + A * a + B)
    (hs : s ^ 2 = e ^ 3 + A * e + B) (hae : a - e ≠ 0) :
    (((b - s) / (a - e)) ^ 2 - a - e) + (((b - -s) / (a - e)) ^ 2 - a - e) =
      2 * e + 2 * ((3 * e ^ 2 + A) / (a - e) + 2 * (e ^ 3 + A * e + B) / (a - e) ^ 2) := by
  have key : (((b - s) / (a - e)) ^ 2 - a - e) + (((b - -s) / (a - e)) ^ 2 - a - e) -
      (2 * e + 2 * ((3 * e ^ 2 + A) / (a - e) + 2 * (e ^ 3 + A * e + B) / (a - e) ^ 2)) =
      (2 * (b ^ 2 - (a ^ 3 + A * a + B)) + 2 * (s ^ 2 - (e ^ 3 + A * e + B))) / (a - e) ^ 2 := by
    field_simp
    ring
  rw [hb, hs, sub_self, sub_self] at key
  simpa [sub_eq_zero] using key

private lemma paired_translation_y_sum {L : Type} [Field L] (A B a b e s : L) (hb : b ^ 2 = a ^ 3 + A * a + B)
    (hs : s ^ 2 = e ^ 3 + A * e + B) (hae : a - e ≠ 0) :
    -((b - s) / (a - e) * ((((b - s) / (a - e)) ^ 2 - a - e) - a) + b) +
        -((b - -s) / (a - e) * ((((b - -s) / (a - e)) ^ 2 - a - e) - a) + b) =
      2 * b * (-(3 * e ^ 2 + A) / (a - e) ^ 2 - 4 * (e ^ 3 + A * e + B) / (a - e) ^ 3) := by
  have key : -((b - s) / (a - e) * ((((b - s) / (a - e)) ^ 2 - a - e) - a) + b) +
        -((b - -s) / (a - e) * ((((b - -s) / (a - e)) ^ 2 - a - e) - a) + b) -
      2 * b * (-(3 * e ^ 2 + A) / (a - e) ^ 2 - 4 * (e ^ 3 + A * e + B) / (a - e) ^ 3) =
      (-2 * b * (b ^ 2 - (a ^ 3 + A * a + B)) - 6 * b * (s ^ 2 - (e ^ 3 + A * e + B))) /
        (a - e) ^ 3 := by
    field_simp
    ring
  rw [hb, hs, sub_self, sub_self] at key
  simpa [sub_eq_zero] using key

private noncomputable def eval_nested_mv_polynomial {F L : Type} [Field F] [Field L] [Algebra F L] (a : L)
    (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) : RatFunc F →ₐ[F] L :=
  RatFunc.liftAlgHom (aeval a) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    ((injective_iff_map_eq_zero (aeval (R := F) a)).mpr fun q hq => by
      by_contra h
      exact ha q h hq))

private lemma eval_nested_algebra_map {F L : Type} [Field F] [Field L] [Algebra F L] (a : L)
    (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) (q : F[X]) :
    eval_nested_mv_polynomial a ha (algebraMap F[X] (RatFunc F) q) = aeval a q := by
  rw [eval_nested_mv_polynomial]
  have h := RatFunc.liftAlgHom_apply_div (φ := aeval a) (hφ :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      ((injective_iff_map_eq_zero (aeval (R := F) a)).mpr fun q hq => by
        by_contra h
        exact ha q h hq)) q 1
  simpa using h

private lemma eval_rat_func_x {F L : Type} [Field F] [Field L] [Algebra F L] (a : L)
    (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) : eval_nested_mv_polynomial a ha RatFunc.X = a := by
  rw [← RatFunc.algebraMap_X, eval_nested_algebra_map, aeval_X]

private lemma eval_rat_func_const {F L : Type} [Field F] [Field L] [Algebra F L] (a : L)
    (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) (c : F) :
    eval_nested_mv_polynomial a ha (RatFunc.C c) = algebraMap F L c := by
  rw [← RatFunc.algebraMap_C, eval_nested_algebra_map, aeval_C]

private lemma rat_func_eval_eq_num_div_denom {F L : Type} [Field F] [Field L] [Algebra F L] (a : L)
    (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) (r : RatFunc F) :
    eval_nested_mv_polynomial a ha r = aeval a r.num / aeval a r.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, eval_nested_algebra_map, eval_nested_algebra_map]

private lemma point_add_x_coordinate {L : Type} [Field L] {V : WeierstrassCurve L} (h1 : V.a₁ = 0)
    (h2 : V.a₂ = 0) (h3 : V.a₃ = 0) {a b e s : L} (ha : V.toAffine.Nonsingular a b)
    (he : V.toAffine.Nonsingular e s) (hae : a ≠ e) :
    point_x (Affine.Point.some a b ha + Affine.Point.some e s he) =
        ((b - s) / (a - e)) ^ 2 - a - e ∧
      point_ordinate (Affine.Point.some a b ha + Affine.Point.some e s he) =
        -((b - s) / (a - e) * ((((b - s) / (a - e)) ^ 2 - a - e) - a) + b) := by
  rw [Affine.Point.add_of_X_ne hae]
  simp only [point_x, point_ordinate, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY,
    Affine.slope_of_X_ne hae, h1, h2, h3]
  constructor <;> ring

private lemma infinite_place_log_sum {G M : Type} [AddCommGroup G] [AddCommGroup M] (g : G → M) (R S : G)
    (p : ℕ) (hp : p • S = 0) (j : ℕ) :
    ∑ k ∈ Finset.range p, g (R + (j + k) • S) = ∑ k ∈ Finset.range p, g (R + k • S) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    have hper : g (R + (j + p) • S) = g (R + (j + 0) • S) := by
      rw [add_nsmul, hp, add_zero, add_zero]
    have h1 := Finset.sum_range_succ (fun k => g (R + (j + k) • S)) p
    have h2 := Finset.sum_range_succ' (fun k => g (R + (j + k) • S)) p
    rw [hper] at h1
    have h3 : ∑ k ∈ Finset.range p, g (R + (j + 1 + k) • S) =
        ∑ k ∈ Finset.range p, g (R + (j + (k + 1)) • S) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_assoc, add_comm 1 k]
    rw [h3]
    have h4 := h1.symm.trans h2
    simp only [add_zero] at h4
    exact (add_right_cancel h4).symm

private lemma sum_truncated_differences_eq {M : Type} [AddCommMonoid M] (g : ℕ → M) (p : ℕ) :
    ∑ k ∈ Finset.Ico 1 p, g (p - k) = ∑ k ∈ Finset.Ico 1 p, g k := by
  refine Finset.sum_nbij' (fun k => p - k) (fun k => p - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    rfl

private lemma torsion_multiple_is_affine {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ}
    {T : W.toAffine.Point} (hT : addOrderOf T = p) {k : ℕ} (hk : k ∈ Finset.Ico 1 p) :
    ∃ e s, ∃ h : W.toAffine.Nonsingular e s, k • T = Affine.Point.some e s h := by
  rw [Finset.mem_Ico] at hk
  have eva_108 : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  cases h_mem_1543 : k • T with
  | zero => exact absurd h_mem_1543 eva_108
  | some e s h => exact ⟨e, s, h, rfl⟩

private lemma short_coefficients_base_change {F : Type} [Field F] {W : WeierstrassCurve F} (L : Type) [Field L]
    [Algebra F L] (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    (W.baseChange L).a₁ = 0 ∧ (W.baseChange L).a₂ = 0 ∧ (W.baseChange L).a₃ = 0 ∧
      (W.baseChange L).a₄ = algebraMap F L W.a₄ ∧ (W.baseChange L).a₆ = algebraMap F L W.a₆ := by
  simp [WeierstrassCurve.baseChange, h₁, h₂, h₃]

private lemma short_equation_of_nonsingular {L : Type} [Field L] {V : WeierstrassCurve L} (h₁ : V.a₁ = 0)
    (h₂ : V.a₂ = 0) (h₃ : V.a₃ = 0) {a b : L} (h : V.toAffine.Nonsingular a b) :
    b ^ 2 = a ^ 3 + V.a₄ * a + V.a₆ := by
  have h' := (Affine.equation_iff a b).mp h.1
  rw [h₁, h₂, h₃] at h'
  linear_combination h'

private lemma torsion_translation_coordinates {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange F).toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hT : addOrderOf T = p) {L : Type} [Field L] [Algebra F L] {a b : L}
    (hR : (W.baseChange L).toAffine.Nonsingular a b) (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0)
    (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
    point_x (Affine.Point.some a b hR + k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) +
        point_x (Affine.Point.some a b hR +
          (p - k) • Affine.Point.map (W' := W) (Algebra.ofId F L) T) =
      2 * algebraMap F L ((k • T).xRep 0) + 2 * eval_nested_mv_polynomial a ha
        (RatFunc.C (3 * (k • T).xRep 0 ^ 2 + W.a₄) / (RatFunc.X - RatFunc.C ((k • T).xRep 0)) +
          2 * RatFunc.C ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆) /
            (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 2) ∧
    point_ordinate (Affine.Point.some a b hR + k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) +
        point_ordinate (Affine.Point.some a b hR +
          (p - k) • Affine.Point.map (W' := W) (Algebra.ofId F L) T) =
      2 * b * eval_nested_mv_polynomial a ha
        (-RatFunc.C (3 * (k • T).xRep 0 ^ 2 + W.a₄) /
            (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 2 -
          4 * RatFunc.C ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆) /
            (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 3) := by
  obtain ⟨coefficient_norm_4, hL2, period_coordinates_2, exponential_coordinates, matrix_polynomial_data_1⟩ := short_coefficients_base_change (W := W) L h₁ h₂ h₃
  obtain ⟨e, s, h, hk'⟩ := torsion_multiple_is_affine hT hk
  have hxk : (k • T).xRep 0 = e := by rw [hk']; simp [Affine.Point.xRep]
  have h_loc_18958 : k • Affine.Point.map (W' := W) (Algebra.ofId F L) T =
      Affine.Point.map (W' := W) (Algebra.ofId F L) (Affine.Point.some e s h) := by
    rw [← map_nsmul, hk']
  rw [Affine.Point.map_some] at h_loc_18958
  have hpT : p • Affine.Point.map (W' := W) (Algebra.ofId F L) T = 0 := by
    rw [← map_nsmul, ← hT, addOrderOf_nsmul_eq_zero, map_zero]
  have hkp : k ≤ p := by rw [Finset.mem_Ico] at hk; omega
  have hneg : (p - k) • Affine.Point.map (W' := W) (Algebra.ofId F L) T =
      -(k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) := by
    rw [sub_nsmul _ hkp, hpT, zero_add]
  rw [hneg, h_loc_18958, Affine.Point.neg_some]
  have hae : a ≠ Algebra.ofId F L e := by
    intro hae
    apply ha (X - C e) (X_sub_C_ne_zero e)
    simp [hae]
  obtain ⟨dimension_eq, dimension_eq_1, polynomial_data_16, submodule_norm_bounds, h_le_656⟩ := short_coefficients_base_change (W := W) F h₁ h₂ h₃
  have hs : s ^ 2 = e ^ 3 + W.a₄ * e + W.a₆ := by
    have := short_equation_of_nonsingular dimension_eq dimension_eq_1 polynomial_data_16 h
    rw [submodule_norm_bounds, h_le_656] at this
    simpa using this
  have hsL : (Algebra.ofId F L s) ^ 2 =
      (Algebra.ofId F L e) ^ 3 + algebraMap F L W.a₄ * Algebra.ofId F L e +
        algebraMap F L W.a₆ := by
    simp only [Algebra.ofId_apply]
    rw [← map_pow, hs]
    simp
  have hb := short_equation_of_nonsingular coefficient_norm_4 hL2 period_coordinates_2 hR
  rw [exponential_coordinates, matrix_polynomial_data_1] at hb
  have h_loc_1162 : a - Algebra.ofId F L e ≠ 0 := sub_ne_zero.mpr hae
  rw [(point_add_x_coordinate coefficient_norm_4 hL2 period_coordinates_2 hR _ hae).1, (point_add_x_coordinate coefficient_norm_4 hL2 period_coordinates_2 hR _ hae).1,
    (point_add_x_coordinate coefficient_norm_4 hL2 period_coordinates_2 hR _ hae).2, (point_add_x_coordinate coefficient_norm_4 hL2 period_coordinates_2 hR _ hae).2, hxk]
  have h_loc_16362 : (W.baseChange L).toAffine.negY (Algebra.ofId F L e) (Algebra.ofId F L s) =
      -Algebra.ofId F L s := by
    simp [Affine.negY, h₁, h₃]
  rw [h_loc_16362]
  have base_bound_of_witness := paired_translation_x_sum _ _ a b _ _ hb hsL h_loc_1162
  have filtered_coefficient_height_estimate := paired_translation_y_sum _ _ a b _ _ hb hsL h_loc_1162
  simp only [map_add, map_sub, map_mul, map_div₀, map_neg, map_pow, map_ofNat, eval_rat_func_const,
    eval_rat_func_x]
  simp only [Algebra.ofId_apply] at base_bound_of_witness filtered_coefficient_height_estimate ⊢
  constructor
  · linear_combination base_bound_of_witness
  · linear_combination filtered_coefficient_height_estimate

private lemma torsion_translation_sum {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange F).toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hT : addOrderOf T = p) (hp : 0 < p) {L : Type} [Field L] [Algebra F L] {a b : L}
    (hR : (W.baseChange L).toAffine.Nonsingular a b) (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) :
    eval_nested_mv_polynomial a ha (weierstrass_rational_function W.a₄ W.a₆ p (fun k => (k • T).xRep 0)) =
        ∑ k ∈ Finset.range p,
            point_x (Affine.Point.some a b hR +
              k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) -
          ∑ k ∈ Finset.Ico 1 p, algebraMap F L ((k • T).xRep 0) ∧
      b * eval_nested_mv_polynomial a ha (weierstrass_transform (weierstrass_rational_function W.a₄ W.a₆ p (fun k => (k • T).xRep 0))) =
        ∑ k ∈ Finset.range p,
          point_ordinate (Affine.Point.some a b hR +
            k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) := by
  have hlo_146 : (2 : L) ≠ 0 := by
    have h := (_root_.map_ne_zero (algebraMap F L)).mpr (two_ne_zero : (2 : F) ≠ 0)
    rwa [map_ofNat] at h
  have h_loc_7251 := torsion_translation_coordinates W p T h₁ h₂ h₃ hT hR ha
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp, Finset.sum_eq_sum_Ico_succ_bot hp]
  simp only [zero_smul, add_zero, zero_add]
  constructor
  · have hsum : ∑ k ∈ Finset.Ico 1 p,
        point_x (Affine.Point.some a b hR + k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) =
        ∑ k ∈ Finset.Ico 1 p, (algebraMap F L ((k • T).xRep 0) + eval_nested_mv_polynomial a ha
          (RatFunc.C (3 * (k • T).xRep 0 ^ 2 + W.a₄) / (RatFunc.X - RatFunc.C ((k • T).xRep 0)) +
            2 * RatFunc.C ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆) /
              (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 2)) := by
      have e1 := sum_truncated_differences_eq (fun k => point_x (Affine.Point.some a b hR +
        k • Affine.Point.map (W' := W) (Algebra.ofId F L) T)) p
      have e2 := Finset.sum_congr rfl fun k hk => (h_loc_7251 k hk).1
      rw [Finset.sum_add_distrib, e1, ← two_mul] at e2
      apply mul_left_cancel₀ hlo_146
      rw [e2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsum, Finset.sum_add_distrib, weierstrass_rational_function, map_add, map_sum, eval_rat_func_x]
    simp only [point_x]
    ring
  · have hsum : ∑ k ∈ Finset.Ico 1 p,
        point_ordinate (Affine.Point.some a b hR + k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) =
        ∑ k ∈ Finset.Ico 1 p, b * eval_nested_mv_polynomial a ha
          (-RatFunc.C (3 * (k • T).xRep 0 ^ 2 + W.a₄) /
              (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 2 -
            4 * RatFunc.C ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆) /
              (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 3) := by
      have e1 := sum_truncated_differences_eq (fun k => point_ordinate (Affine.Point.some a b hR +
        k • Affine.Point.map (W' := W) (Algebra.ofId F L) T)) p
      have e2 := Finset.sum_congr rfl fun k hk => (h_loc_7251 k hk).2
      rw [Finset.sum_add_distrib, e1, ← two_mul] at e2
      apply mul_left_cancel₀ hlo_146
      rw [e2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsum, ratfunc_pole_expansion, map_add, map_one, map_sum, mul_add, mul_one,
      Finset.mul_sum]
    simp only [point_ordinate]

private lemma torsion_point_base_change {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange F).toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hT : addOrderOf T = p) (hp : 0 < p) {L : Type} [Field L] [Algebra F L] {a b : L}
    (hR : (W.baseChange L).toAffine.Nonsingular a b) (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) :
    eval_nested_mv_polynomial a ha (sequence_rational_function W.a₄ W.a₆ p (fun k => (k • T).xRep 0)) =
      (∑ k ∈ Finset.range p,
          point_ordinate (Affine.Point.some a b hR +
            k • Affine.Point.map (W' := W) (Algebra.ofId F L) T)) ^ 2 -
        ((∑ k ∈ Finset.range p,
            point_x (Affine.Point.some a b hR +
              k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) -
          ∑ k ∈ Finset.Ico 1 p, algebraMap F L ((k • T).xRep 0)) ^ 3 +
          algebraMap F L (weierstrass_a_expression W.a₄ p (fun k => (k • T).xRep 0)) *
            (∑ k ∈ Finset.range p, point_x (Affine.Point.some a b hR +
              k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) -
              ∑ k ∈ Finset.Ico 1 p, algebraMap F L ((k • T).xRep 0)) +
          algebraMap F L (weierstrass_ab_expression W.a₄ W.a₆ p (fun k => (k • T).xRep 0))) := by
  obtain ⟨hI, hI'⟩ := torsion_translation_sum W p T h₁ h₂ h₃ hT hp hR ha
  obtain ⟨coefficient_norm_4, hL2, period_coordinates_2, exponential_coordinates, matrix_polynomial_data_1⟩ := short_coefficients_base_change (W := W) L h₁ h₂ h₃
  have hb := short_equation_of_nonsingular coefficient_norm_4 hL2 period_coordinates_2 hR
  rw [exponential_coordinates, matrix_polynomial_data_1] at hb
  simp only [sequence_rational_function, weierstrass_rational_function_2, map_sub, map_add, map_mul, map_pow, eval_rat_func_x, eval_rat_func_const]
  rw [hI]
  linear_combination
    (-(eval_nested_mv_polynomial a ha (weierstrass_transform (weierstrass_rational_function W.a₄ W.a₆ p (fun k => (k • T).xRep 0)))) ^ 2) * hb +
    (b * eval_nested_mv_polynomial a ha (weierstrass_transform (weierstrass_rational_function W.a₄ W.a₆ p (fun k => (k • T).xRep 0))) +
      ∑ k ∈ Finset.range p, point_ordinate (Affine.Point.some a b hR +
        k • Affine.Point.map (W' := W) (Algebra.ofId F L) T)) * hI'

private lemma affine_point_eq_of_equal_coordinates {L : Type} [Field L] {V : WeierstrassCurve L} {x₁ x₂ y : L}
    (h : V.toAffine.Nonsingular x₁ y) (hx : x₁ = x₂) :
    ∃ h' : V.toAffine.Nonsingular x₂ y, Affine.Point.some x₁ y h = Affine.Point.some x₂ y h' := by
  subst hx
  exact ⟨h, rfl⟩

private lemma affine_torsion_translate_identity {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange F).toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hT : addOrderOf T = p) (j : ℕ) (hj : j ∈ Finset.Ico 1 p) (e s : F)
    (h : (W.baseChange F).toAffine.Nonsingular e s) (hQ : j • T = .some e s h)
    (L : Type) [Field L] [Algebra F L] (x y : L)
    (hxy : y ^ 2 = x ^ 3 + algebraMap F L W.a₄ * x + algebraMap F L W.a₆)
    (hx : ∀ q : F[X], q ≠ 0 → aeval x q ≠ 0)
    (hz : ∀ q : F[X], q ≠ 0 →
      aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) q ≠ 0) :
    aeval x (sequence_rational_function W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).num *
        aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e)
          (sequence_rational_function W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).denom =
      aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e)
          (sequence_rational_function W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).num *
        aeval x (sequence_rational_function W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).denom := by
  have hp : 0 < p := by rw [Finset.mem_Ico] at hj; omega
  have h_le_639 : j ≤ p := by rw [Finset.mem_Ico] at hj; omega
  obtain ⟨coefficient_norm_4, hL2, period_coordinates_2, exponential_coordinates, matrix_polynomial_data_1⟩ := short_coefficients_base_change (W := W) L h₁ h₂ h₃
  have hP : (W.baseChange L).toAffine.Nonsingular x y := by
    rw [Affine.nonsingular_iff, Affine.equation_iff, coefficient_norm_4, hL2, period_coordinates_2, exponential_coordinates, matrix_polynomial_data_1]
    refine ⟨by linear_combination hxy, Or.inl ?_⟩
    intro h0
    have hq : (3 * X ^ 2 + C W.a₄ : F[X]) ≠ 0 := by
      intro hq
      have h2 := congrArg (fun q : F[X] => q.coeff 2) hq
      simp at h2
    apply hx _ hq
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_ofNat]
    linear_combination -h0
  have hpT : p • Affine.Point.map (W' := W) (Algebra.ofId F L) T = 0 := by
    rw [← map_nsmul, ← hT, addOrderOf_nsmul_eq_zero, map_zero]
  have h_loc_18701 : j • Affine.Point.map (W' := W) (Algebra.ofId F L) T =
      Affine.Point.map (W' := W) (Algebra.ofId F L) (Affine.Point.some e s h) := by
    rw [← map_nsmul, hQ]
  rw [Affine.Point.map_some] at h_loc_18701
  have hae : x ≠ Algebra.ofId F L e := by
    intro hae
    apply hx (X - C e) (X_sub_C_ne_zero e)
    simp [hae]
  have hPQ : ∃ y', ∃ h' : (W.baseChange L).toAffine.Nonsingular
      (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) y',
      Affine.Point.some x y hP + (p - j) • Affine.Point.map (W' := W) (Algebra.ofId F L) T =
        Affine.Point.some _ y' h' := by
    rw [sub_nsmul _ h_le_639, hpT, zero_add, h_loc_18701, Affine.Point.neg_some, Affine.Point.add_of_X_ne hae]
    refine ⟨_, affine_point_eq_of_equal_coordinates _ ?_⟩
    rw [Affine.slope_of_X_ne hae]
    simp [Affine.addX, Affine.negY, h₁, h₂, h₃]
  obtain ⟨y', h', hP'⟩ := hPQ
  have decode_assignment := torsion_point_base_change W p T h₁ h₂ h₃ hT hp hP hx
  have E2 := torsion_point_base_change W p T h₁ h₂ h₃ hT hp h' hz
  have hshift : ∀ g : (W.baseChange L).toAffine.Point → L,
      ∑ k ∈ Finset.range p, g (Affine.Point.some _ y' h' +
          k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) =
        ∑ k ∈ Finset.range p, g (Affine.Point.some x y hP +
          k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) := by
    intro g
    rw [← hP']
    simp_rw [add_assoc, ← add_nsmul]
    exact infinite_place_log_sum g _ _ p hpT (p - j)
  rw [hshift point_x, hshift point_ordinate, ← decode_assignment, rat_func_eval_eq_num_div_denom, rat_func_eval_eq_num_div_denom] at E2
  rw [div_eq_div_iff (hz _ (RatFunc.denom_ne_zero _)) (hx _ (RatFunc.denom_ne_zero _))] at E2
  linear_combination -E2

theorem torsion_multiple_coordinates {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ)
    (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hT : addOrderOf T = p) (j : ℕ) (hj : j ∈ Finset.Ico 1 p)
    (e s : F) (h : W.toAffine.Nonsingular e s) (hQ : j • T = .some e s h) :
    let N := (sequence_rational_function W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).num
    let M := (sequence_rational_function W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).denom
    ∀ (L : Type) [Field L] [Algebra F L] (x y : L),
        y ^ 2 = x ^ 3 + algebraMap F L W.a₄ * x + algebraMap F L W.a₆ →
        (∀ q : F[X], q ≠ 0 → aeval x q ≠ 0) →
        (∀ q : F[X], q ≠ 0 →
          aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) q ≠
            0) →
        aeval x N * aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x -
            algebraMap F L e) M =
          aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) N *
            aeval x M := by
  intro N M L _ _ x y hxy hx hz
  exact affine_torsion_translate_identity W p T h₁ h₂ h₃ hT j hj e s h hQ L x y hxy hx hz

end Corollaries_1
