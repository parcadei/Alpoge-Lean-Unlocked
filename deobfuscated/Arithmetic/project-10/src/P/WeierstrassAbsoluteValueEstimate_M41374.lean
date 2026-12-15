module

public import P.WeierstrassValue_M10332

public section

namespace Corollaries_1

open WeierstrassCurve Affine

private def weierstrass_real_condition (s t u a b : ℝ) : Prop :=
  (∀ r : ℝ, 0 < r → 0 < u → s = r ^ 2 * u → t ≤ r * u → a = r ∧ b = r) ∧
  (∀ r : ℝ, 0 < r → 0 < u → s ≤ r ^ 2 * u → t ≤ r * u → a ≤ r ∧ b ≤ r) ∧
  (0 < u → s * u < t ^ 2 → ({a, b} : Multiset ℝ) = {t / u, s / t}) ∧
  (u = 0 → 0 < t → ({a, b} : Multiset ℝ) = {1, s / t}) ∧
  (0 < s → t ≤ s → u ≤ s → 1 ≤ a ∧ 1 ≤ b)

private lemma weierstrass_real_condition.swap {s t u a b : ℝ} (h : weierstrass_real_condition s t u a b) : weierstrass_real_condition s t u b a := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨fun r hr hu hs ht ↦ (h₁ r hr hu hs ht).symm, fun r hr hu hs ht ↦ (h₂ r hr hu hs ht).symm,
    fun hu h ↦ ?_, fun hu ht ↦ ?_, fun hs ht hu ↦ (h₅ hs ht hu).symm⟩
  · rw [Multiset.pair_comm, h₃ hu h]
  · rw [Multiset.pair_comm, h₄ hu ht]

private lemma factors_le_of_product_and_max_bound {a b w r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hab : a * b ≤ r ^ 2)
    (hw : w ≤ r) (eva_108 : a ≠ b → w = max a b) : a ≤ r ∧ b ≤ r := by
  rcases eq_or_ne a b with rfl | h
  · have : a ≤ r := by nlinarith
    exact ⟨this, this⟩
  · exact max_le_iff.mp (eva_108 h ▸ hw)

private lemma coordinate_bound_of_ultrametric {s t u a b w : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw₀ : 0 ≤ w) (hw : w ≤ max a b) (eva_108 : a ≠ b → w = max a b) (hs : s = u * (a * b))
    (ht : t = u * w) : weierstrass_real_condition s t u a b := by
  subst hs ht
  have hle : ∀ r : ℝ, 0 < r → u * (a * b) ≤ r ^ 2 * u → u * w ≤ r * u → a ≤ r ∧ b ≤ r :=
    fun r hr hs ht ↦ factors_le_of_product_and_max_bound ha hr (by nlinarith) (by nlinarith) eva_108
  refine ⟨fun r hr _ hs ht ↦ ?_, fun r hr _ hs ht ↦ hle r hr hs ht, fun _ h ↦ ?_,
    fun h ↦ absurd h hu.ne', fun hs ht hu' ↦ ?_⟩
  · obtain ⟨ball_subset_of_local_bounds, h_loc_19016⟩ := hle r hr hs.le ht
    have hab : a * b = r ^ 2 := by nlinarith
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_right ball_subset_of_local_bounds hb, mul_le_mul_of_nonneg_left h_loc_19016 ha]
  · have hlt : a * b < w ^ 2 := by
      refine lt_of_mul_lt_mul_left (a := u ^ 2) ?_ (sq_nonneg u)
      linarith [show u * (a * b) * u = u ^ 2 * (a * b) by ring,
        show (u * w) ^ 2 = u ^ 2 * w ^ 2 by ring]
    have hab : a ≠ b := by
      rintro rfl
      rw [max_self] at hw
      nlinarith
    have hw' := eva_108 hab
    have hw0 : w ≠ 0 := by rintro rfl; nlinarith [mul_nonneg ha hb]
    rw [mul_div_cancel_left₀ _ hu.ne', mul_div_mul_left _ _ hu.ne']
    rcases le_total a b with h | h
    · rw [max_eq_right h] at hw'
      subst hw'
      rw [mul_div_cancel_right₀ _ hw0, Multiset.pair_comm]
    · rw [max_eq_left h] at hw'
      subst hw'
      rw [mul_div_cancel_left₀ _ hw0]
  · have h₁ : 1 ≤ a * b := by nlinarith
    have h₂ : w ≤ a * b := by nlinarith
    rcases eq_or_ne a b with rfl | h
    · have : 1 ≤ a := by nlinarith
      exact ⟨this, this⟩
    · have := eva_108 h
      have := le_max_left a b
      have := le_max_right a b
      constructor <;> nlinarith

private lemma abs_ratio_condition_of_mul {s t b : ℝ} (ht : 0 < t) (hs : s = t * b) :
    weierstrass_real_condition s t 0 1 b := by
  subst hs
  refine ⟨fun _ _ h ↦ absurd h (lt_irrefl 0), fun _ _ h ↦ absurd h (lt_irrefl 0),
    fun h ↦ absurd h (lt_irrefl 0), fun _ _ ↦ ?_, fun _ h _ ↦ ⟨le_rfl, ?_⟩⟩
  · rw [mul_div_cancel_left₀ _ ht.ne']
  · nlinarith

private lemma coordinate_bound_at_infinity (s : ℝ) : weierstrass_real_condition s 0 0 1 1 :=
  ⟨fun _ _ h ↦ absurd h (lt_irrefl 0), fun _ _ h ↦ absurd h (lt_irrefl 0),
    fun h ↦ absurd h (lt_irrefl 0), fun _ h ↦ absurd h (lt_irrefl 0), fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : WeierstrassCurve K}

private lemma projective_coordinate_valuation_bound (wed_100 : IsNonarchimedean v) {R R' : W.toAffine.Point}
    {c S T U : K} (hc : c ≠ 0) (h : c • R.sym2x R' = ![S, T, U]) :
    weierstrass_real_condition (v S) (v T) (v U) (v (R.xRep 0)) (v (R'.xRep 0)) := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  have hc' : 0 < v c := v.pos hc
  match R, R' with
  | 0, 0 =>
    simp only [Point.sym2x_zero_zero] at h₀ h₁ h₂
    simp at h₀ h₁ h₂
    simp [← h₁, ← h₂, coordinate_bound_at_infinity]
  | 0, .some x y hxy =>
    simp only [Point.sym2x_zero_some] at h₀ h₁ h₂
    simp at h₀ h₁ h₂
    simpa [← h₀, ← h₁, ← h₂] using abs_ratio_condition_of_mul hc' (map_mul v c x)
  | .some x y hxy, 0 =>
    simp only [Point.sym2x_some_zero] at h₀ h₁ h₂
    simp at h₀ h₁ h₂
    simpa [← h₀, ← h₁, ← h₂] using (abs_ratio_condition_of_mul hc' (map_mul v c x)).swap
  | .some x y hxy, .some x' y' hxy' =>
    simp only [Point.sym2x_some_some] at h₀ h₁ h₂
    simp at h₀ h₁ h₂
    simp only [← h₀, ← h₁, ← h₂, Point.xRep_some, Matrix.cons_val_zero, map_mul]
    refine coordinate_bound_of_ultrametric hc' (v.nonneg x) (v.nonneg x') (v.nonneg _) (wed_100 x x') (fun eva_108 ↦ ?_)
      rfl rfl
    exact wed_100.add_eq_max_of_ne (map_neg_eq_map v) eva_108

theorem weierstrass_absolute_value_estimate_2 : modular_lattice_condition := by
  intro K _ v W wed_100 P Q hP hQ s t u a b hs ht hu ha hb
  classical
  subst hs ht hu ha hb
  rcases P with _ | ⟨coordinate_field_variable, pri_110, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨xQ, yQ, hQ'⟩
  · exact (hQ rfl).elim
  obtain ⟨c, hc, h⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x (.some coordinate_field_variable pri_110 hP') (.some xQ yQ hQ')
  rw [Point.addSubMap_sym2x_some_some] at h
  have key := projective_coordinate_valuation_bound wed_100 hc h
  rw [map_pow] at key
  exact key

end Corollaries_1
