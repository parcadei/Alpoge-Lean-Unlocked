import P.ModelLiftingPrinciples_M62208

section

namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.absolute_value_implication
open CountingFields_1 _root_.AbcStatement_1

theorem tower_succ_le (h x : ℕ) : tower_1 h x + 1 ≤ tower_1 h (x + 1) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    show 2 ^ tower_1 h x + 1 ≤ 2 ^ tower_1 h (x + 1)
    have h₁ : 1 ≤ 2 ^ tower_1 h x := Nat.one_le_two_pow
    have h₂ : 2 ^ (tower_1 h x + 1) ≤ 2 ^ tower_1 h (x + 1) := Nat.pow_le_pow_right two_pos ih
    rw [pow_succ] at h₂
    omega

theorem tower_monotone {h x y : ℕ} (hxy : x ≤ y) : tower_1 h x ≤ tower_1 h y := by
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right two_pos ih

theorem self_le_tower (h x : ℕ) : x ≤ tower_1 h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans (Nat.lt_two_pow_self).le

theorem tower_sq_le_succ (h x : ℕ) : tower_1 (h + 2) x ^ 2 ≤ tower_1 (h + 2) (x + 1) := by
  show (2 ^ tower_1 (h + 1) x) ^ 2 ≤ 2 ^ tower_1 (h + 1) (x + 1)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  show 2 ^ tower_1 h x * 2 ≤ 2 ^ tower_1 h (x + 1)
  rw [← pow_succ]
  exact Nat.pow_le_pow_right two_pos (tower_succ_le h x)

theorem finite_family_bound_le_tower (g : ℕ) : finite_family_bound_of_bounds (fun g => tower_1 6 (7 * (g + 4) ^ 4)) g ≤
    tower_1 6 ((g + 2) ^ 27) := by
  show tower_1 6 (7 * ((g + 1) ^ 3 + 4) ^ 4) ≤ tower_1 6 ((g + 2) ^ 27)
  refine tower_monotone ?_
  have hy : 2 ≤ g + 2 := Nat.le_add_left 2 g
  have h₁ : (g + 1) ^ 3 + 4 ≤ (g + 2) ^ 3 := by ring_nf; omega
  have h₂ : 8 ≤ (g + 2) ^ 3 := by simpa using Nat.pow_le_pow_left hy 3
  have h₃ : (g + 2) ^ 15 ≤ (g + 2) ^ 24 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 7 * ((g + 1) ^ 3 + 4) ^ 4 ≤ (g + 2) ^ 3 * ((g + 2) ^ 3) ^ 4 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h₁ 4)
    _ = (g + 2) ^ 15 := by ring
    _ ≤ (g + 2) ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem finite_family_le_tower (g : ℕ) :
    torsionBound_1 (finite_family_bound_of_bounds fun g => tower_1 6 (7 * (g + 4) ^ 4)) g ≤ tower_1 6 ((g + 2) ^ 27) := by
  show (g + 1) ^ (g + 3) * tower_1 6 (7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4) ≤ tower_1 6 ((g + 2) ^ 27)
  have hb : (g ^ 2 + 1) ^ 3 + 4 ≤ (g + 2) ^ 6 := by
    have h₁ : (g ^ 2 + 1) ^ 3 + 4 ≤ (g ^ 2 + 4) ^ 3 := by ring_nf; omega
    have h₂ : g ^ 2 + 4 ≤ (g + 2) ^ 2 := by ring_nf; omega
    calc (g ^ 2 + 1) ^ 3 + 4 ≤ ((g + 2) ^ 2) ^ 3 := h₁.trans (Nat.pow_le_pow_left h₂ 3)
      _ = (g + 2) ^ 6 := by ring
  have hx : 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 + 1 ≤ (g + 2) ^ 27 := by
    have hy : 2 ≤ g + 2 := Nat.le_add_left 2 g
    have h₂ : 8 ≤ (g + 2) ^ 3 := by simpa using Nat.pow_le_pow_left hy 3
    have h₃ : 1 ≤ (g + 2) ^ 24 := Nat.one_le_pow _ _ (by omega)
    calc 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 + 1 ≤ 7 * ((g + 2) ^ 6) ^ 4 + (g + 2) ^ 24 :=
          Nat.add_le_add (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hb 4)) h₃
      _ = 8 * (g + 2) ^ 24 := by ring
      _ ≤ (g + 2) ^ 3 * (g + 2) ^ 24 := Nat.mul_le_mul_right _ h₂
      _ = (g + 2) ^ 27 := by ring
  have ha : (g + 1) * (g + 3) ≤ 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 := by
    have h₁ : g ^ 2 + 1 ≤ (g ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h₂ : (g ^ 2 + 1) ^ 3 + 4 ≤ ((g ^ 2 + 1) ^ 3 + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
    nlinarith
  generalize 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 = x at hx ha
  have hp : (g + 1) ^ (g + 3) ≤ tower_1 6 x := by
    have h₁ : (g + 1) ^ (g + 3) ≤ 2 ^ ((g + 1) * (g + 3)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    have h₂ : 2 ^ ((g + 1) * (g + 3)) ≤ 2 ^ tower_1 5 x :=
      Nat.pow_le_pow_right two_pos (ha.trans (self_le_tower 5 x))
    exact h₁.trans h₂
  calc (g + 1) ^ (g + 3) * tower_1 6 x ≤ tower_1 6 x * tower_1 6 x := Nat.mul_le_mul_right _ hp
    _ = tower_1 (4 + 2) x ^ 2 := (sq _).symm
    _ ≤ tower_1 (4 + 2) (x + 1) := tower_sq_le_succ 4 x
    _ ≤ tower_1 6 ((g + 2) ^ 27) := tower_monotone hx

theorem all_counts_of_discriminant_bound {G G' : ℕ → ℕ} (hf : ∀ g, finite_family_bound_of_bounds G g ≤ G' g)
    (ht : ∀ g, torsionBound_1 (finite_family_bound_of_bounds G) g ≤ G' g) (core : uniform_bivariate_bound G) :
        CountingFieldsBounds_1.AllCountsWith_1 G' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := CountingFieldsBounds_1.four_term_bounds.independence_bounds_of_model_lifting_jump core
  exact ⟨fun g d hd m hm => CountingFieldsBounds_1.four_term_bounds.at_most_mono (h₁ g d hd m hm) subset_rfl
    (CountingFieldsBounds_1.product_rpow_bound (hf g) (Nat.cast_nonneg m) _), fun g d hd D hD =>
    CountingFieldsBounds_1.four_term_bounds.at_most_mono (h₂ g d hd D hD) subset_rfl (CountingFieldsBounds_1.product_rpow_bound (hf g)
        (Nat.cast_nonneg D) _), fun g d hd X
    hX => CountingFieldsBounds_1.four_term_bounds.at_most_mono (h₃ g d hd X hX) subset_rfl
        (CountingFieldsBounds_1.product_rpow_bound (hf g) (zero_le_one.trans hX) _),
        fun g d a hd ha X hX => CountingFieldsBounds_1.four_term_bounds.at_most_mono (h₄ g d a hd ha X hX) subset_rfl
            (CountingFieldsBounds_1.product_rpow_bound (hf g) (zero_le_one.trans hX) _),
    fun g l hl hg K _ _ hK => (h₅ g l hl hg K hK).trans
        (CountingFieldsBounds_1.product_rpow_bound (ht g) (abs_nonneg _) _)⟩

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.absolute_value_implication

namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100

theorem absolute_value_implication_holds : absolute_value_implication :=
  absolute_value_implication.all_counts_of_discriminant_bound absolute_value_implication.finite_family_bound_le_tower
      absolute_value_implication.finite_family_le_tower

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
