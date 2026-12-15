import P.PolynomialHeightBound_M83515
import P.PeriodSeriesRelation_M43759

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.FixedDegree_1.fixed_degree_place_criterion.MarkedSubalgebraFamily
open AbcStatement_1 (ht)

private theorem finite_place_rank_bound {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {infinite_place_bounds_1 : InfinitePlace F → ValuativeRankOneBounds ι}
    {κ₁ : FinitePlace F → ValuativeRankOneBounds ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : local_polynomial_height_conditions K D W x J u infinite_place_bounds_1 κ₁ S) (v : InfinitePlace F) (l : ι) :
    (0 ≤ (infinite_place_bounds_1 v).e l → v (x l) ≤ 1) ∧ ((infinite_place_bounds_1 v).e l < 0 → 1 ≤ v (x l)) := by
  obtain ⟨-, -, -, hu, hb⟩ := hK.2.1 v
  have h₂ := (hb l).2
  exact finite_place_bounds_of_exponent_sign v.1 (hx l) (hK.1 true).1 hu (δ := 1) le_rfl (hb l).1
    (by rw [Nat.cast_one]; exact h₂)

private theorem global_place_rank_bound {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {infinite_place_bounds_1 : InfinitePlace F → ValuativeRankOneBounds ι}
    {κ₁ : FinitePlace F → ValuativeRankOneBounds ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : local_polynomial_height_conditions K D W x J u infinite_place_bounds_1 κ₁ S) (w : FinitePlace F) (l : ι) :
    (0 ≤ (κ₁ w).e l → w (x l) ≤ 1) ∧ ((κ₁ w).e l < 0 → 1 ≤ w (x l)) := by
  obtain ⟨-, -, -, hu, hb, -⟩ := hK.2.2.1 w
  have h₂ := (hb l).2
  by_cases h2 : (κ₁ w).kind = 2
  · simp only [h2, ↓reduceIte] at h₂
    exact finite_place_bounds_of_exponent_sign w.1 (hx l) (hK.1 false).1 hu (δ := 1) le_rfl (hb l).1
      (by rw [Nat.cast_one]; exact h₂)
  · simp only [h2, ↓reduceIte, add_zero] at h₂
    exact finite_place_bounds_of_exponent_sign w.1 (hx l) (hK.1 false).1 hu (δ := 0) zero_le_one (hb l).1
      (by rw [Nat.cast_zero, add_zero]; exact h₂)

private theorem log_height_eq_finrank_mul_height {F : Type} [Field F] [NumberField F] (y : F) :
    Height.logHeight₁ y = finrank ℚ F * ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem number_field_finite_bound_1 : place_selection_height_lower_bound := by
  intro F ι φ _ _ _ _ K D W x J u infinite_place_bounds_1 κ₁ S sh a b l₁ e t hx hK ha hb
  have key := place_partition_product_estimate (hx l₁) (fun f => 0 ≤ (sh f).e l₁) e t a b
    (fun v => by simpa [ha v, not_le] using finite_place_rank_bound hx hK v l₁)
    (fun w => by simpa [hb w, not_le] using global_place_rank_bound hx hK w l₁)
  rw [key, log_height_eq_finrank_mul_height]
  exact le_of_eq (by ring)

end w_arith.FixedDegree_1
