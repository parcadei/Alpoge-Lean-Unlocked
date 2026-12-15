import P.ParameterFamilyControl_M87680

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom
open Classical

namespace residue_bound_lower

theorem mul_103 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (x * y) = sum_109 x + sum_109 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

section
variable {F : Type} [Field F] {w : Valuation F Γ}

theorem ske_100 {t : F} (ht : Odd (sum_109 (w t))) (a b : F) :
    w (a ^ 2 + t * b ^ 2) = max (w a ^ 2) (w t * w b ^ 2) := by
  have exc_101 : w t ≠ 0 := by
    intro h; rw [h] at ht; simp [sum_109] at ht
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have ha' : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  have hb' : w b ≠ 0 := (Valuation.ne_zero_iff w).mpr hb
  rw [Valuation.map_add_of_distinct_val, map_pow, map_mul, map_pow]
  rw [map_pow, map_mul, map_pow]
  intro h
  have h2 := congrArg sum_109 h
  rw [pow_two, pow_two, mul_103 ha' ha', mul_103 exc_101 (mul_ne_zero hb' hb'), mul_103 hb' hb'] at h2
  obtain ⟨k, hk⟩ := ht
  omega

theorem local_number_field_estimate {x y x' y' : F} (h : w x ≤ w y) (h' : w x' ≤ w y') : w (x * x') ≤ w (y * y') := by
  rw [map_mul, map_mul]; exact mul_le_mul' h h'

theorem weight_add_degree_le {x y x' y' : F} (h : w x ≤ w y) (hx : x' = x) (hy : y = y') : w x' ≤ w y' := by
  subst hx hy; exact h

theorem valuation_le_of_sq_le {x y : F} (h : w (x ^ 2) ≤ w (y ^ 2)) : w x ≤ w y := by
  rw [map_pow, map_pow] at h
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h

theorem valuation_sq_mono {x y : F} (h : w x ≤ w y) : w (x ^ 2) ≤ w (y ^ 2) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h 2

theorem lev_100 {x y r : F} (hx : w x ≤ w r) (hy : w y ≤ w r) : w (x + y) ≤ w r :=
  Valuation.map_add_le w hx hy

def WeightedIrreducibilityBounds (w : Valuation F Γ) (r T : F) : Prop := w (T ^ 2) ≤ w (2 * r ^ 2)

theorem WeightedIrreducibilityBounds.add {r x y : F} (hx : WeightedIrreducibilityBounds w r x) (hy : WeightedIrreducibilityBounds w r y) : WeightedIrreducibilityBounds w r (x + y) := by
  unfold WeightedIrreducibilityBounds at *
  rw [map_pow] at *
  rcases le_total (w x) (w y) with h | h
  · exact (pow_le_pow_left' (Valuation.map_add_le w h le_rfl) 2).trans hy
  · exact (pow_le_pow_left' (Valuation.map_add_le w le_rfl h) 2).trans hx

theorem WeightedIrreducibilityBounds.exi_106 {r x : F} (hx : WeightedIrreducibilityBounds w r x) : WeightedIrreducibilityBounds w r (-x) := by
  unfold WeightedIrreducibilityBounds at *; rwa [neg_sq]

theorem WeightedIrreducibilityBounds.fg_adjoin_and_is_transcendence_basis {r x y : F} (hx : WeightedIrreducibilityBounds w r x) (hy : WeightedIrreducibilityBounds w r y) : WeightedIrreducibilityBounds w r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.exi_106

theorem WeightedIrreducibilityBounds.exists_bounded_local_ideal_expansion {r : F} : WeightedIrreducibilityBounds w r 0 := by
  unfold WeightedIrreducibilityBounds; simp

theorem WeightedIrreducibilityBounds.congr {r x y : F} (hx : WeightedIrreducibilityBounds w r x) (h : x = y) : WeightedIrreducibilityBounds w r y := h ▸ hx

end
end residue_bound_lower
namespace residue_bound_lower
section
variable {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)

structure CubicSplittingHeightData : Prop where
  two : (2 : F) ≠ 0
  small : w 2 < 1
  add : ∀ x y, w (δ (x + y) - δ x - δ y) ≤ w 2 * max (w x) (w y)
  mul : ∀ x y, w (δ (x * y) - x * δ y - y * δ x) ≤ w 2 * (w x * w y)
  prime : w (δ 2 - 2) ≤ w 2 * w 2

variable (t : F)

def X (g A B C : F) : F := (δ g - 2 * A * δ A - 2 * t * B * δ B - B ^ 2 * δ t) / 2 - C - δ C

def Q (g A B C : F) : F := A ^ 2 * t * B ^ 2 + X δ t g A B C ^ 2

def padic_operator_condition (r g A B C : F) : Prop :=
  g = A ^ 2 + t * B ^ 2 + 2 * C ∧ w (A ^ 2) ≤ w r ∧ w (t * B ^ 2) ≤ w r ∧ w C ≤ w r

variable {w δ t}

theorem CubicSplittingHeightData.effective_bound_of_prime_power_window (H : CubicSplittingHeightData w δ) : w 2 ≤ w 1 := by rw [map_one]; exact H.small.le

theorem CubicSplittingHeightData.etale_solution_of_coarsening (H : CubicSplittingHeightData w δ) {x y : F} (h : w x ≤ w y) : w (2 * x) ≤ w y := by
  rw [map_mul]; exact (mul_le_mul' H.effective_bound_of_prime_power_window h).trans (by rw [map_one, one_mul])

theorem CubicSplittingHeightData.mat_110 (H : CubicSplittingHeightData w δ) {x y : F} (h : w x ≤ w (2 * y)) : w (x / 2) ≤ w y := by
  have h2 : 0 < w 2 := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr H.two
  rw [Valuation.map_div, div_le_iff₀ h2]; rw [map_mul] at h; rwa [mul_comm]

theorem CubicSplittingHeightData.leibniz_defect_le_1 (H : CubicSplittingHeightData w δ) (x y : F) : w (δ (x * y) - x * δ y - y * δ x) ≤ w (2 * (x * y)) := by
  rw [map_mul, map_mul]; exact H.mul x y

theorem CubicSplittingHeightData.sq_derivation_error_le (H : CubicSplittingHeightData w δ) (x : F) : w (δ (x ^ 2) - 2 * x * δ x) ≤ w (2 * x ^ 2) := by
  have := H.leibniz_defect_le_1 x x
  rw [← pow_two] at this
  convert this using 2; ring

theorem CubicSplittingHeightData.lie_preservation_equations (H : CubicSplittingHeightData w δ) {x y r : F} (hx : w x ≤ w r) (hy : w y ≤ w r) :
    w (δ (x + y) - δ x - δ y) ≤ w (2 * r) := by
  rw [map_mul]; exact (H.add x y).trans (mul_le_mul' le_rfl (max_le hx hy))

theorem CubicSplittingHeightData.component_mul_projection_apply (H : CubicSplittingHeightData w δ) : w (δ 2 - 2) ≤ w (2 * 2) := by
  rw [map_mul]; exact H.prime

theorem CubicSplittingHeightData.cubic_coordinate_le (H : CubicSplittingHeightData w δ) {r g A B C : F} (hd : padic_operator_condition w t r g A B C) :
    w (X δ t g A B C) ≤ w r := by
  obtain ⟨rfl, hA, hB, hC⟩ := hd
  have h2C : w (2 * C) ≤ w r := H.etale_solution_of_coarsening hC
  have hAB : w (A ^ 2 + t * B ^ 2) ≤ w r := lev_100 hA hB
  have e : X δ t (A ^ 2 + t * B ^ 2 + 2 * C) A B C =
      (δ (A ^ 2 + t * B ^ 2 + 2 * C) - δ (A ^ 2 + t * B ^ 2) - δ (2 * C)) / 2 +
      (δ (A ^ 2 + t * B ^ 2) - δ (A ^ 2) - δ (t * B ^ 2)) / 2 +
      (δ (A ^ 2) - 2 * A * δ A) / 2 + (δ (t * B ^ 2) - t * δ (B ^ 2) - B ^ 2 * δ t) / 2 +
      t * (δ (B ^ 2) - 2 * B * δ B) / 2 + (δ (2 * C) - 2 * δ C - C * δ 2) / 2 +
      C * (δ 2 - 2) / 2 := by
    unfold X; field_simp [H.two]; ring
  rw [e]
  refine lev_100 (lev_100 (lev_100 (lev_100 (lev_100 (lev_100 ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact H.mat_110 (H.lie_preservation_equations hAB h2C)
  · exact H.mat_110 (H.lie_preservation_equations hA hB)
  · exact H.mat_110 ((H.sq_derivation_error_le A).trans (local_number_field_estimate le_rfl hA))
  · exact H.mat_110 ((H.leibniz_defect_le_1 t (B ^ 2)).trans (local_number_field_estimate le_rfl hB))
  · exact H.mat_110 ((local_number_field_estimate (le_refl (w t)) (H.sq_derivation_error_le B)).trans (weight_add_degree_le (local_number_field_estimate le_rfl hB) (by ring) rfl))
  · exact H.mat_110 ((H.leibniz_defect_le_1 2 C).trans (local_number_field_estimate le_rfl h2C))
  · exact H.mat_110 ((local_number_field_estimate (le_refl (w C)) H.component_mul_projection_apply).trans (weight_add_degree_le (local_number_field_estimate le_rfl h2C) (by ring) rfl))

end
end residue_bound_lower
namespace residue_bound_lower
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem CubicSplittingHeightData.weighted_bounds_two_mul (H : CubicSplittingHeightData w δ) {x r : F} (h : w (x ^ 2) ≤ w (r ^ 2)) : WeightedIrreducibilityBounds w r (2 * x) := by
  have := local_number_field_estimate (le_refl (w 2)) (H.etale_solution_of_coarsening h)
  unfold WeightedIrreducibilityBounds; exact weight_add_degree_le this (by ring) rfl

theorem weighted_bounds_of_square_le {x r : F} (h : w (x ^ 2) ≤ w (2 * r ^ 2)) : WeightedIrreducibilityBounds w r x := h

theorem CubicSplittingHeightData.leibniz_defect_bound (H : CubicSplittingHeightData w δ) {k x y r : F} (h : w ((k * x * y) ^ 2) ≤ w (r ^ 2)) :
    WeightedIrreducibilityBounds w r (k * (δ (x * y) - x * δ y - y * δ x)) := by
  have h1 := valuation_sq_mono (local_number_field_estimate (le_refl (w k)) (H.leibniz_defect_le_1 x y))
  have h2 := H.weighted_bounds_two_mul h
  unfold WeightedIrreducibilityBounds at *; exact h1.trans (weight_add_degree_le h2 (by ring) rfl)

theorem CubicSplittingHeightData.weighted_bounds_mul_derivation_error (H : CubicSplittingHeightData w δ) {k x y r : F} (h : w ((k * x * y) ^ 2) ≤ w (2 * r ^ 2)) :
    WeightedIrreducibilityBounds w r (k * (δ (x * y) - x * δ y - y * δ x) / 2) := by
  have h1 := local_number_field_estimate (le_refl (w k)) (H.leibniz_defect_le_1 x y)
  have h2 := valuation_sq_mono (H.mat_110 (weight_add_degree_le h1 rfl (show k * (2 * (x * y)) = 2 * (k * x * y) by ring)))
  unfold WeightedIrreducibilityBounds; exact h2.trans h

theorem CubicSplittingHeightData.weighted_bounds_square_error (H : CubicSplittingHeightData w δ) {k x r : F} (h : w ((k * x ^ 2) ^ 2) ≤ w (2 * r ^ 2)) :
    WeightedIrreducibilityBounds w r (k * (δ (x ^ 2) - 2 * x * δ x) / 2) := by
  have h1 := local_number_field_estimate (le_refl (w k)) (H.sq_derivation_error_le x)
  have h2 := valuation_sq_mono (H.mat_110 (weight_add_degree_le h1 rfl (show k * (2 * x ^ 2) = 2 * (k * x ^ 2) by ring)))
  unfold WeightedIrreducibilityBounds; exact h2.trans h

theorem CubicSplittingHeightData.weighted_bounds_delta_two (H : CubicSplittingHeightData w δ) {k r : F} (h : w (k ^ 2) ≤ w (r ^ 2)) :
    WeightedIrreducibilityBounds w r (k * (δ 2 - 2) / 2) := by
  have h1 := local_number_field_estimate (le_refl (w k)) H.component_mul_projection_apply
  have h2 := valuation_sq_mono (H.mat_110 (weight_add_degree_le h1 rfl (show k * (2 * 2) = 2 * (2 * k) by ring)))
  have h3 := H.weighted_bounds_two_mul h
  unfold WeightedIrreducibilityBounds at *; exact h2.trans h3

theorem exists_nonzero_sup_valuation (x y : F) : ∃ s, w x ≤ w s ∧ w y ≤ w s ∧ (s = x ∨ s = y) := by
  rcases le_total (w x) (w y) with h | h
  · exact ⟨y, h, le_rfl, Or.inr rfl⟩
  · exact ⟨x, le_rfl, h, Or.inl rfl⟩

theorem CubicSplittingHeightData.additivity_defect_bound (H : CubicSplittingHeightData w δ) {k x y r : F} (hx : w ((k * x) ^ 2) ≤ w (r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (r ^ 2)) : WeightedIrreducibilityBounds w r (k * (δ (x + y) - δ x - δ y)) := by
  obtain ⟨s, hxs, uniform_points_of_torsion_orbit_sum, hs⟩ := exists_nonzero_sup_valuation (w := w) x y
  have h1 := valuation_sq_mono (local_number_field_estimate (le_refl (w k)) (H.lie_preservation_equations hxs uniform_points_of_torsion_orbit_sum))
  have galois_compatibility_of_surjective_hom : w ((k * s) ^ 2) ≤ w (r ^ 2) := by rcases hs with rfl | rfl <;> assumption
  have h2 := H.weighted_bounds_two_mul galois_compatibility_of_surjective_hom
  unfold WeightedIrreducibilityBounds at *; exact h1.trans (weight_add_degree_le h2 (by ring) rfl)

theorem CubicSplittingHeightData.weighted_bounds_add_error_1 (H : CubicSplittingHeightData w δ) {k x y r : F} (hx : w ((k * x) ^ 2) ≤ w (2 * r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (2 * r ^ 2)) : WeightedIrreducibilityBounds w r (k * (δ (x + y) - δ x - δ y) / 2) := by
  obtain ⟨s, hxs, uniform_points_of_torsion_orbit_sum, hs⟩ := exists_nonzero_sup_valuation (w := w) x y
  have h1 := local_number_field_estimate (le_refl (w k)) (H.lie_preservation_equations hxs uniform_points_of_torsion_orbit_sum)
  have h2 := valuation_sq_mono (H.mat_110 (weight_add_degree_le h1 rfl (show k * (2 * s) = 2 * (k * s) by ring)))
  have galois_compatibility_of_surjective_hom : w ((k * s) ^ 2) ≤ w (2 * r ^ 2) := by rcases hs with rfl | rfl <;> assumption
  unfold WeightedIrreducibilityBounds; exact h2.trans galois_compatibility_of_surjective_hom

theorem WeightedIrreducibilityBounds.le (H : CubicSplittingHeightData w δ) {r x : F} (h : WeightedIrreducibilityBounds w r x) : w x ≤ w r :=
  valuation_le_of_sq_le (h.trans (H.etale_solution_of_coarsening le_rfl))

end
end residue_bound_lower
namespace residue_bound_lower
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem CubicSplittingHeightData.drop (H : CubicSplittingHeightData w δ) {x y : F} (h : w x ≤ w (2 * y)) : w x ≤ w y :=
  h.trans (H.etale_solution_of_coarsening le_rfl)

theorem CubicSplittingHeightData.differential_family_estimate (H : CubicSplittingHeightData w δ) (ht : Odd (sum_109 (w t))) {r A B α β D : F}
    (he : α ^ 2 + t * β ^ 2 = 2 * D - 2 * (A * α) - 2 * (t * B * β))
    (hA : w (A ^ 2) ≤ w r) (hB : w (t * B ^ 2) ≤ w r) (hD : w D ≤ w r) :
    w (α ^ 2) ≤ w (2 * r) ∧ w (t * β ^ 2) ≤ w (2 * r) := by
  have ho := ske_100 ht α β
  have hα : w (α ^ 2) ≤ w (α ^ 2 + t * β ^ 2) := by rw [ho, map_pow]; exact le_max_left _ _
  have hβ : w (t * β ^ 2) ≤ w (α ^ 2 + t * β ^ 2) := by
    rw [ho, map_mul, map_pow]; exact le_max_right _ _
  suffices hS : w (α ^ 2 + t * β ^ 2) ≤ w (2 * r) from ⟨hα.trans hS, hβ.trans hS⟩
  have key : ∀ u, w (u ^ 2) ≤ w (r * (α ^ 2 + t * β ^ 2)) →
      w (α ^ 2 + t * β ^ 2) ≤ w (2 * u) → w (α ^ 2 + t * β ^ 2) ≤ w (2 * r) := by
    intro u hu h
    by_cases h0 : w (α ^ 2 + t * β ^ 2) = 0
    · rw [h0]; exact zero_le
    have h1 := (local_number_field_estimate h h).trans (weight_add_degree_le (local_number_field_estimate (le_refl (w (2 * 2))) hu) (by ring)
      (show (2 : F) * 2 * (r * (α ^ 2 + t * β ^ 2)) = 2 * 2 * r * (α ^ 2 + t * β ^ 2) by ring))
    have h_loc_21736 : w (α ^ 2 + t * β ^ 2) * w (α ^ 2 + t * β ^ 2) ≤
        w (2 * 2 * r) * w (α ^ 2 + t * β ^ 2) := by
      rw [← map_mul, ← map_mul]; exact h1
    exact (le_of_mul_le_mul_right h_loc_21736 (zero_lt_iff.mpr h0)).trans
      (weight_add_degree_le (H.etale_solution_of_coarsening (le_refl (w (2 * r)))) (by ring) rfl)
  have hle : w (α ^ 2 + t * β ^ 2) ≤
      max (max (w (2 * D)) (w (2 * (A * α)))) (w (2 * (t * B * β))) := by
    rw [he]; exact (Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl)
  rcases le_max_iff.mp hle with h | h
  · rcases le_max_iff.mp h with h' | h'
    · exact h'.trans (local_number_field_estimate le_rfl hD)
    · exact key (A * α) (weight_add_degree_le (local_number_field_estimate hA hα) (by ring) rfl) h'
  · exact key (t * B * β) (weight_add_degree_le (local_number_field_estimate hB hβ) (by ring) rfl) h

theorem CubicSplittingHeightData.lift_unique_of_jacobian [CharZero F] (H : CubicSplittingHeightData w δ) (ht : Odd (sum_109 (w t))) {r g A B C A' B' C' : F}
    (h1 : padic_operator_condition w t r g A B C) (h2 : padic_operator_condition w t r g A' B' C') :
    w (Q δ t g A' B' C' - Q δ t g A B C) ≤ w (2 * r ^ 2) := by
  obtain ⟨hg1, hA, hB, hC⟩ := h1
  have exists_normalized_moment_derivative : padic_operator_condition w t r g A B C := ⟨hg1, hA, hB, hC⟩
  obtain ⟨hg2, hA', hB', hC'⟩ := h2
  obtain ⟨α, rfl⟩ : ∃ α, A' = A + α := ⟨A' - A, by ring⟩
  obtain ⟨β, rfl⟩ : ∃ β, B' = B + β := ⟨B' - B, by ring⟩
  obtain ⟨D, rfl⟩ : ∃ D, C = C' + D := ⟨C - C', by ring⟩
  have hD : w D ≤ w r := by
    have e : D = (C' + D) - C' := by ring
    rw [e]; exact Valuation.map_sub_le w hC hC'
  have he : α ^ 2 + t * β ^ 2 = 2 * D - 2 * (A * α) - 2 * (t * B * β) := by
    linear_combination hg1 - hg2
  obtain ⟨hα, hβ⟩ := H.differential_family_estimate ht he hA hB hD
  have h_le_2083 : w ((A * α) ^ 2) ≤ w (r ^ 2) := H.drop (weight_add_degree_le (local_number_field_estimate hA hα) (by ring) (by ring))
  have h_le_1006 : w ((t * B * β) ^ 2) ≤ w (r ^ 2) := H.drop (weight_add_degree_le (local_number_field_estimate hB hβ) (by ring) (by ring))
  have hα2 : w ((α ^ 2) ^ 2) ≤ w (2 * r ^ 2) :=
    H.drop (weight_add_degree_le (valuation_sq_mono hα) rfl (by ring))
  have h_loc_2926 : w ((t * β ^ 2) ^ 2) ≤ w (2 * r ^ 2) :=
    H.drop (weight_add_degree_le (valuation_sq_mono hβ) rfl (by ring))
  have hU : WeightedIrreducibilityBounds w r (2 * (A * α) + α ^ 2) := (H.weighted_bounds_two_mul h_le_2083).add hα2
  have hW : WeightedIrreducibilityBounds w r (t * (2 * (B * β) + β ^ 2)) :=
    ((H.weighted_bounds_two_mul h_le_1006).add h_loc_2926).congr (by ring)
  have dedekind_valuation : w (2 * (A * α) + α ^ 2) ≤ w (2 * r) := lev_100 (local_number_field_estimate le_rfl (valuation_le_of_sq_le h_le_2083)) hα
  have polynomial_condition_6 : w (t * (2 * (B * β) + β ^ 2)) ≤ w (2 * r) :=
    weight_add_degree_le (lev_100 (local_number_field_estimate le_rfl (valuation_le_of_sq_le h_le_1006)) hβ) (by ring) rfl
  have hδ : δ (2 * D) = δ (2 * (A * α) + α ^ 2 + t * (2 * (B * β) + β ^ 2)) :=
    congrArg δ (by linear_combination -he)
  have hX : WeightedIrreducibilityBounds w r (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) := by
    have e : X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D) =
        A * α + t * B * β +
        -(A + α) * (δ (A + α) - δ A - δ α) +
        -(t * (B + β)) * (δ (B + β) - δ B - δ β) +
        1 * (δ (C' + D) - δ C' - δ D) +
        -1 * (δ (2 * D) - 2 * δ D - D * δ 2) / 2 +
        -D * (δ 2 - 2) / 2 +
        1 * (δ (2 * (A * α) + α ^ 2 + t * (2 * (B * β) + β ^ 2)) - δ (2 * (A * α) + α ^ 2) -
          δ (t * (2 * (B * β) + β ^ 2))) / 2 +
        1 * (δ (A * α) - A * δ α - α * δ A) +
        A * α * (δ 2 - 2) / 2 +
        1 * (δ (2 * (A * α)) - 2 * δ (A * α) - A * α * δ 2) / 2 +
        1 * (δ (2 * (A * α) + α ^ 2) - δ (2 * (A * α)) - δ (α ^ 2)) / 2 +
        1 * (δ (α ^ 2) - 2 * α * δ α) / 2 +
        1 * (δ (t * (2 * (B * β) + β ^ 2)) - t * δ (2 * (B * β) + β ^ 2) -
          (2 * (B * β) + β ^ 2) * δ t) / 2 +
        t * (δ (B * β) - B * δ β - β * δ B) +
        t * (B * β) * (δ 2 - 2) / 2 +
        t * (δ (2 * (B * β)) - 2 * δ (B * β) - B * β * δ 2) / 2 +
        t * (δ (2 * (B * β) + β ^ 2) - δ (2 * (B * β)) - δ (β ^ 2)) / 2 +
        t * (δ (β ^ 2) - 2 * β * δ β) / 2 := by
      unfold X; linear_combination (1 / 2 : F) * hδ
    rw [e]
    repeat' refine WeightedIrreducibilityBounds.add ?_ ?_
    · exact weighted_bounds_of_square_le (weight_add_degree_le (local_number_field_estimate hA hα) (by ring) (by ring))
    · exact weighted_bounds_of_square_le (weight_add_degree_le (local_number_field_estimate hB hβ) (by ring) (by ring))
    · exact H.additivity_defect_bound (weight_add_degree_le (local_number_field_estimate hA' hA) (by ring) (by ring))
        (H.drop (weight_add_degree_le (local_number_field_estimate hA' hα) (by ring) (by ring)))
    · exact H.additivity_defect_bound (weight_add_degree_le (local_number_field_estimate hB' hB) (by ring) (by ring))
        (H.drop (weight_add_degree_le (local_number_field_estimate hB' hβ) (by ring) (by ring)))
    · exact H.additivity_defect_bound (weight_add_degree_le (valuation_sq_mono hC') (by ring) rfl) (weight_add_degree_le (valuation_sq_mono hD) (by ring) rfl)
    · exact H.weighted_bounds_mul_derivation_error (weight_add_degree_le (H.weighted_bounds_two_mul (valuation_sq_mono hD)) (by ring) rfl)
    · exact H.weighted_bounds_delta_two (weight_add_degree_le (valuation_sq_mono hD) (by ring) rfl)
    · exact H.weighted_bounds_add_error_1 (weight_add_degree_le hU (by ring) rfl) (weight_add_degree_le hW (by ring) rfl)
    · exact H.leibniz_defect_bound (weight_add_degree_le h_le_2083 (by ring) rfl)
    · exact H.weighted_bounds_delta_two h_le_2083
    · exact H.weighted_bounds_mul_derivation_error (weight_add_degree_le (H.weighted_bounds_two_mul h_le_2083) (by ring) rfl)
    · exact H.weighted_bounds_add_error_1 (weight_add_degree_le (H.weighted_bounds_two_mul h_le_2083) (by ring) rfl) (weight_add_degree_le hα2 (by ring) rfl)
    · exact H.weighted_bounds_square_error (weight_add_degree_le hα2 (by ring) rfl)
    · exact H.weighted_bounds_mul_derivation_error (weight_add_degree_le hW (by ring) rfl)
    · exact H.leibniz_defect_bound (weight_add_degree_le h_le_1006 (by ring) rfl)
    · exact H.weighted_bounds_delta_two (weight_add_degree_le h_le_1006 (by ring) rfl)
    · exact H.weighted_bounds_mul_derivation_error (weight_add_degree_le (H.weighted_bounds_two_mul h_le_1006) (by ring) rfl)
    · exact H.weighted_bounds_add_error_1 (weight_add_degree_le (H.weighted_bounds_two_mul h_le_1006) (by ring) rfl) (weight_add_degree_le h_loc_2926 (by ring) rfl)
    · exact H.weighted_bounds_square_error (weight_add_degree_le h_loc_2926 (by ring) rfl)
  have hX1 := H.cubic_coordinate_le exists_normalized_moment_derivative
  have e : Q δ t g (A + α) (B + β) C' - Q δ t g A B (C' + D) =
      A ^ 2 * (t * (2 * (B * β) + β ^ 2)) + (2 * (A * α) + α ^ 2) * (t * B ^ 2) +
      (2 * (A * α) + α ^ 2) * (t * (2 * (B * β) + β ^ 2)) +
      (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) ^ 2 +
      2 * X δ t g A B (C' + D) * (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) := by
    unfold Q; ring
  rw [e]
  refine lev_100 (lev_100 (lev_100 (lev_100 ?_ ?_) ?_) hX) ?_
  · exact weight_add_degree_le (local_number_field_estimate hA polynomial_condition_6) rfl (by ring)
  · exact weight_add_degree_le (local_number_field_estimate dedekind_valuation hB) rfl (by ring)
  · exact H.drop (weight_add_degree_le (local_number_field_estimate dedekind_valuation polynomial_condition_6) rfl (by ring))
  · exact weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (le_refl (w 2)) hX1) (WeightedIrreducibilityBounds.le H hX)) rfl (by ring)

end
end residue_bound_lower
namespace residue_bound_lower
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem padic_operator_condition.mono {s r g A B C : F} (h : padic_operator_condition w t s g A B C) (hs : w s ≤ w r) : padic_operator_condition w t r g A B C :=
  ⟨h.1, h.2.1.trans hs, h.2.2.1.trans hs, h.2.2.2.trans hs⟩

theorem CubicSplittingHeightData.weighted_bounds_add_error (H : CubicSplittingHeightData w δ) {k x y r : F} (hx : w ((k * (x - y)) ^ 2) ≤ w (r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (r ^ 2)) : WeightedIrreducibilityBounds w r (k * (δ x - δ (x - y) - δ y)) := by
  have := H.additivity_defect_bound hx hy; rwa [sub_add_cancel] at this

theorem CubicSplittingHeightData.coordinate_condition_add_1 (H : CubicSplittingHeightData w δ) {r g h a b c a' b' c' : F} (hg : padic_operator_condition w t r g a b c)
    (hh : padic_operator_condition w t r h a' b' c') :
    padic_operator_condition w t r (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) := by
  obtain ⟨rfl, ha, hb, hc⟩ := hg
  obtain ⟨rfl, ha', hb', hc'⟩ := hh
  have idempotent_1 : w (a * a') ≤ w r := valuation_le_of_sq_le (weight_add_degree_le (local_number_field_estimate ha ha') (by ring) (by ring))
  have h_ne_zero_1195 : w (t * (b * b')) ≤ w r := valuation_le_of_sq_le (weight_add_degree_le (local_number_field_estimate hb hb') (by ring) (by ring))
  refine ⟨by ring, ?_, ?_, ?_⟩
  · exact weight_add_degree_le (lev_100 (lev_100 ha ha') (H.etale_solution_of_coarsening idempotent_1)) (by ring) rfl
  · exact weight_add_degree_le (lev_100 (lev_100 hb hb') (H.etale_solution_of_coarsening h_ne_zero_1195)) (by ring) rfl
  · exact Valuation.map_sub_le w (lev_100 hc hc') (lev_100 idempotent_1 h_ne_zero_1195)

theorem CubicSplittingHeightData.valuation_quadratic_error_add [CharZero F] (H : CubicSplittingHeightData w δ) {r g h a b c a' b' c' : F} (hg : padic_operator_condition w t r g a b c)
    (hh : padic_operator_condition w t r h a' b' c') (hgr : w g ≤ w r) (h_le_1802 : w h ≤ w r) :
    w (Q δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) - Q δ t g a b c -
      Q δ t h a' b' c' - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤ w (2 * r ^ 2) := by
  have hs := H.coordinate_condition_add_1 hg hh
  have h_loc_9987 := H.cubic_coordinate_le hg
  have h_loc_10002 := H.cubic_coordinate_le hh
  have hE : w ((δ (g + h) - δ g - δ h) / 2) ≤ w r := H.mat_110 (H.lie_preservation_equations hgr h_le_1802)
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  have hCs := hs.2.2.2
  have hAs := hs.2.1
  have hBs := hs.2.2.1
  have idempotent_1 : w (a * a') ≤ w r := valuation_le_of_sq_le (weight_add_degree_le (local_number_field_estimate ha ha') (by ring) (by ring))
  have h_ne_zero_1195 : w (t * (b * b')) ≤ w r := valuation_le_of_sq_le (weight_add_degree_le (local_number_field_estimate hb hb') (by ring) (by ring))
  have hP : w (a * a' + t * (b * b')) ≤ w r := lev_100 idempotent_1 h_ne_zero_1195
  set sequence_index_bound := X δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b')))
  set h_loc_4108 := X δ t g a b c
  set weighted_pair_height := X δ t h a' b' c'
  have int_109 : WeightedIrreducibilityBounds w r (sequence_index_bound - (h_loc_4108 + weighted_pair_height + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b')))) := by
    have e : sequence_index_bound - (h_loc_4108 + weighted_pair_height + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) =
        -(a + a') * (δ (a + a') - δ a - δ a') +
        -(t * (b + b')) * (δ (b + b') - δ b - δ b') +
        -1 * (δ (c + c') - δ c - δ c') +
        1 * (δ (c + c') - δ (c + c' - (a * a' + t * (b * b'))) - δ (a * a' + t * (b * b'))) +
        1 * (δ (a * a' + t * (b * b')) - δ (a * a') - δ (t * (b * b'))) +
        1 * (δ (a * a') - a * δ a' - a' * δ a) +
        t * (δ (b * b') - b * δ b' - b' * δ b) +
        1 * (δ (t * (b * b')) - t * δ (b * b') - b * b' * δ t) := by
      simp only [sequence_index_bound, h_loc_4108, weighted_pair_height, X]; ring
    rw [e]
    repeat' refine WeightedIrreducibilityBounds.add ?_ ?_
    · exact H.additivity_defect_bound (weight_add_degree_le (local_number_field_estimate hAs ha) (by ring) (by ring)) (weight_add_degree_le (local_number_field_estimate hAs ha') (by ring) (by ring))
    · exact H.additivity_defect_bound (weight_add_degree_le (local_number_field_estimate hBs hb) (by ring) (by ring)) (weight_add_degree_le (local_number_field_estimate hBs hb') (by ring) (by ring))
    · exact H.additivity_defect_bound (weight_add_degree_le (valuation_sq_mono hc) (by ring) rfl) (weight_add_degree_le (valuation_sq_mono hc') (by ring) rfl)
    · exact H.weighted_bounds_add_error (weight_add_degree_le (valuation_sq_mono hCs) (by ring) rfl) (weight_add_degree_le (valuation_sq_mono hP) (by ring) rfl)
    · exact H.additivity_defect_bound (weight_add_degree_le (valuation_sq_mono idempotent_1) (by ring) rfl) (weight_add_degree_le (valuation_sq_mono h_ne_zero_1195) (by ring) rfl)
    · exact H.leibniz_defect_bound (weight_add_degree_le (valuation_sq_mono idempotent_1) (by ring) rfl)
    · exact H.leibniz_defect_bound (weight_add_degree_le (valuation_sq_mono h_ne_zero_1195) (by ring) rfl)
    · exact H.leibniz_defect_bound (weight_add_degree_le (valuation_sq_mono h_ne_zero_1195) (by ring) rfl)
  have hY : w (h_loc_4108 + weighted_pair_height + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) ≤ w r := lev_100
      (lev_100 (lev_100 h_loc_9987 h_loc_10002) hE) hP
  have map_zeta_ratio := WeightedIrreducibilityBounds.le H int_109
  have e0 : Q δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) - Q δ t g a b c - Q δ
      t h a' b' c' -
      g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 = ((a + a') ^ 2 * t * (b + b') ^ 2 + sequence_index_bound ^ 2) - (a ^
          2 * t * b ^ 2 + h_loc_4108 ^ 2) -
      (a' ^ 2 * t * b' ^ 2 + weighted_pair_height ^ 2) - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 := rfl
  have e : ((a + a') ^ 2 * t * (b + b') ^ 2 + sequence_index_bound ^ 2) - (a ^ 2 * t * b ^ 2 + h_loc_4108 ^ 2) -
      (a' ^ 2 * t * b' ^ 2 + weighted_pair_height ^ 2) - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 = (sequence_index_bound - (h_loc_4108 + weighted_pair_height +
          ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b')))) ^ 2 +
      2 * ((h_loc_4108 + weighted_pair_height + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) * (sequence_index_bound - (h_loc_4108 + weighted_pair_height +
          ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))))) +
      2 * (h_loc_4108 * weighted_pair_height + h_loc_4108 * ((δ (g + h) - δ g - δ h) / 2) + h_loc_4108 * (a * a' + t * (b * b')) + weighted_pair_height * ((δ (g
          + h) - δ g - δ h) / 2) + weighted_pair_height * (a * a' + t * (b * b')) + ((δ (g + h) - δ g - δ h) / 2) * (a
          * a' + t * (b * b'))) +
      2 * (t * a ^ 2 * (b * b') + t * (a * a') * b ^ 2 + 3 * ((a * a') * (t * (b * b'))) +
        t * (a * a') * b' ^ 2 + t * a' ^ 2 * (b * b') - c * (a' ^ 2 + t * b' ^ 2) -
        c' * (a ^ 2 + t * b ^ 2) - 2 * (c * c')) := by
    linear_combination (-h) * hg' + (-(a ^ 2 + t * b ^ 2 + 2 * c)) * hh'
  rw [e0, e]
  have h_loc_5812 : ∀ {x y : F}, w x ≤ w r → w y ≤ w r → w (x * y) ≤ w (r ^ 2) :=
    fun hx hy => weight_add_degree_le (local_number_field_estimate hx hy) rfl (by ring)
  have h_le_988 : w (a ^ 2 + t * b ^ 2) ≤ w r := lev_100 ha hb
  have h_le_1054 : w (a' ^ 2 + t * b' ^ 2) ≤ w r := lev_100 ha' hb'
  refine lev_100 (lev_100 (lev_100 int_109 ?_) ?_) ?_
  · exact local_number_field_estimate le_rfl (h_loc_5812 hY map_zeta_ratio)
  · refine local_number_field_estimate le_rfl ?_
    refine lev_100 (lev_100 (lev_100 (lev_100 (lev_100 ?_ ?_) ?_) ?_) ?_) ?_ <;> exact h_loc_5812 ‹_› ‹_›
  · refine local_number_field_estimate le_rfl ?_
    have h_le_6122 : w (t * a ^ 2 * (b * b')) ≤ w (r ^ 2) :=
      valuation_le_of_sq_le (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate ha ha) (local_number_field_estimate hb hb')) (by ring) (by ring))
    have h_loc_11670 : w (t * a' ^ 2 * (b * b')) ≤ w (r ^ 2) :=
      valuation_le_of_sq_le (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate ha' ha') (local_number_field_estimate hb hb')) (by ring) (by ring))
    have h_lt_1109 : w (t * (a * a') * b ^ 2) ≤ w (r ^ 2) := weight_add_degree_le (h_loc_5812 idempotent_1 hb) (by ring) rfl
    have h_loc_9889 : w (t * (a * a') * b' ^ 2) ≤ w (r ^ 2) := weight_add_degree_le (h_loc_5812 idempotent_1 hb') (by ring) rfl
    refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w
      (lev_100 (lev_100 (lev_100 (lev_100 h_le_6122 h_lt_1109) ?_) h_loc_9889) h_loc_11670) (h_loc_5812 hc h_le_1054)) (h_loc_5812 hc' h_le_988)) ?_
    · have h3 : w (3 : F) ≤ w 1 := by
        rw [show (3 : F) = 2 + 1 by norm_num]; exact lev_100 H.effective_bound_of_prime_power_window le_rfl
      exact weight_add_degree_le (local_number_field_estimate h3 (h_loc_5812 idempotent_1 h_ne_zero_1195)) rfl (one_mul _)
    · exact H.etale_solution_of_coarsening (h_loc_5812 hc hc')

end
end residue_bound_lower
namespace residue_bound_lower
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem neg_apply_neg_le {x y : F} (h : w x ≤ w y) : w (-x) ≤ w y := by rwa [Valuation.map_neg]

theorem CubicSplittingHeightData.weighted_bounds_sq_derivation_error (H : CubicSplittingHeightData w δ) {k x r : F} (h : w ((k * x ^ 2) ^ 2) ≤ w (r ^ 2)) :
    WeightedIrreducibilityBounds w r (k * (δ (x ^ 2) - 2 * x * δ x)) := by
  have h1 := valuation_sq_mono (local_number_field_estimate (le_refl (w k)) (H.sq_derivation_error_le x))
  have h2 := H.weighted_bounds_two_mul h
  unfold WeightedIrreducibilityBounds at *; exact h1.trans (weight_add_degree_le h2 (by ring) rfl)

theorem CubicSplittingHeightData.weighted_bound_delta_two_sub_two (H : CubicSplittingHeightData w δ) {k r : F} (h : w (k ^ 2) ≤ w (r ^ 2)) :
    WeightedIrreducibilityBounds w r (k * (δ 2 - 2)) := by
  have h1 := valuation_sq_mono (local_number_field_estimate (le_refl (w k)) H.component_mul_projection_apply)
  have h2 := H.weighted_bounds_two_mul h
  unfold WeightedIrreducibilityBounds at *; exact h1.trans (weight_add_degree_le (H.etale_solution_of_coarsening (H.etale_solution_of_coarsening h2)) (by ring) rfl)


theorem valuation_mixed_terms_le {g h a b c a' b' c' : F} (ha : w (a ^ 2) ≤ w g) (hb : w (t * b ^ 2) ≤ w g)
    (hc : w c ≤ w g) (ha' : w (a' ^ 2) ≤ w h) (hb' : w (t * b' ^ 2) ≤ w h) (hc' : w c' ≤ w h) :
    w (t * a ^ 3 * b * a' ^ 3 * b' + t ^ 2 * a ^ 3 * b * a' * b' ^ 3 - t * a ^ 2 * b ^ 2 * a' ^ 2 *
        c' - t * a ^ 2 * b ^ 2 * a' ^ 2 * c' - t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c' - t ^ 2 * a ^ 2 *
        b ^ 2 * b' ^ 2 * c' - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 *
        c * a' ^ 2 * b' ^ 2 - t * a ^ 2 * c * a' ^ 2 * b' ^ 2 + t ^ 2 * a * b ^ 3 * a' ^ 3 * b' + t
        ^ 3 * a * b ^ 3 * a' * b' ^ 3 - t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2 - t ^ 2 * b ^ 2 * c * a'
        ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2)
        := by
  have m0 : w (t * a ^ 3 * b * a' ^ 3 * b') ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha ha) ha) hb) ha') ha') ha') hb') (by ring) (by ring))
  have m1 : w (t ^ 2 * a ^ 3 * b * a' * b' ^ 3) ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha ha) ha) hb) ha') hb') hb') hb') (by ring) (by ring))
  have dot_product_singleton_words : w (t * a ^ 2 * b ^ 2 * a' ^ 2 * c') ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha ha) hb) hb) ha') ha') hc') hc') (by ring) (by ring))
  have ad_cube_apply_eq_ad_apply : w (t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c') ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha ha) hb) hb) hb') hb') hc') hc') (by ring) (by ring))
  have number_field_polynomial_data_2 : w (t * a ^ 2 * b ^ 2 * c' ^ 2) ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha ha) hb) hb) hc') hc') hc') hc') (by ring) (by ring))
  have core_condition_22 : w (t * a ^ 2 * c * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha ha) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  have linear_independence_eq : w (t ^ 2 * a * b ^ 3 * a' ^ 3 * b') ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha hb) hb) hb) ha') ha') ha') hb') (by ring) (by ring))
  have analytic_compatibility : w (t ^ 3 * a * b ^ 3 * a' * b' ^ 3) ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha hb) hb) hb) ha') hb') hb') hb') (by ring) (by ring))
  have number_field_eq : w (t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hb hb) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  have algebra_identity_eq_1 : w (t * c ^ 2 * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  exact weight_add_degree_le (show w ((t * a ^ 3 * b * a' ^ 3 * b') + (t ^ 2 * a ^ 3 * b * a' * b' ^ 3) + (-(t * a ^
      2 * b ^ 2 * a' ^ 2 * c')) + (-(t * a ^ 2 * b ^ 2 * a' ^ 2 * c')) + (-(t ^ 2 * a ^ 2 * b ^ 2 *
      b' ^ 2 * c')) + (-(t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c')) + (-(t * a ^ 2 * b ^ 2 * c' ^ 2)) +
      (-(t * a ^ 2 * b ^ 2 * c' ^ 2)) + (-(t * a ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t * a ^ 2 * c * a'
      ^ 2 * b' ^ 2)) + (t ^ 2 * a * b ^ 3 * a' ^ 3 * b') + (t ^ 3 * a * b ^ 3 * a' * b' ^ 3) + (-(t
      ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t * c ^ 2
      * a' ^ 2 * b' ^ 2)) + (-(t * c ^ 2 * a' ^ 2 * b' ^ 2))) ≤ w ((g * h) ^ 2) from
    (lev_100 (lev_100 (lev_100 (lev_100 (lev_100 (lev_100 (lev_100 (lev_100 (lev_100 (lev_100 (lev_100 (lev_100
        (lev_100 (lev_100 (lev_100 m0 m1) (neg_apply_neg_le dot_product_singleton_words)) (neg_apply_neg_le dot_product_singleton_words)) (neg_apply_neg_le ad_cube_apply_eq_ad_apply)) (neg_apply_neg_le ad_cube_apply_eq_ad_apply)) (neg_apply_neg_le
        number_field_polynomial_data_2)) (neg_apply_neg_le number_field_polynomial_data_2)) (neg_apply_neg_le core_condition_22)) (neg_apply_neg_le core_condition_22)) linear_independence_eq) analytic_compatibility) (neg_apply_neg_le number_field_eq)) (neg_apply_neg_le number_field_eq)) (neg_apply_neg_le algebra_identity_eq_1))
        (neg_apply_neg_le algebra_identity_eq_1))) (by ring) rfl

theorem CubicSplittingHeightData.padic_operator_mul_char_zero [CharZero F] (H : CubicSplittingHeightData w δ) {g h a b c a' b' c' : F} (hg : padic_operator_condition w t g g a b c)
    (hh : padic_operator_condition w t h h a' b' c') :
    w (Q δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^ 2)))
        * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b *
        b')))) - g ^ 2 * Q δ t h a' b' c' - h ^ 2 * Q δ t g a b c -
      ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤ w (2 * (g * h) ^ 2) := by
  have h_loc_9987 := H.cubic_coordinate_le hg
  have h_loc_10002 := H.cubic_coordinate_le hh
  have hE : w ((δ (g * h) - g * δ h - h * δ g) / 2) ≤ w (g * h) := H.mat_110 (H.leibniz_defect_le_1 g h)
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  set sequence_index_bound := X δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^
      2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b
      * b'))))
  set h_loc_4108 := X δ t g a b c
  set weighted_pair_height := X δ t h a' b' c'
  set AffineLieEmbedding := (δ (g * h) - g * δ h - h * δ g) / 2 with h_loc_3361
  have int_109 : WeightedIrreducibilityBounds w (g * h) (sequence_index_bound - (g * weighted_pair_height + h * h_loc_4108 + AffineLieEmbedding)) := by
    have e : sequence_index_bound - (g * weighted_pair_height + h * h_loc_4108 + AffineLieEmbedding) =
        2 * (t * a * b * a' * b' + t * a * b * a' * b') +
        (-a * a' + t * b * b') * (δ (a * a') - a * δ a' - a' * δ a) +
        (t * a * a' - t ^ 2 * b * b') * (δ (b * b') - b * δ b' - b' * δ b) +
        (-a * a' - t * b * b') * (δ (t * (b * b')) - t * δ (b * b') - (b * b') * δ t) +
        (-a * a' - t * b * b') * (δ ((a * a') + (t * (b * b'))) - δ (a * a') - δ (t * (b * b'))) +
        (-t * a * b' - t * b * a') * (δ (a * b') - a * δ b' - b' * δ a) +
        (-t * a * b' - t * b * a') * (δ (b * a') - b * δ a' - a' * δ b) +
        (-t * a * b' - t * b * a') * (δ ((a * b') + (b * a')) - δ (a * b') - δ (b * a')) +
        (-c') * (δ (a ^ 2) - 2 * a * δ a) +
        (-t * c') * (δ (b ^ 2) - 2 * b * δ b) +
        (-c') * (δ (t * (b ^ 2)) - t * δ (b ^ 2) - (b ^ 2) * δ t) +
        (-c') * (δ ((a ^ 2) + (t * (b ^ 2))) - δ (a ^ 2) - δ (t * (b ^ 2))) +
        (-1) * (δ (((a ^ 2) + (t * (b ^ 2))) * c') - ((a ^ 2) + (t * (b ^ 2))) * δ c' - c' * δ ((a ^
            2) + (t * (b ^ 2)))) +
        (-c) * (δ (a' ^ 2) - 2 * a' * δ a') +
        (-t * c) * (δ (b' ^ 2) - 2 * b' * δ b') +
        (-c) * (δ (t * (b' ^ 2)) - t * δ (b' ^ 2) - (b' ^ 2) * δ t) +
        (-c) * (δ ((a' ^ 2) + (t * (b' ^ 2))) - δ (a' ^ 2) - δ (t * (b' ^ 2))) +
        (-1) * (δ (c * ((a' ^ 2) + (t * (b' ^ 2)))) - c * δ ((a' ^ 2) + (t * (b' ^ 2))) - ((a' ^ 2)
            + (t * (b' ^ 2))) * δ c) +
        (-1) * (δ ((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) - δ (((a ^
            2) + (t * (b ^ 2))) * c') - δ (c * ((a' ^ 2) + (t * (b' ^ 2))))) +
        (-1 - 1) * (δ (c * c') - c * δ c' - c' * δ c) +
        (t * a * b * a' * b' - c * c') * (δ 2 - 2) +
        (-1) * (δ (2 * (c * c')) - 2 * δ (c * c') - (c * c') * δ 2) +
        (-1) * (δ (((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c
            * c'))) - δ ((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) - δ
            (2 * (c * c'))) +
        (b * b' + b * b') * (δ (t * (a * a')) - t * δ (a * a') - (a * a') * δ t) +
        (1 + 1) * (δ ((t * (a * a')) * (b * b')) - (t * (a * a')) * δ (b * b') - (b * b') * δ (t *
            (a * a'))) +
        (1) * (δ (2 * ((t * (a * a')) * (b * b'))) - 2 * δ ((t * (a * a')) * (b * b')) - ((t * (a *
            a')) * (b * b')) * δ 2) +
        (1) * (δ (((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c *
            c'))) - δ ((((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2
            * (c * c'))) - (2 * ((t * (a * a')) * (b * b')))) - δ (2 * ((t * (a * a')) * (b * b'))))
            := by
      simp only [sequence_index_bound, h_loc_4108, weighted_pair_height, X, h_loc_3361]; rw [hg', hh']; ring
    rw [e]
    repeat' refine WeightedIrreducibilityBounds.add ?_ ?_
    · exact H.weighted_bounds_two_mul (valuation_sq_mono (weight_add_degree_le (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (lev_100 (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha hb) ha')
        hb') (by ring) (by ring))) (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.leibniz_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((-(a ^ 2 * a' ^ 2)) + (t * a * b * a' * b')) ≤ w (g * h)
        from (lev_100 (neg_apply_neg_le (valuation_le_of_sq_le (x := a ^ 2 * a' ^ 2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha ha) ha')
        ha') (by ring) (by ring)))) (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.leibniz_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((t * a * b * a' * b') + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w (g
        * h) from (lev_100 (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha hb)
        ha') hb') (by ring) (by ring))) (neg_apply_neg_le (valuation_le_of_sq_le (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g * h)
        (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hb hb) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.leibniz_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((-(t * a * b * a' * b')) + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w
        (g * h) from (lev_100 (neg_apply_neg_le (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate
        ha hb) ha') hb') (by ring) (by ring)))) (neg_apply_neg_le (valuation_le_of_sq_le (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g
        * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hb hb) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.additivity_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((-(a ^ 2 * a' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g * h)
        from (lev_100 (neg_apply_neg_le (valuation_le_of_sq_le (x := a ^ 2 * a' ^ 2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha ha) ha')
        ha') (by ring) (by ring)))) (neg_apply_neg_le (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate
        (local_number_field_estimate (local_number_field_estimate ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl)) (valuation_sq_mono (weight_add_degree_le (show w ((-(t
        * a * b * a' * b')) + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w (g * h) from (lev_100 (neg_apply_neg_le (valuation_le_of_sq_le
        (x := t * a * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha hb) ha') hb') (by ring) (by
        ring)))) (neg_apply_neg_le (valuation_le_of_sq_le (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hb hb)
        hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.leibniz_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((-(t * a ^ 2 * b' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g
        * h) from (lev_100 (neg_apply_neg_le (valuation_le_of_sq_le (x := t * a ^ 2 * b' ^ 2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha
        ha) hb') hb') (by ring) (by ring)))) (neg_apply_neg_le (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h)
        (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.leibniz_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((-(t * a * b * a' * b')) + (-(t * b ^ 2 * a' ^ 2))) ≤ w (g
        * h) from (lev_100 (neg_apply_neg_le (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha
        hb) ha') hb') (by ring) (by ring)))) (neg_apply_neg_le (valuation_le_of_sq_le (x := t * b ^ 2 * a' ^ 2) (y := g * h)
        (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hb hb) ha') ha') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.additivity_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((-(t * a ^ 2 * b' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g
        * h) from (lev_100 (neg_apply_neg_le (valuation_le_of_sq_le (x := t * a ^ 2 * b' ^ 2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha
        ha) hb') hb') (by ring) (by ring)))) (neg_apply_neg_le (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h)
        (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl)) (valuation_sq_mono (weight_add_degree_le (show
        w ((-(t * a * b * a' * b')) + (-(t * b ^ 2 * a' ^ 2))) ≤ w (g * h) from (lev_100 (neg_apply_neg_le
        (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha hb) ha') hb') (by ring)
        (by ring)))) (neg_apply_neg_le (valuation_le_of_sq_le (x := t * b ^ 2 * a' ^ 2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hb hb)
        ha') ha') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.weighted_bounds_sq_derivation_error (valuation_sq_mono (weight_add_degree_le (show w ((-(a ^ 2 * c'))) ≤ w (g * h) from (neg_apply_neg_le (valuation_le_of_sq_le (x := a ^
        2 * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha ha) hc') hc') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.weighted_bounds_sq_derivation_error (valuation_sq_mono (weight_add_degree_le (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (neg_apply_neg_le (valuation_le_of_sq_le (x :=
        t * b ^ 2 * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hb hb) hc') hc') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.leibniz_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (neg_apply_neg_le (valuation_le_of_sq_le (x :=
        t * b ^ 2 * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hb hb) hc') hc') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.additivity_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((-(a ^ 2 * c'))) ≤ w (g * h) from (neg_apply_neg_le (valuation_le_of_sq_le (x := a ^
        2 * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha ha) hc') hc') (by ring) (by ring))))) (by ring)
        rfl)) (valuation_sq_mono (weight_add_degree_le (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (neg_apply_neg_le (valuation_le_of_sq_le (x := t * b
        ^ 2 * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hb hb) hc') hc') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.leibniz_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c'))) ≤ w (g * h) from
        (lev_100 (neg_apply_neg_le (valuation_le_of_sq_le (x := a ^ 2 * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha ha) hc') hc') (by
        ring) (by ring)))) (neg_apply_neg_le (valuation_le_of_sq_le (x := t * b ^ 2 * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hb hb)
        hc') hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.weighted_bounds_sq_derivation_error (valuation_sq_mono (weight_add_degree_le (show w ((-(c * a' ^ 2))) ≤ w (g * h) from (neg_apply_neg_le (valuation_le_of_sq_le (x := c *
        a' ^ 2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc) ha') ha') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.weighted_bounds_sq_derivation_error (valuation_sq_mono (weight_add_degree_le (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (neg_apply_neg_le (valuation_le_of_sq_le (x :=
        t * c * b' ^ 2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc) hb') hb') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.leibniz_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (neg_apply_neg_le (valuation_le_of_sq_le (x :=
        t * c * b' ^ 2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc) hb') hb') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.additivity_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((-(c * a' ^ 2))) ≤ w (g * h) from (neg_apply_neg_le (valuation_le_of_sq_le (x := c *
        a' ^ 2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc) ha') ha') (by ring) (by ring))))) (by ring)
        rfl)) (valuation_sq_mono (weight_add_degree_le (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (neg_apply_neg_le (valuation_le_of_sq_le (x := t * c
        * b' ^ 2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc) hb') hb') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.leibniz_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((-(c * a' ^ 2)) + (-(t * c * b' ^ 2))) ≤ w (g * h) from
        (lev_100 (neg_apply_neg_le (valuation_le_of_sq_le (x := c * a' ^ 2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc) ha') ha') (by
        ring) (by ring)))) (neg_apply_neg_le (valuation_le_of_sq_le (x := t * c * b' ^ 2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc)
        hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.additivity_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c'))) ≤ w (g * h) from
        (lev_100 (neg_apply_neg_le (valuation_le_of_sq_le (x := a ^ 2 * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha ha) hc') hc') (by
        ring) (by ring)))) (neg_apply_neg_le (valuation_le_of_sq_le (x := t * b ^ 2 * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hb hb)
        hc') hc') (by ring) (by ring)))))) (by ring) rfl)) (valuation_sq_mono (weight_add_degree_le (show w ((-(c * a' ^ 2)) +
        (-(t * c * b' ^ 2))) ≤ w (g * h) from (lev_100 (neg_apply_neg_le (valuation_le_of_sq_le (x := c * a' ^ 2) (y := g * h)
        (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc) ha') ha') (by ring) (by ring)))) (neg_apply_neg_le (valuation_le_of_sq_le (x := t * c * b' ^
        2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.leibniz_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((-(c * c')) + (-(c * c'))) ≤ w (g * h) from (lev_100 (neg_apply_neg_le
        (valuation_le_of_sq_le (x := c * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc) hc') hc') (by ring) (by ring))))
        (neg_apply_neg_le (valuation_le_of_sq_le (x := c * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc) hc') hc') (by ring) (by
        ring)))))) (by ring) rfl))
    · exact H.weighted_bound_delta_two_sub_two (valuation_sq_mono (weight_add_degree_le (show w ((t * a * b * a' * b') + (-(c * c'))) ≤ w (g * h) from
        (lev_100 (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha hb) ha') hb') (by
        ring) (by ring))) (neg_apply_neg_le (valuation_le_of_sq_le (x := c * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc) hc')
        hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.leibniz_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((-(c * c')) + (-(c * c'))) ≤ w (g * h) from (lev_100 (neg_apply_neg_le
        (valuation_le_of_sq_le (x := c * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc) hc') hc') (by ring) (by ring))))
        (neg_apply_neg_le (valuation_le_of_sq_le (x := c * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc) hc') hc') (by ring) (by
        ring)))))) (by ring) rfl))
    · exact H.additivity_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c')) + (-(c * a' ^ 2)) +
        (-(t * c * b' ^ 2))) ≤ w (g * h) from (lev_100 (lev_100 (lev_100 (neg_apply_neg_le (valuation_le_of_sq_le (x := a ^ 2 *
        c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha ha) hc') hc') (by ring) (by ring)))) (neg_apply_neg_le (valuation_le_of_sq_le (x
        := t * b ^ 2 * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hb hb) hc') hc') (by ring) (by ring)))))
        (neg_apply_neg_le (valuation_le_of_sq_le (x := c * a' ^ 2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc) ha') ha') (by ring)
        (by ring))))) (neg_apply_neg_le (valuation_le_of_sq_le (x := t * c * b' ^ 2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc) hb')
        hb') (by ring) (by ring)))))) (by ring) rfl)) (valuation_sq_mono (weight_add_degree_le (show w ((-(c * c')) + (-(c *
        c'))) ≤ w (g * h) from (lev_100 (neg_apply_neg_le (valuation_le_of_sq_le (x := c * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc
        hc) hc') hc') (by ring) (by ring)))) (neg_apply_neg_le (valuation_le_of_sq_le (x := c * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate
        (local_number_field_estimate hc hc) hc') hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.leibniz_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (lev_100 (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha hb) ha')
        hb') (by ring) (by ring))) (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.leibniz_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (lev_100 (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha hb) ha')
        hb') (by ring) (by ring))) (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.leibniz_defect_bound (valuation_sq_mono (weight_add_degree_le (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (lev_100 (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha hb) ha')
        hb') (by ring) (by ring))) (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.weighted_bounds_add_error (valuation_sq_mono (weight_add_degree_le (show w ((a ^ 2 * c') + (-(t * a * b * a' * b')) + (-(t * a * b * a'
        * b')) + (t * b ^ 2 * c') + (c * a' ^ 2) + (t * c * b' ^ 2) + (c * c') + (c * c')) ≤ w (g *
        h) from (lev_100 (lev_100 (lev_100 (lev_100 (lev_100 (lev_100 (lev_100 (valuation_le_of_sq_le (x := a ^ 2 * c') (y
        := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha ha) hc') hc') (by ring) (by ring))) (neg_apply_neg_le (valuation_le_of_sq_le (x := t * a
        * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha hb) ha') hb') (by ring) (by ring)))))
        (neg_apply_neg_le (valuation_le_of_sq_le (x := t * a * b * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha hb) ha') hb') (by
        ring) (by ring))))) (valuation_le_of_sq_le (x := t * b ^ 2 * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hb hb) hc')
        hc') (by ring) (by ring)))) (valuation_le_of_sq_le (x := c * a' ^ 2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate hc hc)
        ha') ha') (by ring) (by ring)))) (valuation_le_of_sq_le (x := t * c * b' ^ 2) (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate
        hc hc) hb') hb') (by ring) (by ring)))) (valuation_le_of_sq_le (x := c * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate
        hc hc) hc') hc') (by ring) (by ring)))) (valuation_le_of_sq_le (x := c * c') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate
        hc hc) hc') hc') (by ring) (by ring))))) (by ring) rfl)) (valuation_sq_mono (weight_add_degree_le (show w ((t * a * b *
        a' * b') + (t * a * b * a' * b')) ≤ w (g * h) from (lev_100 (valuation_le_of_sq_le (x := t * a * b * a' * b')
        (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha hb) ha') hb') (by ring) (by ring))) (valuation_le_of_sq_le (x := t * a * b
        * a' * b') (y := g * h) (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (local_number_field_estimate ha hb) ha') hb') (by ring) (by ring))))) (by ring)
        rfl))
  have hY : w (g * weighted_pair_height + h * h_loc_4108 + AffineLieEmbedding) ≤ w (g * h) :=
    lev_100 (lev_100 (local_number_field_estimate le_rfl h_loc_10002) (weight_add_degree_le (local_number_field_estimate (le_refl (w h)) h_loc_9987) rfl (by ring))) hE
  have map_zeta_ratio := WeightedIrreducibilityBounds.le H int_109
  have e0 : Q δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^
      2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b
      * b')))) - g ^ 2 * Q δ t h a' b' c' - h ^ 2 * Q δ t g a b c -
      AffineLieEmbedding ^ 2 = (((a * a') + (t * (b * b'))) ^ 2 * t * ((a * b') + (b * a')) ^ 2 + sequence_index_bound ^ 2) - g ^ 2 *
          (a' ^ 2 * t * b' ^ 2 + weighted_pair_height ^ 2) -
      h ^ 2 * (a ^ 2 * t * b ^ 2 + h_loc_4108 ^ 2) - AffineLieEmbedding ^ 2 := rfl
  have e : (((a * a') + (t * (b * b'))) ^ 2 * t * ((a * b') + (b * a')) ^ 2 + sequence_index_bound ^ 2) - g ^ 2 * (a'
      ^ 2 * t * b' ^ 2 + weighted_pair_height ^ 2) -
      h ^ 2 * (a ^ 2 * t * b ^ 2 + h_loc_4108 ^ 2) - AffineLieEmbedding ^ 2 = (sequence_index_bound - (g * weighted_pair_height + h * h_loc_4108 + AffineLieEmbedding)) ^ 2 +
      2 * ((g * weighted_pair_height + h * h_loc_4108 + AffineLieEmbedding) * (sequence_index_bound - (g * weighted_pair_height + h * h_loc_4108 + AffineLieEmbedding))) + 2 * (g * weighted_pair_height * (h * h_loc_4108) + g * weighted_pair_height
          * AffineLieEmbedding + h * h_loc_4108 * AffineLieEmbedding) +
      2 * (t * a ^ 3 * b * a' ^ 3 * b' + t ^ 2 * a ^ 3 * b * a' * b' ^ 3 - t * a ^ 2 * b ^ 2 * a' ^
          2 * c' - t * a ^ 2 * b ^ 2 * a' ^ 2 * c' - t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c' - t ^ 2 * a
          ^ 2 * b ^ 2 * b' ^ 2 * c' - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 * b ^ 2 * c' ^ 2 - t *
          a ^ 2 * c * a' ^ 2 * b' ^ 2 - t * a ^ 2 * c * a' ^ 2 * b' ^ 2 + t ^ 2 * a * b ^ 3 * a' ^ 3
          * b' + t ^ 3 * a * b ^ 3 * a' * b' ^ 3 - t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2 - t ^ 2 * b ^
          2 * c * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2) := by
    linear_combination (-(g + (a ^ 2 + t * b ^ 2 + 2 * c)) * (a' ^ 2 * t * b' ^ 2)) * hg' +
      (-(h + (a' ^ 2 + t * b' ^ 2 + 2 * c')) * (a ^ 2 * t * b ^ 2)) * hh'
  rw [e0, e]
  refine lev_100 (lev_100 (lev_100 int_109 ?_) ?_) ?_
  · exact local_number_field_estimate le_rfl (weight_add_degree_le (local_number_field_estimate hY map_zeta_ratio) rfl (by ring))
  · refine local_number_field_estimate le_rfl (lev_100 (lev_100 ?_ ?_) ?_)
    · exact weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (le_refl (w g)) h_loc_10002) (local_number_field_estimate (le_refl (w h)) h_loc_9987)) rfl (by ring)
    · exact weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (le_refl (w g)) h_loc_10002) hE) rfl (by ring)
    · exact weight_add_degree_le (local_number_field_estimate (local_number_field_estimate (le_refl (w h)) h_loc_9987) hE) rfl (by ring)
  · exact local_number_field_estimate le_rfl (valuation_mixed_terms_le ha hb hc ha' hb' hc')

end
end residue_bound_lower
namespace residue_bound_lower
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem CubicSplittingHeightData.padic_operator_mul (H : CubicSplittingHeightData w δ) {g h a b c a' b' c' : F} (hg : padic_operator_condition w t g g a b c)
    (hh : padic_operator_condition w t h h a' b' c') : padic_operator_condition w t (g * h) (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b
        * a')) ((((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c *
        c'))) - (2 * ((t * (a * a')) * (b * b')))) := by
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  refine ⟨by rw [hg', hh']; ring, ?_, ?_, ?_⟩
  · obtain ⟨s, h1, h2, hs⟩ := exists_nonzero_sup_valuation (w := w) (a * a') (t * (b * b'))
    refine (valuation_sq_mono (lev_100 h1 h2)).trans ?_
    rcases hs with rfl | rfl
    · exact weight_add_degree_le (local_number_field_estimate ha ha') (by ring) rfl
    · exact weight_add_degree_le (local_number_field_estimate hb hb') (by ring) rfl
  · obtain ⟨s, h1, h2, hs⟩ := exists_nonzero_sup_valuation (w := w) (a * b') (b * a')
    refine (local_number_field_estimate (le_refl (w t)) (valuation_sq_mono (lev_100 h1 h2))).trans ?_
    rcases hs with rfl | rfl
    · exact weight_add_degree_le (local_number_field_estimate ha hb') (by ring) rfl
    · exact weight_add_degree_le (local_number_field_estimate hb ha') (by ring) (by ring)
  · have hK : w ((t * (a * a')) * (b * b')) ≤ w (g * h) :=
      valuation_le_of_sq_le (weight_add_degree_le (local_number_field_estimate (local_number_field_estimate ha ha') (local_number_field_estimate hb hb')) (by ring) (by ring))
    exact Valuation.map_sub_le w (lev_100 (lev_100 (local_number_field_estimate (lev_100 ha hb) hc')
      (weight_add_degree_le (local_number_field_estimate hc (lev_100 ha' hb')) rfl rfl)) (H.etale_solution_of_coarsening (local_number_field_estimate hc hc'))) (H.etale_solution_of_coarsening hK)

end
end residue_bound_lower

theorem residue_bound_lower : projective_family_bound := by
  intro K F _ _ _ _ _ w δ t A B C hw hap hodd h_mem_1416 h_loc_9527
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : ((2 : ℕ) : F) = 2 := by norm_num
  have H : residue_bound_lower.CubicSplittingHeightData w δ :=
    { two := two_ne_zero
      small := hw
      add := fun x y => by have := hap.add x y; rwa [h2] at this
      mul := fun x y => by have := hap.mul x y; rwa [h2] at this
      prime := by have := hap.prime; rwa [h2] at this }
  have hd : ∀ g, residue_bound_lower.padic_operator_condition w t g g (A g) (B g) (C g) :=
    fun g => ⟨h_mem_1416 g, (h_loc_9527 g).1, (h_loc_9527 g).2.1, (h_loc_9527 g).2.2⟩
  refine ⟨fun g => ?_, fun g h => ?_, fun g h => ?_⟩
  · rw [← map_pow]
    exact residue_bound_lower.lev_100 (residue_bound_lower.weight_add_degree_le (residue_bound_lower.local_number_field_estimate (hd g).2.1 (hd g).2.2.1)
      (by ring) (by ring)) (residue_bound_lower.valuation_sq_mono (H.cubic_coordinate_le (hd g)))
  · obtain ⟨r, hgr, h_le_1802, hr⟩ := residue_bound_lower.exists_nonzero_sup_valuation (w := w) g h
    have hs := H.coordinate_condition_add_1 ((hd g).mono hgr) ((hd h).mono h_le_1802)
    have e1 := H.lift_unique_of_jacobian hodd hs ((hd (g + h)).mono (residue_bound_lower.lev_100 hgr h_le_1802))
    have e2 := H.valuation_quadratic_error_add ((hd g).mono hgr) ((hd h).mono h_le_1802) hgr h_le_1802
    have hle : w (2 * r ^ 2) ≤ w 2 * max (w g) (w h) ^ 2 := by
      rw [map_mul, map_pow]
      rcases hr with rfl | rfl
      · exact le_refl _ |>.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) 2))
      · exact le_refl _ |>.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) 2))
    refine le_trans ?_ hle
    refine residue_bound_lower.weight_add_degree_le (residue_bound_lower.lev_100 e1 e2) ?_ rfl
    simp only [lift, residue_bound_lower.Q, residue_bound_lower.X]; ring
  · have e1 := H.lift_unique_of_jacobian hodd (H.padic_operator_mul (hd g) (hd h)) (hd (g * h))
    have e2 := H.padic_operator_mul_char_zero (hd g) (hd h)
    have hle : w (2 * (g * h) ^ 2) = w 2 * (w g * w h) ^ 2 := by
      rw [map_mul, map_pow, map_mul]
    rw [← hle]
    refine residue_bound_lower.weight_add_degree_le (residue_bound_lower.lev_100 e1 e2) ?_ rfl
    simp only [lift, residue_bound_lower.Q, residue_bound_lower.X]; ring

end w_arith.LevelSeven_1
