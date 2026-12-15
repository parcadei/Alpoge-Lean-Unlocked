import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace ideal_valuation_property

theorem valuation_eq_one_iff_unit {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff (x⁻¹), map_inv₀]
  constructor
  · intro h
    refine ⟨?_, h.le, by rw [h, inv_one]⟩
    rintro rfl
    simp at h
  · rintro ⟨h0, h1, h2⟩
    have hpos : 0 < A.valuation x := by
      rw [pos_iff_ne_zero, Ne, map_eq_zero]
      exact h0
    exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

theorem map_int_mul_eq_one {K L : Type} [Field K] [Field L] {V : ValuationSubring K} (ρ : V →+* L)
    (g h : V) (hgh : g.1 * h.1 = 1) : ρ g * ρ h = 1 := by
  rw [← map_mul]
  have : g * h = 1 := Subtype.ext hgh
  rw [this, map_one]

theorem exists_inv_of_residue_ne_zero {K L : Type} [Field K] [Field L] {V : ValuationSubring K} (ρ : V →+* L)
    (exists_det_difference_representation : ∀ f : V, ρ f = 0 ↔ V.valuation f.1 < 1) (g : V) (hg : ρ g ≠ 0) :
    ∃ h : g.1⁻¹ ∈ V, ρ ⟨g.1⁻¹, h⟩ = (ρ g)⁻¹ := by
  have h1 : V.valuation g.1 = 1 :=
    le_antisymm (V.valuation_le_one g) (not_lt.1 fun h => hg ((exists_det_difference_representation g).2 h))
  obtain ⟨h0, -, hinv⟩ := (valuation_eq_one_iff_unit V g.1).1 h1
  refine ⟨hinv, ?_⟩
  exact eq_inv_of_mul_eq_one_right (map_int_mul_eq_one ρ g ⟨g.1⁻¹, hinv⟩ (mul_inv_cancel₀ h0))

end ideal_valuation_property

theorem ideal_valuation_property : boundedness_dedekind_hypothesis := by
  intro K L _ _ V ρ Q hρ
  have hm : RingHom.ker ρ = IsLocalRing.maximalIdeal V :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
  have exists_det_difference_representation : ∀ f : V, ρ f = 0 ↔ V.valuation f.1 < 1 := by
    intro f
    rw [← V.valuation_lt_one_iff, ← hm, RingHom.mem_ker]
  refine ⟨exists_det_difference_representation, ?_⟩
  let S : Subring K := (Q.toSubring.comap ρ).map V.toSubring.subtype
  have h_loc_2313 : ∀ x : K, x ∈ S ↔ ∃ h : x ∈ V, ρ ⟨x, h⟩ ∈ Q := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨h, hq⟩
      exact ⟨⟨x, h⟩, hq, rfl⟩
  have key : ∀ g : V, g.1 ∈ S ∨ g.1⁻¹ ∈ S := by
    intro g
    by_cases hg : ρ g = 0
    · left
      exact (h_loc_2313 g.1).2 ⟨g.2, by rw [hg]; exact Q.zero_mem⟩
    · obtain ⟨hinv, h_loc_2541⟩ := ideal_valuation_property.exists_inv_of_residue_ne_zero ρ exists_det_difference_representation g hg
      rcases Q.mem_or_inv_mem (ρ g) with hq | hq
      · left
        exact (h_loc_2313 g.1).2 ⟨g.2, hq⟩
      · right
        exact (h_loc_2313 _).2 ⟨hinv, by rw [h_loc_2541]; exact hq⟩
  let W : ValuationSubring K := ValuationSubring.ofSubring S fun x => by
    rcases V.mem_or_inv_mem x with hx | hx
    · exact key ⟨x, hx⟩
    · rcases key ⟨x⁻¹, hx⟩ with h | h
      · exact Or.inr h
      · left
        simpa using h
  have h_mem_1344 : ∀ x : K, x ∈ W ↔ ∃ h : x ∈ V, ρ ⟨x, h⟩ ∈ Q := h_loc_2313
  refine ⟨W, fun x hx => ((h_mem_1344 x).1 hx).1, fun f => ⟨?_, ?_⟩⟩
  · rw [h_mem_1344]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨f.2, h⟩⟩
  · rw [ideal_valuation_property.valuation_eq_one_iff_unit, ideal_valuation_property.valuation_eq_one_iff_unit, h_mem_1344, h_mem_1344]
    constructor
    · rintro ⟨h0, ⟨_, hq⟩, ⟨hinv, hq'⟩⟩
      have height_bound_prod := ideal_valuation_property.map_int_mul_eq_one ρ f ⟨f.1⁻¹, hinv⟩ (mul_inv_cancel₀ h0)
      have eva_108 : ρ f ≠ 0 := left_ne_zero_of_mul_eq_one height_bound_prod
      refine ⟨eva_108, hq, ?_⟩
      rw [← eq_inv_of_mul_eq_one_right height_bound_prod]
      exact hq'
    · rintro ⟨eva_108, hq, hq'⟩
      have h0 : f.1 ≠ 0 := by
        intro h
        apply eva_108
        have : f = 0 := Subtype.ext h
        rw [this, map_zero]
      obtain ⟨hinv, h_loc_2541⟩ := ideal_valuation_property.exists_inv_of_residue_ne_zero ρ exists_det_difference_representation f eva_108
      exact ⟨h0, ⟨f.2, hq⟩, ⟨hinv, by rw [h_loc_2541]; exact hq'⟩⟩

end w_arith.SmoothCurve_1
