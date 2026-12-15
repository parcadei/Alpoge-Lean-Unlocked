import Mathlib
import R.LiftUnique_M92452
import R.CompBaseApply_M09175
import R.TransformEqComapConstruction_M47406
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.PullbackChart_M53536
import R.CompAppTopApply_M28711
import R.PullbackChartCoordinateDivisor_M58397
import R.RestrictCoordinateIdeal_M86799
import R.EtaleCoordinateChart_M97060
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem comap_top_off_support {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    Z.comap (V.ι ≫ π) = ⊤ := by
  refine comap_eq_top_of_avoids_support_1 _ Z fun x => ?_
  show π.base x.1 ∉ Z.support
  exact hV x.2

private theorem restrict_comap_eq_comap_restrict {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (D : X.IdealSheafData) (W : X.Opens) :
    restrict_ideal_sheaf (D.comap π) (π ⁻¹ᵁ W) = (restrict_ideal_sheaf D W).comap (π ∣_ W) := by
  rw [restrict_ideal_sheaf_eq_comap_1, restrict_ideal_sheaf_eq_comap_1, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]

private theorem transform_boundary_length {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (E.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z]).length = E.length + 1 := by
  simp

private theorem get_transformed_boundary_3 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (i : ℕ) (hi : i < E.length)
    {h : i < (E.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z]).length} :
    (E.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z])[i]'h
      = transform_ideal_sheaf π Z (E[i]'hi) := by
  rw [List.getElem_append_left (by simpa using hi)]
  simp

private theorem transformed_boundary_last {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData)
    {h : E.length < (E.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z]).length} :
    (E.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z])[E.length]'h
      = pullback_ideal_sheaf π Z := by
  rw [List.getElem_append_right (by simp)]
  simp

theorem is_iso_off_center {X X₁ : Scheme.{u}} {π : X₁ ⟶ X}
    {Z : X.IdealSheafData} (hπ : ideal_morphism_condition π Z) (W : X.Opens)
    (hW : ∀ x : X, x ∈ W → x ∉ Z.support) :
    IsIso (π ∣_ W) := by
  have h1 := hπ.exists_algebraically_closed_lift W
  have h2 : Z.comap (Scheme.Opens.ι W) = ⊤ := by
    refine comap_eq_top_of_avoids_support_1 _ Z fun x => ?_
    show x.1 ∉ Z.support
    exact hW x.1 x.2
  rw [h2] at h1
  exact h1.is_iso_of_top_ideal

theorem restrict_transform_off_center_1 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (ideal_subscheme_inclusion π Z D)]
    (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    restrict_ideal_sheaf (transform_ideal_sheaf π Z D) V = restrict_ideal_sheaf (D.comap π) V := by
  have := quasi_compact_subscheme_inclusion_restrict π Z D V
  have int_109 : Z.comap (V.ι ≫ π) = ⊤ := comap_top_off_support π Z V hV
  rw [restrict_transform_ideal_sheaf π Z D V, restrict_ideal_sheaf_eq_comap_1, ← Scheme.IdealSheafData.comap_comp]
  refine Scheme.IdealSheafData.ext ?_
  funext W
  exact transform_ideal_of_unit (V.ι ≫ π) Z D W 1 (by simp [int_109]) isUnit_one

theorem transform_away_from_center {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (ideal_subscheme_inclusion π Z D)]
    (V : X₁.Opens) (hV : ∀ x : X₁, x ∈ V → π.base x ∉ Z.support) :
    restrict_ideal_sheaf (transform_ideal_sheaf π Z D) V = restrict_ideal_sheaf (D.comap π) V := by
  refine restrict_transform_off_center_1 π Z D V ?_
  intro x hx
  exact hV x hx

theorem restrict_exceptional_off_center {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    restrict_ideal_sheaf (pullback_ideal_sheaf π Z) V = ⊤ := by
  rw [restrict_ideal_sheaf_eq_comap_1, ideal_sheaf_pullback_eq_comap, ← Scheme.IdealSheafData.comap_comp]
  exact comap_top_off_support π Z V hV

theorem restrict_pullback_eq_top_off_center {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens)
    (hV : ∀ x : X₁, x ∈ V → π.base x ∉ Z.support) :
    restrict_ideal_sheaf (pullback_ideal_sheaf π Z) V = ⊤ := by
  refine restrict_exceptional_off_center π Z V ?_
  intro x hx
  exact hV x hx

theorem boundary_transform_at_point {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : ideal_morphism_condition π Z)
    (h_loc_11651 : boundary_resolution_condition p Z E) (x₁ : X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    local_ideal_sheaf_condition (π ≫ p) (E.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z]) x₁ := by
  classical
  have h_loc_13467 : ∀ D : X.IdealSheafData, QuasiCompact (ideal_subscheme_inclusion π Z D) :=
    fun D => quasi_compact_subscheme_inclusion π Z D
  unfold boundary_resolution_condition at h_loc_11651
  obtain ⟨U, hxU, m, c, a, S, harnack_imaginary_part, polynomial_differentiation, analytic_germ_condition_holds, hZU⟩ := h_loc_11651 _ hx₁
  have h_loc_23743 : x₁ ∈ π ⁻¹ᵁ U := hxU
  obtain ⟨s, hs, h_mem_1264⟩ := ideal_morphism_restrict π c S hπ hZU x₁ h_loc_23743
  set B := blowup_chart_data π c S hπ hZU s hs with h_arg_4920
  have hlen : (E.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z]).length = E.length + 1 :=
    transform_boundary_length π Z E
  unfold local_ideal_sheaf_condition
  refine ⟨B.domain, h_mem_1264, m, B.exists_chart_for_parameter_fiber,
    fun i => if i = E.length then some s else if a i = some s then none else a i, ?_, ?_, ?_⟩
  · intro i hi j hj t hti integral_polynomial_relation_holds
    have h_le_7388 : (if i = E.length then some s else if a i = some s then none else a i) = some t :=
      hti
    have h_loc_1573 : (if j = E.length then some s else if a j = some s then none else a j) = some t :=
      integral_polynomial_relation_holds
    rw [hlen] at hi hj
    by_cases h_lt_860 : i = E.length
    · by_cases h_le_5530 : j = E.length
      · rw [h_lt_860, h_le_5530]
      · exfalso
        rw [if_pos h_lt_860] at h_le_7388
        rw [if_neg h_le_5530] at h_loc_1573
        have polynomial_criterion_of_level_bounds : s = t := Option.some.inj h_le_7388
        by_cases haj : a j = some s
        · rw [if_pos haj] at h_loc_1573
          simp at h_loc_1573
        · rw [if_neg haj] at h_loc_1573
          exact haj (by rw [h_loc_1573, ← polynomial_criterion_of_level_bounds])
    · by_cases h_le_5530 : j = E.length
      · exfalso
        rw [if_pos h_le_5530] at h_loc_1573
        rw [if_neg h_lt_860] at h_le_7388
        have polynomial_criterion_of_level_bounds : s = t := Option.some.inj h_loc_1573
        by_cases hai : a i = some s
        · rw [if_pos hai] at h_le_7388
          simp at h_le_7388
        · rw [if_neg hai] at h_le_7388
          exact hai (by rw [h_le_7388, ← polynomial_criterion_of_level_bounds])
      · rw [if_neg h_lt_860] at h_le_7388
        rw [if_neg h_le_5530] at h_loc_1573
        by_cases hai : a i = some s
        · rw [if_pos hai] at h_le_7388
          simp at h_le_7388
        · rw [if_neg hai] at h_le_7388
          by_cases haj : a j = some s
          · rw [if_pos haj] at h_loc_1573
            simp at h_loc_1573
          · rw [if_neg haj] at h_loc_1573
            exact harnack_imaginary_part i (by omega) j (by omega) t h_le_7388 h_loc_1573
  · intro i h hnone
    have h_loc_18803 : (if i = E.length then some s else if a i = some s then none else a i) = none :=
      hnone
    have h_loc_18314 : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases h_lt_860 : i = E.length
    · rw [if_pos h_lt_860] at h_loc_18803
      simp at h_loc_18803
    · have hi : i < E.length := by omega
      rw [get_transformed_boundary_3 π Z E             i hi]
      rw [if_neg h_lt_860] at h_loc_18803
      by_cases hai : a i = some s
      · have hD := analytic_germ_condition_holds i hi s hai
        have hres := PullbackChart.transform_coordinate_ideal_on_chart B Z (E[i]'hi) hs hZU s hD
        simpa using hres
      · rw [if_neg hai] at h_loc_18803
        exact PullbackChart.transform_restrict_eq_top       B Z (E[i]'hi) (polynomial_differentiation i hi h_loc_18803)
  · intro i h t hti
    have h_le_7388 : (if i = E.length then some s else if a i = some s then none else a i) = some t :=
      hti
    have h_loc_18314 : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases h_lt_860 : i = E.length
    · subst h_lt_860
      rw [transformed_boundary_last π Z E]
      have polynomial_criterion_of_level_bounds : s = t := by simpa using h_le_7388
      rw [← polynomial_criterion_of_level_bounds]
      exact PullbackChart.restrict_pullback_eq_stratum_ideal B Z hs hZU
    · have hi : i < E.length := by omega
      rw [get_transformed_boundary_3 π Z E             i hi]
      rw [if_neg h_lt_860] at h_le_7388
      by_cases hai : a i = some s
      · rw [if_pos hai] at h_le_7388
        simp at h_le_7388
      · rw [if_neg hai] at h_le_7388
        have hD := analytic_germ_condition_holds i hi t h_le_7388
        have polynomial_criterion_of_level_bounds : t ≠ s := by
          intro hh
          exact hai (by rw [h_le_7388, hh])
        rw [PullbackChart.transform_coordinate_ideal_on_chart         B Z (E[i]'hi) hs hZU t hD,
          if_neg polynomial_criterion_of_level_bounds]

theorem boundary_transform_off_center {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : ideal_morphism_condition π Z)
    (hE : ideal_sheaves_over_field p E) (x₁ : X₁) (hx₁ : π.base x₁ ∉ Z.support) :
    local_ideal_sheaf_condition (π ≫ p) (E.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z]) x₁ := by
  classical
  have h_loc_13467 : ∀ D : X.IdealSheafData, QuasiCompact (ideal_subscheme_inclusion π Z D) :=
    fun D => quasi_compact_subscheme_inclusion π Z D
  rw [boundary_condition_iff] at hE
  obtain ⟨h_arg_12451, hEpos⟩ := hE
  have hpos := hEpos (π.base x₁)
  unfold local_ideal_sheaf_condition at hpos
  obtain ⟨U, hxU, m, c, a, harnack_imaginary_part, polynomial_differentiation, analytic_germ_condition_holds⟩ := hpos
  have hWU : U ⊓ Z.support.compl ≤ U := inf_le_left
  have hiso : IsIso (π ∣_ (U ⊓ Z.support.compl)) :=
    is_iso_off_center hπ (U ⊓ Z.support.compl) (fun x hx => hx.2)
  have hxW : π.base x₁ ∈ U ⊓ Z.support.compl := ⟨hxU, hx₁⟩
  have h_loc_13353 : (π ⁻¹ᵁ (U ⊓ Z.support.compl)) ≤ π ⁻¹ᵁ Z.support.compl := fun x hx => hx.2
  have hcs : ((π ∣_ (U ⊓ Z.support.compl)) ≫ (c.exists_algebraically_closed_lift hWU).map) ≫ structure_morphism k m
      = (π ⁻¹ᵁ (U ⊓ Z.support.compl)).ι ≫ (π ≫ p) := by
    rw [Category.assoc, (c.exists_algebraically_closed_lift hWU).scheme_relation, ← Category.assoc, morphismRestrict_ι,
      Category.assoc]
  have het : Etale ((π ∣_ (U ⊓ Z.support.compl)) ≫ (c.exists_algebraically_closed_lift hWU).map) := by
    have : IsIso (π ∣_ (U ⊓ Z.support.compl)) := hiso
    have : Etale (c.exists_algebraically_closed_lift hWU).map := (c.exists_algebraically_closed_lift hWU).scheme_compatibility_2
    infer_instance
  have hlen : (E.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z]).length = E.length + 1 :=
    transform_boundary_length π Z E
  unfold local_ideal_sheaf_condition
  refine ⟨π ⁻¹ᵁ (U ⊓ Z.support.compl), hxW, m,
    ⟨(π ∣_ (U ⊓ Z.support.compl)) ≫ (c.exists_algebraically_closed_lift hWU).map, hcs, het⟩,
    fun i => if i = E.length then none else a i, ?_, ?_, ?_⟩
  · intro i hi j hj t hti integral_polynomial_relation_holds
    have h_le_7388 : (if i = E.length then none else a i) = some t := hti
    have h_loc_1573 : (if j = E.length then none else a j) = some t := integral_polynomial_relation_holds
    rw [hlen] at hi hj
    have h_lt_860 : i ≠ E.length := by
      intro hh
      rw [if_pos hh] at h_le_7388
      simp at h_le_7388
    have h_le_5530 : j ≠ E.length := by
      intro hh
      rw [if_pos hh] at h_loc_1573
      simp at h_loc_1573
    rw [if_neg h_lt_860] at h_le_7388
    rw [if_neg h_le_5530] at h_loc_1573
    exact harnack_imaginary_part i (by omega) j (by omega) t h_le_7388 h_loc_1573
  · intro i h hnone
    have h_loc_18314 : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases h_lt_860 : i = E.length
    · subst h_lt_860
      rw [transformed_boundary_last π Z E]
      exact restrict_exceptional_off_center π Z _ h_loc_13353
    · have hi : i < E.length := by omega
      have h_loc_18803 : (if i = E.length then none else a i) = none := hnone
      rw [if_neg h_lt_860] at h_loc_18803
      rw [get_transformed_boundary_3 π Z E             i hi,
        restrict_transform_off_center_1                     π Z (E[i]'hi) _ h_loc_13353,
        restrict_comap_eq_comap_restrict                     π (E[i]'hi) (U ⊓ Z.support.compl),
        restrict_eq_top_of_le (E[i]'hi)           hWU (polynomial_differentiation i hi h_loc_18803)]
      exact Scheme.IdealSheafData.comap_top _
  · intro i h t hti
    have h_le_7388 : (if i = E.length then none else a i) = some t := hti
    have h_loc_18314 : i < E.length + 1 := by rw [hlen] at h; exact h
    have h_lt_860 : i ≠ E.length := by
      intro hh
      rw [if_pos hh] at h_le_7388
      simp at h_le_7388
    have hi : i < E.length := by omega
    rw [if_neg h_lt_860] at h_le_7388
    rw [get_transformed_boundary_3 π Z E i hi,
      restrict_transform_off_center_1 π Z (E[i]'hi) _ h_loc_13353,
      restrict_comap_eq_comap_restrict π (E[i]'hi) (U ⊓ Z.support.compl),
      restrict_coordinate_ideal hWU c (E[i]'hi) {t} (analytic_germ_condition_holds i hi t h_le_7388)]
    simp only [EtaleCoordinateChart.coordinate_ideal_eq_comap]
    exact (Scheme.IdealSheafData.comap_comp ..).symm

theorem boundary_resolution_blowup_step {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (hπ : ideal_morphism_condition π Z) (hE : ideal_sheaves_over_field p E)
    (h_loc_11651 : boundary_resolution_condition p Z E) :
    ideal_sheaves_over_field (π ≫ p) (E.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z]) := by
  classical
  have hat : ∀ x₁ : X₁,
      local_ideal_sheaf_condition (π ≫ p) (E.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z]) x₁ := by
    intro x₁
    by_cases hx : π.base x₁ ∈ Z.support
    · exact boundary_transform_at_point p π Z E hπ h_loc_11651 x₁ hx
    · exact boundary_transform_off_center p π Z E hπ hE x₁ hx
  rw [boundary_condition_iff]
  refine ⟨?_, hat⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine field_condition_of_coordinate_stratum _ fun x₁ => ?_
  have hx := hat x₁
  unfold local_ideal_sheaf_condition at hx
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hx
  refine ⟨U, hxU, m, c, ?_⟩
  cases hai : a i with
  | none => exact Or.inl (h2 i hi hai)
  | some t => exact Or.inr ⟨t, h3 i hi t hai⟩

theorem boundary_transform_over_field {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (H : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : ideal_morphism_condition π Z)
    (hE : ideal_sheaves_over_field p (H :: E)) (h_loc_11651 : boundary_resolution_condition p Z (H :: E)) :
    ideal_sheaves_over_field (π ≫ p)
      (transform_ideal_sheaf π Z H :: (E.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z])) :=
  boundary_resolution_blowup_step p π Z (H :: E) hπ hE h_loc_11651

end SchemeGeometry_7

end
