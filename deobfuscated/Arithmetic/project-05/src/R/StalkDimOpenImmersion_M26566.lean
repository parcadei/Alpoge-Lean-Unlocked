import Mathlib
import R.SchemeResolutionProperty_M25534
import R.PullbackChart_M53536
import R.SchemeResolution_M84029
import R.TransformBoundaryLength_M82921
import R.EtaleCoordinateChart_M97060
import R.StalkDimensionLeSchemeDimension_M90391
import R.KrullDimensionLtTop_M30102
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

theorem stalk_dim_open_immersion {Y W : Scheme.{u}} (g : Y ⟶ W)
    [AlgebraicGeometry.IsOpenImmersion g] (y : Y) :
    ringKrullDim (Y.presheaf.stalk y) = ringKrullDim (W.presheaf.stalk (g.base y)) := by
  have : IsIso (g.stalkMap y) := inferInstance
  have e : (W.presheaf.stalk (g.base y)) ≅ (Y.presheaf.stalk y) := asIso (g.stalkMap y)
  exact (ringKrullDim_eq_of_ringEquiv e.commRingCatIsoToRingEquiv).symm

theorem noetherian_stalk_of_etale {Y W : Scheme.{u}} (g : Y ⟶ W)
    [AlgebraicGeometry.IsOpenImmersion g] (y : Y)
    [IsNoetherianRing (W.presheaf.stalk (g.base y))] :
    IsNoetherianRing (Y.presheaf.stalk y) := by
  have hiso : IsIso (g.stalkMap y) := inferInstance
  exact isNoetherianRing_of_ringEquiv _
    (CategoryTheory.asIso (g.stalkMap y)).commRingCatIsoToRingEquiv

theorem stalk_dim_le_chart_rank {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsLocallyNoetherian Y]
    {U : Y.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (y : Y) (hy : y ∈ U) :
    ringKrullDim (Y.presheaf.stalk y) ≤ ((m : ℕ∞) : WithBot ℕ∞) := by
  have := c.scheme_compatibility_2
  have hbase : U.ι.base (⟨y, hy⟩ : ↥U) = y := rfl
  have h0 : IsNoetherianRing (Y.presheaf.stalk (U.ι.base (⟨y, hy⟩ : ↥U))) := by
    rw [hbase]
    exact inferInstance
  have h1 : IsNoetherianRing (U.toScheme.presheaf.stalk (⟨y, hy⟩ : ↥U)) :=
    noetherian_stalk_of_etale U.ι (⟨y, hy⟩ : ↥U)
  have h2 := stalk_dimension_bound c.map (⟨y, hy⟩ : ↥U)
  have h3 := stalk_dim_open_immersion U.ι (⟨y, hy⟩ : ↥U)
  rw [hbase] at h3
  rw [← h3]
  exact h2

theorem chart_rank_le_dimension {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (hU : (U : Set X).Nonempty) :
    ((m : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim ↥X := by
  have : AlgebraicGeometry.Etale c.map := c.scheme_compatibility_2
  have : AlgebraicGeometry.IsLocallyNoetherian X :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨x0, hx0⟩ := hU
  obtain ⟨V, h_loc_11180, hxv, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := U.toScheme) (x := ⟨x0, hx0⟩) (U := ⊤) trivial
  obtain ⟨y, hy⟩ := exists_closed_point_open V h_loc_11180 ⟨_, hxv⟩
  have he1 : AlgebraicGeometry.Etale (Scheme.Opens.ι V) := inferInstance
  have intertwine_transformed_operator : AlgebraicGeometry.Etale (V.ι ≫ c.map) := inferInstance
  have : IsNoetherianRing (X.presheaf.stalk ((V.ι ≫ U.ι).base y)) := inferInstance
  have : IsNoetherianRing (V.toScheme.presheaf.stalk y) :=
    noetherian_stalk_of_etale (V.ι ≫ U.ι) y
  calc ((m : ℕ∞) : WithBot ℕ∞)
      = ringKrullDim (V.toScheme.presheaf.stalk y) :=
        (etale_closed_point_stalk (V.ι ≫ c.map) y hy).symm
    _ = ringKrullDim (X.presheaf.stalk ((V.ι ≫ U.ι).base y)) :=
        stalk_dim_open_immersion (V.ι ≫ U.ι) y
    _ ≤ topologicalKrullDim ↥X :=
        stalk_dimension_le_scheme_dimension X ((V.ι ≫ U.ι).base y)

theorem stalk_dim_eq_of_projection {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (hπ : ideal_morphism_condition π Z) (x₁ : X₁) (hx₁ : π.base x₁ ∉ Z.support) :
    ringKrullDim (X₁.presheaf.stalk x₁) = ringKrullDim (X.presheaf.stalk (π.base x₁)) := by
  obtain ⟨W, h_loc_15393⟩ : ∃ W : X.Opens, (W : Set X) = (Z.support : Set X)ᶜ :=
    ⟨⟨(Z.support : Set X)ᶜ, Z.support.2.isOpen_compl⟩, rfl⟩
  have hW : ∀ x : X, x ∈ W → x ∉ Z.support := by
    intro x hxm
    have h2 : x ∈ (W : Set X) := hxm
    rw [h_loc_15393] at h2
    exact h2
  have hxW : π.base x₁ ∈ W := by
    have h2 : π.base x₁ ∈ (Z.support : Set X)ᶜ := hx₁
    rw [← h_loc_15393] at h2
    exact h2
  have hx : x₁ ∈ π ⁻¹ᵁ W := hxW
  have hiso : IsIso (π ∣_ W) := is_iso_off_center hπ W hW
  have h_loc_16264 : AlgebraicGeometry.IsOpenImmersion (π ∣_ W) := inferInstance
  have e1 := stalk_dim_open_immersion (Scheme.Opens.ι (π ⁻¹ᵁ W))
    (⟨x₁, hx⟩ : ↥(π ⁻¹ᵁ W))
  have e2 := stalk_dim_open_immersion ((π ∣_ W) ≫ Scheme.Opens.ι W)
    (⟨x₁, hx⟩ : ↥(π ⁻¹ᵁ W))
  rw [morphismRestrict_ι] at e2
  exact e1.symm.trans e2

theorem boundary_resolution_pullback {k : Type u} [Field k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_loc_11651 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z) :
    topologicalKrullDim ↥X₁ ≤ topologicalKrullDim ↥X := by
  have h_le_5481 : AlgebraicGeometry.IsLocallyNoetherian X :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian p
  have h_loc_19186 : AlgebraicGeometry.IsLocallyNoetherian X₁ :=
    locally_noetherian_of_ideal_morphism π Z hπ
  refine krull_dim_le_of_stalk X₁ _ ?_
  intro x₁
  by_cases hx : π.base x₁ ∈ Z.support
  · obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := h_loc_11651.exists_siegel_combination_matrix hx
    have hxU : x₁ ∈ π ⁻¹ᵁ U := hU
    obtain ⟨s, hs, hmem⟩ := ideal_morphism_restrict π c S hπ h4 x₁ hxU
    have hle := stalk_dim_le_chart_rank (π ≫ p)
      (blowup_chart_data π c S hπ h4 s hs).exists_chart_for_parameter_fiber x₁ hmem
    refine hle.trans ?_
    exact chart_rank_le_dimension p c ⟨π.base x₁, hU⟩
  · rw [stalk_dim_eq_of_projection π Z hπ x₁ hx]
    exact stalk_dimension_le_scheme_dimension X (π.base x₁)

private theorem finite_dim_to_nat_mono {a b : WithBot ℕ∞} (hab : a ≤ b) (hb : b < ⊤) :
    encode_extended_order a ≤ encode_extended_order b := by
  revert hab hb
  induction a using WithBot.recBotCoe with
  | bot =>
      intro _ _
      rw [dimension_index_bot]
      exact Nat.zero_le _
  | coe x =>
      induction b using WithBot.recBotCoe with
      | bot =>
          intro hab _
          exact absurd (le_bot_iff.mp hab) (by simp)
      | coe y =>
          intro hab hb
          have hy : y ≠ ⊤ := fun h => hb.ne (by simp [h])
          obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hy
          have hxy : x ≤ ((n : ℕ) : ℕ∞) := WithBot.coe_le_coe.mp hab
          have hx : x ≠ ⊤ := by
            intro h
            rw [h, top_le_iff] at hxy
            exact absurd hxy (by simp)
          obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hx
          have hmn : m ≤ n := by exact_mod_cast hxy
          rw [succ_bound_coe, succ_bound_coe]
          have h1 : ((m : ℕ) : ℕ∞).toNat = m := by simp
          have h2 : ((n : ℕ) : ℕ∞).toNat = n := by simp
          omega

theorem boundary_transform_quasi_compact {k : Type u} [Field k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_loc_11651 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z) :
    scheme_complexity X₁ ≤ scheme_complexity X := by
  have h1 : topologicalKrullDim ↥X₁ ≤ topologicalKrullDim ↥X :=
    boundary_resolution_pullback p π Z E h_loc_11651 hπ
  have h2 : topologicalKrullDim ↥X < ⊤ :=
    topological_dimension_lt_top p inferInstance inferInstance
  simp only [scheme_complexity_eq]
  exact finite_dim_to_nat_mono h1 h2

end SchemeGeometry_7
