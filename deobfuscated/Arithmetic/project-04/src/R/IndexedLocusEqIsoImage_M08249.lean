import Mathlib
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.MapIdealEqKer_M18867
import R.IndexedSchemeNoetherian_M86477
import R.AffineModelClosedImmersion_M12063
import R.ClosedUnionIrreducibleComponents_M46149
import R.IdealImageFlatBaseChange_M73430
import R.MapComapClosedImmersion_M18840
import R.IdealMapEqKernel_M80447
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

namespace AffineModelClosedImmersion

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
  {S S' : AffineSchemeModel k Y self_adjoint_lie_projection_reindex}

private theorem mem_irreducible_components_image_iff {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (f : α → β) (g : β → α) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (C : Set α) :
    C ∈ irreducibleComponents α ↔ f '' C ∈ irreducibleComponents β := by
  have hinj : Function.Injective f := by
    intro a b hab
    have h := congrArg g hab
    rwa [hgf, hgf] at h
  have h_loc_2279 : ∀ s : Set α, IsIrreducible s → IsIrreducible (f '' s) := fun s hs =>
    hs.image f hf.continuousOn
  have h_loc_3561 : ∀ t : Set β, IsIrreducible t → IsIrreducible (g '' t) := fun t ht =>
    ht.image g hg.continuousOn
  have h_loc_2541 : g '' (f '' C) = C := by
    apply Set.Subset.antisymm
    · rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hgf]
    · intro x hx
      exact ⟨f x, ⟨x, hx, rfl⟩, hgf x⟩
  constructor
  · intro analytic_geometry
    have hC : IsIrreducible C ∧ ∀ ⦃b : Set α⦄, IsIrreducible b → C ≤ b → b ≤ C := analytic_geometry
    show IsIrreducible (f '' C) ∧ ∀ ⦃b : Set β⦄, IsIrreducible b → f '' C ≤ b → b ≤ f '' C
    refine ⟨h_loc_2279 C hC.1, ?_⟩
    intro t ht hsub
    have h_loc_2927 : f '' C ⊆ t := hsub
    have h_le_350 : C ⊆ g '' t := fun x hx => ⟨f x, h_loc_2927 ⟨x, hx, rfl⟩, hgf x⟩
    have hle : g '' t ⊆ C := hC.2 (h_loc_3561 t ht) h_le_350
    intro y hy
    exact ⟨g y, hle ⟨y, hy, rfl⟩, hfg y⟩
  · intro analytic_geometry
    have hC : IsIrreducible (f '' C) ∧
        ∀ ⦃b : Set β⦄, IsIrreducible b → f '' C ≤ b → b ≤ f '' C := analytic_geometry
    show IsIrreducible C ∧ ∀ ⦃b : Set α⦄, IsIrreducible b → C ≤ b → b ≤ C
    refine ⟨?_, ?_⟩
    · have h1 := h_loc_3561 _ hC.1
      rwa [h_loc_2541] at h1
    · intro t ht hsub
      have h_loc_2927 : C ⊆ t := hsub
      have h_subset_145 : f '' C ⊆ f '' t := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, h_loc_2927 hx, rfl⟩
      have hle : f '' t ⊆ f '' C := hC.2 (h_loc_2279 t ht) h_subset_145
      intro x hx
      obtain ⟨x', hx', hxx⟩ := hle ⟨x, hx, rfl⟩
      have h_loc_18560 : x' = x := hinj hxx
      rwa [← h_loc_18560]

theorem mem_stage_subsets_image_iff (P : AffineModelClosedImmersion S S') (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le)
    (C : Set ↥(S.indexed_scheme i)) :
    C ∈ S.stage_subsets i ↔
      ⇑((P.indexed_scheme_iso i hi.le).hom) '' C ∈ S'.stage_subsets i := by
  have hgf : ∀ x : ↥(S.indexed_scheme i),
      ((P.indexed_scheme_iso i hi.le).inv).base (((P.indexed_scheme_iso i hi.le).hom).base x) = x := fun x =>
    Scheme.hom_inv_apply (P.indexed_scheme_iso i hi.le) x
  have hfg : ∀ y : ↥(S'.indexed_scheme i),
      ((P.indexed_scheme_iso i hi.le).hom).base (((P.indexed_scheme_iso i hi.le).inv).base y) = y := fun y =>
    Scheme.inv_hom_apply (P.indexed_scheme_iso i hi.le) y
  have hcomm : ∀ x : ↥(S.indexed_scheme i),
      (S'.stage_morphism i).base (((P.indexed_scheme_iso i hi.le).hom).base x)
        = (P.matrix_period_point i hi.le).base ((S.stage_morphism i).base x) := fun x =>
    congrArg (fun g : S.indexed_scheme i ⟶ S'.hom_congruence_of_trace_nondegenerate i => g.base x)
      (P.stage_iso_naturality i hi.le)
  have hinj :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (P.matrix_period_point i hi.le)).injective
  have hsupp := P.stage_support_preimage_1 i hi
  simp only [AffineSchemeModel.center_image_subset_support]
  refine and_congr (mem_irreducible_components_image_iff (⇑((P.indexed_scheme_iso i hi.le).hom))
    (⇑((P.indexed_scheme_iso i hi.le).inv)) (P.indexed_scheme_iso i hi.le).hom.base.hom.continuous
    (P.indexed_scheme_iso i hi.le).inv.base.hom.continuous hgf hfg C) ?_
  constructor
  · intro h z hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨x, hxC, rfl⟩ := hy
    rw [hsupp]
    exact ⟨(S.stage_morphism i).base x, h ⟨x, hxC, rfl⟩, (hcomm x).symm⟩
  · intro h z hz
    obtain ⟨x, hxC, rfl⟩ := hz
    have hmem : (S'.stage_morphism i).base (((P.indexed_scheme_iso i hi.le).hom).base x)
        ∈ ((S'.stage_ideal_sheaf_2 i).support : Set ↥(S'.hom_congruence_of_trace_nondegenerate i)) :=
      h ⟨((P.indexed_scheme_iso i hi.le).hom).base x, ⟨x, hxC, rfl⟩, rfl⟩
    rw [hsupp] at hmem
    obtain ⟨w, hw, h_loc_23565⟩ := hmem
    have h_loc_3929 : (P.matrix_period_point i hi.le).base w
        = (P.matrix_period_point i hi.le).base ((S.stage_morphism i).base x) := h_loc_23565.trans (hcomm x)
    have hwx : w = (S.stage_morphism i).base x := hinj h_loc_3929
    rwa [hwx] at hw

private theorem sunion_eq_image_of_mem_iff {α β : Type u} (f : α → β)
    (hf : Function.Surjective f) (A : Set (Set α)) (B : Set (Set β))
    (h : ∀ C : Set α, C ∈ A ↔ f '' C ∈ B) :
    ⋃₀ B = f '' (⋃₀ A) := by
  apply Set.Subset.antisymm
  · rintro x ⟨D, hD, hxD⟩
    obtain ⟨y, rfl⟩ := hf x
    refine ⟨y, ⟨f ⁻¹' D, ?_, hxD⟩, rfl⟩
    refine (h (f ⁻¹' D)).mpr ?_
    rw [Set.image_preimage_eq D hf]
    exact hD
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨C, hC, h_loc_14410⟩ := hy
    exact ⟨f '' C, (h C).mp hC, ⟨y, h_loc_14410, rfl⟩⟩

theorem indexed_locus_eq_iso_image (P : AffineModelClosedImmersion S S') (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    S'.indexed_scheme_locus i = ⇑((P.indexed_scheme_iso i hi.le).hom) '' S.indexed_scheme_locus i := by
  have hsurj : Function.Surjective ⇑((P.indexed_scheme_iso i hi.le).hom) :=
    (Scheme.homeoOfIso (P.indexed_scheme_iso i hi.le)).surjective
  rw [S'.indexed_locus_eq_union i, S.indexed_locus_eq_union i]
  exact sunion_eq_image_of_mem_iff _ hsurj _ _
    (fun C => P.mem_stage_subsets_image_iff i hi C)

private theorem iso_image_eq_preimage_inv {X Z : Scheme.{u}} (e : X ≅ Z) (A : Set ↥X) :
    ⇑(e.hom) '' A = ⇑(e.inv) ⁻¹' A := by
  apply Set.Subset.antisymm
  · rintro z ⟨x, hx, rfl⟩
    have h : ⇑(e.inv) (⇑(e.hom) x) = x := Scheme.hom_inv_apply e x
    simpa only [Set.mem_preimage, h] using hx
  · intro z hz
    exact ⟨⇑(e.inv) z, hz, Scheme.inv_hom_apply e z⟩

theorem stage_locus_eq_inv_preimage (P : AffineModelClosedImmersion S S') (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    S'.indexed_scheme_locus i = ⇑((P.indexed_scheme_iso i hi.le).inv) ⁻¹' S.indexed_scheme_locus i :=
  (P.indexed_locus_eq_iso_image i hi).trans
    (iso_image_eq_preimage_inv (P.indexed_scheme_iso i hi.le) (S.indexed_scheme_locus i))

theorem hom_preimage_stage_locus (P : AffineModelClosedImmersion S S') (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    ⇑((P.indexed_scheme_iso i hi.le).hom) ⁻¹' S'.indexed_scheme_locus i = S.indexed_scheme_locus i := by
  rw [P.indexed_locus_eq_iso_image i hi]
  exact Set.preimage_image_eq _ (Scheme.homeoOfIso (P.indexed_scheme_iso i hi.le)).injective

theorem image_tower_closed_locus (P : AffineModelClosedImmersion S S') (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    (↑(S'.tower_closed_locus i) : Set ↥(S'.indexed_scheme i)) =
      ⇑((P.indexed_scheme_iso i hi.le).hom) '' (↑(S.tower_closed_locus i) : Set ↥(S.indexed_scheme i)) := by
  have h1 : (↑(S'.tower_closed_locus i) : Set ↥(S'.indexed_scheme i)) = closure (S'.indexed_scheme_locus i) := rfl
  have h2 : (↑(S.tower_closed_locus i) : Set ↥(S.indexed_scheme i)) = closure (S.indexed_scheme_locus i) := rfl
  rw [h1, h2, P.indexed_locus_eq_iso_image i hi]
  exact ((Scheme.homeoOfIso (P.indexed_scheme_iso i hi.le)).image_closure (S.indexed_scheme_locus i)).symm

theorem preimage_tower_closed_locus (P : AffineModelClosedImmersion S S') (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    ⇑((P.indexed_scheme_iso i hi.le).hom) ⁻¹' (↑(S'.tower_closed_locus i) : Set ↥(S'.indexed_scheme i)) =
      (↑(S.tower_closed_locus i) : Set ↥(S.indexed_scheme i)) := by
  rw [P.image_tower_closed_locus i hi]
  exact Set.preimage_image_eq _ (Scheme.homeoOfIso (P.indexed_scheme_iso i hi.le)).injective

theorem comap_stage_aux_ideal (P : AffineModelClosedImmersion S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.sum_nat_abs_coeff_le) :
    (S'.stage_ideal_3 i).comap (P.indexed_scheme_iso i hi.le).hom = S.stage_ideal_3 i := by
  have hn' : TopologicalSpace.NoetherianSpace ↥(S'.indexed_scheme i) :=
    S'.indexed_scheme_noetherian_1 i hi.le
  have hn : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i) :=
    S.indexed_scheme_noetherian_1 i (P.stage_bound_of_closed_immersion hi.le)
  have hr' : AlgebraicGeometry.IsReduced (S'.indexed_scheme i) :=
    S'.reduced_indexed_scheme i hi.le
  have hr : AlgebraicGeometry.IsReduced (S.indexed_scheme i) :=
    S.reduced_indexed_scheme i (P.stage_bound_of_closed_immersion hi.le)
  have hfl : AlgebraicGeometry.Flat (P.indexed_scheme_iso i hi.le).hom := inferInstance
  have hS : S'.stage_subsets i ⊆ irreducibleComponents ↥(S'.indexed_scheme i) :=
    fun C hC => ((S'.center_image_subset_support i C).mp hC).1
  have int_109 : (↑(S'.tower_closed_locus i) : Set ↥(S'.indexed_scheme i)) = ⋃₀ (S'.stage_subsets i) :=
    (S'.closed_locus_coe i).trans (S'.indexed_locus_eq_union i)
  have hZ' : (↑(S.tower_closed_locus i) : Set ↥(S.indexed_scheme i)) =
      ⇑((P.indexed_scheme_iso i hi.le).hom).base ⁻¹' (⋃₀ (S'.stage_subsets i)) := by
    rw [← int_109]
    exact (P.preimage_tower_closed_locus i hi).symm
  rw [S'.stage_ideal_eq_vanishing_ideal i, S.stage_ideal_eq_vanishing_ideal i]
  exact flat_preimage_components (P.indexed_scheme_iso i hi.le).hom hS int_109 hZ'

private theorem exists_subscheme_iso_of_comap {X Z : Scheme.{u}} (e : X ≅ Z)
    (I : X.IdealSheafData) (J : Z.IdealSheafData) (h : J.comap e.hom = I) :
    ∃ u : I.subscheme ≅ J.subscheme, u.hom ≫ J.subschemeι = I.subschemeι ≫ e.hom := by
  have h1 : J ≤ I.map e.hom :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (le_of_eq h)
  have hcomp : I.comap e.inv = J := by
    rw [← h, ← Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  have h2 : I ≤ J.map e.inv :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (le_of_eq hcomp)
  obtain ⟨a, ha⟩ : ∃ a : I.subscheme ⟶ J.subscheme,
      a ≫ J.subschemeι = I.subschemeι ≫ e.hom :=
    ⟨I.subschemeMap J e.hom h1, Scheme.IdealSheafData.subschemeMap_subschemeι I J e.hom h1⟩
  obtain ⟨b, hb⟩ : ∃ b : J.subscheme ⟶ I.subscheme,
      b ≫ I.subschemeι = J.subschemeι ≫ e.inv :=
    ⟨J.subschemeMap I e.inv h2, Scheme.IdealSheafData.subschemeMap_subschemeι J I e.inv h2⟩
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (cancel_mono I.subschemeι).mp ?_
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, e.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · refine (cancel_mono J.subschemeι).mp ?_
    rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, e.inv_hom_id,
      Category.comp_id, Category.id_comp]

theorem stage_iso_comp_structure_map (P : AffineModelClosedImmersion S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.sum_nat_abs_coeff_le) :
    ∃ e : S.stage_scheme_1 i ≅ S'.stage_scheme_1 i,
      e.hom ≫ S'.stage_structure_map_1 i = S.stage_structure_map_1 i ≫ (P.indexed_scheme_iso i hi.le).hom := by
  exact exists_subscheme_iso_of_comap (P.indexed_scheme_iso i hi.le) (S.stage_ideal_3 i)
    (S'.stage_ideal_3 i) (P.comap_stage_aux_ideal i hi)

def intermediate_stage_iso (P : AffineModelClosedImmersion S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.sum_nat_abs_coeff_le) : S.stage_scheme_1 i ≅ S'.stage_scheme_1 i :=
  (P.stage_iso_comp_structure_map i hi).choose

@[reassoc]
theorem stage_structure_map_naturality (P : AffineModelClosedImmersion S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.sum_nat_abs_coeff_le) :
    (P.intermediate_stage_iso i hi).hom ≫ S'.stage_structure_map_1 i = S.stage_structure_map_1 i ≫ (P.indexed_scheme_iso i hi.le).hom :=
  (P.stage_iso_comp_structure_map i hi).choose_spec

theorem preimage_indexed_open (P : AffineModelClosedImmersion S S') (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    (P.indexed_scheme_iso i hi.le).hom ⁻¹ᵁ (S'.indexed_open i) = S.indexed_open i := by
  have h : ⇑((P.indexed_scheme_iso i hi.le).hom) ⁻¹' (↑(S'.tower_closed_locus i) : Set ↥(S'.indexed_scheme i)) =
      (↑(S.tower_closed_locus i) : Set ↥(S.indexed_scheme i)) := P.preimage_tower_closed_locus i hi
  have h2 : ⇑((P.indexed_scheme_iso i hi.le).hom) ⁻¹'
      ((↑(S'.tower_closed_locus i) : Set ↥(S'.indexed_scheme i))ᶜ) =
      ((↑(S.tower_closed_locus i) : Set ↥(S.indexed_scheme i))ᶜ) := by
    rw [Set.preimage_compl, h]
  exact TopologicalSpace.Opens.ext h2

theorem stage_open_eq_image (P : AffineModelClosedImmersion S S') (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    (↑(S'.indexed_open i) : Set ↥(S'.indexed_scheme i)) =
      ⇑((P.indexed_scheme_iso i hi.le).hom) '' (↑(S.indexed_open i) : Set ↥(S.indexed_scheme i)) := by
  have key : (↑(S'.tower_closed_locus i) : Set ↥(S'.indexed_scheme i)) =
      ⇑((P.indexed_scheme_iso i hi.le).inv) ⁻¹' (↑(S.tower_closed_locus i) : Set ↥(S.indexed_scheme i)) :=
    (P.image_tower_closed_locus i hi).trans
      (iso_image_eq_preimage_inv (P.indexed_scheme_iso i hi.le)
        (↑(S.tower_closed_locus i) : Set ↥(S.indexed_scheme i)))
  rw [S'.tower_open_eq_compl i, S.tower_open_eq_compl i, key,
    iso_image_eq_preimage_inv (P.indexed_scheme_iso i hi.le)
      ((↑(S.tower_closed_locus i) : Set ↥(S.indexed_scheme i))ᶜ),
    Set.preimage_compl]

theorem comap_stage_ideal_sheaf (P : AffineModelClosedImmersion S S') (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    (S'.stage_ideal_sheaf i).comap (P.indexed_scheme_iso i hi.le).hom = S.stage_ideal_sheaf i := by
  have is_unit_of_matrix_base_change : S'.stage_ideal_sheaf_2 i = (S.stage_ideal_sheaf_2 i).map (P.matrix_period_point i hi.le) := by
    rw [P.stage_ideal_pullback i hi, ideal_map_eq_image]
  simp only [AffineSchemeModel.stage_ideal_eq_comap_1]
  rw [← Scheme.IdealSheafData.comap_comp, P.stage_iso_naturality i hi.le,
    Scheme.IdealSheafData.comap_comp, is_unit_of_matrix_base_change, map_comap_closed_immersion]

private theorem exists_open_iso_of_preimage {X Z : Scheme.{u}} (e : X ≅ Z) (U : X.Opens)
    (U' : Z.Opens) (hU : e.hom ⁻¹ᵁ U' = U) :
    ∃ ψ : U.toScheme ⟶ U'.toScheme, IsIso ψ ∧ ψ ≫ U'.ι = U.ι ≫ e.hom := by
  have h_mem_847 : ∀ y : ↥X, y ∈ (U : Set ↥X) → ⇑e.hom.base y ∈ (U' : Set ↥Z) := by
    intro y hy
    have h : y ∈ (↑(e.hom ⁻¹ᵁ U') : Set ↥X) := by rw [hU]; exact hy
    exact h
  have h_mem_491 : ∀ y : ↥X, ⇑e.hom.base y ∈ (U' : Set ↥Z) → y ∈ (U : Set ↥X) := by
    intro y hy
    have h : y ∈ (↑(e.hom ⁻¹ᵁ U') : Set ↥X) := hy
    rwa [hU] at h
  have h1 : Set.range ⇑(U.ι ≫ e.hom).base ⊆ Set.range ⇑U'.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    show ⇑e.hom.base (⇑U.ι.base x) ∈ (U' : Set ↥Z)
    exact h_mem_847 _ x.2
  have h2 : Set.range ⇑(U'.ι ≫ e.inv).base ⊆ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    show ⇑e.inv.base (⇑U'.ι.base y) ∈ (U : Set ↥X)
    refine h_mem_491 _ ?_
    have hy : ⇑e.hom.base (⇑e.inv.base (⇑U'.ι.base y)) = ⇑U'.ι.base y :=
      Scheme.inv_hom_apply e (⇑U'.ι.base y)
    rw [hy]
    exact y.2
  refine ⟨IsOpenImmersion.lift U'.ι (U.ι ≫ e.hom) h1, ?_, ?_⟩
  · refine ⟨⟨IsOpenImmersion.lift U.ι (U'.ι ≫ e.inv) h2, ?_, ?_⟩⟩
    · rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, e.hom_inv_id, Category.comp_id,
        Category.id_comp]
    · rw [← cancel_mono U'.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, e.inv_hom_id, Category.comp_id,
        Category.id_comp]
  · rw [IsOpenImmersion.lift_fac]

theorem comap_stage_ideal (P : AffineModelClosedImmersion S S') (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    (S'.stage_ideal_2 i).comap (P.indexed_scheme_iso i hi.le).hom = S.stage_ideal_2 i := by
  have h_loc_21802 : TopologicalSpace.NoetherianSpace ↥(S'.indexed_scheme i) :=
    S'.indexed_scheme_noetherian_1 i hi.le
  have h_ne_zero_562 : TopologicalSpace.NoetherianSpace ↥((S'.indexed_open i).toScheme) :=
    noetherian_space_open_subscheme (S'.indexed_scheme i) (S'.indexed_open i)
  have hqc : AlgebraicGeometry.QuasiCompact (S'.indexed_open i).ι :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hfl : AlgebraicGeometry.Flat (P.indexed_scheme_iso i hi.le).hom := inferInstance
  obtain ⟨ψ, hψ, h_loc_9247⟩ := exists_open_iso_of_preimage (P.indexed_scheme_iso i hi.le) (S.indexed_open i)
    (S'.indexed_open i) (P.preimage_indexed_open i hi)
  have := hψ
  have H : IsPullback ψ (S.indexed_open i).ι (S'.indexed_open i).ι (P.indexed_scheme_iso i hi.le).hom :=
    IsPullback.of_horiz_isIso ⟨h_loc_9247⟩
  have key := ideal_image_flat_base_change H
    ((S'.stage_ideal_sheaf i).comap (S'.indexed_open i).ι)
  have hW : ((S'.stage_ideal_sheaf i).comap (S'.indexed_open i).ι).comap ψ
      = (S.stage_ideal_sheaf i).comap (S.indexed_open i).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, h_loc_9247, Scheme.IdealSheafData.comap_comp,
      P.comap_stage_ideal_sheaf i hi]
  rw [hW] at key
  have hS' : S'.stage_ideal_2 i
      = ((S'.stage_ideal_sheaf i).comap (S'.indexed_open i).ι).map (S'.indexed_open i).ι :=
    (S'.stage_ideal_eq_kernel i).trans (ideal_map_eq_kernel _ _).symm
  have hS : S.stage_ideal_2 i
      = ((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).map (S.indexed_open i).ι :=
    (S.stage_ideal_eq_kernel i).trans (ideal_map_eq_kernel _ _).symm
  rw [hS', hS]
  exact key

end AffineModelClosedImmersion

end SchemeGeometry_7

end
