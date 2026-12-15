import Mathlib
import R.IsNoetherianOfIdealMorphism_M73586
import R.TransitionIsBlowup_M98547
import R.IdealSheafPullbackEqComap_M66304
import R.LaurentCoefficientBound_M09965
import R.EtaleCoordinateChart_M97060
import R.IdealBoundaryOfSmoothCenter_M97966
import R.MemOrderAtLeastLocus_M29553
import R.DifferentialBasisOfUnitDet_M20108
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M91027
import R.MarkedIdealReductionOfTwoLe_M44920
import R.SmoothCenterHypotheses_M37205
import R.BddAboveOfOrderBound_M63285
import R.BoundaryAdjustedIdealEqOfUnique_M50169
import R.BoundaryIdealFactorization_M28420
import R.ExistsRootReflectionMatrix_M99844
import R.BoundaryOrderEqOne_M83030
import R.BoundaryIntersectionBounds_M42939
import R.IntegralLieBracketBasis_M20838
import R.MonomialIdealFactorization_M04777
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.SemilinearDegreeTransfer_M95436
import R.StructureMorphismZero_M25883
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.SchemeResolutionCriterion_M45287
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

section local_section_analytic_derivative_condition

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {N : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

def IdealBoundarySequence.exceptional_ideal_transform (s : IdealBoundarySequence p N μ E) (M : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (s.extend_by_product i).IdealSheafData
  | 0 => M.comap s.isoZero.hom
  | i + 1 =>
      (IdealBoundarySequence.exceptional_ideal_transform s M m i).comap (s.transition_map i) * s.exists_nonzero_poly_vanishing_on_exceptional i ^ (μ - m)

@[simp]
theorem IdealBoundarySequence.initial_ideal_eq_comap (s : IdealBoundarySequence p N μ E) (M : X.IdealSheafData)
    (m : ℕ) : IdealBoundarySequence.exceptional_ideal_transform s M m 0 = M.comap s.isoZero.hom :=
  rfl

@[simp]
theorem IdealBoundarySequence.boundary_transform_succ (s : IdealBoundarySequence p N μ E) (M : X.IdealSheafData)
    (m i : ℕ) :
    IdealBoundarySequence.exceptional_ideal_transform s M m (i + 1) =
      (IdealBoundarySequence.exceptional_ideal_transform s M m i).comap (s.transition_map i) * s.exists_nonzero_poly_vanishing_on_exceptional i ^ (μ - m) :=
  rfl

def IdealBoundarySequence.controlled_transform_1 (s : IdealBoundarySequence p N μ E) (I : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (s.extend_by_product i).IdealSheafData
  | 0 => I.comap s.isoZero.hom
  | i + 1 =>
      semilinear_degree_transfer ((IdealBoundarySequence.controlled_transform_1 s I m i).comap (s.transition_map i)) (s.exists_nonzero_poly_vanishing_on_exceptional i) m

@[simp]
theorem IdealBoundarySequence.controlled_transform_zero (s : IdealBoundarySequence p N μ E) (I : X.IdealSheafData)
    (m : ℕ) : IdealBoundarySequence.controlled_transform_1 s I m 0 = I.comap s.isoZero.hom :=
  rfl

@[simp]
theorem IdealBoundarySequence.tower_transition_ideal_transform (s : IdealBoundarySequence p N μ E) (I : X.IdealSheafData)
    (m i : ℕ) :
    IdealBoundarySequence.controlled_transform_1 s I m (i + 1) =
      semilinear_degree_transfer ((IdealBoundarySequence.controlled_transform_1 s I m i).comap (s.transition_map i)) (s.exists_nonzero_poly_vanishing_on_exceptional i) m :=
  rfl

end local_section_analytic_derivative_condition

section Transport

variable {A B : Scheme.{u}}

private theorem support_comap_eq_preimage_1 {A' B' : Scheme.{u}} (f : A' ⟶ B') (I : B'.IdealSheafData) :
    (↑(I.comap f).support : Set ↥A') = ⇑f.base ⁻¹' (↑I.support : Set ↥B') := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
  rfl

private theorem comap_one {A' B' : Scheme.{u}} (f : A' ⟶ B') :
    (1 : B'.IdealSheafData).comap f = 1 := by
  simp

private theorem support_mul_subset_union {Y : Scheme.{u}} (P Q : Y.IdealSheafData) :
    (↑(P * Q).support : Set ↥Y) ⊆ (↑P.support : Set ↥Y) ∪ (↑Q.support : Set ↥Y) := by
  rw [Scheme.IdealSheafData.support_mul]
  exact Set.Subset.rfl

private theorem support_pow_subset {Y : Scheme.{u}} (P : Y.IdealSheafData) (n : ℕ) :
    (↑(P ^ n).support : Set ↥Y) ⊆ (↑P.support : Set ↥Y) := by
  rcases eq_or_ne n 0 with rfl | hn
  · intro x hx
    have h1 : ideal_sheaf_stalk (P ^ 0) x = ⊤ := by
      rw [ideal_stalk_pow, pow_zero, ← Ideal.one_eq_top]
    exact absurd h1 ((mem_support_iff_stalk_ne_top (P ^ 0) x).1 hx)
  · rw [Scheme.IdealSheafData.support_pow]
    exact hn

private theorem support_subset_mul_right {Y : Scheme.{u}} (P Q : Y.IdealSheafData) :
    (↑Q.support : Set ↥Y) ⊆ (↑(P * Q).support : Set ↥Y) := by
  rw [Scheme.IdealSheafData.support_mul]
  exact Set.subset_union_right

private theorem component_of_maximal_irreducible {Y : Scheme.{u}} {C S : Set ↥Y} (h1 : IsIrreducible C)
    (h2 : C ⊆ S) (h3 : ∀ C', IsIrreducible C' → C' ⊆ S → C ⊆ C' → C' ⊆ C) :
    scheme_subset_condition C S := by
  unfold scheme_subset_condition
  exact ⟨h1, h2, fun C' hC' h_le_3758 h_arg_6628 => Set.Subset.antisymm (h3 C' hC' h_arg_6628 h_le_3758) h_le_3758⟩

private theorem irreducible_component_characterization {Y : Scheme.{u}} {C S : Set ↥Y} (h : scheme_subset_condition C S) :
    IsIrreducible C ∧ C ⊆ S ∧ ∀ C', IsIrreducible C' → C' ⊆ S → C ⊆ C' → C' ⊆ C := by
  unfold scheme_subset_condition at h
  exact ⟨h.1, h.2.1, fun C' hC' h_arg_6628 h_le_3758 => (h.2.2 C' hC' h_le_3758 h_arg_6628).subset⟩

private theorem comap_open_inclusion {Y : Scheme.{u}} {U V : Y.Opens} (h : U ≤ V)
    (D : Y.IdealSheafData) : (D.comap V.ι).comap (Y.homOfLE h) = D.comap U.ι := by
  rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]

private theorem comap_mem_boundary_closure {Y : Scheme.{u}} {E : List Y.IdealSheafData}
    {U V : Y.Opens} (h : U ≤ V) :
    ∀ y ∈ Submonoid.closure ((fun D : Y.IdealSheafData => D.comap V.ι) '' {D | D ∈ E}),
      y.comap (Y.homOfLE h) ∈
        Submonoid.closure ((fun D : Y.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  intro y hy
  induction hy using Submonoid.closure_induction with
  | mem D hD =>
      obtain ⟨D₀, h_loc_8654, rfl⟩ := hD
      rw [comap_open_inclusion]
      exact Submonoid.subset_closure ⟨D₀, h_loc_8654, rfl⟩
  | one =>
      rw [comap_one]
      exact one_mem _
  | mul a b _ _ iha ihb =>
      rw [Scheme.IdealSheafData.ideal_sheaf_comap_mul]
      exact mul_mem iha ihb

private theorem boundary_ideal_of_mem {Y : Scheme.{u}} {E : List Y.IdealSheafData}
    {D : Y.IdealSheafData} (hD : D ∈ E) : boundary_ideal_condition_1 E D := by
  rw [boundary_ideal_iff_locally_generated]
  intro x
  refine ⟨⊤, trivial, ?_⟩
  exact Submonoid.subset_closure ⟨D, hD, rfl⟩

private theorem boundary_ideal_mul {Y : Scheme.{u}} (E : List Y.IdealSheafData)
    {P Q : Y.IdealSheafData} (hP : boundary_ideal_condition_1 E P) (hQ : boundary_ideal_condition_1 E Q) :
    boundary_ideal_condition_1 E (P * Q) := by
  rw [boundary_ideal_iff_locally_generated] at hP hQ ⊢
  intro x
  obtain ⟨dedekind_valuation_condition_1, hx1, h1⟩ := hP x
  obtain ⟨matrix_inv_and_det_derivative_formulas, hx2, h2⟩ := hQ x
  refine ⟨dedekind_valuation_condition_1 ⊓ matrix_inv_and_det_derivative_formulas, ⟨hx1, hx2⟩, ?_⟩
  have shifted_commutator_sandwich_eq_zero := comap_mem_boundary_closure (E := E) (inf_le_left : dedekind_valuation_condition_1 ⊓ matrix_inv_and_det_derivative_formulas ≤ dedekind_valuation_condition_1) _ h1
  have mul_106 := comap_mem_boundary_closure (E := E) (inf_le_right : dedekind_valuation_condition_1 ⊓ matrix_inv_and_det_derivative_formulas ≤ matrix_inv_and_det_derivative_formulas) _ h2
  rw [comap_open_inclusion] at shifted_commutator_sandwich_eq_zero mul_106
  rw [Scheme.IdealSheafData.ideal_sheaf_comap_mul]
  exact mul_mem shifted_commutator_sandwich_eq_zero mul_106

private theorem boundary_ideal_pow {Y : Scheme.{u}} (E : List Y.IdealSheafData)
    {P : Y.IdealSheafData} (hP : boundary_ideal_condition_1 E P) (n : ℕ) : boundary_ideal_condition_1 E (P ^ n) := by
  rw [boundary_ideal_iff_locally_generated] at hP ⊢
  intro x
  obtain ⟨U, hxU, h⟩ := hP x
  refine ⟨U, hxU, ?_⟩
  rw [Scheme.IdealSheafData.comap_pow]
  exact pow_mem h n

private theorem comap_mem_closure_image {Y : Scheme.{u}} (L2 : List Y.IdealSheafData) :
    ∀ (L : List Y.IdealSheafData), (∀ D ∈ L, boundary_ideal_condition_1 L2 D) → ∀ x : ↥Y,
      ∃ V : Y.Opens, x ∈ V ∧ ∀ D ∈ L, D.comap V.ι ∈
        Submonoid.closure ((fun D' : Y.IdealSheafData => D'.comap V.ι) '' {D' | D' ∈ L2}) := by
  intro L
  induction L with
  | nil =>
      intro _ x
      refine ⟨⊤, trivial, ?_⟩
      intro D hD
      exact absurd hD (by simp)
  | cons padic_field_derivation L ih =>
      intro szp_100 x
      obtain ⟨half_support_integral, h_arg_2562, hV1⟩ := ih (fun D hD => szp_100 D (by simp [hD])) x
      obtain ⟨paired_coordinate_map_2, h_arg_12073, hV2⟩ :=
        (boundary_ideal_iff_locally_generated L2 padic_field_derivation).1 (szp_100 padic_field_derivation (by simp)) x
      refine ⟨half_support_integral ⊓ paired_coordinate_map_2, ⟨h_arg_2562, h_arg_12073⟩, ?_⟩
      intro D hD
      rcases List.mem_cons.1 hD with rfl | hD'
      · have hk := comap_mem_boundary_closure (E := L2) (inf_le_right : half_support_integral ⊓ paired_coordinate_map_2 ≤ paired_coordinate_map_2) _ hV2
        rwa [comap_open_inclusion] at hk
      · have hk := comap_mem_boundary_closure (E := L2) (inf_le_left : half_support_integral ⊓ paired_coordinate_map_2 ≤ half_support_integral) _ (hV1 D hD')
        rwa [comap_open_inclusion] at hk

private theorem boundary_condition_transfer {Y : Scheme.{u}} {L1 L2 : List Y.IdealSheafData}
    (h : ∀ D ∈ L1, boundary_ideal_condition_1 L2 D) {P : Y.IdealSheafData} (hP : boundary_ideal_condition_1 L1 P) :
    boundary_ideal_condition_1 L2 P := by
  rw [boundary_ideal_iff_locally_generated] at hP ⊢
  intro x
  obtain ⟨U, hxU, hU⟩ := hP x
  obtain ⟨vanish_of_mul_vec_eq_zero, h_arg_7953, hV0⟩ := comap_mem_closure_image L2 L1 h x
  refine ⟨U ⊓ vanish_of_mul_vec_eq_zero, ⟨hxU, h_arg_7953⟩, ?_⟩
  have h1 := comap_mem_boundary_closure (E := L1) (inf_le_left : U ⊓ vanish_of_mul_vec_eq_zero ≤ U) _ hU
  rw [comap_open_inclusion] at h1
  refine Submonoid.closure_le.2 ?_ h1
  rintro y ⟨D, hD, rfl⟩
  have h2 := comap_mem_boundary_closure (E := L2) (inf_le_right : U ⊓ vanish_of_mul_vec_eq_zero ≤ vanish_of_mul_vec_eq_zero) _ (hV0 D hD)
  rwa [comap_open_inclusion] at h2

private theorem support_subset_union_of_local_factorization {Y : Scheme.{u}} (D' A' B' : Y.IdealSheafData)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (ε : ℕ), x ∈ U ∧
      D'.comap U.ι = A'.comap U.ι * B'.comap U.ι ^ ε) :
    (↑D'.support : Set ↥Y) ⊆ (↑A'.support : Set ↥Y) ∪ (↑B'.support : Set ↥Y) := by
  intro x hx
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hA, hB⟩ := hcon
  obtain ⟨U, ε, hxU, heq⟩ := h x
  have h_ne_zero_861 : ideal_order_at A' x = 0 := (ideal_order_zero_iff_not_mem_support A' x).2 hA
  have hB0 : ideal_order_at B' x = 0 := (ideal_order_zero_iff_not_mem_support B' x).2 hB
  have h_loc_19519 : ideal_order_at (A'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    rw [ideal_order_open_immersion U.ι A' (⟨x, hxU⟩ : ↥U)]
    exact h_ne_zero_861
  have h_loc_8880 : ideal_order_at (B'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    rw [ideal_order_open_immersion U.ι B' (⟨x, hxU⟩ : ↥U)]
    exact hB0
  have hnA := (ideal_order_zero_iff_not_mem_support (A'.comap U.ι) (⟨x, hxU⟩ : ↥U)).1 h_loc_19519
  have hnB := (ideal_order_zero_iff_not_mem_support (B'.comap U.ι) (⟨x, hxU⟩ : ↥U)).1 h_loc_8880
  have hlo_117 : ideal_order_at (D'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    refine (ideal_order_zero_iff_not_mem_support (D'.comap U.ι) (⟨x, hxU⟩ : ↥U)).2 ?_
    rw [heq]
    intro hmem
    rcases support_mul_subset_union (A'.comap U.ι) (B'.comap U.ι ^ ε) hmem with h1 | h2
    · exact hnA h1
    · exact hnB (support_pow_subset (B'.comap U.ι) ε h2)
  rw [ideal_order_open_immersion U.ι D' (⟨x, hxU⟩ : ↥U)] at hlo_117
  exact (ideal_order_zero_iff_not_mem_support D' x).1 hlo_117 hx

private theorem boundary_condition_of_local_factorization {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (D' A' B' : Y.IdealSheafData) (hA : A' ∈ L) (hB : B' ∈ L)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (ε : ℕ), x ∈ U ∧
      D'.comap U.ι = A'.comap U.ι * B'.comap U.ι ^ ε) :
    boundary_ideal_condition_1 L D' := by
  rw [boundary_ideal_iff_locally_generated]
  intro x
  obtain ⟨U, ε, hxU, heq⟩ := h x
  refine ⟨U, hxU, ?_⟩
  have hA2 : A'.comap U.ι ∈
      Submonoid.closure ((fun padic_field_derivation : Y.IdealSheafData => padic_field_derivation.comap U.ι) '' {padic_field_derivation | padic_field_derivation ∈ L}) :=
    Submonoid.subset_closure ⟨A', hA, rfl⟩
  have submodule_independence : B'.comap U.ι ∈
      Submonoid.closure ((fun padic_field_derivation : Y.IdealSheafData => padic_field_derivation.comap U.ι) '' {padic_field_derivation | padic_field_derivation ∈ L}) :=
    Submonoid.subset_closure ⟨B', hB, rfl⟩
  rw [heq]
  exact mul_mem hA2 (pow_mem submodule_independence ε)

theorem boundary_ideal_condition_1.etale_chart_restrict_pullback (f : A ⟶ B) {E : List B.IdealSheafData} {M : B.IdealSheafData}
    (h : boundary_ideal_condition_1 E M) :
    boundary_ideal_condition_1 (List.map (fun D : B.IdealSheafData => D.comap f) E) (M.comap f) := by
  rw [boundary_ideal_iff_locally_generated] at h ⊢
  intro x
  obtain ⟨U, hxU, hmem⟩ := h (f.base x)
  refine ⟨f ⁻¹ᵁ U, hxU, ?_⟩
  have hcomp : f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f :=
    Scheme.Hom.resLE_comp_ι f le_rfl
  have key : ∀ J : B.IdealSheafData,
      (J.comap f).comap (f ⁻¹ᵁ U).ι = (J.comap U.ι).comap (f.resLE U (f ⁻¹ᵁ U) le_rfl) := by
    intro J
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcomp]
  have main : ∀ y ∈ Submonoid.closure ((fun D : B.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}),
      y.comap (f.resLE U (f ⁻¹ᵁ U) le_rfl) ∈
        Submonoid.closure ((fun D : A.IdealSheafData => D.comap (f ⁻¹ᵁ U).ι) ''
          {D | D ∈ List.map (fun D : B.IdealSheafData => D.comap f) E}) := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem D hD =>
        obtain ⟨D₀, h_loc_8654, rfl⟩ := hD
        rw [← key D₀]
        exact Submonoid.subset_closure ⟨D₀.comap f, List.mem_map.2 ⟨D₀, h_loc_8654, rfl⟩, rfl⟩
    | one =>
        rw [comap_one]
        exact one_mem _
    | mul a b _ _ iha ihb =>
        rw [Scheme.IdealSheafData.ideal_sheaf_comap_mul]
        exact mul_mem iha ihb
  rw [key M]
  exact main _ hmem

theorem MonomialIdealFactorization.boundary_condition_comap_iso (e : A ≅ B) {E : List B.IdealSheafData}
    {I M N : B.IdealSheafData} (h : MonomialIdealFactorization E I M N) :
    MonomialIdealFactorization (List.map (fun D : B.IdealSheafData => D.comap e.hom) E) (I.comap e.hom)
      (M.comap e.hom) (N.comap e.hom) := by
  have hAB : ∀ x : ↥A, (e.inv).base ((e.hom).base x) = x := by
    intro x
    simp
  have hBA : ∀ y : ↥B, (e.hom).base ((e.inv).base y) = y := by
    intro y
    simp
  have hcont : Continuous (⇑e.hom.base) := (Scheme.homeoOfIso e).continuous
  have hcont' : Continuous (⇑e.inv.base) := (Scheme.homeoOfIso e).symm.continuous
  refine ⟨?_, ?_, h.monomial.etale_chart_restrict_pullback e.hom, ?_⟩
  · rw [h.eq_mul, Scheme.IdealSheafData.ideal_sheaf_comap_mul]
  · intro x hx
    rw [support_comap_eq_preimage_1] at hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (h.support_subset_union hx)
    refine Set.mem_iUnion₂.2 ⟨D.comap e.hom, List.mem_map.2 ⟨D, hD, rfl⟩, ?_⟩
    rw [support_comap_eq_preimage_1]
    exact hxD
  · rintro D hD C h_loc_18062 hCD h_le_3171 h_le_1955
    obtain ⟨D₀, h_loc_8654, rfl⟩ := List.mem_map.1 hD
    rw [support_comap_eq_preimage_1] at hCD
    rw [support_comap_eq_preimage_1] at h_le_1955
    refine h.polynomial_reduction_4 D₀ h_loc_8654 (⇑e.hom.base '' C) (h_loc_18062.image _ hcont.continuousOn)
      (Set.image_subset_iff.2 hCD) ?_ (Set.image_subset_iff.2 h_le_1955)
    intro C' h_arg_5611 h_arg_4772 h_le_3758
    have hsub : ⇑e.inv.base '' C' ⊆ (↑((D₀.comap e.hom)).support : Set ↥A) := by
      rw [support_comap_eq_preimage_1]
      rintro x ⟨y, hy, rfl⟩
      simp only [Set.mem_preimage, hBA]
      exact h_arg_4772 hy
    have h_subset_78 : C ⊆ ⇑e.inv.base '' C' := by
      intro x hx
      exact ⟨(e.hom).base x, h_le_3758 ⟨x, hx, rfl⟩, hAB x⟩
    have hfin := h_le_3171 (⇑e.inv.base '' C') (h_arg_5611.image _ hcont'.continuousOn) hsub h_subset_78
    intro y hy
    exact ⟨(e.inv).base y, hfin ⟨y, hy, rfl⟩, hBA y⟩

end Transport

section h_arg_14218

def SchemeOverField.normalized_gap_of_factorization (T : SchemeOverField.{u}) (N : T.scheme.IdealSheafData) (μ : ℕ) :
    SchemeOverField.{u} :=
  { base := T.base
    instField := T.instField
    scheme := T.scheme
    structure_morphism_to_spec := T.structure_morphism_to_spec
    ideal := N
    mult := μ
    boundary := T.boundary }

@[simp]
theorem SchemeOverField.replace_ideal_base (T : SchemeOverField.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.normalized_gap_of_factorization N μ).base = T.base :=
  rfl

@[simp]
theorem SchemeOverField.replace_ideal_scheme (T : SchemeOverField.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.normalized_gap_of_factorization N μ).scheme = T.scheme :=
  rfl

@[simp]
theorem SchemeOverField.replace_ideal_structure_morphism (T : SchemeOverField.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.normalized_gap_of_factorization N μ).structure_morphism_to_spec = T.structure_morphism_to_spec :=
  rfl

@[simp]
theorem SchemeOverField.replace_ideal_ideal (T : SchemeOverField.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.normalized_gap_of_factorization N μ).ideal = N :=
  rfl

@[simp]
theorem SchemeOverField.replace_ideal_mult (T : SchemeOverField.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.normalized_gap_of_factorization N μ).mult = μ :=
  rfl

@[simp]
theorem SchemeOverField.replace_ideal_boundary (T : SchemeOverField.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.normalized_gap_of_factorization N μ).boundary = T.boundary :=
  rfl

theorem SchemeOverField.theta_value_entry_nonvanishing.normalized_gap_of_factorization {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    {M N : T.scheme.IdealSheafData} (hsplit : MonomialIdealFactorization T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) :
    (T.normalized_gap_of_factorization N μ).theta_value_entry_nonvanishing :=
  { charZero := hT.charZero
    membership_eq := hT.membership_eq
    sheaf_membership_identity := hsplit.residual_factor_admissible hT.sheaf_membership_identity
    one_le_mult := le_trans hT.one_le_mult hμ
    quasi_compact := hT.quasi_compact
    smooth := hT.smooth
    scheme_compatibility := hT.scheme_compatibility }

end h_arg_14218

section Helpers

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {N : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

private theorem exceptional_eq_pullback_center (s : IdealBoundarySequence p N μ E) (i : ℕ) :
    s.exists_nonzero_poly_vanishing_on_exceptional i = pullback_ideal_sheaf (s.transition_map i) (s.center i) := by
  rw [IdealBoundarySequence.exceptional_ideal_eq_comap, ideal_sheaf_pullback_eq_comap]

private theorem exceptional_ideal_regular (s : IdealBoundarySequence p N μ E) (i : ℕ)
    (hi : i < s.length) : ideal_sheaf_condition_3 (s.exists_nonzero_poly_vanishing_on_exceptional i) := by
  rw [exceptional_eq_pullback_center]
  exact pullback_ideal_sheaf_condition (s.transition_is_blowup i hi)

private theorem subset_order_at_least {Y : Scheme.{u}} (Mi rational_matrix_algebra_condition_1 is_valuation_admissible : Y.IdealSheafData)
    (h : is_valuation_admissible = Mi * rational_matrix_algebra_condition_1) (m : ℕ) (S : Set ↥Y) (hS : S ⊆ order_at_least_locus rational_matrix_algebra_condition_1 m) :
    S ⊆ order_at_least_locus is_valuation_admissible m := by
  intro x hx
  have h1 : (m : ℕ∞) ≤ ideal_order_at rational_matrix_algebra_condition_1 x := (mem_order_at_least_locus _ _ _).1 (hS hx)
  have h2 := order_add_le_order_mul Mi rational_matrix_algebra_condition_1 x
  rw [← h] at h2
  exact (mem_order_at_least_locus _ _ _).2 (le_trans h1 (le_trans le_add_self h2))

private theorem exceptional_power_factorization (s : IdealBoundarySequence p N μ E) (m : ℕ) (hm : m ≤ μ)
    (i : ℕ) (hi : i < s.length) (is_valuation_admissible Mi : (s.extend_by_product i).IdealSheafData)
    (h : is_valuation_admissible = Mi * s.ideal i) :
    s.exists_nonzero_poly_vanishing_on_exceptional i ^ m *
        (Mi.comap (s.transition_map i) * s.exists_nonzero_poly_vanishing_on_exceptional i ^ (μ - m) * s.ideal (i + 1))
      = is_valuation_admissible.comap (s.transition_map i) := by
  have local_valuation_transfer_of_variable_family : s.exists_nonzero_poly_vanishing_on_exceptional i ^ μ * s.ideal (i + 1) = (s.ideal i).comap (s.transition_map i) := by
    rw [exceptional_eq_pullback_center]
    exact s.boundary_index_lt_1 i hi
  have hF : s.exists_nonzero_poly_vanishing_on_exceptional i ^ m * s.exists_nonzero_poly_vanishing_on_exceptional i ^ (μ - m) = s.exists_nonzero_poly_vanishing_on_exceptional i ^ μ := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  calc s.exists_nonzero_poly_vanishing_on_exceptional i ^ m *
          (Mi.comap (s.transition_map i) * s.exists_nonzero_poly_vanishing_on_exceptional i ^ (μ - m) * s.ideal (i + 1))
      = Mi.comap (s.transition_map i) *
          ((s.exists_nonzero_poly_vanishing_on_exceptional i ^ m * s.exists_nonzero_poly_vanishing_on_exceptional i ^ (μ - m)) * s.ideal (i + 1)) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = Mi.comap (s.transition_map i) * ((s.ideal i).comap (s.transition_map i)) := by rw [hF, local_valuation_transfer_of_variable_family]
    _ = is_valuation_admissible.comap (s.transition_map i) := by rw [h, Scheme.IdealSheafData.ideal_sheaf_comap_mul]

private theorem center_tower_ideal_transform (s : IdealBoundarySequence p N μ E)
    (I : X.IdealSheafData) (m i : ℕ) :
    IdealBoundarySequence.controlled_transform_1 s I m i
      = ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver).ideal_transform_tower I m i := by
  induction i with
  | zero =>
      exact (SchemeTowerOver.ideal_transform_tower_zero ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver) I m).symm
  | succ n ih =>
      have h2 := SchemeTowerOver.tower_transform_step ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver) I m n
      refine Eq.trans ?_ h2.symm
      exact congrArg
        (fun J : (s.extend_by_product n).IdealSheafData =>
          semilinear_degree_transfer (J.comap (s.transition_map n)) (s.exists_nonzero_poly_vanishing_on_exceptional n) m) ih

private theorem controlled_transform_comap (s : IdealBoundarySequence p N μ E)
    (I : X.IdealSheafData) (m i : ℕ) :
    (IdealBoundarySequence.controlled_transform_1 s I m i).comap (s.transition_map i)
      = (((IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver).ideal_transform_tower I m i).comap
          (((IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver).map i) :=
  congrArg (fun J : (s.extend_by_product i).IdealSheafData => J.comap (s.transition_map i))
    (center_tower_ideal_transform s I m i)

private theorem controlled_transform_succ (s : IdealBoundarySequence p N μ E)
    (I : X.IdealSheafData) (m i : ℕ)
    (h : ∃ has_normalized_inverse_data, s.exists_nonzero_poly_vanishing_on_exceptional i ^ m * has_normalized_inverse_data
        = (IdealBoundarySequence.controlled_transform_1 s I m i).comap (s.transition_map i)) :
    s.exists_nonzero_poly_vanishing_on_exceptional i ^ m * IdealBoundarySequence.controlled_transform_1 s I m (i + 1)
      = (IdealBoundarySequence.controlled_transform_1 s I m i).comap (s.transition_map i) := by
  obtain ⟨has_normalized_inverse_data, h_le_2249⟩ := h
  have hd := SchemeTowerOver.ideal_transform_comparison ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver)
    I m i ⟨has_normalized_inverse_data, h_le_2249.trans (controlled_transform_comap s I m i)⟩
  exact (congrArg (fun J : (s.extend_by_product (i + 1)).IdealSheafData => s.exists_nonzero_poly_vanishing_on_exceptional i ^ m * J)
      (center_tower_ideal_transform s I m (i + 1))).trans
    (hd.trans (controlled_transform_comap s I m i).symm)

private theorem compatible_tower_transform_boundary (s : IdealBoundarySequence p N μ E) (i : ℕ) (hi : i ≤ s.length) :
    ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver).transform_ideal_list_2 E i = s.boundary i :=
  (IdealSheafTowerWithProjections.transform_ideal_list_eq_boundary (IdealSheafTowerWithProjections.compatible_tower_of_centers s) i hi).trans
    (IdealSheafTowerWithProjections.compatible_tower_boundary s i)

private theorem order_eq_mark_on_center (s : IdealBoundarySequence p N μ E)
    (h_loc_11950 : ∀ i ≤ s.length, ∀ x : ↥(s.extend_by_product i), ideal_order_at (s.ideal i) x ≤ (μ : ℕ∞))
    (i : ℕ) (hi : i < s.length) (x : ↥(s.extend_by_product i)) (hx : x ∈ (s.center i).support) :
    ideal_order_at (s.ideal i) x = (μ : ℕ∞) :=
  le_antisymm (h_loc_11950 i (le_of_lt hi) x) ((mem_order_at_least_locus _ _ _).1 (s.invariant_boundary_lt_eq i hi hx))

end Helpers

section h_arg_10283

theorem split_ideal_boundary_sequence (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    {M N : T.scheme.IdealSheafData} (hsplit : MonomialIdealFactorization T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : IdealBoundarySequence T.structure_morphism_to_spec N μ T.boundary)
    (h_loc_11950 : ∀ i ≤ s.length, ∀ x : ↥(s.extend_by_product i), ideal_order_at (s.ideal i) x ≤ (μ : ℕ∞))
    (i : ℕ) (hi : i ≤ s.length) :
    MonomialIdealFactorization (s.boundary i) (IdealBoundarySequence.controlled_transform_1 s T.ideal T.mult i)
        (IdealBoundarySequence.exceptional_ideal_transform s M T.mult i) (s.ideal i) ∧
      (i < s.length →
        (∀ x ∈ (s.center i).support, ideal_order_at (s.ideal i) x = (μ : ℕ∞)) ∧
        (↑(s.center i).support : Set ↥(s.extend_by_product i)) ⊆
          order_at_least_locus (IdealBoundarySequence.controlled_transform_1 s T.ideal T.mult i) T.mult ∧
        ∃ has_normalized_inverse_data : (s.extend_by_product (i + 1)).IdealSheafData,
          s.exists_nonzero_poly_vanishing_on_exceptional i ^ T.mult * has_normalized_inverse_data =
            (IdealBoundarySequence.controlled_transform_1 s T.ideal T.mult i).comap (s.transition_map i)) := by
  have h_loc_11145 : scheme_resolution_hypothesis.{u} := scheme_ideal_principle
  have h_le_5949 : (T.normalized_gap_of_factorization N μ).theta_value_entry_nonvanishing := hT.normalized_gap_of_factorization hsplit hμ
  have h_le_1283 : ∀ j, j ≤ s.length →
      MonomialIdealFactorization (s.boundary j) (IdealBoundarySequence.controlled_transform_1 s T.ideal T.mult j)
        (IdealBoundarySequence.exceptional_ideal_transform s M T.mult j) (s.ideal j) := by
    intro j
    induction j with
    | zero =>
        intro _
        rw [s.boundary_zero, s.eq_zero_of_pderiv_closed]
        exact hsplit.boundary_condition_comap_iso s.isoZero
    | succ n ih =>
        intro hn
        have hn' : n < s.length := hn
        have commuting_matrix_polynomial_relation := ih (le_of_lt hn')
        have height_ratio_le : s.exists_nonzero_poly_vanishing_on_exceptional n ^ T.mult *
            ((IdealBoundarySequence.exceptional_ideal_transform s M T.mult n).comap (s.transition_map n)
              * s.exists_nonzero_poly_vanishing_on_exceptional n ^ (μ - T.mult) * s.ideal (n + 1))
            = (IdealBoundarySequence.controlled_transform_1 s T.ideal T.mult n).comap (s.transition_map n) :=
          exceptional_power_factorization s T.mult hμ n hn' _ _ commuting_matrix_polynomial_relation.eq_mul
        have hlo_166 := controlled_transform_succ s T.ideal T.mult n ⟨_, height_ratio_le⟩
        have heq : IdealBoundarySequence.controlled_transform_1 s T.ideal T.mult (n + 1)
            = IdealBoundarySequence.exceptional_ideal_transform s M T.mult (n + 1) * s.ideal (n + 1) := by
          refine cancel_ideal_power_left (exceptional_ideal_regular s n hn')
            T.mult ?_
          rw [hlo_166, ← height_ratio_le]
          simp only [IdealBoundarySequence.boundary_transform_succ, mul_comm, mul_left_comm]
        have h_loc_13634 := SchemeOverField.theta_value_entry_nonvanishing.hom_congruence_of_trace_nondegenerate h_loc_11145 h_le_5949 s n (le_of_lt hn')
        have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth ((s.center n).subschemeι ≫ s.boundary_structure_morphism n) := by
          rw [IdealBoundarySequence.boundary_structure_map_eq]
          exact s.smooth_boundary_strata n hn'
        have h_loc_23664 : boundary_resolution_condition (s.boundary_structure_morphism n) (s.center n) (s.boundary n) := by
          rw [IdealBoundarySequence.boundary_structure_map_eq]
          exact s.boundary_open_subscheme_property n hn'
        have hbl : ideal_morphism_condition (s.transition_map n) (s.center n) := s.transition_is_blowup n hn'
        have h_cont_24 : s.boundary (n + 1) =
            List.map (transform_ideal_sheaf (s.transition_map n) (s.center n)) (s.boundary n) ++
              [pullback_ideal_sheaf (s.transition_map n) (s.center n)] := s.local_index_lt n hn'
        have h_mem_2056 : pullback_ideal_sheaf (s.transition_map n) (s.center n) ∈ s.boundary (n + 1) := by
          rw [h_cont_24]
          simp
        have h_mem_1125 : s.exists_nonzero_poly_vanishing_on_exceptional n ∈ s.boundary (n + 1) := by
          rw [exceptional_eq_pullback_center]
          exact h_mem_2056
        have h_mem_2357 : ∀ D₀ ∈ s.boundary n,
            transform_ideal_sheaf (s.transition_map n) (s.center n) D₀ ∈ s.boundary (n + 1) := by
          intro D₀ h_loc_8654
          rw [h_cont_24]
          exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, h_loc_8654, rfl⟩)
        have hfac : ∀ D₀ ∈ s.boundary n, ∀ x' : ↥(s.extend_by_product (n + 1)),
            ∃ (U : (s.extend_by_product (n + 1)).Opens) (ε : ℕ), x' ∈ U ∧
              (D₀.comap (s.transition_map n)).comap U.ι =
                (transform_ideal_sheaf (s.transition_map n) (s.center n) D₀).comap U.ι *
                  (pullback_ideal_sheaf (s.transition_map n) (s.center n)).comap U.ι ^ ε := by
          intro D₀ h_loc_8654 x'
          obtain ⟨U, ε, hxU, _, _, h_loc_5482⟩ :=
            hG.scheme_data_4.normalized_gap_basis_condition _ h_loc_13634 (s.center n) eval2_smul_of_is_homogeneous h_loc_23664 _
              (s.transition_map n) hbl D₀ h_loc_8654 x'
          exact ⟨U, ε, hxU, h_loc_5482⟩
        have h_mem_4 : ∀ D₀ ∈ s.boundary n,
            boundary_ideal_condition_1 (s.boundary (n + 1)) (D₀.comap (s.transition_map n)) := by
          intro D₀ h_loc_8654
          exact boundary_condition_of_local_factorization _ _ _ _ (h_mem_2357 D₀ h_loc_8654) h_mem_2056 (hfac D₀ h_loc_8654)
        have h_loc_10161 : boundary_ideal_condition_1 (s.boundary (n + 1))
            ((IdealBoundarySequence.exceptional_ideal_transform s M T.mult n).comap (s.transition_map n)) := by
          refine boundary_condition_transfer ?_ (commuting_matrix_polynomial_relation.monomial.etale_chart_restrict_pullback (s.transition_map n))
          intro D hD
          obtain ⟨D₀, h_loc_8654, rfl⟩ := List.mem_map.1 hD
          exact h_mem_4 D₀ h_loc_8654
        refine ⟨heq, ?_, ?_, ?_⟩
        · intro x hx
          rw [IdealBoundarySequence.boundary_transform_succ] at hx
          rcases support_mul_subset_union _ _ hx with hx1 | hx2
          · rw [support_comap_eq_preimage_1] at hx1
            obtain ⟨D₀, h_loc_8654, hxD⟩ := Set.mem_iUnion₂.1 (commuting_matrix_polynomial_relation.support_subset_union hx1)
            have hx' : x ∈ (↑((D₀.comap (s.transition_map n))).support : Set ↥(s.extend_by_product (n + 1))) := by
              rw [support_comap_eq_preimage_1]
              exact hxD
            rcases support_subset_union_of_local_factorization _ _ _ (hfac D₀ h_loc_8654) hx' with h1 | h2
            · exact Set.mem_iUnion₂.2 ⟨_, h_mem_2357 D₀ h_loc_8654, h1⟩
            · exact Set.mem_iUnion₂.2 ⟨_, h_mem_2056, h2⟩
          · exact Set.mem_iUnion₂.2 ⟨_, h_mem_1125, support_pow_subset _ _ hx2⟩
        · rw [IdealBoundarySequence.boundary_transform_succ]
          exact boundary_ideal_mul _ h_loc_10161 (boundary_ideal_pow _ (boundary_ideal_of_mem h_mem_1125) _)
        · intro D hD C h_loc_18062 hCD h_le_3171 h_subset_78
          rw [h_cont_24] at hD
          rcases List.mem_append.1 hD with hD' | hD'
          · obtain ⟨D₀, h_loc_8654, rfl⟩ := List.mem_map.1 hD'
            obtain ⟨η', C0, h_loc_20057, _, h_arg_4786, _, h_arg_3897⟩ :=
              hG.normalized_gap_condition _ h_loc_13634 (s.center n) eval2_smul_of_is_homogeneous h_loc_23664 _ (s.transition_map n) hbl
                D₀ h_loc_8654 C (component_of_maximal_irreducible h_loc_18062 hCD h_le_3171)
            obtain ⟨hc1, nor_101, hc3⟩ := irreducible_component_characterization h_arg_4786
            have h_mem_1449 : η' ∈ C := by
              rw [h_loc_20057]
              exact subset_closure (Set.mem_singleton η')
            have h2 : η' ∈
                (↑((s.ideal n).comap (s.transition_map n)).support : Set ↥(s.extend_by_product (n + 1))) := by
              rw [← s.boundary_index_lt_1 n hn']
              exact support_subset_mul_right _ _ (h_subset_78 h_mem_1449)
            rw [support_comap_eq_preimage_1] at h2
            have h_subset_64 : C0 ⊆ (↑(s.ideal n).support : Set ↥(s.extend_by_product n)) := by
              rw [h_arg_3897]
              exact closure_minimal (Set.singleton_subset_iff.2 h2) (s.ideal n).support.2
            exact commuting_matrix_polynomial_relation.polynomial_reduction_4 D₀ h_loc_8654 C0 hc1 nor_101 hc3 h_subset_64
          · rw [List.mem_singleton] at hD'
            subst hD'
            exact hG.normalized_gap_condition_1 _ h_loc_13634 (s.center n) eval2_smul_of_is_homogeneous h_loc_23664 _
              (s.transition_map n) hbl (s.ideal n) μ (order_eq_mark_on_center s h_loc_11950 n hn')
              (s.ideal (n + 1)) (s.boundary_index_lt_1 n hn') C (component_of_maximal_irreducible h_loc_18062 hCD h_le_3171) h_subset_78
  refine ⟨h_le_1283 i hi, ?_⟩
  intro hilt
  refine ⟨fun x hx => order_eq_mark_on_center s h_loc_11950 i hilt x hx, ?_, ?_⟩
  · refine subset_order_at_least _ _ _ (h_le_1283 i hi).eq_mul T.mult _ ?_
    intro x hx
    exact order_locus_antitone (s.ideal i) hμ (s.invariant_boundary_lt_eq i hilt hx)
  · exact ⟨_, exceptional_power_factorization s T.mult hμ i hilt _ _ (h_le_1283 i hi).eq_mul⟩

theorem smooth_center_order_bound (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}}
    (hT : T.theta_value_entry_nonvanishing) {M N : T.scheme.IdealSheafData}
    (hsplit : MonomialIdealFactorization T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : IdealBoundarySequence T.structure_morphism_to_spec N μ T.boundary)
    (h_loc_11950 : ∀ i ≤ s.length, ∀ x : ↥(s.extend_by_product i), ideal_order_at (s.ideal i) x ≤ (μ : ℕ∞)) :
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult
      T.boundary := by
  have homogeneous_component_eq_self_1 := (IdealSheafTowerWithProjections.compatible_tower_of_centers s).tower_ideal_conditions
  refine ⟨?_, ?_, homogeneous_component_eq_self_1.smooth_boundary_strata, homogeneous_component_eq_self_1.boundary_open_subscheme_property⟩
  · intro i hi
    have hi' : i < s.length := hi
    obtain ⟨has_normalized_inverse_data, h_le_2249⟩ := ((split_ideal_boundary_sequence hG hT hsplit hμ s h_loc_11950 i (le_of_lt hi')).2 hi').2.2
    exact ⟨has_normalized_inverse_data, h_le_2249.trans (controlled_transform_comap s T.ideal T.mult i)⟩
  · intro i hi
    have hi' : i < s.length := hi
    have hsub := ((split_ideal_boundary_sequence hG hT hsplit hμ s h_loc_11950 i (le_of_lt hi')).2 hi').2.1
    intro x hx
    have h1 : (T.mult : ℕ∞) ≤ ideal_order_at (IdealBoundarySequence.controlled_transform_1 s T.ideal T.mult i) x :=
      (mem_order_at_least_locus _ _ _).1 (hsub hx)
    have he : ideal_order_at (IdealBoundarySequence.controlled_transform_1 s T.ideal T.mult i) x
        = ideal_order_at (((IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver).ideal_transform_tower T.ideal T.mult i) x :=
      congrArg (fun J : (s.extend_by_product i).IdealSheafData => ideal_order_at J x)
        (center_tower_ideal_transform s T.ideal T.mult i)
    exact (mem_order_at_least_locus _ _ _).2 (he ▸ h1)

theorem smooth_center_order_control (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    {M N : T.scheme.IdealSheafData} (hsplit : MonomialIdealFactorization T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : IdealBoundarySequence T.structure_morphism_to_spec N μ T.boundary)
    (h_loc_11950 : ∀ i ≤ s.length, ∀ x : ↥(s.extend_by_product i), ideal_order_at (s.ideal i) x ≤ (μ : ℕ∞))
    (h_loc_16015 : ∀ i < s.length,
      MarkedIdealReduction (s.extend_by_product i) (s.boundary_structure_morphism i) (s.ideal i) μ (s.product_extension_locus i) (s.center i))
    (i : ℕ) (hi : i < s.length) :
    MarkedIdealTransform (s.extend_by_product i) (s.boundary_structure_morphism i) (IdealBoundarySequence.controlled_transform_1 s T.ideal T.mult i) T.mult
      (s.product_extension_locus i) (s.center i) := by
  have commuting_matrix_polynomial_relation := (split_ideal_boundary_sequence hG hT hsplit hμ s h_loc_11950 i (le_of_lt hi)).1
  have h_loc_11724 : (↑(IdealBoundarySequence.exceptional_ideal_transform s M T.mult i).support : Set ↥(s.extend_by_product i)) ⊆
      s.product_extension_locus i := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (commuting_matrix_polynomial_relation.support_subset_union hx)
    exact (IdealBoundarySequence.mem_product_locus_iff_boundary_support s i x).2 ⟨D, hD, hxD⟩
  exact MarkedIdealTransform.h_arg_4084 (IdealBoundarySequence.exceptional_ideal_transform s M T.mult i) (s.ideal i) μ commuting_matrix_polynomial_relation.eq_mul
    h_loc_11724 hμ (s.invariant_boundary_lt_eq i hi) (h_loc_16015 i hi)

theorem boundary_sequence_of_stage_conditions (hG : SmoothCenterHypotheses_1.{u})
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) {M N : T.scheme.IdealSheafData}
    (hsplit : MonomialIdealFactorization T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : IdealBoundarySequence T.structure_morphism_to_spec N μ T.boundary)
    (h_loc_11950 : ∀ i ≤ s.length, ∀ x : ↥(s.extend_by_product i), ideal_order_at (s.ideal i) x ≤ (μ : ℕ∞))
    (hTop : (T.subst (s.extend_by_product s.length) (s.boundary_structure_morphism s.length)
      (IdealBoundarySequence.controlled_transform_1 s T.ideal T.mult s.length) (s.boundary s.length)).theta_value_entry_nonvanishing) :
    boundary_adjusted_ideal (s.boundary s.length)
        (IdealBoundarySequence.controlled_transform_1 s T.ideal T.mult s.length) = s.ideal s.length ∧
      transform_ideal_sheaf_1 (s.boundary s.length)
        (IdealBoundarySequence.controlled_transform_1 s T.ideal T.mult s.length) =
          IdealBoundarySequence.exceptional_ideal_transform s M T.mult s.length := by
  have h_loc_18939 := (split_ideal_boundary_sequence hG hT hsplit hμ s h_loc_11950 s.length le_rfl).1
  exact ⟨hG.boundary_adjusted_ideal_eq_of_unique _ hTop _ _ h_loc_18939, hG.monomial_part_eq_of_factorization _ hTop _ _ h_loc_18939⟩

theorem tower_pointwise_order_bound {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {N : X.IdealSheafData} {μ : ℕ}
    {E : List X.IdealSheafData} (s : IdealBoundarySequence p N μ E)
    (h_loc_11950 : ∀ i ≤ s.length, ∀ x : ↥(s.extend_by_product i), ideal_order_at (s.ideal i) x ≤ (μ : ℕ∞))
    (hempty : order_at_least_locus (s.ideal s.length) μ = ∅) (hμ : 1 ≤ μ) :
    ideal_sheaf_order (s.ideal s.length) < μ :=
  order_lt_of_locus_empty (s.ideal s.length) (h_loc_11950 s.length le_rfl) hμ hempty

end h_arg_10283

section h_arg_6449

private theorem nat_sub_le_of_le_add {a : ℕ∞} {m s : ℕ}
    (h : (m : ℕ∞) ≤ a + (s : ℕ∞)) : ((m - s : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | eva_108
  · exact le_top
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp eva_108
    have h' : m ≤ n + s := by exact_mod_cast h
    have h'' : m - s ≤ n := by omega
    exact_mod_cast h''

theorem resolution_condition_pullback (h_arg_5711 : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u})
    (hT : T.theta_value_entry_nonvanishing) (Z : T.scheme.IdealSheafData)
    (h_arg_3176 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec))
    (h_loc_23664 : boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : ideal_morphism_condition π Z)
    (has_normalized_inverse_data Mon period_map_absolute_value_bound : T.scheme.IdealSheafData) (m sum_exponents_le_total_degree : ℕ)
    (hsplit : MonomialIdealFactorization T.boundary has_normalized_inverse_data Mon period_map_absolute_value_bound)
    (h_le_7942 : (↑Z.support : Set ↥T.scheme) ⊆ order_at_least_locus has_normalized_inverse_data m)
    (h_loc_7108 : ∀ x ∈ Z.support, ideal_order_at period_map_absolute_value_bound x = (sum_exponents_le_total_degree : ℕ∞))
    (B' : X'.IdealSheafData) (h_arg_10423 : pullback_ideal_sheaf π Z ^ m * B' = has_normalized_inverse_data.comap π)
    (A' : X'.IdealSheafData) (h_arg_231 : pullback_ideal_sheaf π Z ^ sum_exponents_le_total_degree * A' = period_map_absolute_value_bound.comap π) :
    ∃ C : X'.IdealSheafData,
      pullback_ideal_sheaf π Z ^ m * C = Mon.comap π * pullback_ideal_sheaf π Z ^ sum_exponents_le_total_degree := by
  rcases Nat.lt_or_ge sum_exponents_le_total_degree m with hms | hms
  · have := hT.charZero
    have := hT.smooth
    have : AlgebraicGeometry.IsNoetherian T.scheme := hT.is_noetherian_of_ideal_morphism
    have : AlgebraicGeometry.IsNoetherian X' := noetherian_of_ideal_morphism hbl
    have hsub : (↑Z.support : Set ↥T.scheme) ⊆ order_at_least_locus Mon (m - sum_exponents_le_total_degree) := by
      intro x hx
      refine (mem_order_at_least_locus Mon (m - sum_exponents_le_total_degree) x).2 ?_
      have h1 : (m : ℕ∞) ≤ ideal_order_at has_normalized_inverse_data x := (mem_order_at_least_locus has_normalized_inverse_data m x).1 (h_le_7942 hx)
      rw [hsplit.order_of_monomial_factorization T.structure_morphism_to_spec x, h_loc_7108 x hx] at h1
      exact nat_sub_le_of_le_add h1
    have hle : Mon ≤ Z ^ (m - sum_exponents_le_total_degree) :=
      ideal_boundary_of_smooth_center T.structure_morphism_to_spec Z Mon T.boundary h_loc_23664 (m - sum_exponents_le_total_degree) hsub
    obtain ⟨C, hC, -⟩ := exists_unique_ideal_transform π Z Mon (m - sum_exponents_le_total_degree) hbl hle
    refine ⟨C, ?_⟩
    have h_loc_21244 : m - sum_exponents_le_total_degree + sum_exponents_le_total_degree = m := Nat.sub_add_cancel hms.le
    calc pullback_ideal_sheaf π Z ^ m * C
        = pullback_ideal_sheaf π Z ^ (m - sum_exponents_le_total_degree) * pullback_ideal_sheaf π Z ^ sum_exponents_le_total_degree * C := by
          rw [← pow_add, h_loc_21244]
      _ = pullback_ideal_sheaf π Z ^ (m - sum_exponents_le_total_degree) * C * pullback_ideal_sheaf π Z ^ sum_exponents_le_total_degree := by
          simp only [mul_comm, mul_left_comm]
      _ = Mon.comap π * pullback_ideal_sheaf π Z ^ sum_exponents_le_total_degree := by rw [hC]
  · refine ⟨Mon.comap π * pullback_ideal_sheaf π Z ^ (sum_exponents_le_total_degree - m), ?_⟩
    have ten_101 : pullback_ideal_sheaf π Z ^ m * pullback_ideal_sheaf π Z ^ (sum_exponents_le_total_degree - m)
        = pullback_ideal_sheaf π Z ^ sum_exponents_le_total_degree := by
      rw [← pow_add, Nat.add_sub_cancel' hms]
    calc pullback_ideal_sheaf π Z ^ m * (Mon.comap π * pullback_ideal_sheaf π Z ^ (sum_exponents_le_total_degree - m))
        = Mon.comap π * (pullback_ideal_sheaf π Z ^ m * pullback_ideal_sheaf π Z ^ (sum_exponents_le_total_degree - m)) := by
          simp only [mul_assoc, mul_comm]
      _ = Mon.comap π * pullback_ideal_sheaf π Z ^ sum_exponents_le_total_degree := by rw [ten_101]

private theorem mem_closed_compl {Y : Scheme.{u}} (S : TopologicalSpace.Closeds ↥Y)
    (x : ↥Y) : x ∈ S.compl ↔ x ∉ S := Iff.rfl

private theorem comap_eq_one_of_disjoint_support {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.Opens) (h : ∀ x : ↥Y, x ∈ U → x ∉ (↑I.support : Set ↥Y)) : I.comap U.ι = 1 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  exact comap_eq_top_of_avoids_support_1 U.ι I (fun y => h y.1 y.2)

private theorem ideal_order_at_open {Y : Scheme.{u}} (U : Y.Opens) (I : Y.IdealSheafData)
    (x : ↥Y) (hx : x ∈ U) : ideal_order_at (I.comap U.ι) ⟨x, hx⟩ = ideal_order_at I x := by
  have h := ideal_order_open_immersion U.ι I ⟨x, hx⟩
  simpa using h

private theorem comap_list_prod {A B : Scheme.{u}} (f : A ⟶ B) :
    ∀ L : List B.IdealSheafData,
      (L.prod).comap f = (L.map (fun D : B.IdealSheafData => D.comap f)).prod := by
  intro L
  induction L with
  | nil =>
      rw [List.prod_nil, List.map_nil, List.prod_nil]
      exact comap_one f
  | cons D L ih =>
      rw [List.prod_cons, Scheme.IdealSheafData.ideal_sheaf_comap_mul, ih, List.map_cons, List.prod_cons]

private theorem exists_list_of_mem_closure_comap {A B : Scheme.{u}} (f : A ⟶ B)
    (E : List B.IdealSheafData) {y : A.IdealSheafData}
    (hy : y ∈ Submonoid.closure ((fun D : B.IdealSheafData => D.comap f) '' {D | D ∈ E})) :
    ∃ L : List B.IdealSheafData, (∀ D ∈ L, D ∈ E) ∧
      y = (L.map (fun D : B.IdealSheafData => D.comap f)).prod := by
  induction hy using Submonoid.closure_induction with
  | mem a ha =>
      obtain ⟨D, hD, rfl⟩ := ha
      refine ⟨[D], ?_, ?_⟩
      · intro D' hD'
        rw [List.mem_singleton.1 hD']
        exact hD
      · simp
  | one => exact ⟨[], by simp, by simp⟩
  | mul a b _ _ iha ihb =>
      obtain ⟨L1, h1, e1⟩ := iha
      obtain ⟨L2, h2, e2⟩ := ihb
      refine ⟨L1 ++ L2, ?_, ?_⟩
      · intro D hD
        rcases List.mem_append.1 hD with h | h
        · exact h1 D h
        · exact h2 D h
      · rw [e1, e2, List.map_append, List.prod_append]

private theorem irreducible_inter_open {α : Type u} [TopologicalSpace α] {S O : Set α}
    (hS : IsIrreducible S) (hO : IsOpen O) (eva_108 : (S ∩ O).Nonempty) :
    IsIrreducible (S ∩ O) := by
  refine ⟨eva_108, ?_⟩
  intro u v hu wed_100 finite_family_of_valuation_bound intermediate_field_valuation_condition_holds_3
  obtain ⟨a, ha, hau⟩ := finite_family_of_valuation_bound
  obtain ⟨b, hb, hbv⟩ := intermediate_field_valuation_condition_holds_3
  obtain ⟨c, h_mem_621, hc⟩ :=
    hS.2 (u ∩ O) (v ∩ O) (hu.inter hO) (wed_100.inter hO) ⟨a, ha.1, hau, ha.2⟩ ⟨b, hb.1, hbv, hb.2⟩
  exact ⟨c, ⟨h_mem_621, hc.1.2⟩, hc.1.1, hc.2.1⟩

private theorem exists_generic_point_closure (X : Scheme.{u}) {S : Set ↥X}
    (hS : IsIrreducible S) : ∃ η : ↥X, closure ({η} : Set ↥X) = closure S := by
  obtain ⟨η, hη⟩ := QuasiSober.sober hS.closure isClosed_closure
  exact ⟨η, hη⟩

private theorem generic_point_mem_open_1 {α : Type u} [TopologicalSpace α] {S : Set α}
    {η : α} (hη : closure ({η} : Set α) = closure S) {O : Set α} (hO : IsOpen O)
    (eva_108 : (S ∩ O).Nonempty) : η ∈ O := by
  by_contra hx
  have h1 : closure ({η} : Set α) ⊆ Oᶜ :=
    closure_minimal (Set.singleton_subset_iff.2 hx) hO.isClosed_compl
  rw [hη] at h1
  obtain ⟨a, haS, h_mem_745⟩ := eva_108
  exact (h1 (subset_closure haS)) h_mem_745

private theorem subset_closed_of_generic_mem {α : Type u} [TopologicalSpace α]
    {S : Set α} {η : α} (hη : closure ({η} : Set α) = closure S) {F : Set α} (hF : IsClosed F)
    (hmem : η ∈ F) : S ⊆ F := by
  have h1 : closure ({η} : Set α) ⊆ F := closure_minimal (Set.singleton_subset_iff.2 hmem) hF
  rw [hη] at h1
  exact fun a ha => h1 (subset_closure ha)

private theorem is_noetherian_spec_field (k : Type u) [Field k] :
    AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) := by
  rw [AlgebraicGeometry.isNoetherian_Spec]
  infer_instance

private theorem is_noetherian_center (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (Z : T.scheme.IdealSheafData)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec)) :
    AlgebraicGeometry.IsNoetherian Z.subscheme := by
  have := eval2_smul_of_is_homogeneous
  have := hT.quasi_compact
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) :=
    is_noetherian_spec_field T.base
  have : AlgebraicGeometry.LocallyOfFiniteType (Z.subschemeι ≫ T.structure_morphism_to_spec) := inferInstance
  have : AlgebraicGeometry.QuasiCompact (Z.subschemeι ≫ T.structure_morphism_to_spec) := inferInstance
  exact noetherian_of_quasi_compact_locally_finite_type (Z.subschemeι ≫ T.structure_morphism_to_spec)

private theorem exists_center_neighborhood (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (Z : T.scheme.IdealSheafData)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec))
    (y : ↥T.scheme) (hy : y ∈ (↑Z.support : Set ↥T.scheme)) :
    ∃ V : T.scheme.Opens, y ∈ V ∧
      IsIrreducible ((↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme)) := by
  have := hT.charZero
  have := hT.smooth
  have : AlgebraicGeometry.IsNoetherian Z.subscheme := is_noetherian_center T hT Z eval2_smul_of_is_homogeneous
  have : TopologicalSpace.NoetherianSpace ↥Z.subscheme := inferInstance
  have h_loc_6245 : Topology.IsClosedEmbedding (⇑(Z.subschemeι).base) :=
    AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding Z.subschemeι
  have hrange : Set.range (⇑(Z.subschemeι).base) = (↑Z.support : Set ↥T.scheme) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  obtain ⟨y', hy'⟩ : ∃ y' : ↥Z.subscheme, (Z.subschemeι).base y' = y := by
    have h1 : y ∈ Set.range (⇑(Z.subschemeι).base) := by rw [hrange]; exact hy
    exact h1
  have hfin : (irreducibleComponents ↥Z.subscheme).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hC₁ : irreducibleComponent y' ∈ irreducibleComponents ↥Z.subscheme :=
    irreducibleComponent_mem_irreducibleComponents y'
  have h_mem_1200 : y' ∈ irreducibleComponent y' := mem_irreducibleComponent
  have h_loc_22171 : IsClosed
      (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
        C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C) := by
    refine Set.Finite.isClosed_biUnion (hfin.subset (fun C hC => hC.1)) ?_
    intro C hC
    exact h_loc_6245.isClosedMap _ (isClosed_of_mem_irreducibleComponents C hC.1)
  have hyR : y ∉ (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
      C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C) := by
    intro hmem
    obtain ⟨C, hC, h_loc_14410⟩ := Set.mem_iUnion₂.1 hmem
    obtain ⟨c, h_loc_19548, h_loc_5494⟩ := h_loc_14410
    have h_mem_2362 : c = y' := h_loc_6245.injective (by rw [h_loc_5494, hy'])
    have hdisj := scheme_resolution_criterion_1 T.base Z.subscheme (Z.subschemeι ≫ T.structure_morphism_to_spec) eval2_smul_of_is_homogeneous
      C hC.1 (irreducibleComponent y') hC₁ hC.2
    exact (Set.disjoint_left.mp hdisj (h_mem_2362 ▸ h_loc_19548)) h_mem_1200
  have h_mem_2400 : (↑Z.support : Set ↥T.scheme) ∩
        (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
          C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ
      = ((⇑(Z.subschemeι).base) '' (irreducibleComponent y')) ∩
        (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
          C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro a ⟨haS, h_mem_925⟩
      rw [← hrange] at haS
      obtain ⟨c, rfl⟩ := haS
      refine ⟨⟨c, ?_, rfl⟩, h_mem_925⟩
      by_contra hcc
      have eva_108 : irreducibleComponent c ≠ irreducibleComponent y' := by
        intro h_loc_5482
        exact hcc (h_loc_5482 ▸ mem_irreducibleComponent)
      exact h_mem_925 (Set.mem_iUnion₂.2 ⟨irreducibleComponent c,
        ⟨irreducibleComponent_mem_irreducibleComponents c, eva_108⟩,
        ⟨c, mem_irreducibleComponent, rfl⟩⟩)
    · rintro a ⟨h_mem_1722, h_mem_925⟩
      refine ⟨?_, h_mem_925⟩
      rw [← hrange]
      exact Set.image_subset_range _ _ h_mem_1722
  have h_le_4222 : IsIrreducible ((↑Z.support : Set ↥T.scheme) ∩
      (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
        C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ) := by
    rw [h_mem_2400]
    exact irreducible_inter_open
      (isIrreducible_irreducibleComponent.image _ h_loc_6245.continuous.continuousOn)
      h_loc_22171.isOpen_compl ⟨y, ⟨y', h_mem_1200, hy'⟩, hyR⟩
  exact ⟨⟨_, h_loc_22171.isOpen_compl⟩, hyR, h_le_4222⟩

private theorem smooth_center_transform (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u})
    (hT : T.theta_value_entry_nonvanishing) (Z : T.scheme.IdealSheafData)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec))
    (h_loc_23664 : boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : ideal_morphism_condition π Z)
    (Mon : T.scheme.IdealSheafData) (h_loc_20617 : boundary_ideal_condition_1 T.boundary Mon) :
    boundary_ideal_condition_1 (List.map (transform_ideal_sheaf π Z) T.boundary ++ [pullback_ideal_sheaf π Z])
      (Mon.comap π) := by
  have h_mem_2056 : pullback_ideal_sheaf π Z ∈
      List.map (transform_ideal_sheaf π Z) T.boundary ++ [pullback_ideal_sheaf π Z] := by simp
  have h_mem_2357 : ∀ D₀ ∈ T.boundary, transform_ideal_sheaf π Z D₀ ∈
      List.map (transform_ideal_sheaf π Z) T.boundary ++ [pullback_ideal_sheaf π Z] := by
    intro D₀ h_loc_8654
    exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, h_loc_8654, rfl⟩)
  have hfac : ∀ D₀ ∈ T.boundary, ∀ x' : ↥X',
      ∃ (U : X'.Opens) (ε : ℕ), x' ∈ U ∧
        (D₀.comap π).comap U.ι =
          (transform_ideal_sheaf π Z D₀).comap U.ι * (pullback_ideal_sheaf π Z).comap U.ι ^ ε := by
    intro D₀ h_loc_8654 x'
    obtain ⟨U, ε, hxU, _, _, h_loc_5482⟩ :=
      hG.scheme_data_4.normalized_gap_basis_condition T hT Z eval2_smul_of_is_homogeneous h_loc_23664 X' π hbl D₀ h_loc_8654 x'
    exact ⟨U, ε, hxU, h_loc_5482⟩
  have h_mem_4 : ∀ D₀ ∈ T.boundary,
      boundary_ideal_condition_1 (List.map (transform_ideal_sheaf π Z) T.boundary ++ [pullback_ideal_sheaf π Z])
        (D₀.comap π) := fun D₀ h_loc_8654 =>
    boundary_condition_of_local_factorization _ _ _ _ (h_mem_2357 D₀ h_loc_8654) h_mem_2056 (hfac D₀ h_loc_8654)
  refine boundary_condition_transfer ?_ (h_loc_20617.etale_chart_restrict_pullback π)
  intro D hD
  obtain ⟨D₀, h_loc_8654, rfl⟩ := List.mem_map.1 hD
  exact h_mem_4 D₀ h_loc_8654

private theorem smooth_center_pullback (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u})
    (hT : T.theta_value_entry_nonvanishing) (Z : T.scheme.IdealSheafData)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec))
    (h_loc_23664 : boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : ideal_morphism_condition π Z)
    (x' : ↥X') (z : ↥T.scheme)
    (coordinate_height_bound_one : ∀ D ∈ T.boundary,
      (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
      z ∈ D.support)
    (h_loc_8439 : ∀ D ∈ T.boundary,
      ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
      z ∉ D.support) :
    ∀ L : List T.scheme.IdealSheafData, (∀ D ∈ L, D ∈ T.boundary) →
      ∃ (U : X'.Opens) (m : U.toScheme.IdealSheafData) (s : ℕ), x' ∈ U ∧
        m ∈ Submonoid.closure ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (transform_ideal_sheaf π Z) T.boundary}) ∧
        ((L.prod).comap π).comap U.ι = m * ((pullback_ideal_sheaf π Z).comap U.ι) ^ s ∧
        ideal_order_at (L.prod) z = (s : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  intro L
  induction L with
  | nil =>
      intro _
      refine ⟨⊤, 1, 0, trivial, one_mem _, ?_, ?_⟩
      · rw [List.prod_nil, comap_one, comap_one, pow_zero, mul_one]
      · rw [List.prod_nil, Scheme.IdealSheafData.one_eq_top, ideal_order_top_1]
        simp
  | cons D L ih =>
      intro szp_100
      have hD : D ∈ T.boundary := szp_100 D List.mem_cons_self
      obtain ⟨U₁, m₁, s₁, hx1, hm1, heq1, h_loc_1628⟩ :=
        ih (fun D' hD' => szp_100 D' (List.mem_cons_of_mem _ hD'))
      obtain ⟨U₂, ε, hx2, h_arg_10480, h_arg_5756, heq2⟩ :=
        hG.scheme_data_4.normalized_gap_basis_condition T hT Z eval2_smul_of_is_homogeneous h_loc_23664 X' π hbl D hD x'
      have h_loc_10294 : (D.comap π).comap (U₁ ⊓ U₂).ι
          = (transform_ideal_sheaf π Z D).comap (U₁ ⊓ U₂).ι
            * ((pullback_ideal_sheaf π Z).comap (U₁ ⊓ U₂).ι) ^ ε := by
        have h : ((D.comap π).comap U₂.ι).comap
              (X'.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
            = ((transform_ideal_sheaf π Z D).comap U₂.ι
              * ((pullback_ideal_sheaf π Z).comap U₂.ι) ^ ε).comap
                (X'.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) := by
          rw [heq2]
        simp only [Scheme.IdealSheafData.ideal_sheaf_comap_mul, Scheme.IdealSheafData.comap_pow,
          comap_open_inclusion] at h
        exact h
      have h_loc_2546 : ((L.prod).comap π).comap (U₁ ⊓ U₂).ι
          = (m₁.comap (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)))
            * ((pullback_ideal_sheaf π Z).comap (U₁ ⊓ U₂).ι) ^ s₁ := by
        have h : (((L.prod).comap π).comap U₁.ι).comap
              (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
            = (m₁ * ((pullback_ideal_sheaf π Z).comap U₁.ι) ^ s₁).comap
                (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) := by
          rw [heq1]
        simp only [Scheme.IdealSheafData.ideal_sheaf_comap_mul, Scheme.IdealSheafData.comap_pow,
          comap_open_inclusion] at h
        exact h
      have h_loc_5402 : ideal_order_at D z = (ε : ℕ∞) := by
        rcases h_arg_10480 with h0 | h1
        · have h_exists_211 : ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
              (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme)
                ⊆ (↑D.support : Set ↥T.scheme)) := by
            intro hex
            have h_loc_21736 : ε = 1 := h_arg_5756.2 hex
            rw [h0] at h_loc_21736
            simp at h_loc_21736
          have hme_111 := h_loc_8439 D hD h_exists_211
          rw [h0, (ideal_order_zero_iff_not_mem_support D z).2 hme_111]
          simp
        · have h_le_1494 := coordinate_height_bound_one D hD (h_arg_5756.1 h1)
          rw [h1, IdealSheafPullback_1.boundary_order_eq_one T hT D hD z h_le_1494]
          simp
      refine ⟨U₁ ⊓ U₂, (transform_ideal_sheaf π Z D).comap (U₁ ⊓ U₂).ι
        * (m₁.comap (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))), ε + s₁, ⟨hx1, hx2⟩, ?_, ?_, ?_⟩
      · refine mul_mem (Submonoid.subset_closure ⟨transform_ideal_sheaf π Z D, ?_, rfl⟩) ?_
        · exact List.mem_map.2 ⟨D, hD, rfl⟩
        · exact comap_mem_boundary_closure
            (E := List.map (transform_ideal_sheaf π Z) T.boundary) inf_le_left m₁ hm1
      · rw [List.prod_cons, Scheme.IdealSheafData.ideal_sheaf_comap_mul, Scheme.IdealSheafData.ideal_sheaf_comap_mul,
          h_loc_10294, h_loc_2546, pow_add, mul_mul_mul_comm]
      · rw [List.prod_cons, ideal_order_mul T.base T.structure_morphism_to_spec D L.prod z, h_loc_5402, h_loc_1628,
          Nat.cast_add]

theorem smooth_center_exceptional (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u})
    (hT : T.theta_value_entry_nonvanishing) (Z : T.scheme.IdealSheafData)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec))
    (h_loc_23664 : boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : ideal_morphism_condition π Z)
    (Mon : T.scheme.IdealSheafData) (h_loc_20617 : boundary_ideal_condition_1 T.boundary Mon)
    (d : ℕ) (hd : Mon ≤ Z ^ d)
    (C : X'.IdealSheafData) (hC : pullback_ideal_sheaf π Z ^ d * C = Mon.comap π) :
    boundary_ideal_condition_1 (List.map (transform_ideal_sheaf π Z) T.boundary ++ [pullback_ideal_sheaf π Z]) C := by
  have := hT.charZero
  have := hT.smooth
  have h_loc_9028 : ideal_sheaf_condition_3 (pullback_ideal_sheaf π Z) := pullback_ideal_sheaf_condition hbl
  have h_mem_2056 : pullback_ideal_sheaf π Z ∈
      List.map (transform_ideal_sheaf π Z) T.boundary ++ [pullback_ideal_sheaf π Z] := by simp
  have h_loc_22718 := smooth_center_transform hG T hT Z eval2_smul_of_is_homogeneous h_loc_23664 X' π hbl Mon h_loc_20617
  have h_loc_8431 : ∀ U : X'.Opens,
      ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (transform_ideal_sheaf π Z) T.boundary})
        ⊆ ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (transform_ideal_sheaf π Z) T.boundary ++ [pullback_ideal_sheaf π Z]}) := by
    intro U
    exact Set.image_mono (fun D hD => List.mem_append_left _ hD)
  rw [boundary_ideal_iff_locally_generated]
  intro x'
  by_cases h_loc_20212 : x' ∈ (pullback_ideal_sheaf π Z).support
  · have h_loc_17408 : (π.base x') ∈ (↑Z.support : Set ↥T.scheme) := by
      have h0 : (↑(pullback_ideal_sheaf π Z).support : Set ↥X')
          = ⇑π.base ⁻¹' (↑Z.support : Set ↥T.scheme) := by
        rw [ideal_sheaf_pullback_eq_comap, support_comap_eq_preimage_1]
      have h1 : x' ∈ (↑(pullback_ideal_sheaf π Z).support : Set ↥X') := h_loc_20212
      rw [h0] at h1
      exact h1
    obtain ⟨V₀, h_arg_8601, h_arg_10073⟩ :=
      exists_center_neighborhood T hT Z eval2_smul_of_is_homogeneous (π.base x') h_loc_17408
    obtain ⟨W, h_loc_1835, h_loc_281⟩ :=
      (boundary_ideal_iff_locally_generated T.boundary Mon).1 h_loc_20617 (π.base x')
    obtain ⟨L, h_mem_1396, h_loc_2546⟩ := exists_list_of_mem_closure_comap W.ι T.boundary h_loc_281
    have h_loc_15393 : Mon.comap W.ι = (L.prod).comap W.ι := by
      rw [comap_list_prod W.ι L]
      exact h_loc_2546
    have h_mem_65 : π.base x' ∈ ((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
        ∩ (↑W : Set ↥T.scheme) := ⟨⟨h_loc_17408, h_arg_8601⟩, h_loc_1835⟩
    have hirr : IsIrreducible (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
        ∩ (↑W : Set ↥T.scheme)) := irreducible_inter_open h_arg_10073 W.2 ⟨_, h_mem_65⟩
    obtain ⟨η, hη⟩ := exists_generic_point_closure T.scheme hirr
    have h_mem_30 : η ∈ (↑Z.support : Set ↥T.scheme) := by
      have h1 : closure (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
          ∩ (↑W : Set ↥T.scheme)) ⊆ (↑Z.support : Set ↥T.scheme) :=
        closure_minimal (fun a ha => ha.1.1) (Z.support).2
      have h2 : η ∈ closure (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
          ∩ (↑W : Set ↥T.scheme)) := by
        rw [← hη]
        exact subset_closure rfl
      exact h1 h2
    have h_mem_50 : η ∈ W := generic_point_mem_open_1 hη W.2 ⟨_, h_mem_65, h_loc_1835⟩
    have coordinate_height_bound_one : ∀ D ∈ T.boundary, (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
        η ∈ D.support := by
      rintro D hD ⟨V, hyV, hsub⟩
      have h_mem_1149 : η ∈ V := generic_point_mem_open_1 hη V.2 ⟨_, h_mem_65, hyV⟩
      exact hsub ⟨h_mem_30, h_mem_1149⟩
    have h_loc_8439 : ∀ D ∈ T.boundary, ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
        η ∉ D.support := by
      intro D _ hnot hmem
      refine hnot ⟨V₀ ⊓ W, ⟨h_arg_8601, h_loc_1835⟩, ?_⟩
      have hsub := subset_closed_of_generic_mem hη (D.support).2 hmem
      intro a ha
      have harnack_imaginary_part : a ∈ (↑Z.support : Set ↥T.scheme) := ha.1
      have polynomial_differentiation : a ∈ (↑(V₀ ⊓ W) : Set ↥T.scheme) := ha.2
      rw [TopologicalSpace.Opens.coe_inf] at polynomial_differentiation
      exact hsub ⟨⟨harnack_imaginary_part, polynomial_differentiation.1⟩, polynomial_differentiation.2⟩
    obtain ⟨U₂, m, s, hx2, h_arg_5524, h_loc_9715, h_loc_12579⟩ :=
      smooth_center_pullback hG T hT Z eval2_smul_of_is_homogeneous h_loc_23664 X' π hbl x' η coordinate_height_bound_one h_loc_8439 L h_mem_1396
    have h_loc_6411 : ((d : ℕ) : ℕ∞) ≤ ideal_order_at Mon η := by
      have h1 : η ∈ order_at_least_locus Z 1 := (order_one_locus_iff_support Z η).2 h_mem_30
      have h2 : η ∈ order_at_least_locus (Z ^ d) (d * 1) := order_locus_subset_pow Z d 1 h1
      rw [mul_one] at h2
      have h3 : ((d : ℕ) : ℕ∞) ≤ ideal_order_at (Z ^ d) η := (mem_order_at_least_locus _ _ _).1 h2
      exact le_trans h3 (ideal_order_antitone_2 hd η)
    have h_loc_8877 : ideal_order_at Mon η = ideal_order_at (L.prod) η := by
      rw [← ideal_order_at_open W Mon η h_mem_50, ← ideal_order_at_open W (L.prod) η h_mem_50, h_loc_15393]
    have hds : d ≤ s := by
      rw [h_loc_8877, h_loc_12579] at h_loc_6411
      exact_mod_cast h_loc_6411
    refine ⟨U₂ ⊓ π ⁻¹ᵁ W, ⟨hx2, h_loc_1835⟩, ?_⟩
    have hlo_102 : ∀ J : T.scheme.IdealSheafData,
        (J.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          = (J.comap W.ι).comap (π.resLE W (U₂ ⊓ π ⁻¹ᵁ W) inf_le_right) := by
      intro J
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Scheme.Hom.resLE_comp_ι]
    have h_loc_3462 : (Mon.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
        = ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by
      rw [hlo_102 Mon, hlo_102 (L.prod), h_loc_15393]
    have h_le_5527 : ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
        = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
          * ((pullback_ideal_sheaf π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ s := by
      have h : (((L.prod).comap π).comap U₂.ι).comap
            (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂))
          = (m * ((pullback_ideal_sheaf π Z).comap U₂.ι) ^ s).comap
              (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)) := by
        rw [h_loc_9715]
      simp only [Scheme.IdealSheafData.ideal_sheaf_comap_mul, Scheme.IdealSheafData.comap_pow,
        comap_open_inclusion] at h
      exact h
    have hm' : (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂))) ∈
        Submonoid.closure ((fun D : X'.IdealSheafData => D.comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ''
          {D | D ∈ List.map (transform_ideal_sheaf π Z) T.boundary}) :=
      comap_mem_boundary_closure (E := List.map (transform_ideal_sheaf π Z) T.boundary)
        inf_le_left m h_arg_5524
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : d + (s - d) = s := Nat.add_sub_cancel' hds
    have h_loc_4614 : ((pullback_ideal_sheaf π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          * (C.comap (U₂ ⊓ π ⁻¹ᵁ W).ι)
        = ((pullback_ideal_sheaf π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
            * ((pullback_ideal_sheaf π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
      calc ((pullback_ideal_sheaf π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
              * (C.comap (U₂ ⊓ π ⁻¹ᵁ W).ι)
          = (((pullback_ideal_sheaf π Z) ^ d) * C).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by
            rw [Scheme.IdealSheafData.ideal_sheaf_comap_mul]
        _ = (Mon.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by rw [hC]
        _ = ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := h_loc_3462
        _ = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
              * ((pullback_ideal_sheaf π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ s := h_le_5527
        _ = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
              * ((pullback_ideal_sheaf π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (d + (s - d)) := by
            rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
        _ = ((pullback_ideal_sheaf π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ d
              * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
                * ((pullback_ideal_sheaf π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
            rw [pow_add]
            exact mul_left_comm _ _ _
        _ = ((pullback_ideal_sheaf π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
              * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
                * ((pullback_ideal_sheaf π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
            rw [Scheme.IdealSheafData.comap_pow]
    have h_loc_20057 := (h_loc_9028.pow d).comap_mul_left_cancel (U₂ ⊓ π ⁻¹ᵁ W) h_loc_4614
    rw [h_loc_20057]
    have h_mem_1426 : (pullback_ideal_sheaf π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι ∈
        ((fun D : X'.IdealSheafData => D.comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ''
          {D | D ∈ List.map (transform_ideal_sheaf π Z) T.boundary ++ [pullback_ideal_sheaf π Z]}) :=
      ⟨pullback_ideal_sheaf π Z, h_mem_2056, rfl⟩
    refine mul_mem (Submonoid.closure_mono (h_loc_8431 (U₂ ⊓ π ⁻¹ᵁ W)) hm') ?_
    exact pow_mem (Submonoid.subset_closure h_mem_1426) (s - d)
  · obtain ⟨U₀, hx0, h_mem_2540⟩ :=
      (boundary_ideal_iff_locally_generated _ _).1 h_loc_22718 x'
    have h_mem_1683 : x' ∈ (pullback_ideal_sheaf π Z).support.compl :=
      (mem_closed_compl _ _).2 h_loc_20212
    refine ⟨U₀ ⊓ (pullback_ideal_sheaf π Z).support.compl, ⟨hx0, h_mem_1683⟩, ?_⟩
    have number_field_polynomial_4 : (pullback_ideal_sheaf π Z).comap (U₀ ⊓ (pullback_ideal_sheaf π Z).support.compl).ι = 1 := by
      refine comap_eq_one_of_disjoint_support _ _ ?_
      intro x hx
      exact (mem_closed_compl _ _).1 hx.2
    have h_loc_19445 : C.comap (U₀ ⊓ (pullback_ideal_sheaf π Z).support.compl).ι
        = (Mon.comap π).comap (U₀ ⊓ (pullback_ideal_sheaf π Z).support.compl).ι := by
      calc C.comap (U₀ ⊓ (pullback_ideal_sheaf π Z).support.compl).ι
          = (1 : (U₀ ⊓ (pullback_ideal_sheaf π Z).support.compl).toScheme.IdealSheafData) ^ d
              * C.comap (U₀ ⊓ (pullback_ideal_sheaf π Z).support.compl).ι := by
            rw [one_pow, one_mul]
        _ = ((pullback_ideal_sheaf π Z).comap (U₀ ⊓ (pullback_ideal_sheaf π Z).support.compl).ι) ^ d
              * C.comap (U₀ ⊓ (pullback_ideal_sheaf π Z).support.compl).ι := by rw [number_field_polynomial_4]
        _ = (((pullback_ideal_sheaf π Z) ^ d) * C).comap
              (U₀ ⊓ (pullback_ideal_sheaf π Z).support.compl).ι := by
            rw [Scheme.IdealSheafData.ideal_sheaf_comap_mul, Scheme.IdealSheafData.comap_pow]
        _ = (Mon.comap π).comap (U₀ ⊓ (pullback_ideal_sheaf π Z).support.compl).ι := by rw [hC]
    rw [h_loc_19445]
    have hfin := comap_mem_boundary_closure
      (E := List.map (transform_ideal_sheaf π Z) T.boundary ++ [pullback_ideal_sheaf π Z])
      (inf_le_left : U₀ ⊓ (pullback_ideal_sheaf π Z).support.compl ≤ U₀) _ h_mem_2540
    rwa [comap_open_inclusion] at hfin

theorem boundary_resolution_step_1 (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u})
    (hT : T.theta_value_entry_nonvanishing) (Z : T.scheme.IdealSheafData)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec))
    (h_loc_23664 : boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : ideal_morphism_condition π Z)
    (has_normalized_inverse_data Mon period_map_absolute_value_bound : T.scheme.IdealSheafData) (m sum_exponents_le_total_degree : ℕ)
    (hsplit : MonomialIdealFactorization T.boundary has_normalized_inverse_data Mon period_map_absolute_value_bound)
    (h_le_7942 : (↑Z.support : Set ↥T.scheme) ⊆ order_at_least_locus has_normalized_inverse_data m)
    (h_loc_7108 : ∀ x ∈ Z.support, ideal_order_at period_map_absolute_value_bound x = (sum_exponents_le_total_degree : ℕ∞))
    (B' : X'.IdealSheafData) (hB' : pullback_ideal_sheaf π Z ^ m * B' = has_normalized_inverse_data.comap π)
    (A' : X'.IdealSheafData) (hA' : pullback_ideal_sheaf π Z ^ sum_exponents_le_total_degree * A' = period_map_absolute_value_bound.comap π)
    (C : X'.IdealSheafData)
    (hC : pullback_ideal_sheaf π Z ^ m * C = Mon.comap π * pullback_ideal_sheaf π Z ^ sum_exponents_le_total_degree) :
    MonomialIdealFactorization
      (List.map (transform_ideal_sheaf π Z) T.boundary ++ [pullback_ideal_sheaf π Z]) B' C A' := by
  have := hT.charZero
  have := hT.smooth
  have h_loc_9028 : ideal_sheaf_condition_3 (pullback_ideal_sheaf π Z) := pullback_ideal_sheaf_condition hbl
  have h_mem_2056 : pullback_ideal_sheaf π Z ∈
      List.map (transform_ideal_sheaf π Z) T.boundary ++ [pullback_ideal_sheaf π Z] := by
    simp
  have h_mem_2357 : ∀ D₀ ∈ T.boundary, transform_ideal_sheaf π Z D₀ ∈
      List.map (transform_ideal_sheaf π Z) T.boundary ++ [pullback_ideal_sheaf π Z] := by
    intro D₀ h_loc_8654
    exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, h_loc_8654, rfl⟩)
  have hfac : ∀ D₀ ∈ T.boundary, ∀ x' : ↥X',
      ∃ (U : X'.Opens) (ε : ℕ), x' ∈ U ∧
        (D₀.comap π).comap U.ι =
          (transform_ideal_sheaf π Z D₀).comap U.ι * (pullback_ideal_sheaf π Z).comap U.ι ^ ε := by
    intro D₀ h_loc_8654 x'
    obtain ⟨U, ε, hxU, _, _, h_loc_5482⟩ :=
      hG.scheme_data_4.normalized_gap_basis_condition T hT Z eval2_smul_of_is_homogeneous h_loc_23664 X' π hbl D₀ h_loc_8654 x'
    exact ⟨U, ε, hxU, h_loc_5482⟩
  have h_mem_4 : ∀ D₀ ∈ T.boundary,
      boundary_ideal_condition_1 (List.map (transform_ideal_sheaf π Z) T.boundary ++ [pullback_ideal_sheaf π Z])
        (D₀.comap π) := by
    intro D₀ h_loc_8654
    exact boundary_condition_of_local_factorization _ _ _ _ (h_mem_2357 D₀ h_loc_8654) h_mem_2056 (hfac D₀ h_loc_8654)
  have h_loc_1250 : boundary_ideal_condition_1 (List.map (transform_ideal_sheaf π Z) T.boundary ++ [pullback_ideal_sheaf π Z])
      (Mon.comap π) := by
    refine boundary_condition_transfer ?_ (hsplit.monomial.etale_chart_restrict_pullback π)
    intro D hD
    obtain ⟨D₀, h_loc_8654, rfl⟩ := List.mem_map.1 hD
    exact h_mem_4 D₀ h_loc_8654
  have key : pullback_ideal_sheaf π Z ^ m * B' = pullback_ideal_sheaf π Z ^ m * (C * A') := by
    rw [← mul_assoc (pullback_ideal_sheaf π Z ^ m) C A', hC, hB', hsplit.eq_mul,
      Scheme.IdealSheafData.ideal_sheaf_comap_mul,
      mul_assoc (Mon.comap π) (pullback_ideal_sheaf π Z ^ sum_exponents_le_total_degree) A', hA']
  refine ⟨(h_loc_9028.pow m).laurent_coefficient_bound key, ?_, ?_, ?_⟩
  · intro x hx
    have hx1 : x ∈ (↑(pullback_ideal_sheaf π Z ^ m * C).support : Set ↥X') :=
      support_subset_mul_right _ C hx
    rw [hC] at hx1
    rcases support_mul_subset_union _ _ hx1 with h1 | h2
    · rw [support_comap_eq_preimage_1] at h1
      obtain ⟨D₀, h_loc_8654, hxD⟩ := Set.mem_iUnion₂.1 (hsplit.support_subset_union h1)
      have hx' : x ∈ (↑((D₀.comap π)).support : Set ↥X') := by
        rw [support_comap_eq_preimage_1]
        exact hxD
      rcases support_subset_union_of_local_factorization _ _ _ (hfac D₀ h_loc_8654) hx' with h3 | h4
      · exact Set.mem_iUnion₂.2 ⟨_, h_mem_2357 D₀ h_loc_8654, h3⟩
      · exact Set.mem_iUnion₂.2 ⟨_, h_mem_2056, h4⟩
    · exact Set.mem_iUnion₂.2 ⟨_, h_mem_2056, support_pow_subset _ _ h2⟩
  · rcases Nat.lt_or_ge sum_exponents_le_total_degree m with hms | hms
    · have hsub : (↑Z.support : Set ↥T.scheme) ⊆ order_at_least_locus Mon (m - sum_exponents_le_total_degree) := by
        intro x hx
        refine (mem_order_at_least_locus Mon (m - sum_exponents_le_total_degree) x).2 ?_
        have h1 : (m : ℕ∞) ≤ ideal_order_at has_normalized_inverse_data x := (mem_order_at_least_locus has_normalized_inverse_data m x).1 (h_le_7942 hx)
        rw [hsplit.order_of_monomial_factorization T.structure_morphism_to_spec x, h_loc_7108 x hx] at h1
        exact nat_sub_le_of_le_add h1
      have hle : Mon ≤ Z ^ (m - sum_exponents_le_total_degree) :=
        ideal_boundary_of_smooth_center T.structure_morphism_to_spec Z Mon T.boundary h_loc_23664 (m - sum_exponents_le_total_degree) hsub
      have finite_group_eq : pullback_ideal_sheaf π Z ^ (m - sum_exponents_le_total_degree) * C = Mon.comap π := by
        refine (h_loc_9028.pow sum_exponents_le_total_degree).laurent_coefficient_bound ?_
        rw [← mul_assoc (pullback_ideal_sheaf π Z ^ sum_exponents_le_total_degree) (pullback_ideal_sheaf π Z ^ (m - sum_exponents_le_total_degree)) C,
          ← pow_add, Nat.add_sub_cancel' hms.le, hC,
          mul_comm (Mon.comap π) (pullback_ideal_sheaf π Z ^ sum_exponents_le_total_degree)]
      exact smooth_center_exceptional hG T hT Z eval2_smul_of_is_homogeneous h_loc_23664 X' π hbl Mon
        hsplit.monomial (m - sum_exponents_le_total_degree) hle C finite_group_eq
    · have matrix_geometry_identity : C = Mon.comap π * pullback_ideal_sheaf π Z ^ (sum_exponents_le_total_degree - m) := by
        refine (h_loc_9028.pow m).laurent_coefficient_bound ?_
        rw [hC,
          ← mul_assoc (pullback_ideal_sheaf π Z ^ m) (Mon.comap π)
            (pullback_ideal_sheaf π Z ^ (sum_exponents_le_total_degree - m)),
          mul_comm (pullback_ideal_sheaf π Z ^ m) (Mon.comap π),
          mul_assoc (Mon.comap π) (pullback_ideal_sheaf π Z ^ m)
            (pullback_ideal_sheaf π Z ^ (sum_exponents_le_total_degree - m)),
          ← pow_add, Nat.add_sub_cancel' hms]
      rw [matrix_geometry_identity]
      exact boundary_ideal_mul _ h_loc_1250 (boundary_ideal_pow _ (boundary_ideal_of_mem h_mem_2056) _)
  · rintro D hD BoundedProjectionData h_loc_18062 hCD h_le_3171 hCA
    rcases List.mem_append.1 hD with hD' | hD'
    · obtain ⟨D₀, h_loc_8654, rfl⟩ := List.mem_map.1 hD'
      obtain ⟨η', C0, h_loc_20057, _, h_arg_4786, _, h_arg_3897⟩ :=
        hG.normalized_gap_condition T hT Z eval2_smul_of_is_homogeneous h_loc_23664 X' π hbl D₀ h_loc_8654 BoundedProjectionData
          (component_of_maximal_irreducible h_loc_18062 hCD h_le_3171)
      obtain ⟨hc1, nor_101, hc3⟩ := irreducible_component_characterization h_arg_4786
      have h_mem_1449 : η' ∈ BoundedProjectionData := by
        rw [h_loc_20057]
        exact subset_closure (Set.mem_singleton η')
      have h2 : η' ∈ (↑(period_map_absolute_value_bound.comap π).support : Set ↥X') := by
        rw [← hA']
        exact support_subset_mul_right _ _ (hCA h_mem_1449)
      rw [support_comap_eq_preimage_1] at h2
      have h_subset_64 : C0 ⊆ (↑period_map_absolute_value_bound.support : Set ↥T.scheme) := by
        rw [h_arg_3897]
        exact closure_minimal (Set.singleton_subset_iff.2 h2) period_map_absolute_value_bound.support.2
      exact hsplit.polynomial_reduction_4 D₀ h_loc_8654 C0 hc1 nor_101 hc3 h_subset_64
    · rw [List.mem_singleton] at hD'
      subst hD'
      exact hG.normalized_gap_condition_1 T hT Z eval2_smul_of_is_homogeneous h_loc_23664 X' π hbl period_map_absolute_value_bound sum_exponents_le_total_degree h_loc_7108 A' hA'
        BoundedProjectionData (component_of_maximal_irreducible h_loc_18062 hCD h_le_3171) hCA

end h_arg_6449

end SchemeGeometry_7

end
