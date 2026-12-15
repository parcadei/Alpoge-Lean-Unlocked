import Mathlib
import R.LiftUnique_M92452
import R.CompBaseApply_M09175
import R.ExistsAlgebraicallyClosedLift_M27521
import R.SchemeConstructionAux_M59081
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.TransformEqComapConstruction_M47406
import R.TransitionIsBlowup_M98547
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.SchemeResolution_M84029
import R.IsNoetherianOfAffineSections_M62918
import R.AffineTargetData_M21731
import R.ClosedImmersionOfClopen_M06676
import R.RightInjectionRangeEqualsLeftComplemen_M83389
import R.KernelSubschemeReduced_M83962
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StageMorphismEqSubschemeInclusion_M80076
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry_7

namespace AffineSchemeModel

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]

variable (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex)

theorem stage_is_noetherian (i : ℕ) (hi : i ≤ S.sum_nat_abs_coeff_le) :
    AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate i) := by
  have h_loc_16034 : IsNoetherianRing ↥(CommRingCat.of k) := by
    show IsNoetherianRing k
    infer_instance
  have hspec : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) :=
    AlgebraicGeometry.isNoetherian_Spec.mpr h_loc_16034
  have h_loc_19419 : AlgebraicGeometry.IsNoetherian S.base_scheme :=
    noetherian_of_quasi_compact_locally_finite_type S.structure_morphism_1
  have h0 : AlgebraicGeometry.IsNoetherian (S.blowup_sequence_1.extend_by_product 0) :=
    noetherian_of_iso S.blowup_sequence_1.isoZero.symm
  revert hi
  induction i with
  | zero =>
    intro _
    exact h0
  | succ n ih =>
    intro hi
    have hn : AlgebraicGeometry.IsNoetherian (S.blowup_sequence_1.extend_by_product n) :=
      ih (Nat.le_of_succ_le hi)
    exact noetherian_of_ideal_morphism (S.blowup_sequence_1.transition_is_blowup n hi)

theorem stage_morphism_eq_subscheme_inclusion (j : ℕ) :
    S.stage_morphism j = (S.stage_ideal_sheaf_3 j).subschemeι := rfl

private theorem noetherian_space_of_closed_immersion
    {Z X : Scheme.{u}} (f : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥X) :
    TopologicalSpace.NoetherianSpace ↥Z := by
  have := h
  have nonvanishing_on_closed_ball_of_frequently := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding f
  exact nonvanishing_on_closed_ball_of_frequently.toIsEmbedding.toIsInducing.noetherianSpace

theorem indexed_scheme_noetherian (j : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate j)) :
    TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme j) :=
  noetherian_space_of_closed_immersion (S.stage_ideal_sheaf_3 j).subschemeι h

theorem stage_ideal_inclusion (i : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate (i + 1))) :
    AlgebraicGeometry.QuasiCompact
      (ideal_subscheme_inclusion (S.transition_morphism i) (S.stage_ideal_sheaf_2 i) (S.stage_ideal_sheaf_3 i)) := by
  have := h
  exact quasi_compact_subscheme_inclusion _ _ _

def indexed_open_subset (i : ℕ) (h : IsOpen (S.indexed_scheme_locus i)) : (S.indexed_scheme i).Opens :=
  ⟨S.indexed_scheme_locus i, h⟩

theorem coe_indexed_open (i : ℕ) (h : IsOpen (S.indexed_scheme_locus i)) :
    ((S.indexed_open_subset i h : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) =
      S.indexed_scheme_locus i := rfl

theorem stage_open_subset (i : ℕ) (h : IsOpen (S.indexed_scheme_locus i))
    (_hn : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i)) :
    Disjoint ((S.indexed_open_subset i h : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i))
      ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 : x ∈ S.indexed_scheme_locus i := hx
  have h2 : x ∈ closure (S.indexed_scheme_locus i) := subset_closure h1
  exact hx' h2

theorem indexed_open_union (i : ℕ) (h : IsOpen (S.indexed_scheme_locus i))
    (hn : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i)) :
    ((S.indexed_open_subset i h : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) ∪
        ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) = Set.univ := by
  have := hn
  rw [S.coe_indexed_open i h, S.tower_open_eq_compl i, S.closed_locus_coe i]
  exact Set.union_compl_self _

theorem is_compl_stage_open (i : ℕ) (h : IsOpen (S.indexed_scheme_locus i))
    (hn : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i)) :
    IsCompl (S.indexed_open_subset i h) (S.indexed_open i) := by
  have hd := S.stage_open_subset i h hn
  have hu := S.indexed_open_union i h hn
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot,
      ← Set.disjoint_iff_inter_eq_empty]
    exact hd
  · rw [codisjoint_iff]
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top]
    exact hu

theorem indexed_open_eq_compl_locus (i : ℕ) :
    ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) =
      ((S.tower_closed_locus i : TopologicalSpace.Closeds ↥(S.indexed_scheme i)) :
        Set ↥(S.indexed_scheme i))ᶜ := rfl

theorem is_closed_indexed_open (i : ℕ)
    (hn : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i))
    (h : IsOpen (S.indexed_scheme_locus i)) :
    IsClosed ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) := by
  have := hn
  have hc : ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i))
      = (S.indexed_scheme_locus i)ᶜ := by
    rw [S.indexed_open_eq_compl_locus i, S.closed_locus_coe i]
  rw [hc]
  exact isClosed_compl_iff.mpr h

theorem stage_locus_subset_support (i : ℕ) :
    ⇑(S.stage_morphism i).base '' (S.indexed_scheme_locus i) ⊆
      ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
  rintro x ⟨y, hy, rfl⟩
  rw [S.indexed_locus_eq_union i, Set.mem_sUnion] at hy
  obtain ⟨C, hC, h_loc_14410⟩ := hy
  exact ((S.center_image_subset_support i C).mp hC).2 ⟨y, h_loc_14410, rfl⟩

theorem subset_indexed_open (i : ℕ)
    (hn : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i))
    (h : IsOpen (S.indexed_scheme_locus i)) :
    ((S.stage_ideal_2 i).support : Set ↥(S.indexed_scheme i)) ⊆
      ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) := by
  have := hn
  have co_mul_vec_eq_map_of_real_mul_vec : ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) =
      (S.indexed_scheme_locus i)ᶜ := by
    rw [S.tower_open_eq_compl i, S.closed_locus_coe i]
  have h_loc_10754 := (S.indexed_open i).ι.isOpenEmbedding
  have h_ne_zero_562 := h_loc_10754.toIsEmbedding.toIsInducing.noetherianSpace
  have h_loc_21665 := noetherian_space_of_closed_immersion
    ((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).subschemeι h_ne_zero_562
  have hqc : AlgebraicGeometry.QuasiCompact
      (((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).subschemeι ≫
        (S.indexed_open i).ι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hr : Set.range ⇑(S.indexed_open i).ι.base =
      ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) :=
    (S.indexed_open i).range_ι
  rw [S.stage_ideal_eq_kernel i, Scheme.Hom.support_ker, co_mul_vec_eq_map_of_real_mul_vec]
  refine closure_minimal ?_ h.isClosed_compl
  rintro y ⟨z, rfl⟩
  rw [← co_mul_vec_eq_map_of_real_mul_vec, ← hr]
  exact ⟨_, rfl⟩

theorem indexed_scheme_reduced [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j))
    (i : ℕ) (hi : i ≤ S.sum_nat_abs_coeff_le) :
    AlgebraicGeometry.IsReduced (S.indexed_scheme i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have hq : AlgebraicGeometry.QuasiCompact S.emb := inferInstance
    have rat_norm_inv_two_le_one : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.blowup_sequence_1.isoZero.inv) :=
      inferInstance
    exact kernel_subscheme_reduced (S.emb ≫ S.blowup_sequence_1.isoZero.inv)
  | succ n ih =>
    intro hi
    have h_loc_10644 : AlgebraicGeometry.IsReduced (S.stage_ideal_sheaf_3 n).subscheme :=
      ih (Nat.le_of_succ_le hi)
    have hno : AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate (n + 1)) := hN (n + 1) hi
    have hqc : AlgebraicGeometry.QuasiCompact
        (ideal_subscheme_inclusion (S.transition_morphism n) (S.stage_ideal_sheaf_2 n) (S.stage_ideal_sheaf_3 n)) :=
      SchemeGeometry_7.quasi_compact_ideal_inclusion
        (S.transition_morphism n) (S.stage_ideal_sheaf_2 n) (S.stage_ideal_sheaf_3 n)
    exact reduced_transform_subscheme (S.transition_morphism n) (S.stage_ideal_sheaf_2 n)
      (S.stage_ideal_sheaf_3 n) (S.blowup_sequence_1.transition_is_blowup n hi)

private theorem range_inl_eq_preimage {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' V := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base z) = a.base z := by
      have h := congrArg (fun f : A ⟶ X => f.base z) (coprod.inl_desc a b)
      exact h
    rw [Set.mem_preimage, h1]
    exact ha z
  · intro z hz
    by_contra hme_111
    have hz2 : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [right_injection_range_equals_left_complement]
      exact hme_111
    obtain ⟨y, rfl⟩ := hz2
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      exact h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj hz (hb y)

private theorem range_inr_eq_preimage {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' W := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      exact h
    rw [Set.mem_preimage, h1]
    exact hb y
  · intro z hz
    rw [right_injection_range_equals_left_complement]
    intro h_le_1280
    obtain ⟨x, rfl⟩ := h_le_1280
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base x) = a.base x := by
      have h := congrArg (fun f : A ⟶ X => f.base x) (coprod.inl_desc a b)
      exact h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj (ha x) hz

private theorem vanishing_ideal_of_closed_set {X : Scheme.{u}}
    [AlgebraicGeometry.IsReduced X] (C : X.Opens)
    (hC : IsClosed ((C : Set ↥X))) (J : X.IdealSheafData)
    (blo_104 : J = Scheme.IdealSheafData.vanishingIdeal
      (⟨(C : Set ↥X), hC⟩ : TopologicalSpace.Closeds ↥X)) :
    ∃ e : J.subscheme ≅ C.toScheme, e.hom ≫ C.ι = J.subschemeι := by
  subst blo_104
  exact exists_vanishing_subscheme_iso C hC

private theorem ideal_morphism_factorization {X X₁ S₀ : Scheme.{u}} (j : S₀ ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [Mono j]
    [AlgebraicGeometry.IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (hπ : ideal_morphism_condition π Z) (D : X.IdealSheafData) (hD : Scheme.Hom.ker j = D)
    (q : (transform_ideal_sheaf π Z D).subscheme ⟶ S₀)
    (hq : q ≫ j = (transform_ideal_sheaf π Z D).subschemeι ≫ π) :
    ideal_morphism_condition q (Z.comap j) := by
  subst hD
  have h2 := strict_transform_inclusion_square j π Z
  have h3 : q = transformed_subscheme_morphism j π Z := by
    rw [← cancel_mono j, hq, h2]
  rw [h3]
  exact ideal_morphism_base_change j π Z hπ

private theorem coproduct_of_disjoint_cover {A A' F : Scheme.{u}} (g : A' ⟶ A) (j : F ⟶ A)
    (I : A.IdealSheafData) (V W : A.Opens)
    (hdisj : Disjoint ((V : Set ↥A)) ((W : Set ↥A)))
    (hcov : (V : Set ↥A) ∪ (W : Set ↥A) = Set.univ)
    (hgV : ∀ x : ↥A', g.base x ∈ (V : Set ↥A))
    (h_le_3896 : ∀ y : ↥F, j.base y ∈ (W : Set ↥A))
    (e : F ≅ W.toScheme) (he : e.hom ≫ W.ι = j)
    (h_le_4102 : I.comap W.ι = ⊤)
    (h_loc_19474 : A' ⟶ V.toScheme) (h_loc_6259 : h_loc_19474 ≫ V.ι = g)
    (ideal_condition_of_lt_length : ideal_morphism_condition h_loc_19474 (I.comap V.ι)) :
    ideal_morphism_condition (coprod.desc g j) I := by
  have h_loc_14562 : Set.range ⇑(coprod.inl : A' ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ V).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact range_inl_eq_preimage g j _ _ hdisj hgV h_le_3896
  have h_loc_5812 : Set.range ⇑(coprod.inr : F ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ W).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact range_inr_eq_preimage g j _ _ hdisj hgV h_le_3896
  obtain ⟨δ, hδ⟩ : ∃ δ : A' ≅ (coprod.desc g j ⁻¹ᵁ V).toScheme,
      δ.hom ≫ (coprod.desc g j ⁻¹ᵁ V).ι = (coprod.inl : A' ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ h_loc_14562, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ h_loc_14562⟩
  obtain ⟨ε, hε⟩ : ∃ ε : F ≅ (coprod.desc g j ⁻¹ᵁ W).toScheme,
      ε.hom ≫ (coprod.desc g j ⁻¹ᵁ W).ι = (coprod.inr : F ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ h_loc_5812, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ h_loc_5812⟩
  have exists_root_action_scalar : δ.hom ≫ (coprod.desc g j ∣_ V) = h_loc_19474 := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hδ,
      coprod.inl_desc, h_loc_6259]
  have grading_compatibility_of_conjugation : ε.hom ≫ (coprod.desc g j ∣_ W) = e.hom := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hε,
      coprod.inr_desc, he]
  have hV : ideal_morphism_condition (coprod.desc g j ∣_ V) (I.comap V.ι) := by
    have hb := ideal_condition_of_lt_length.blowup_compatible_of_iso δ.symm
    rw [← exists_root_action_scalar, Iso.symm_hom, Iso.inv_hom_id_assoc] at hb
    exact hb
  have h_loc_10930 : IsIso (coprod.desc g j ∣_ W) := by
    have hw : (coprod.desc g j ∣_ W) = ε.inv ≫ e.hom := by
      rw [← grading_compatibility_of_conjugation, Iso.inv_hom_id_assoc]
    rw [hw]
    infer_instance
  have hW : ideal_morphism_condition (coprod.desc g j ∣_ W) (I.comap W.ι) := by
    rw [h_le_4102]
    exact ideal_morphism_condition.ideal_morphism_top_of_iso _
  have h_loc_16264 : ∀ b : Bool,
      IsOpenImmersion (Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) := by
    intro b
    cases b
    · exact (inferInstance : IsOpenImmersion V.ι)
    · exact (inferInstance : IsOpenImmersion W.ι)
  refine ideal_morphism_condition.ideal_morphism_of_open_cover (coprod.desc g j) I
      (fun b : Bool => Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b)
      (fun b : Bool => Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) ?_ ?_
  · intro x
    by_cases hx : x ∈ (V : Set ↥A)
    · refine ⟨false, ?_⟩
      show x ∈ Set.range ⇑V.ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    · refine ⟨true, ?_⟩
      show x ∈ Set.range ⇑W.ι.base
      rw [Scheme.Opens.range_ι]
      have hxu : x ∈ (V : Set ↥A) ∪ (W : Set ↥A) := by rw [hcov]; trivial
      exact hxu.resolve_left hx
  · intro b
    cases b
    · show ideal_morphism_condition (pullback.snd (coprod.desc g j) V.ι) (I.comap V.ι)
      have hb := hV.blowup_compatible_of_iso (pullbackRestrictIsoRestrict (coprod.desc g j) V)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb
    · show ideal_morphism_condition (pullback.snd (coprod.desc g j) W.ι) (I.comap W.ι)
      have hb := hW.blowup_compatible_of_iso (pullbackRestrictIsoRestrict (coprod.desc g j) W)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb

theorem coproduct_ideal_morphism_condition [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (i : ℕ) (hi : i < S.sum_nat_abs_coeff_le)
    (h : IsOpen (S.indexed_scheme_locus i))
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j)) :
    ideal_morphism_condition (coprod.desc (S.stage_transition i) (S.stage_structure_map_1 i)) (S.stage_ideal_2 i) := by
  have form_nonneg_of_mem : AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate i) := hN i hi.le
  have hn1 : AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate (i + 1)) := hN (i + 1) hi
  have h_loc_936 : TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate i) := inferInstance
  have h_loc_20103 : TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate (i + 1)) := inferInstance
  have h_loc_9495 : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i) :=
    S.indexed_scheme_noetherian i h_loc_936
  have h_loc_19950 : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme (i + 1)) :=
    S.indexed_scheme_noetherian (i + 1) h_loc_20103
  have h_loc_10644 : AlgebraicGeometry.IsReduced (S.indexed_scheme i) :=
    S.indexed_scheme_reduced hN i hi.le
  have h_loc_2193 : AlgebraicGeometry.QuasiCompact
      (ideal_subscheme_inclusion (S.transition_morphism i) (S.stage_ideal_sheaf_2 i) (S.stage_ideal_sheaf_3 i)) :=
    S.stage_ideal_inclusion i h_loc_20103
  have hUc : IsClosed ((S.indexed_open_subset i h : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) := by
    rw [S.coe_indexed_open i h]
    exact S.is_closed_stage_locus i
  have hFI : S.stage_ideal_3 i
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨((S.indexed_open_subset i h : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)), hUc⟩ :
            TopologicalSpace.Closeds ↥(S.indexed_scheme i)) := by
    rw [S.stage_ideal_eq_vanishing_ideal i]
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    show ((S.tower_closed_locus i : TopologicalSpace.Closeds ↥(S.indexed_scheme i)) :
        Set ↥(S.indexed_scheme i)) =
      ((S.indexed_open_subset i h : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i))
    rw [S.closed_locus_coe i, S.coe_indexed_open i h]
  obtain ⟨e, he⟩ := vanishing_ideal_of_closed_set (S.indexed_open_subset i h) hUc
    (S.stage_ideal_3 i) hFI
  have h_loc_6936 : ideal_morphism_condition (S.stage_transition i) (S.stage_ideal_sheaf i) := by
    have hln : AlgebraicGeometry.IsLocallyNoetherian (S.hom_congruence_of_trace_nondegenerate (i + 1)) := inferInstance
    have hmono : Mono (S.stage_morphism i) := inferInstance
    exact ideal_morphism_factorization (S.stage_morphism i) (S.transition_morphism i) (S.stage_ideal_sheaf_2 i)
      (S.blowup_sequence_1.transition_is_blowup i hi) (S.stage_ideal_sheaf_3 i) (by simp) (S.stage_transition i)
      (S.transition_comp_stage i)
  have h_loc_752 : ∀ x : ↥(S.indexed_scheme (i + 1)),
      (S.stage_transition i).base x ∈
        ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) := by
    have h_loc_17926 : IsClosed ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) :=
      S.is_closed_indexed_open i h_loc_9495 h
    have h_loc_13478 : IsClosed (⇑(S.stage_morphism i).base ''
        ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i))) :=
      (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.stage_morphism i)).isClosedMap _ h_loc_17926
    have hsub : (((S.stage_ideal_sheaf_3 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) \
          ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)))
        ⊆ ⇑(S.stage_morphism i).base ''
            ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) := by
      rintro y ⟨hy, hy2⟩
      rw [← Scheme.IdealSheafData.range_subschemeι] at hy
      obtain ⟨z, rfl⟩ := hy
      refine ⟨z, ?_, rfl⟩
      by_contra hz
      refine absurd (S.stage_locus_subset_support i ⟨z, ?_, rfl⟩) hy2
      have hz' : z ∈ ((S.tower_closed_locus i : TopologicalSpace.Closeds ↥(S.indexed_scheme i)) :
          Set ↥(S.indexed_scheme i)) := by
        by_contra hz2
        exact hz (by rw [S.tower_open_eq_compl i]; exact hz2)
      rw [S.closed_locus_coe i] at hz'
      exact hz'
    intro x
    have h1 : (S.stage_morphism (i + 1)).base x ∈
        ((S.stage_ideal_sheaf_3 (i + 1)).support : Set ↥(S.hom_congruence_of_trace_nondegenerate (i + 1))) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨x, rfl⟩
    rw [S.stage_ideal_succ i,
      support_transform_eq_closure_1 (S.transition_morphism i) (S.stage_ideal_sheaf_2 i) (S.stage_ideal_sheaf_3 i)] at h1
    have h2 : closure (⇑(S.transition_morphism i).base ⁻¹'
          (((S.stage_ideal_sheaf_3 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) \
            ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i))))
        ⊆ ⇑(S.transition_morphism i).base ⁻¹' (⇑(S.stage_morphism i).base ''
            ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i))) :=
      closure_minimal (Set.preimage_mono hsub)
        (h_loc_13478.preimage (S.transition_morphism i).base.hom.continuous)
    obtain ⟨v, wed_100, h_loc_1475⟩ := h2 h1
    have h3 : (S.stage_morphism i).base ((S.stage_transition i).base x)
        = (S.transition_morphism i).base ((S.stage_morphism (i + 1)).base x) := by
      have hc := congrArg (fun f : S.indexed_scheme (i + 1) ⟶ S.hom_congruence_of_trace_nondegenerate i => f.base x)
        (S.transition_comp_stage i)
      simpa using hc
    have h4 : (S.stage_morphism i).base v = (S.stage_morphism i).base ((S.stage_transition i).base x) := by
      rw [h3, h_loc_1475]
    have h5 := (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.stage_morphism i)).injective h4
    rw [← h5]
    exact wed_100
  have h_loc_11328 : Set.range ⇑(𝟙 (S.indexed_scheme (i + 1))).base
      = Set.range ⇑(S.stage_transition i ⁻¹ᵁ (S.indexed_open i)).ι.base := by
    rw [Scheme.Opens.range_ι]
    have hA : Set.range ⇑(𝟙 (S.indexed_scheme (i + 1))).base = Set.univ := by simp
    rw [hA]
    symm
    rw [Set.eq_univ_iff_forall]
    intro z
    exact h_loc_752 z
  obtain ⟨ζ, hζ⟩ : ∃ ζ : S.indexed_scheme (i + 1) ≅ (S.stage_transition i ⁻¹ᵁ (S.indexed_open i)).toScheme,
      ζ.hom ≫ (S.stage_transition i ⁻¹ᵁ (S.indexed_open i)).ι = 𝟙 (S.indexed_scheme (i + 1)) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ h_loc_11328, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ h_loc_11328⟩
  have h_loc_6259 : (ζ.hom ≫ (S.stage_transition i ∣_ (S.indexed_open i))) ≫ (S.indexed_open i).ι
      = S.stage_transition i := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hζ, Category.id_comp]
  have h_ne_zero_562 : TopologicalSpace.NoetherianSpace ↥((S.indexed_open i).toScheme) :=
    ((S.indexed_open i).ι.isOpenEmbedding).toIsEmbedding.toIsInducing.noetherianSpace
  have h_loc_21665 : TopologicalSpace.NoetherianSpace
      ↥(((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).subscheme) :=
    noetherian_space_of_closed_immersion
      ((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).subschemeι h_ne_zero_562
  have tangent_size_one_of_height_axioms : AlgebraicGeometry.QuasiCompact
      (((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).subschemeι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have rat_norm_inv_two_le_one : AlgebraicGeometry.QuasiCompact
      ((((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).subschemeι) ≫
        (S.indexed_open i).ι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have h_loc_15393 : (S.stage_ideal_2 i).comap (S.indexed_open i).ι
      = (S.stage_ideal_sheaf i).comap (S.indexed_open i).ι := by
    rw [S.stage_ideal_eq_kernel i]
    exact comap_kernel_open_immersion _ _
  have h_loc_1825 : ideal_morphism_condition (ζ.hom ≫ (S.stage_transition i ∣_ (S.indexed_open i)))
      ((S.stage_ideal_2 i).comap (S.indexed_open i).ι) := by
    rw [h_loc_15393]
    exact (h_loc_6936.exists_algebraically_closed_lift (S.indexed_open i)).blowup_compatible_of_iso ζ
  have h_le_4102 : (S.stage_ideal_2 i).comap (S.indexed_open_subset i h).ι = ⊤ := by
    refine comap_eq_top_of_avoids_support_1 _ _ ?_
    intro x hx
    have h1 : (S.indexed_open_subset i h).ι.base x ∈
        ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) :=
      S.subset_indexed_open i h_loc_9495 h hx
    have h2 : (S.indexed_open_subset i h).ι.base x ∈
        ((S.indexed_open_subset i h : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) := by
      rw [← Scheme.Opens.range_ι]
      exact ⟨x, rfl⟩
    exact Set.disjoint_left.mp (S.stage_open_subset i h h_loc_9495) h2 h1
  refine coproduct_of_disjoint_cover (S.stage_transition i) (S.stage_structure_map_1 i) (S.stage_ideal_2 i)
      (S.indexed_open i) (S.indexed_open_subset i h) ((S.stage_open_subset i h h_loc_9495).symm)
      ?_ h_loc_752 ?_ e he h_le_4102 (ζ.hom ≫ (S.stage_transition i ∣_ (S.indexed_open i))) h_loc_6259 h_loc_1825
  · rw [Set.union_comm]
    exact S.indexed_open_union i h h_loc_9495
  · intro y
    have hy : (S.stage_structure_map_1 i).base y ∈ Set.range ⇑(S.indexed_open_subset i h).ι.base := by
      refine ⟨e.hom.base y, ?_⟩
      have hc := congrArg (fun f : (S.stage_ideal_3 i).subscheme ⟶ S.indexed_scheme i => f.base y) he
      simpa using hc
    rwa [Scheme.Opens.range_ι] at hy

private def coproduct_swap_tail (A F T : Scheme.{u}) : A ⨿ (T ⨿ F) ⟶ (A ⨿ F) ⨿ T :=
  coprod.desc ((coprod.inl : A ⟶ A ⨿ F) ≫ (coprod.inl : A ⨿ F ⟶ (A ⨿ F) ⨿ T))
    (coprod.desc (coprod.inr : T ⟶ (A ⨿ F) ⨿ T)
      ((coprod.inr : F ⟶ A ⨿ F) ≫ (coprod.inl : A ⨿ F ⟶ (A ⨿ F) ⨿ T)))

private def coprod_reassoc_swap (A F T : Scheme.{u}) : (A ⨿ F) ⨿ T ⟶ A ⨿ (T ⨿ F) :=
  coprod.desc
    (coprod.desc (coprod.inl : A ⟶ A ⨿ (T ⨿ F))
      ((coprod.inr : F ⟶ T ⨿ F) ≫ (coprod.inr : T ⨿ F ⟶ A ⨿ (T ⨿ F))))
    ((coprod.inl : T ⟶ T ⨿ F) ≫ (coprod.inr : T ⨿ F ⟶ A ⨿ (T ⨿ F)))

private def coproduct_swap_assoc (A F T : Scheme.{u}) : A ⨿ (T ⨿ F) ≅ (A ⨿ F) ⨿ T where
  hom := coproduct_swap_tail A F T
  inv := coprod_reassoc_swap A F T
  hom_inv_id := by
    refine coprod.hom_ext ?_ ?_
    · simp [coproduct_swap_tail, coprod_reassoc_swap, coprod.inl_desc, coprod.inr_desc]
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [coproduct_swap_tail, coprod_reassoc_swap, coprod.inl_desc, coprod.inr_desc]
  inv_hom_id := by
    refine coprod.hom_ext ?_ ?_
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [coproduct_swap_tail, coprod_reassoc_swap, coprod.inl_desc, coprod.inr_desc]
    · simp [coproduct_swap_tail, coprod_reassoc_swap, coprod.inl_desc, coprod.inr_desc]

private theorem scheme_iso_hom (A F T : Scheme.{u}) :
    (coproduct_swap_assoc A F T).hom = coproduct_swap_tail A F T := rfl

theorem stage_ideal_bound (i : ℕ)
    (h : ideal_morphism_condition (coprod.desc (S.stage_transition i) (S.stage_structure_map_1 i)) (S.stage_ideal_2 i)) :
    ideal_morphism_condition (S.uniform_bound_of_monic_family i) (S.stage_ideal_sheaf_1 i) := by
  have tangent_size_one_of_height_axioms : AlgebraicGeometry.QuasiCompact (S.stage_ideal_2 i).subschemeι := inferInstance
  have rat_norm_inv_two_le_one : AlgebraicGeometry.QuasiCompact
      ((S.stage_ideal_2 i).subschemeι ≫
        (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i)) := inferInstance
  have exists_det_difference_representation : Scheme.Hom.ker (S.stage_ideal_2 i).subschemeι = S.stage_ideal_2 i := by simp
  have hl : (S.stage_ideal_sheaf_1 i).comap (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i)
      = S.stage_ideal_2 i := by
    rw [S.stage_ideal_eq_kernel_inl i,
      ker_comp_inl_comap (Y := S.stage_scheme i) (S.stage_ideal_2 i).subschemeι, exists_det_difference_representation]
  have hr : (S.stage_ideal_sheaf_1 i).comap (coprod.inr : S.stage_scheme i ⟶ S.stage_scheme_2 i) = ⊤ := by
    rw [S.stage_ideal_eq_kernel_inl i,
      ker_inl_comap_inr_1 (Y := S.stage_scheme i) (S.stage_ideal_2 i).subschemeι]
  have h₁ : ideal_morphism_condition (coprod.desc (S.stage_transition i) (S.stage_structure_map_1 i))
      ((S.stage_ideal_sheaf_1 i).comap (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i)) := by
    rw [hl]; exact h
  have h₂ : ideal_morphism_condition (𝟙 (S.stage_scheme i))
      ((S.stage_ideal_sheaf_1 i).comap (coprod.inr : S.stage_scheme i ⟶ S.stage_scheme_2 i)) := by
    rw [hr]; exact ideal_morphism_id_top _
  have is_unit_of_matrix_base_change := ideal_morphism_condition.ideal_morphism_coprod_map h₁ h₂
  have hcomp :
      (coproduct_swap_assoc (S.indexed_scheme (i + 1)) (S.stage_scheme_1 i) (S.stage_scheme i)).hom ≫
          coprod.map (coprod.desc (S.stage_transition i) (S.stage_structure_map_1 i)) (𝟙 (S.stage_scheme i)) =
        S.uniform_bound_of_monic_family i := by
    refine coprod.hom_ext ?_ ?_
    · simp [scheme_iso_hom, coproduct_swap_tail, AffineSchemeModel.uniform_bound_of_monic_family,
        coprod.inl_desc, coprod.inr_desc]
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [scheme_iso_hom, coproduct_swap_tail, AffineSchemeModel.uniform_bound_of_monic_family,
          coprod.inl_desc, coprod.inr_desc]
  have hfin := is_unit_of_matrix_base_change.blowup_compatible_of_iso
    (coproduct_swap_assoc (S.indexed_scheme (i + 1)) (S.stage_scheme_1 i) (S.stage_scheme i))
  rw [hcomp] at hfin
  exact hfin

end AffineSchemeModel

def AffineSchemeModel.indexed_scheme_loci_open {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) : Prop :=
  ∀ i < S.sum_nat_abs_coeff_le, IsOpen (S.indexed_scheme_locus i)

def AffineSchemeModel.noetherian_at_each_stage {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) : Prop :=
  ∀ i ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate i)

theorem reduced_affine_finite_type {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex)
    (hiso : AffineSchemeModel.indexed_scheme_loci_open S) (h_loc_7548 : AffineSchemeModel.noetherian_at_each_stage S) :
    S.ideal_sheaf_resolution_condition := by
  intro i hi
  rw [S.tower_map_succ_op i]
  exact AffineSchemeModel.stage_ideal_bound S i
    (AffineSchemeModel.coproduct_ideal_morphism_condition S i hi (hiso i hi) h_loc_7548)

def scheme_data_condition (A : scheme_data_type.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex),
    AffineSchemeModel.indexed_scheme_loci_open (D.assemble_scheme_data A)

theorem scheme_condition_of_finite_type (A : scheme_data_type.{u}) (k : Type u) [Field k] [CharZero k]
    (Y : Scheme.{u}) (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) :
    AffineSchemeModel.noetherian_at_each_stage (D.assemble_scheme_data A) := by
  intro i hi
  exact AffineSchemeModel.stage_is_noetherian (D.assemble_scheme_data A) i hi

theorem admissible_of_scheme_condition (A : scheme_data_type.{u}) (h : scheme_data_condition A) :
    scheme_admissible A := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _ D
  exact reduced_affine_finite_type (D.assemble_scheme_data A) (h k Y self_adjoint_lie_projection_reindex D)
    (scheme_condition_of_finite_type A k Y self_adjoint_lie_projection_reindex D)

def image_vanishing_ideal {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X)

theorem image_ideal_eq_vanishing_ideal {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) :
    image_vanishing_ideal f C =
      Scheme.IdealSheafData.vanishingIdeal
        (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X) := rfl

theorem support_image_ideal {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) :
    ((image_vanishing_ideal f C).support : Set ↥X) = closure (⇑f.base '' C) := by
  rw [image_ideal_eq_vanishing_ideal]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal
    (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X)

theorem support_image_ideal_eq_closed_image {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z)
    (hC : IsClosed (⇑f.base '' C)) :
    ((image_vanishing_ideal f C).support : Set ↥X) = ⇑f.base '' C := by
  rw [support_image_ideal f C, hC.closure_eq]

theorem is_clopen_irreducible_component {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (C : Set ↥X)
    (hC : C ∈ irreducibleComponents ↥X) : IsClopen C :=
  irreducible_component_clopen p inferInstance hC

theorem smooth_clopen_subscheme {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (C : Set ↥X) (hC : IsClopen C) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.isClosed⟩ : TopologicalSpace.Closeds ↥X)).subschemeι ≫ p) := by
  have h_loc_19557 : AlgebraicGeometry.IsReduced X := reduced_of_smooth_field p
  obtain ⟨e, he⟩ := exists_vanishing_subscheme_iso
    (⟨C, hC.isOpen⟩ : X.Opens) hC.isClosed
  have key : AlgebraicGeometry.Smooth
      ((e.hom ≫ Scheme.Opens.ι (⟨C, hC.isOpen⟩ : X.Opens)) ≫ p) := inferInstance
  rw [he] at key
  exact key

namespace AffineSchemeModel

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]

variable (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex)

def stage_structure_morphism (i : ℕ) : S.hom_congruence_of_trace_nondegenerate i ⟶ Spec (CommRingCat.of k) :=
  S.blowup_sequence_1.structure_morphism_to_spec i ≫ S.structure_morphism_1

theorem stage_structure_eq (i : ℕ) :
    S.stage_structure_morphism i = S.blowup_sequence_1.structure_morphism_to_spec i ≫ S.structure_morphism_1 := rfl

def stage_structure_morphism_1 (i : ℕ) : S.indexed_scheme i ⟶ Spec (CommRingCat.of k) :=
  S.stage_morphism i ≫ S.stage_structure_morphism i

theorem stage_morphism_factorization (i : ℕ) :
    S.stage_structure_morphism_1 i = S.stage_morphism i ≫ S.stage_structure_morphism i := rfl

theorem locally_finite_type_stage (i : ℕ) (hi : i ≤ S.sum_nat_abs_coeff_le) :
    AlgebraicGeometry.LocallyOfFiniteType (S.stage_structure_morphism i) := by
  have key : ∀ j : ℕ, j ≤ S.sum_nat_abs_coeff_le →
      AlgebraicGeometry.LocallyOfFiniteType (S.blowup_sequence_1.structure_morphism_to_spec j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [BlowupSequence_1.structure_morphism_zero]
      infer_instance
    | succ n ih =>
      intro hn
      have hft : AlgebraicGeometry.LocallyOfFiniteType (S.blowup_sequence_1.structure_morphism_to_spec n) :=
        ih (Nat.le_of_succ_le hn)
      have hno : AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate n) :=
        S.stage_is_noetherian n (Nat.le_of_succ_le hn)
      have h_loc_758 : AlgebraicGeometry.IsProper (S.blowup_sequence_1.transition_map n) :=
        scheme_construction_aux (S.hom_congruence_of_trace_nondegenerate n) (S.hom_congruence_of_trace_nondegenerate (n + 1)) (S.blowup_sequence_1.transition_map n)
          (S.stage_ideal_sheaf_2 n) (S.blowup_sequence_1.transition_is_blowup n hn)
      have h_finite_73 : AlgebraicGeometry.LocallyOfFiniteType (S.blowup_sequence_1.transition_map n) :=
        inferInstance
      rw [BlowupSequence_1.structure_morphism_succ_1]
      infer_instance
  have := key i hi
  rw [S.stage_structure_eq i]
  infer_instance

theorem stage_locally_of_finite_type (i : ℕ) (hi : i ≤ S.sum_nat_abs_coeff_le) :
    AlgebraicGeometry.LocallyOfFiniteType (S.stage_structure_morphism_1 i) := by
  have h_loc_9611 : AlgebraicGeometry.LocallyOfFiniteType (S.stage_structure_morphism i) :=
    S.locally_finite_type_stage i hi
  have hι : AlgebraicGeometry.LocallyOfFiniteType (S.stage_morphism i) := inferInstance
  rw [S.stage_morphism_factorization i]
  infer_instance

end AffineSchemeModel

end SchemeGeometry_7

end
