import Mathlib
import R.LiftUnique_M92452
import R.CompBaseApply_M09175
import R.ExistsAlgebraicallyClosedLift_M27521
import R.SchemeResolutionProperty_M25534
import R.TransitionIsBlowup_M98547
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.SchemeHypothesis_M88821
import R.ClosedImmersionOfClopen_M06676
import R.RightInjectionRangeEqualsLeftComplemen_M83389
import R.KernelSubschemeReduced_M83962
import R.SmoothPushforward_M01475
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem noetherian_space_of_closed_immersion {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsClosedImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥B) : TopologicalSpace.NoetherianSpace ↥A := by
  have := h
  exact (Scheme.Hom.isClosedEmbedding f).toIsEmbedding.toIsInducing.noetherianSpace

private theorem noetherian_space_of_immersion {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsOpenImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥B) : TopologicalSpace.NoetherianSpace ↥A := by
  have := h
  exact f.isOpenEmbedding.toIsEmbedding.toIsInducing.noetherianSpace

private theorem range_comp_base_1 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Set.range ⇑(f ≫ g).base = ⇑g.base '' Set.range ⇑f.base := by
  ext x
  simp [Set.range_comp]

private theorem quasi_compact_subscheme_inclusion {X X₁ : Scheme.{u}}
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (h : TopologicalSpace.NoetherianSpace ↥X₁) :
    AlgebraicGeometry.QuasiCompact (ideal_subscheme_inclusion π Z D) := by
  have := noetherian_space_of_immersion (Scheme.Opens.ι (comap_subscheme_open π Z D))
    (noetherian_space_of_closed_immersion (D.comap π).subschemeι h)
  infer_instance

private theorem kernel_eq_of_source_iso {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T)
    (e : A ≅ B) (h : e.hom ≫ g = f) : Scheme.Hom.ker f = Scheme.Hom.ker g := by
  have : CategoryTheory.IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  exact kernel_eq_of_iso f g e.hom h

private theorem ker_restrict_of_support {A X : Scheme.{u}} (a : A ⟶ X)
    (U : X.Opens) (V : A.Opens)
    (hle : ((a ⁻¹ᵁ U : A.Opens) : Set ↥A) ⊆ ((V : A.Opens) : Set ↥A))
    [AlgebraicGeometry.QuasiCompact a]
    [AlgebraicGeometry.QuasiCompact (Scheme.Opens.ι V ≫ a)] :
    (Scheme.Hom.ker (Scheme.Opens.ι V ≫ a)).comap (Scheme.Opens.ι U)
      = (Scheme.Hom.ker a).comap (Scheme.Opens.ι U) := by
  have h_loc_4758 : ((Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U) : (V.toScheme).Opens) :
        Set ↥(V.toScheme))
      = ⇑(Scheme.Opens.ι V).base ⁻¹' ((a ⁻¹ᵁ U : A.Opens) : Set ↥A) := rfl
  have h_loc_21214 : Set.range ⇑(Scheme.Opens.ι V).base = ((V : A.Opens) : Set ↥A) :=
    Scheme.Opens.range_ι V
  have hrange : Set.range
        ⇑(Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V).base
      = Set.range ⇑(Scheme.Opens.ι (a ⁻¹ᵁ U)).base := by
    rw [range_comp_base_1, Scheme.Opens.range_ι, Scheme.Opens.range_ι, h_loc_4758,
      Set.image_preimage_eq_inter_range, h_loc_21214, Set.inter_eq_self_of_subset_left hle]
  have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac
      (Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V)
      (Scheme.Opens.ι (a ⁻¹ᵁ U)) hrange
  have h1 : ((Scheme.Opens.ι V ≫ a) ∣_ U) ≫ Scheme.Opens.ι U
      = Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ (Scheme.Opens.ι V ≫ a) :=
    morphismRestrict_ι (Scheme.Opens.ι V ≫ a) U
  have hcomm : (IsOpenImmersion.isoOfRangeEq
        (Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V)
        (Scheme.Opens.ι (a ⁻¹ᵁ U)) hrange).hom ≫ (a ∣_ U)
      = (Scheme.Opens.ι V ≫ a) ∣_ U := by
    refine (cancel_mono (Scheme.Opens.ι U)).mp ?_
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hfac]
    exact (Category.assoc _ _ _).trans h1.symm
  rw [kernel_comap_open_immersion (Scheme.Opens.ι V ≫ a) U,
    kernel_comap_open_immersion a U]
  exact kernel_eq_of_source_iso _ _ _ hcomm

private theorem exists_subscheme_iso_congr {X : Scheme.{u}} {J J' : X.IdealSheafData} (h : J = J')
    {T : Scheme.{u}} (f : T ⟶ X)
    (he : ∃ e : J'.subscheme ≅ T, e.hom ≫ f = J'.subschemeι) :
    ∃ e : J.subscheme ≅ T, e.hom ≫ f = J.subschemeι := by
  subst h
  exact he

private theorem image_irreducible_component {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (f : A → B) (hf : Topology.IsOpenEmbedding f)
    (nonvanishing_on_closed_ball_of_frequently : IsClosed (Set.range f)) {T : Set A} (hT : T ∈ irreducibleComponents A) :
    f '' T ∈ irreducibleComponents B := by
  have h_irred_5 : IsIrreducible T := hT.1
  have hmax : ∀ ⦃D : Set B⦄, IsIrreducible D → f '' T ≤ D → D ≤ f '' T := by
    intro D hD h_subset_46
    have h_loc_9630 : D ⊆ Set.range f := by
      by_contra hcon
      obtain ⟨z, h_loc_5154, hz⟩ := Set.not_subset.mp hcon
      obtain ⟨a0, ha0⟩ := h_irred_5.1
      have hw : (D ∩ Set.range f).Nonempty := ⟨f a0, h_subset_46 ⟨a0, ha0, rfl⟩, ⟨a0, rfl⟩⟩
      obtain ⟨y, -, hy1, hy2⟩ :=
        hD.2 (Set.range f) (Set.range f)ᶜ hf.isOpen_range nonvanishing_on_closed_ball_of_frequently.isOpen_compl hw ⟨z, h_loc_5154, hz⟩
      exact hy2 hy1
    have hpre : IsIrreducible (f ⁻¹' D) := by
      constructor
      · obtain ⟨b, hb⟩ := hD.1
        obtain ⟨a, rfl⟩ := h_loc_9630 hb
        exact ⟨a, hb⟩
      · intro O₁ O₂ h_loc_11790 h_loc_12713 h₁ h₂
        obtain ⟨x₁, h_arg_11772, h_arg_9181⟩ := h₁
        obtain ⟨x₂, h_arg_7674, h_loc_16906⟩ := h₂
        obtain ⟨y, h_mem_1263, hy1, hy2⟩ :=
          hD.2 (f '' O₁) (f '' O₂) (hf.isOpenMap _ h_loc_11790) (hf.isOpenMap _ h_loc_12713)
            ⟨f x₁, h_arg_11772, ⟨x₁, h_arg_9181, rfl⟩⟩ ⟨f x₂, h_arg_7674, ⟨x₂, h_loc_16906, rfl⟩⟩
        obtain ⟨a₁, ha₁, h_arg_68⟩ := hy1
        obtain ⟨a₂, ha₂, h_arg_12431⟩ := hy2
        refine ⟨a₂, ?_, ?_, ha₂⟩
        · show f a₂ ∈ D
          rw [h_arg_12431]
          exact h_mem_1263
        · have h_loc_5482 : a₂ = a₁ := hf.injective (h_arg_12431.trans h_arg_68.symm)
          rw [h_loc_5482]
          exact ha₁
    have h_le_3913 : T ≤ f ⁻¹' D := fun x hx => h_subset_46 ⟨x, hx, rfl⟩
    intro y hy
    obtain ⟨a, rfl⟩ := h_loc_9630 hy
    exact ⟨a, hT.2 hpre h_le_3913 hy, rfl⟩
  exact ⟨h_irred_5.image f hf.continuous.continuousOn, hmax⟩

private def coproduct_reassociate_swap (A F G : Scheme.{u}) : (A ⨿ (F ⨿ G)) ⟶ ((A ⨿ G) ⨿ F) :=
  coprod.desc (coprod.inl ≫ coprod.inl) (coprod.desc coprod.inr (coprod.inr ≫ coprod.inl))

private def coprod_assoc_swap (A F G : Scheme.{u}) : ((A ⨿ G) ⨿ F) ⟶ (A ⨿ (F ⨿ G)) :=
  coprod.desc (coprod.desc coprod.inl (coprod.inr ≫ coprod.inr)) (coprod.inl ≫ coprod.inr)

private theorem coprod_comparison_is_iso (A F G : Scheme.{u}) :
    CategoryTheory.IsIso (coproduct_reassociate_swap A F G) := by
  refine ⟨⟨coprod_assoc_swap A F G, ?_, ?_⟩⟩
  · refine coprod.hom_ext ?_ (coprod.hom_ext ?_ ?_) <;>
      simp only [coproduct_reassociate_swap, coprod_assoc_swap, Category.assoc, coprod.inl_desc,
        coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]
  · refine coprod.hom_ext (coprod.hom_ext ?_ ?_) ?_ <;>
      simp only [coproduct_reassociate_swap, coprod_assoc_swap, Category.assoc, coprod.inl_desc,
        coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]

private theorem ideal_condition_coprod_left {A B F G : Scheme.{u}} (a : A ⟶ B) (g : G ⟶ B)
    (K : B.IdealSheafData) (J : (B ⨿ F).IdealSheafData)
    (hinl : J.comap (coprod.inl : B ⟶ B ⨿ F) = K)
    (hinr : J.comap (coprod.inr : F ⟶ B ⨿ F) = ⊤)
    (h : ideal_morphism_condition (coprod.desc a g) K) :
    ideal_morphism_condition (coprod.desc (a ≫ (coprod.inl : B ⟶ B ⨿ F))
      (coprod.desc (coprod.inr : F ⟶ B ⨿ F) (g ≫ (coprod.inl : B ⟶ B ⨿ F)))) J := by
  have is_unit_of_matrix_base_change : ideal_morphism_condition (coprod.map (coprod.desc a g) (𝟙 F)) J := by
    refine ideal_morphism_condition.ideal_morphism_coprod_map ?_ ?_
    · rw [hinl]
      exact h
    · rw [hinr]
      exact ideal_morphism_id_top _
  have := coprod_comparison_is_iso A F G
  have hfac : coproduct_reassociate_swap A F G ≫ coprod.map (coprod.desc a g) (𝟙 F)
      = coprod.desc (a ≫ (coprod.inl : B ⟶ B ⨿ F))
        (coprod.desc (coprod.inr : F ⟶ B ⨿ F) (g ≫ (coprod.inl : B ⟶ B ⨿ F))) := by
    refine coprod.hom_ext ?_ (coprod.hom_ext ?_ ?_) <;>
      simp only [coproduct_reassociate_swap, Category.assoc, coprod.inl_desc, coprod.inr_desc,
        coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map,
        Category.id_comp]
  exact ideal_morphism_of_iso _ _ (coproduct_reassociate_swap A F G) hfac _ is_unit_of_matrix_base_change

namespace AffineEmbeddingData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
  (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex)

theorem stage_ideal_succ_1 (i : ℕ) :
    S.stage_ideal_sheaf_3 (i + 1) =
      transform_ideal_sheaf (S.transition_morphism i) (S.stage_ideal_sheaf_2 i) (S.stage_ideal_sheaf_3 i) :=
  S.stage_ideal_succ i

theorem stage_morphism_eq_subscheme_inclusion (j : ℕ) : S.stage_morphism j = (S.stage_ideal_sheaf_3 j).subschemeι := rfl

theorem indexed_scheme_noetherian (j : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate j)) :
    TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme j) :=
  noetherian_space_of_closed_immersion (S.stage_morphism j) h

def indexed_open_subset (i : ℕ) (h : IsOpen (S.indexed_scheme_locus i)) : (S.indexed_scheme i).Opens :=
  ⟨S.indexed_scheme_locus i, h⟩

theorem coe_indexed_open (i : ℕ) (h : IsOpen (S.indexed_scheme_locus i)) :
    ((S.indexed_open_subset i h : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) =
      S.indexed_scheme_locus i := rfl

theorem mem_indexed_open_subset (i : ℕ) (h : IsOpen (S.indexed_scheme_locus i)) (x : ↥(S.indexed_scheme i)) :
    x ∈ S.indexed_open_subset i h ↔ x ∈ S.indexed_scheme_locus i := Iff.rfl

theorem stage_locus_subset_support (i : ℕ) :
    ⇑(S.stage_morphism i).base '' (S.indexed_scheme_locus i) ⊆
      ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx
  exact ((S.center_image_subset_support i C).mp hC).2 (Set.mem_image_of_mem _ hxC)

theorem transition_range_subset_locus (i : ℕ) (_hi : i < S.sum_nat_abs_coeff_le)
    (hN : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i))
    (hN' : TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate (i + 1)))
    (hopen : IsOpen (S.indexed_scheme_locus i)) :
    Set.range ⇑(S.stage_transition i).base ⊆
      ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) := by
  have := hN
  have hqc : AlgebraicGeometry.QuasiCompact
      (ideal_subscheme_inclusion (S.transition_morphism i) (S.stage_ideal_sheaf_2 i) (S.stage_ideal_sheaf_3 i)) :=
    quasi_compact_subscheme_inclusion _ _ _ hN'
  have h_loc_7554 : Topology.IsClosedEmbedding ⇑(S.stage_morphism i).base :=
    Scheme.Hom.isClosedEmbedding (S.stage_morphism i)
  have h_loc_18489 : ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i))
      = (S.indexed_scheme_locus i)ᶜ := by
    rw [S.tower_open_eq_compl i, S.closed_locus_coe i]
  have h_loc_22171 : IsClosed (⇑(S.stage_morphism i).base ''
      ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i))) := by
    refine h_loc_7554.isClosedMap _ ?_
    rw [h_loc_18489]
    exact hopen.isClosed_compl
  have hsub : (((S.stage_ideal_sheaf_3 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) \
        ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)))
      ⊆ ⇑(S.stage_morphism i).base ''
        ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) := by
    rintro w ⟨hw, hw'⟩
    have exists_norm_reduction : w ∈ Set.range ⇑(S.stage_morphism i).base := by
      rw [Scheme.IdealSheafData.range_subschemeι (S.stage_ideal_sheaf_3 i)]
      exact hw
    obtain ⟨z, rfl⟩ := exists_norm_reduction
    refine ⟨z, ?_, rfl⟩
    rw [h_loc_18489]
    intro hz
    exact hw' (S.stage_locus_subset_support i ⟨z, hz, rfl⟩)
  have nonvanishing_on_closed_ball_of_frequently : closure (⇑(S.transition_morphism i).base ⁻¹'
        (((S.stage_ideal_sheaf_3 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) \
          ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i))))
      ⊆ ⇑(S.transition_morphism i).base ⁻¹' (⇑(S.stage_morphism i).base ''
        ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i))) :=
    closure_minimal (Set.preimage_mono hsub)
      (h_loc_22171.preimage (S.transition_morphism i).base.hom.continuous)
  rintro _ ⟨x, rfl⟩
  have h1 : ⇑(S.stage_morphism (i + 1)).base x ∈
      ((S.stage_ideal_sheaf_3 (i + 1)).support : Set ↥(S.hom_congruence_of_trace_nondegenerate (i + 1))) := by
    rw [← Scheme.IdealSheafData.range_subschemeι (S.stage_ideal_sheaf_3 (i + 1))]
    exact Set.mem_range_self x
  rw [S.stage_ideal_succ i, support_transform_eq_closure_1] at h1
  have h2 := nonvanishing_on_closed_ball_of_frequently h1
  have he : ⇑(S.stage_morphism i).base (⇑(S.stage_transition i).base x)
      = ⇑(S.transition_morphism i).base (⇑(S.stage_morphism (i + 1)).base x) := by
    have h := congrArg (fun m : S.indexed_scheme (i + 1) ⟶ S.hom_congruence_of_trace_nondegenerate i => ⇑m.base x) (S.transition_comp_stage i)
    simpa using h
  have h3 : ⇑(S.stage_morphism i).base (⇑(S.stage_transition i).base x) ∈
      ⇑(S.stage_morphism i).base ''
        ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) := by
    rw [he]
    exact h2
  obtain ⟨z, hz, hzeq⟩ := h3
  have h_loc_20426 : z = ⇑(S.stage_transition i).base x := h_loc_7554.injective hzeq
  rw [← h_loc_20426]
  exact hz

theorem exists_stage_open_iso (i : ℕ)
    [AlgebraicGeometry.IsReduced (S.indexed_scheme i)]
    (hN : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i))
    (hopen : IsOpen (S.indexed_scheme_locus i)) :
    ∃ e : S.stage_scheme_1 i ≅ Scheme.Opens.toScheme (S.indexed_open_subset i hopen),
      e.hom ≫ Scheme.Opens.ι (S.indexed_open_subset i hopen) = S.stage_structure_map_1 i := by
  have := hN
  have hC : IsClosed ((S.indexed_open_subset i hopen : (S.indexed_scheme i).Opens) :
      Set ↥(S.indexed_scheme i)) := S.is_closed_stage_locus i
  have h_loc_9656 : S.stage_ideal_3 i
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨((S.indexed_open_subset i hopen : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)), hC⟩ :
            TopologicalSpace.Closeds ↥(S.indexed_scheme i)) := by
    rw [S.stage_ideal_eq_vanishing_ideal i]
    congr 1
    exact TopologicalSpace.Closeds.ext (S.closed_locus_coe i)
  exact exists_subscheme_iso_congr h_loc_9656 _
    (exists_vanishing_subscheme_iso (S.indexed_open_subset i hopen) hC)

private theorem coproduct_ideal_morphism_condition (i : ℕ)
    [AlgebraicGeometry.IsReduced (S.indexed_scheme i)]
    (hN : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i))
    (hopen : IsOpen (S.indexed_scheme_locus i))
    (hf : Set.range ⇑(S.stage_transition i).base ⊆ Set.range ⇑(S.indexed_open i).ι.base)
    (hlo_102 : ideal_morphism_condition (IsOpenImmersion.lift (S.indexed_open i).ι (S.stage_transition i) hf)
      ((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι)) :
    ideal_morphism_condition (coprod.desc (S.stage_transition i) (S.stage_structure_map_1 i)) (S.stage_ideal_2 i) := by
  have := hN
  have h_loc_18489 : ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i))
      = (S.indexed_scheme_locus i)ᶜ := by
    rw [S.tower_open_eq_compl i, S.closed_locus_coe i]
  have h_loc_2545 : ((S.indexed_open_subset i hopen : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i))
      = S.indexed_scheme_locus i := rfl
  have hcompl : IsCompl (S.indexed_open i) (S.indexed_open_subset i hopen) := by
    constructor
    · rw [disjoint_iff]
      refine TopologicalSpace.Opens.ext ?_
      rw [TopologicalSpace.Opens.coe_inf, h_loc_18489, h_loc_2545, TopologicalSpace.Opens.coe_bot]
      exact Set.compl_inter_self _
    · rw [codisjoint_iff]
      refine TopologicalSpace.Opens.ext ?_
      rw [TopologicalSpace.Opens.coe_sup, h_loc_18489, h_loc_2545, TopologicalSpace.Opens.coe_top]
      exact Set.compl_union_self _
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := S.exists_stage_open_iso i hN hopen
  have hg : Set.range ⇑(S.stage_structure_map_1 i).base ⊆ Set.range ⇑(S.indexed_open_subset i hopen).ι.base := by
    rw [← lie_bracket_eq_zero_of_ne]
    rintro _ ⟨z, rfl⟩
    exact ⟨⇑e'.hom.base z, by simp⟩
  have h_loc_7774 : IsOpenImmersion.lift (S.indexed_open_subset i hopen).ι (S.stage_structure_map_1 i) hg = e'.hom := by
    refine (cancel_mono (S.indexed_open_subset i hopen).ι).mp ?_
    rw [IsOpenImmersion.lift_fac, lie_bracket_eq_zero_of_ne]
  have : CategoryTheory.IsIso
      (IsOpenImmersion.lift (S.indexed_open_subset i hopen).ι (S.stage_structure_map_1 i) hg) := by
    rw [h_loc_7774]
    infer_instance
  have h_loc_17169 : TopologicalSpace.NoetherianSpace ↥((S.indexed_open i).toScheme) :=
    noetherian_space_of_immersion (S.indexed_open i).ι hN
  have h_loc_21682 : TopologicalSpace.NoetherianSpace
      ↥(((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).subscheme) :=
    noetherian_space_of_closed_immersion
      ((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).subschemeι h_loc_17169
  have tangent_size_one_of_height_axioms : AlgebraicGeometry.QuasiCompact
      ((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).subschemeι := inferInstance
  have rat_norm_inv_two_le_one : AlgebraicGeometry.QuasiCompact
      (((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).subschemeι ≫
        (S.indexed_open i).ι) := inferInstance
  have h_le_664 : (S.stage_ideal_2 i).comap (S.indexed_open i).ι
      = (S.stage_ideal_sheaf i).comap (S.indexed_open i).ι := by
    rw [S.stage_ideal_eq_kernel i]
    exact comap_kernel_open_immersion _ _
  have h_le_129 : (S.stage_ideal_2 i).comap (S.indexed_open_subset i hopen).ι = ⊤ := by
    rw [S.stage_ideal_eq_kernel i]
    refine comap_eq_top_of_avoids_support_1 _ _ ?_
    intro x hx
    have hx' : ⇑(S.indexed_open_subset i hopen).ι.base x ∈
        ((Scheme.Hom.ker (((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).subschemeι ≫
          (S.indexed_open i).ι)).support : Set ↥(S.indexed_scheme i)) := hx
    rw [Scheme.Hom.support_ker (((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).subschemeι ≫
      (S.indexed_open i).ι)] at hx'
    have h_loc_5115 : Set.range ⇑((((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).subschemeι ≫
        (S.indexed_open i).ι)).base
        ⊆ ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) := by
      rw [← Scheme.Opens.range_ι (S.indexed_open i)]
      rintro _ ⟨z, rfl⟩
      exact ⟨⇑(((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).subschemeι).base z, by simp⟩
    have h_loc_363 : IsClosed
        ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) := by
      rw [h_loc_18489]
      exact hopen.isClosed_compl
    have hmem := closure_minimal h_loc_5115 h_loc_363 hx'
    rw [h_loc_18489] at hmem
    refine hmem ?_
    have h0 : ⇑(S.indexed_open_subset i hopen).ι.base x ∈
        Set.range ⇑(S.indexed_open_subset i hopen).ι.base := Set.mem_range_self x
    rw [Scheme.Opens.range_ι] at h0
    exact h0
  have h_loc_16264 : ∀ b : Bool, AlgebraicGeometry.IsOpenImmersion
      (Bool.rec (motive := fun b : Bool =>
          (cond b (S.indexed_open i).toScheme (S.indexed_open_subset i hopen).toScheme) ⟶ S.indexed_scheme i)
        (S.indexed_open_subset i hopen).ι (S.indexed_open i).ι b) := by
    intro b
    cases b
    · exact inferInstanceAs
        (AlgebraicGeometry.IsOpenImmersion (S.indexed_open_subset i hopen).ι)
    · exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (S.indexed_open i).ι)
  refine ideal_morphism_condition.ideal_morphism_of_open_cover _ _
    (fun b : Bool => cond b (S.indexed_open i).toScheme (S.indexed_open_subset i hopen).toScheme)
    (Bool.rec (motive := fun b : Bool =>
        (cond b (S.indexed_open i).toScheme (S.indexed_open_subset i hopen).toScheme) ⟶ S.indexed_scheme i)
      (S.indexed_open_subset i hopen).ι (S.indexed_open i).ι) ?_ ?_
  · intro x
    by_cases hx : x ∈ S.indexed_scheme_locus i
    · refine ⟨false, ?_⟩
      show x ∈ Set.range ⇑(S.indexed_open_subset i hopen).ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    · refine ⟨true, ?_⟩
      show x ∈ Set.range ⇑(S.indexed_open i).ι.base
      rw [Scheme.Opens.range_ι, h_loc_18489]
      exact hx
  · intro b
    cases b
    · show ideal_morphism_condition (pullback.snd (coprod.desc (S.stage_transition i) (S.stage_structure_map_1 i))
        (S.indexed_open_subset i hopen).ι) ((S.stage_ideal_2 i).comap (S.indexed_open_subset i hopen).ι)
      rw [h_le_129]
      obtain ⟨e, he1, _⟩ :=
        pullback_coprod_desc_iso_right (S.stage_transition i) (S.stage_structure_map_1 i) hcompl hf hg
      have : CategoryTheory.IsIso (pullback.snd (coprod.desc (S.stage_transition i) (S.stage_structure_map_1 i))
          (S.indexed_open_subset i hopen).ι) := by
        rw [← he1]
        infer_instance
      exact ideal_morphism_condition.ideal_morphism_top_of_iso _
    · show ideal_morphism_condition (pullback.snd (coprod.desc (S.stage_transition i) (S.stage_structure_map_1 i))
        (S.indexed_open i).ι) ((S.stage_ideal_2 i).comap (S.indexed_open i).ι)
      rw [h_le_664]
      obtain ⟨e, he1, _⟩ :=
        pullback_coprod_desc_iso_left (S.stage_transition i) (S.stage_structure_map_1 i) hcompl hf hg
      exact ideal_morphism_of_iso _ _ e.hom he1 _ hlo_102

theorem indexed_scheme_reduced [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j, j ≤ S.sum_nat_abs_coeff_le → AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j))
    (j : ℕ) (hj : j ≤ S.sum_nat_abs_coeff_le) :
    AlgebraicGeometry.IsReduced (S.indexed_scheme j) := by
  revert hj
  induction j with
  | zero =>
    intro _
    have := S.is_closed_immersion_2
    have hq : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.blowup_sequence_1.isoZero.inv) := inferInstance
    exact kernel_subscheme_reduced (S.emb ≫ S.blowup_sequence_1.isoZero.inv)
  | succ n ih =>
    intro hj
    have hn : n < S.sum_nat_abs_coeff_le := Nat.lt_of_succ_le hj
    have : AlgebraicGeometry.IsReduced (S.stage_ideal_sheaf_3 n).subscheme := ih (le_of_lt hn)
    have h_loc_20993 : TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate (n + 1)) := by
      have : AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate (n + 1)) := hN (n + 1) hj
      infer_instance
    have : AlgebraicGeometry.QuasiCompact
        (ideal_subscheme_inclusion (S.transition_morphism n) (S.stage_ideal_sheaf_2 n) (S.stage_ideal_sheaf_3 n)) :=
      quasi_compact_subscheme_inclusion _ _ _ h_loc_20993
    exact reduced_transform_subscheme (S.transition_morphism n) (S.stage_ideal_sheaf_2 n)
      (S.stage_ideal_sheaf_3 n) (S.blowup_sequence_1.transition_is_blowup n hn)

theorem stage_ideal_bound (i : ℕ)
    (h : ideal_morphism_condition (coprod.desc (S.stage_transition i) (S.stage_structure_map_1 i)) (S.stage_ideal_2 i)) :
    ideal_morphism_condition (S.uniform_bound_of_monic_family i) (S.stage_ideal_sheaf_1 i) := by
  have tangent_size_one_of_height_axioms : AlgebraicGeometry.QuasiCompact (S.stage_ideal_2 i).subschemeι := inferInstance
  have rat_norm_inv_two_le_one : AlgebraicGeometry.QuasiCompact ((S.stage_ideal_2 i).subschemeι ≫
      (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i)) := by
    have : AlgebraicGeometry.QuasiCompact
        (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i) := quasi_compact_coprod_inl _ _
    infer_instance
  have hinl : (S.stage_ideal_sheaf_1 i).comap (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i)
      = S.stage_ideal_2 i := by
    rw [S.stage_ideal_eq_kernel_inl i, ker_comp_inl_comap,
      Scheme.IdealSheafData.ker_subschemeι]
  have hinr : (S.stage_ideal_sheaf_1 i).comap (coprod.inr : S.stage_scheme i ⟶ S.stage_scheme_2 i) = ⊤ := by
    rw [S.stage_ideal_eq_kernel_inl i]
    exact ker_inl_comap_inr_1 _
  exact ideal_condition_coprod_left (S.stage_transition i) (S.stage_structure_map_1 i) (S.stage_ideal_2 i) (S.stage_ideal_sheaf_1 i)
    hinl hinr h

private theorem stage_locus_noetherian_open (hres : scheme_resolution_property_3.{u})
    (i : ℕ)
    (hi : i < S.sum_nat_abs_coeff_le) (h_le_4386 : AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate i))
    (h_mem_1609 : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i))
    (hopen : IsOpen (S.indexed_scheme_locus i))
    (hf : Set.range ⇑(S.stage_transition i).base ⊆ Set.range ⇑(S.indexed_open i).ι.base) :
    ideal_morphism_condition (IsOpenImmersion.lift (S.indexed_open i).ι (S.stage_transition i) hf)
      ((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι) := by
  have := h_le_4386
  have := h_mem_1609
  have h_loc_18489 : ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i))
      = (S.indexed_scheme_locus i)ᶜ := by
    rw [S.tower_open_eq_compl i, S.closed_locus_coe i]
  have h_loc_22569 : IsClosed ((S.indexed_open i : (S.indexed_scheme i).Opens) :
      Set ↥(S.indexed_scheme i)) := by
    rw [h_loc_18489]
    exact hopen.isClosed_compl
  have h_loc_10891 : Set.range ⇑(S.indexed_open i).ι.base
      = ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) :=
    Scheme.Opens.range_ι _
  have h_mem_1736 : AlgebraicGeometry.IsClosedImmersion ((S.indexed_open i).ι ≫ S.stage_morphism i) := by
    refine AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion _ ?_
    have h_loc_3732 : IsClosed (⇑(S.stage_morphism i).base ''
        ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i))) :=
      (Scheme.Hom.isClosedEmbedding (S.stage_morphism i)).isClosedMap _ h_loc_22569
    have hr : Set.range ⇑((S.indexed_open i).ι ≫ S.stage_morphism i).base
        = ⇑(S.stage_morphism i).base ''
          ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) := by
      rw [range_comp_base_1, h_loc_10891]
    have hfin : IsClosed (Set.range ⇑((S.indexed_open i).ι ≫ S.stage_morphism i).base) := by
      rw [hr]
      exact h_loc_3732
    exact hfin
  have h_mem_407 : ∀ T ∈ irreducibleComponents ↥((S.indexed_open i).toScheme),
      ¬ (⇑((S.indexed_open i).ι ≫ S.stage_morphism i).base '' T
        ⊆ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i))) := by
    intro T hT hsub
    have h_mem_1238 : ⇑(S.indexed_open i).ι.base '' T
        ∈ irreducibleComponents ↥(S.indexed_scheme i) := by
      refine image_irreducible_component _ (S.indexed_open i).ι.isOpenEmbedding ?_ hT
      rw [h_loc_10891]
      exact h_loc_22569
    have h_loc_2541 : ⇑((S.indexed_open i).ι ≫ S.stage_morphism i).base '' T
        = ⇑(S.stage_morphism i).base '' (⇑(S.indexed_open i).ι.base '' T) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨_, ⟨t, ht, rfl⟩, by simp⟩
      · rintro ⟨z, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, by simp⟩
    rw [h_loc_2541] at hsub
    have h_mem_348 : ⇑(S.indexed_open i).ι.base '' T ∈ S.stage_subsets i := ⟨h_mem_1238, hsub⟩
    obtain ⟨t, ht⟩ := hT.1.1
    have h1 : ⇑(S.indexed_open i).ι.base t ∈ S.indexed_scheme_locus i :=
      Set.subset_sUnion_of_mem h_mem_348 ⟨t, ht, rfl⟩
    have h2 : ⇑(S.indexed_open i).ι.base t
        ∈ ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) := by
      rw [← h_loc_10891]
      exact Set.mem_range_self t
    rw [h_loc_18489] at h2
    exact h2 h1
  have h_loc_16971 : AlgebraicGeometry.QuasiCompact (S.stage_morphism i) := inferInstance
  have h_ne_zero_254 : AlgebraicGeometry.QuasiCompact ((S.indexed_open i).ι ≫ S.stage_morphism i) := inferInstance
  have h_loc_13606 : ((S.stage_morphism i ⁻¹ᵁ (S.stage_ideal_sheaf_2 i).support.compl :
        (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i))
      ⊆ ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) := by
    intro x hx
    have hx' : ⇑(S.stage_morphism i).base x
        ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := hx
    rw [h_loc_18489]
    intro hfr
    exact hx' (S.stage_locus_subset_support i ⟨x, hfr, rfl⟩)
  have h_loc_18151 := ker_restrict_of_support (S.stage_morphism i) (S.stage_ideal_sheaf_2 i).support.compl
    (S.indexed_open i) h_loc_13606
  have h_loc_6940 : Scheme.Hom.ker (S.stage_morphism i) = S.stage_ideal_sheaf_3 i :=
    Scheme.IdealSheafData.ker_subschemeι (S.stage_ideal_sheaf_3 i)
  have hST : transform_ideal_sheaf (S.transition_morphism i) (S.stage_ideal_sheaf_2 i)
      (Scheme.Hom.ker ((S.indexed_open i).ι ≫ S.stage_morphism i)) = S.stage_ideal_sheaf_3 (i + 1) := by
    rw [S.stage_ideal_succ i]
    refine transform_eq_of_eq_off_center (S.transition_morphism i) (S.stage_ideal_sheaf_2 i) _ _ ?_
    rw [h_loc_18151, h_loc_6940]
  have h_loc_21743 := hres (S.hom_congruence_of_trace_nondegenerate i) (S.hom_congruence_of_trace_nondegenerate (i + 1)) ((S.indexed_open i).toScheme)
      ((S.indexed_open i).ι ≫ S.stage_morphism i) (S.transition_morphism i) (S.stage_ideal_sheaf_2 i)
      (S.blowup_sequence_1.transition_is_blowup i hi) h_mem_407
  rw [hST] at h_loc_21743
  obtain ⟨ψ, h_arg_171, h_arg_11198⟩ := h_loc_21743
  have : Mono ((S.indexed_open i).ι ≫ S.stage_morphism i) := inferInstance
  have hψ : ψ = IsOpenImmersion.lift (S.indexed_open i).ι (S.stage_transition i) hf := by
    refine (cancel_mono ((S.indexed_open i).ι ≫ S.stage_morphism i)).mp ?_
    rw [h_arg_171, ← Category.assoc, IsOpenImmersion.lift_fac]
    exact (S.transition_comp_stage i).symm
  rw [hψ] at h_arg_11198
  rw [Scheme.IdealSheafData.comap_comp] at h_arg_11198
  exact h_arg_11198

end AffineEmbeddingData

def scheme_compatibility_condition (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ),
    i < (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).sum_nat_abs_coeff_le →
      IsOpen ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).indexed_scheme_locus i)

def scheme_compatibility_criterion (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ),
    i ≤ (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).sum_nat_abs_coeff_le →
      AlgebraicGeometry.IsNoetherian ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).hom_congruence_of_trace_nondegenerate i)

theorem scheme_data_compatibility (A : scheme_data_type.{u})
    (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (hiso : scheme_compatibility_condition A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous)
    (h_loc_7548 : scheme_compatibility_criterion A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous)
    (hres : scheme_resolution_property_3.{u}) :
    scheme_invariance_condition_1 A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _
  set S := AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex with h_loc_17124
  intro i hi
  have hopen : IsOpen (S.indexed_scheme_locus i) := hiso k Y self_adjoint_lie_projection_reindex i hi
  have h_le_4386 : ∀ j, j ≤ S.sum_nat_abs_coeff_le → TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate j) := by
    intro j hj
    have : AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j) := h_loc_7548 k Y self_adjoint_lie_projection_reindex j hj
    infer_instance
  have h_mem_1609 : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i) :=
    S.indexed_scheme_noetherian i (h_le_4386 i (le_of_lt hi))
  have h_loc_9872 : AlgebraicGeometry.IsReduced (S.indexed_scheme i) :=
    S.indexed_scheme_reduced (fun j hj => h_loc_7548 k Y self_adjoint_lie_projection_reindex j hj) i (le_of_lt hi)
  have hf : Set.range ⇑(S.stage_transition i).base ⊆ Set.range ⇑(S.indexed_open i).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact S.transition_range_subset_locus i hi h_mem_1609 (h_le_4386 (i + 1) hi) hopen
  have hlo_102 := S.stage_locus_noetherian_open hres i hi (h_loc_7548 k Y self_adjoint_lie_projection_reindex i (le_of_lt hi))
    h_mem_1609 hopen hf
  rw [S.tower_map_succ_op i]
  exact S.stage_ideal_bound i
    (AffineEmbeddingData.coproduct_ideal_morphism_condition S i h_mem_1609 hopen hf hlo_102)

end SchemeGeometry_7

end
