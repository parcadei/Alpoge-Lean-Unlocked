import Mathlib
import R.IsNoetherianOfIdealMorphism_M73586
import R.IdealSheafConditionFlatComap_M77542
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.StableUnderBaseChangedEndomorphism_M91027
import R.LintegralWeightedMeasureLe_M77298
import R.ExistsPrimeLeOfDerivativeDetNotMem_M16430
import R.DerivationCompatibilityOfBasis_M93968
import R.ExistsIndependentLinearProjections_M37445
import R.BoundaryIntersectionBounds_M42939
import R.IsBoundaryCompatibleGapBasis_M63390
import R.ExistsBoundAfterMatrixMap_M81686
import R.BoundaryGapInduction_M04086
import R.TransformTowerEqAppend_M00128
import R.OriginalIndicesImageEqErase_M29715
import R.EventuallySiegelFamilyEstimate_M85715
import R.BoundaryStrataCondition_M87107
import R.BoundaryBoundsFlatPullback_M85126
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def ReindexedSchemeTowerMap.boundary_sequence_base_change {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')} (g : Y ⟶ X)
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    {I' : Y.IdealSheafData} {m' : ℕ} {E' : List Y.IdealSheafData}
    {s₁ s₂ : IdealSheafTowerWithProjections q I' m' E'} {t₁ t₂ : IdealSheafTowerWithProjections p I m E}
    (hs : s₁ = s₂) (ht : t₁ = t₂)
    (c : ReindexedSchemeTowerMap g s₁.boundary_tower_of_maximal.toBlowupSequence_1 t₁.boundary_tower_of_maximal.toBlowupSequence_1) :
    ReindexedSchemeTowerMap g s₂.boundary_tower_of_maximal.toBlowupSequence_1 t₂.boundary_tower_of_maximal.toBlowupSequence_1 := by
  subst hs
  subst ht
  exact c

noncomputable abbrev SchemeOverField.induced_scheme_with_ideal (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData) : SchemeOverField.{u} :=
  (T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E'

private theorem not_mem_support_top {X : Scheme.{u}} (y : ↥X)
    (h : y ∈ (⊤ : X.IdealSheafData).support) : False := by
  have hb : (⊤ : X.IdealSheafData).support = ⊥ :=
    (Scheme.IdealSheafData.support_eq_bot_iff _).mpr rfl
  rw [hb] at h
  have h' : y ∈ ((⊥ : TopologicalSpace.Closeds ↥X) : Set ↥X) := h
  rw [TopologicalSpace.Closeds.coe_bot] at h'
  simp at h'

private theorem not_mem_support_of_comap_top_1 {A B : Scheme.{u}} (u : B ⟶ A)
    (I : A.IdealSheafData) (htop : I.comap u = ⊤) (y : ↥B) (hz : u.base y ∈ I.support) : False := by
  have hmem : y ∈ (I.comap u).support := Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr hz
  rw [htop] at hmem
  exact not_mem_support_top y hmem

private theorem flat_terminal_tower_map {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Flat φ] {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (c : ReindexedSchemeTowerMap φ s' s) : AlgebraicGeometry.Flat c.terminal_tower_map :=
  MorphismProperty.of_isPullback c.terminal_square_is_pullback.flip inferInstance

private theorem noetherian_ideal_tower_stages {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hX : AlgebraicGeometry.IsNoetherian X) (d : IdealSheafTowerWithProjections p I m E) :
    ∀ i ≤ d.length, AlgebraicGeometry.IsNoetherian (d.obj i) := by
  have : AlgebraicGeometry.IsNoetherian X := hX
  intro i
  induction i with
  | zero =>
      intro _
      exact noetherian_of_iso d.toSchemeTowerOver.isoZero.symm
  | succ n ih =>
      intro hn
      have : AlgebraicGeometry.IsNoetherian (d.obj n) := ih (le_of_lt hn)
      exact noetherian_of_ideal_morphism (d.toSchemeTowerOver.boundary_lt_eq n hn)

private theorem terminal_ideal_ne_top {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealSheafTowerWithProjections p I m E) (h : IdealSheafTowerWithProjections.tower_admissible s) : s.terminal_ideal_sheaf_2 ≠ ⊤ := h.1

private theorem initial_ideal_tower_length (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u}) :
    (ideal_tower_at_stage hinv T 0).length = 0 := ideal_sheaf_tower_length _ _ _ _

private theorem flat_base_change_single_step {A B : Scheme.{u}} (φ : B ⟶ A)
    (t : SchemeTowerOver A) (t' : SchemeTowerOver B) (ht : t.length = 1) (ht' : t'.length = 1)
    (ψ : t'.obj 0 ⟶ t.obj 0)
    (hψ : t'.isoZero.hom ≫ φ ≫ t.isoZero.inv = ψ) (exists_chain_preimage : AlgebraicGeometry.Flat ψ)
    (center_eq_comap_1 : t'.center 0 = (t.center 0).comap ψ) (eva_108 : t'.center 0 ≠ ⊤) :
    Nonempty (ReindexedSchemeTowerMap φ t'.blowup_sequence_of_tower_with_centers t.blowup_sequence_of_tower_with_centers) := by
  have := exists_chain_preimage
  have hlt : (0 : ℕ) < t.length := by rw [ht]; omega
  have hlt' : (0 : ℕ) < t'.length := by rw [ht']; omega
  have hB : ideal_morphism_condition (t.map 0) (t.center 0) := t.boundary_lt_eq 0 hlt
  have hB' : ideal_morphism_condition (t'.map 0) ((t.center 0).comap ψ) := by
    have h := t'.boundary_lt_eq 0 hlt'
    rwa [center_eq_comap_1] at h
  obtain ⟨qq, -, hlo_172⟩ := hB.exists_pullback_of_ideal_condition ψ hB'
  refine ⟨ReindexedSchemeTowerMap.reindexed_tower_map_data φ t t' ht ht' qq ?_ ?_ eva_108⟩
  · rw [hψ]
    exact hlo_172
  · rw [hψ]
    exact center_eq_comap_1

private theorem ideal_tower_base_change_1 {k₁ k₂ : Type u}
    [Field k₁] [Field k₂] {X₁ X₂ : Scheme.{u}}
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {I₁ : X₁.IdealSheafData} {m₁ : ℕ}
    {E₁ : List X₁.IdealSheafData} {p₂ : X₂ ⟶ Spec (CommRingCat.of k₂)} {I₂ : X₂.IdealSheafData}
    {m₂ : ℕ} {E₂ : List X₂.IdealSheafData} (g : X₂ ⟶ X₁) (hg : AlgebraicGeometry.Flat g)
    (hinv : IdealSheafLocusInvariance.{u}) (S : IdealSheafTowerWithProjections p₁ I₁ m₁ E₁)
    (S' : IdealSheafTowerWithProjections p₂ I₂ m₂ E₂) (hS : IdealSheafTowerWithProjections.tower_admissible S)
    (c : ReindexedSchemeTowerMap g S'.blowup_sequence_of_tower_with_centers S.blowup_sequence_of_tower_with_centers)
    (htop : (S.terminal_ideal_sheaf_2).comap c.terminal_tower_map = ⊤) :
    Nonempty (ReindexedSchemeTowerMap g S'.blowup_sequence_of_tower_with_centers (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv S).blowup_sequence_of_tower_with_centers) := by
  have := hg
  have : AlgebraicGeometry.Flat c.terminal_tower_map := flat_terminal_tower_map c
  have h_loc_24891 : ∀ i : ℕ, i < (S.tower_from_last_stage hS).toSchemeTowerOver.length →
      ∀ z : ↥((S.tower_from_last_stage hS).toSchemeTowerOver.obj i),
        z ∈ ((S.tower_from_last_stage hS).toSchemeTowerOver.center i).support →
        ∀ y : ↥(S'.obj S'.length),
          c.terminal_tower_map.base y ≠ ((S.tower_from_last_stage hS).toSchemeTowerOver.proj i).base z := by
    intro i hi z hz y heq
    have hlen : (S.tower_from_last_stage hS).toSchemeTowerOver.length = 1 :=
      IdealSheafTowerWithProjections.last_stage_tower_length ..
    have mul_vec_mem_kernel : i = 0 := by omega
    subst mul_vec_mem_kernel
    have h_loc_20426 : ((S.tower_from_last_stage hS).toSchemeTowerOver.proj 0).base z ∈ S.terminal_ideal_sheaf_2.support := hz
    have hz2 : c.terminal_tower_map.base y ∈ S.terminal_ideal_sheaf_2.support := by
      rw [heq]
      exact h_loc_20426
    exact not_mem_support_of_comap_top_1 c.terminal_tower_map S.terminal_ideal_sheaf_2 htop y hz2
  have h_loc_1940 : (ideal_sheaf_tower (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toSchemeTowerOver.length = 0 := ideal_sheaf_tower_length _ _ _ _
  have e := ReindexedSchemeTowerMap.tower_map_avoiding_centers c.terminal_tower_map (S.tower_from_last_stage hS).toSchemeTowerOver h_loc_24891
    (ideal_sheaf_tower (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toSchemeTowerOver h_loc_1940
  have c2 := ReindexedSchemeTowerMap.append_reindexed_tower_maps S.toSchemeTowerOver (S.tower_from_last_stage hS).toSchemeTowerOver
    S'.toSchemeTowerOver
    (ideal_sheaf_tower (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toSchemeTowerOver c e
  refine ⟨?_⟩
  rw [IdealSheafTowerWithProjections.transform_tower_eq_append hinv S hS, IdealSheafTowerWithProjections.append_underlying_tower]
  exact ReindexedSchemeTowerMap.reindexed_tower_map_of_append g S'.toSchemeTowerOver
    (S.initial_scheme_tower (S.tower_from_last_stage hS)).blowup_sequence_of_tower_with_centers
    (ideal_sheaf_tower (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toSchemeTowerOver h_loc_1940 c2

private theorem ideal_tower_base_change_compatibility {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    {X₁ X₂ : Scheme.{u}}
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {I₁ : X₁.IdealSheafData} {m₁ : ℕ}
    {E₁ : List X₁.IdealSheafData} {p₂ : X₂ ⟶ Spec (CommRingCat.of k₂)} {I₂ : X₂.IdealSheafData}
    {m₂ : ℕ} {E₂ : List X₂.IdealSheafData} (g : X₂ ⟶ X₁) (hg : AlgebraicGeometry.Flat g)
    (hinv : IdealSheafLocusInvariance.{u}) (S : IdealSheafTowerWithProjections p₁ I₁ m₁ E₁)
    (S' : IdealSheafTowerWithProjections p₂ I₂ m₂ E₂) (hS : IdealSheafTowerWithProjections.tower_admissible S)
    (hS' : IdealSheafTowerWithProjections.tower_admissible S') (c : ReindexedSchemeTowerMap g S'.blowup_sequence_of_tower_with_centers S.blowup_sequence_of_tower_with_centers)
    (center_eq_comap_1 : S'.terminal_ideal_sheaf_2 = (S.terminal_ideal_sheaf_2).comap c.terminal_tower_map) :
    Nonempty (ReindexedSchemeTowerMap g (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv S').blowup_sequence_of_tower_with_centers
      (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv S).blowup_sequence_of_tower_with_centers) := by
  have := hg
  have : AlgebraicGeometry.Flat c.terminal_tower_map := flat_terminal_tower_map c
  have h1 : (S'.tower_from_last_stage hS').toSchemeTowerOver.isoZero.hom ≫ c.terminal_tower_map ≫
      (S.tower_from_last_stage hS).toSchemeTowerOver.isoZero.inv
      = c.terminal_tower_map ≫ (S.tower_from_last_stage hS).toSchemeTowerOver.isoZero.inv :=
    Category.id_comp _
  have h2 : c.terminal_tower_map ≫ (S.tower_from_last_stage hS).toSchemeTowerOver.isoZero.inv = c.terminal_tower_map :=
    Category.comp_id _
  have hconj : (S'.tower_from_last_stage hS').toSchemeTowerOver.isoZero.hom ≫ c.terminal_tower_map ≫
      (S.tower_from_last_stage hS).toSchemeTowerOver.isoZero.inv = c.terminal_tower_map := h1.trans h2
  obtain ⟨e⟩ := flat_base_change_single_step c.terminal_tower_map
    (S.tower_from_last_stage hS).toSchemeTowerOver
    (S'.tower_from_last_stage hS').toSchemeTowerOver (IdealSheafTowerWithProjections.last_stage_tower_length ..)
    (IdealSheafTowerWithProjections.last_stage_tower_length ..) c.terminal_tower_map hconj
    (flat_terminal_tower_map c) center_eq_comap_1 (terminal_ideal_ne_top S' hS')
  refine ⟨?_⟩
  rw [IdealSheafTowerWithProjections.transform_tower_eq_append hinv S hS,
    IdealSheafTowerWithProjections.transform_tower_eq_append hinv S' hS',
    IdealSheafTowerWithProjections.append_underlying_tower, IdealSheafTowerWithProjections.append_underlying_tower]
  exact ReindexedSchemeTowerMap.append_reindexed_tower_maps S.toSchemeTowerOver (S.tower_from_last_stage hS).toSchemeTowerOver
    S'.toSchemeTowerOver (S'.tower_from_last_stage hS').toSchemeTowerOver c e

private theorem flat_pullback_ideal_condition_1 (h_arg_190 : BoundaryIntersectionBounds.{u})
    (automorphy_factor_submodule : SchemeOverField.{u})
    (h_arg_2176 : Scheme.{u}) (k' : Type u) [h_loc_6134 : Field k'] (twisted_power_sum_condition : h_arg_2176 ⟶ Spec (CommRingCat.of k'))
    (φ : h_arg_2176 ⟶ automorphy_factor_submodule.scheme) (hφ : AlgebraicGeometry.Flat φ)
    (I' : h_arg_2176.IdealSheafData) (E2 : List h_arg_2176.IdealSheafData)
    (h_loc_13634 : BlowupSequence.IsBoundaryCompatibleGapBasis automorphy_factor_submodule)
    (h_loc_547 : BlowupSequence.IsBoundaryCompatibleGapBasis (@SchemeOverField.mk k' h_loc_6134 h_arg_2176 twisted_power_sum_condition I' automorphy_factor_submodule.mult E2))
    (hI' : I' = automorphy_factor_submodule.ideal.comap φ)
    (double_block_equiv_1 : SchemeOverField.boundary_list_relation E2 (automorphy_factor_submodule.boundary.map fun D => D.comap φ))
    (h_loc_12045 : ∀ (A : automorphy_factor_submodule.scheme.IdealSheafData) (y : ↥h_arg_2176),
      ideal_order_at (A.comap φ) y = ideal_order_at A (φ y)) :
    (boundary_order_index I' automorphy_factor_submodule.mult E2 ≠ 0 → boundary_order_index automorphy_factor_submodule.ideal automorphy_factor_submodule.mult automorphy_factor_submodule.boundary ≠ 0) ∧
      (boundary_order_index automorphy_factor_submodule.ideal automorphy_factor_submodule.mult automorphy_factor_submodule.boundary ≠ 0 →
        ((combine_ideal_sheaves_1 automorphy_factor_submodule.ideal automorphy_factor_submodule.mult automorphy_factor_submodule.boundary).comap φ = ⊤ ∨
          (boundary_order_index I' automorphy_factor_submodule.mult E2 ≠ 0 ∧
            combine_ideal_sheaves_1 I' automorphy_factor_submodule.mult E2 = (combine_ideal_sheaves_1 automorphy_factor_submodule.ideal automorphy_factor_submodule.mult automorphy_factor_submodule.boundary).comap φ))) := by
  classical
  have := hφ
  subst hI'
  have h_loc_9971 : (@SchemeOverField.mk k' h_loc_6134 h_arg_2176 twisted_power_sum_condition (automorphy_factor_submodule.ideal.comap φ) automorphy_factor_submodule.mult E2).with_boundary
      (automorphy_factor_submodule.boundary.map fun D => D.comap φ) = automorphy_factor_submodule.pullback_scheme_with_ideal_over_field h_arg_2176 k' twisted_power_sum_condition φ :=
    SchemeOverField.scheme_with_ideal_mk_congr h_arg_2176 automorphy_factor_submodule.mult rfl rfl rfl
  have h_loc_20047 : BlowupSequence.IsBoundaryCompatibleGapBasis (automorphy_factor_submodule.pullback_scheme_with_ideal_over_field h_arg_2176 k' twisted_power_sum_condition φ) := by
    rw [← h_loc_9971]
    exact BlowupSequence.gap_basis_with_boundary h_arg_190 _ h_loc_547 _ double_block_equiv_1
  have hP : BlowupSequence.BoundaryStrataCondition automorphy_factor_submodule h_arg_2176 k' twisted_power_sum_condition φ :=
    BlowupSequence.BoundaryStrataCondition.boundary_bounds_flat_pullback h_arg_190 automorphy_factor_submodule h_loc_13634.valid h_arg_2176 k' twisted_power_sum_condition φ h_loc_20047.valid h_loc_12045
  have stable_subspace_of_commuting_span : boundary_order_index (automorphy_factor_submodule.pullback_scheme_with_ideal_over_field h_arg_2176 k' twisted_power_sum_condition φ).ideal (automorphy_factor_submodule.pullback_scheme_with_ideal_over_field h_arg_2176 k' twisted_power_sum_condition φ).mult
      (automorphy_factor_submodule.pullback_scheme_with_ideal_over_field h_arg_2176 k' twisted_power_sum_condition φ).boundary = boundary_order_index (automorphy_factor_submodule.ideal.comap φ) automorphy_factor_submodule.mult E2 :=
    (BlowupSequence.boundary_order_index_congr_1 (automorphy_factor_submodule.ideal.comap φ) automorphy_factor_submodule.mult double_block_equiv_1).symm
  have h_loc_18729 : combine_ideal_sheaves_1 (automorphy_factor_submodule.pullback_scheme_with_ideal_over_field h_arg_2176 k' twisted_power_sum_condition φ).ideal (automorphy_factor_submodule.pullback_scheme_with_ideal_over_field h_arg_2176 k' twisted_power_sum_condition φ).mult
      (automorphy_factor_submodule.pullback_scheme_with_ideal_over_field h_arg_2176 k' twisted_power_sum_condition φ).boundary = combine_ideal_sheaves_1 (automorphy_factor_submodule.ideal.comap φ) automorphy_factor_submodule.mult E2 :=
    (BlowupSequence.combined_ideal_boundary_congr (automorphy_factor_submodule.ideal.comap φ) automorphy_factor_submodule.mult double_block_equiv_1).symm
  refine ⟨?_, ?_⟩
  · intro eva_108
    have hne' : boundary_order_index (automorphy_factor_submodule.pullback_scheme_with_ideal_over_field h_arg_2176 k' twisted_power_sum_condition φ).ideal (automorphy_factor_submodule.pullback_scheme_with_ideal_over_field h_arg_2176 k' twisted_power_sum_condition φ).mult
        (automorphy_factor_submodule.pullback_scheme_with_ideal_over_field h_arg_2176 k' twisted_power_sum_condition φ).boundary ≠ 0 := by
      rw [stable_subspace_of_commuting_span]
      exact eva_108
    exact (BlowupSequence.boundary_strata_of_bounds h_arg_190 automorphy_factor_submodule h_arg_2176 k' twisted_power_sum_condition φ h_loc_13634 h_loc_20047 hP hne').1
  · intro h0
    by_cases hz : boundary_order_index (automorphy_factor_submodule.pullback_scheme_with_ideal_over_field h_arg_2176 k' twisted_power_sum_condition φ).ideal (automorphy_factor_submodule.pullback_scheme_with_ideal_over_field h_arg_2176 k' twisted_power_sum_condition φ).mult
        (automorphy_factor_submodule.pullback_scheme_with_ideal_over_field h_arg_2176 k' twisted_power_sum_condition φ).boundary = 0
    · exact Or.inl (BlowupSequence.boundary_order_of_strata h_arg_190 automorphy_factor_submodule h_arg_2176 k' twisted_power_sum_condition φ h_loc_13634 h_loc_20047 hP h0
        (Or.inl hz))
    · have hle := (BlowupSequence.boundary_strata_of_intersection_bounds h_arg_190 automorphy_factor_submodule h_arg_2176 k' twisted_power_sum_condition φ h_loc_13634 h_loc_20047
        hP).resolve_left hz
      rw [BlowupSequence.derivative_presentation_pullback] at hle
      rcases hle with hlt | ⟨hm, hx, hs⟩
      · exact Or.inl (BlowupSequence.boundary_order_of_strata h_arg_190 automorphy_factor_submodule h_arg_2176 k' twisted_power_sum_condition φ h_loc_13634 h_loc_20047 hP h0
          (Or.inr hlt))
      · refine Or.inr ⟨?_, ?_⟩
        · rw [← stable_subspace_of_commuting_span]
          exact hz
        · rw [← h_loc_18729]
          exact BlowupSequence.boundary_strata_pullback_1 h_arg_190 automorphy_factor_submodule h_arg_2176 k' twisted_power_sum_condition φ h_loc_13634 h_loc_20047 hP
            hm.symm hx.symm
            (BlowupSequence.pullback_marked_ideal_condition automorphy_factor_submodule h_arg_2176 k' twisted_power_sum_condition φ hs)

private theorem boundary_locus_flat_pullback
    (h_arg_190 : BoundaryIntersectionBounds.{u}) (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hg : AlgebraicGeometry.Flat g) (E' : List Y.IdealSheafData)
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (hE : SchemeOverField.boundary_list_relation E' (T.boundary.map fun D => D.comap g))
    (hT' : BlowupSequence.IsBoundaryCompatibleGapBasis (T.induced_scheme_with_ideal Y k' q g E'))
    (h_loc_11950 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structure_morphism_to_spec = pB →
      ∀ (rational_matrix_size_bound : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@SchemeOverField.mk T.base T.instField B pB rational_matrix_size_bound T.mult EB).theta_value_entry_nonvanishing →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), ideal_order_at (A.comap a) z = ideal_order_at A (a z))
    (S : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (S' : IdealSheafTowerWithProjections (T.induced_scheme_with_ideal Y k' q g E').structure_morphism_to_spec
      (T.induced_scheme_with_ideal Y k' q g E').ideal (T.induced_scheme_with_ideal Y k' q g E').mult
      (T.induced_scheme_with_ideal Y k' q g E').boundary)
    (h_loc_13634 : BlowupSequence.IsBoundaryCompatibleGapBasis (tower_target T S))
    (h_loc_547 : BlowupSequence.IsBoundaryCompatibleGapBasis
      (tower_target (T.induced_scheme_with_ideal Y k' q g E') S'))
    (c : ReindexedSchemeTowerMap g S'.blowup_sequence_of_tower_with_centers S.blowup_sequence_of_tower_with_centers) :
    (IdealSheafTowerWithProjections.tower_admissible S' →
        boundary_order_index (tower_target T S).ideal (tower_target T S).mult
          (tower_target T S).boundary ≠ 0) ∧
      (IdealSheafTowerWithProjections.tower_admissible S →
        Nonempty (ReindexedSchemeTowerMap g S'.blowup_sequence_of_tower_with_centers
            (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv S).blowup_sequence_of_tower_with_centers) ∨
          (IdealSheafTowerWithProjections.tower_admissible S' ∧
            Nonempty (ReindexedSchemeTowerMap g
              (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv S').blowup_sequence_of_tower_with_centers
              (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv S).blowup_sequence_of_tower_with_centers))) := by
  classical
  have h_loc_3379 : AlgebraicGeometry.Flat g := hg
  have h_loc_4930 : @AlgebraicGeometry.Flat (T.induced_scheme_with_ideal Y k' q g E').scheme T.scheme g := hg
  have hflt : AlgebraicGeometry.Flat c.terminal_tower_map := flat_terminal_tower_map c
  have hN : ∀ i : ℕ, i ≤ S.length → AlgebraicGeometry.IsNoetherian (S.obj i) :=
    noetherian_ideal_tower_stages hT.valid.is_noetherian_of_ideal_morphism S
  have hN' : ∀ i : ℕ, i ≤ S'.length → AlgebraicGeometry.IsNoetherian (S'.obj i) :=
    noetherian_ideal_tower_stages hT'.valid.is_noetherian_of_ideal_morphism S'
  obtain ⟨h_loc_3244, h_arg_12242⟩ := ReindexedSchemeTowerMap.flat_pullback_ideal_property S S' c rfl hE hN hN'
  have hsq : IsPullback c.terminal_tower_map (S'.proj S'.length) (S.proj S.length) g := by
    rw [IdealSheafTowerWithProjections.tower_projection_eq_structure_map S S.length,
      IdealSheafTowerWithProjections.tower_projection_eq_structure_map S' S'.length]
    exact c.terminal_square_is_pullback
  have h_loc_12045 : ∀ (A : (S.obj S.length).IdealSheafData) (y : ↥(S'.obj S'.length)),
      ideal_order_at (A.comap c.terminal_tower_map) y = ideal_order_at A (c.terminal_tower_map y) :=
    fun A y => h_loc_11950 (S.obj S.length) (S.proj S.length) (S.proj S.length ≫ T.structure_morphism_to_spec) rfl
      (S.ideal S.length) (S.boundary S.length) h_loc_13634.valid (S'.obj S'.length) c.terminal_tower_map
      (S'.proj S'.length) hsq A y
  have h_loc_9143 := flat_pullback_ideal_condition_1 h_arg_190 (tower_target T S)
    (S'.obj S'.length) k' (S'.proj S'.length ≫ q) c.terminal_tower_map
    (flat_terminal_tower_map c) (S'.ideal S'.length) (S'.boundary S'.length)
    h_loc_13634 h_loc_547 h_loc_3244 h_arg_12242 h_loc_12045
  refine ⟨fun h_loc_12685 => h_loc_9143.1
    (terminal_boundary_index_ne_zero (T.induced_scheme_with_ideal Y k' q g E') S' h_loc_12685), ?_⟩
  intro h_loc_2816
  have h0 := terminal_boundary_index_ne_zero T S h_loc_2816
  rcases h_loc_9143.2 h0 with h_loc_24891 | ⟨hne', h_arg_12444⟩
  · exact Or.inl
      (ideal_tower_base_change_1 g hg hinv S S' h_loc_2816 c h_loc_24891)
  · have h_loc_12685 : IdealSheafTowerWithProjections.tower_admissible S' :=
      tower_target_nonzero_invariant h_arg_190 (T.induced_scheme_with_ideal Y k' q g E') S'
        h_loc_547 hne'
    exact Or.inr ⟨h_loc_12685, ideal_tower_base_change_compatibility g hg hinv S S' h_loc_2816 h_loc_12685 c h_arg_12444⟩

private theorem flat_pullback_boundary_condition
    (h_arg_190 : BoundaryIntersectionBounds.{u}) (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hg : AlgebraicGeometry.Flat g) (E' : List Y.IdealSheafData)
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (hE : SchemeOverField.boundary_list_relation E' (T.boundary.map fun D => D.comap g))
    (hT' : BlowupSequence.IsBoundaryCompatibleGapBasis (T.induced_scheme_with_ideal Y k' q g E'))
    (h_loc_11950 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structure_morphism_to_spec = pB →
      ∀ (rational_matrix_size_bound : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@SchemeOverField.mk T.base T.instField B pB rational_matrix_size_bound T.mult EB).theta_value_entry_nonvanishing →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), ideal_order_at (A.comap a) z = ideal_order_at A (a z))
    (n : ℕ) :
    n ≤ locus_invariant hinv T →
    ∃ j : ℕ,
      (∀ j' : ℕ, j' < j →
        IdealSheafTowerWithProjections.tower_admissible (ideal_tower_at_stage hinv (T.induced_scheme_with_ideal Y k' q g E') j')) ∧
      Nonempty (ReindexedSchemeTowerMap g
        (ideal_tower_at_stage hinv (T.induced_scheme_with_ideal Y k' q g E') j).blowup_sequence_of_tower_with_centers
        (ideal_tower_at_stage hinv T n).blowup_sequence_of_tower_with_centers) := by
  have := hg
  induction n with
  | zero =>
    intro _
    refine ⟨0, fun j' hj' => absurd hj' (Nat.not_lt_zero j'), ⟨?_⟩⟩
    refine ReindexedSchemeTowerMap.tower_map_avoiding_centers g (ideal_tower_at_stage hinv T 0).toSchemeTowerOver ?_
      (ideal_tower_at_stage hinv (T.induced_scheme_with_ideal Y k' q g E') 0).toSchemeTowerOver
      (initial_ideal_tower_length hinv (T.induced_scheme_with_ideal Y k' q g E'))
    intro i hi
    exact absurd hi (by rw [initial_ideal_tower_length hinv T]; exact Nat.not_lt_zero i)
  | succ n ih =>
    intro hn
    have hn' : n < locus_invariant hinv T := lt_of_lt_of_le (Nat.lt_succ_self n) hn
    obtain ⟨j, h_arg_9653, hc⟩ := ih (le_of_lt hn')
    obtain ⟨c⟩ := hc
    have h_loc_2816 : IdealSheafTowerWithProjections.tower_admissible (ideal_tower_at_stage hinv T n) :=
      iterate_tower_admissible hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary n hn'
    rcases (boundary_locus_flat_pullback h_arg_190 hinv T Y k' q g hg E' hT hE hT' h_loc_11950
      (ideal_tower_at_stage hinv T n)
      (ideal_tower_at_stage hinv (T.induced_scheme_with_ideal Y k' q g E') j)
      (boundary_gap_induction h_arg_190 hinv T hT n)
      (boundary_gap_induction h_arg_190 hinv
        (T.induced_scheme_with_ideal Y k' q g E') hT' j) c).2 h_loc_2816 with h | ⟨h_loc_12685, h⟩
    · exact ⟨j, h_arg_9653, h⟩
    · refine ⟨j + 1, ?_, h⟩
      intro j' hj'
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with h1 | h1
      · exact h_arg_9653 j' h1
      · rw [h1]
        exact h_loc_12685

theorem flat_pullback_ideal_condition
    (h_arg_190 : BoundaryIntersectionBounds.{u}) (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g] (E' : List Y.IdealSheafData)
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (hE : SchemeOverField.boundary_list_relation E' (T.boundary.map fun D => D.comap g))
    (hT' : BlowupSequence.IsBoundaryCompatibleGapBasis (T.induced_scheme_with_ideal Y k' q g E'))
    (h_loc_11950 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structure_morphism_to_spec = pB →
      ∀ (rational_matrix_size_bound : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@SchemeOverField.mk T.base T.instField B pB rational_matrix_size_bound T.mult EB).theta_value_entry_nonvanishing →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), ideal_order_at (A.comap a) z = ideal_order_at A (a z)) :
    compatible_blowup_sequences g
      (invariant_ideal_sheaf_locus hinv (T.induced_scheme_with_ideal Y k' q g E')).toBlowupSequence_1
      (invariant_ideal_sheaf_locus hinv T).toBlowupSequence_1 := by
  classical
  have hg : AlgebraicGeometry.Flat g := inferInstance
  obtain ⟨j, h_arg_9653, hc⟩ := flat_pullback_boundary_condition h_arg_190 hinv T Y k' q g hg E'
    hT hE hT' h_loc_11950 (locus_invariant hinv T) le_rfl
  obtain ⟨c⟩ := hc
  have h_loc_7090 : ¬ IdealSheafTowerWithProjections.tower_admissible
      (ideal_tower_at_stage hinv (T.induced_scheme_with_ideal Y k' q g E') j) := by
    intro h_loc_12685
    refine (boundary_locus_flat_pullback h_arg_190 hinv T Y k' q g hg E' hT hE hT' h_loc_11950
      (ideal_tower_at_stage hinv T (locus_invariant hinv T))
      (ideal_tower_at_stage hinv (T.induced_scheme_with_ideal Y k' q g E') j)
      (boundary_gap_induction h_arg_190 hinv T hT
        (locus_invariant hinv T))
      (boundary_gap_induction h_arg_190 hinv
        (T.induced_scheme_with_ideal Y k' q g E') hT' j) c).1 h_loc_12685 ?_
    exact tower_target_multiplicity h_arg_190 hinv T hT
  have h_loc_21485 : ideal_sheaf_invariant hinv (T.induced_scheme_with_ideal Y k' q g E').structure_morphism_to_spec
      (T.induced_scheme_with_ideal Y k' q g E').ideal (T.induced_scheme_with_ideal Y k' q g E').mult
      (T.induced_scheme_with_ideal Y k' q g E').boundary = j :=
    iterate_of_admissible_prefix hinv (T.induced_scheme_with_ideal Y k' q g E').structure_morphism_to_spec
      (T.induced_scheme_with_ideal Y k' q g E').ideal (T.induced_scheme_with_ideal Y k' q g E').mult
      (T.induced_scheme_with_ideal Y k' q g E').boundary j
      ((IdealSheafTowerWithProjections.tower_invariance_iff_not_admissible hinv
        (ideal_sheaf_tower (T.induced_scheme_with_ideal Y k' q g E').structure_morphism_to_spec
          (T.induced_scheme_with_ideal Y k' q g E').ideal (T.induced_scheme_with_ideal Y k' q g E').mult
          (T.induced_scheme_with_ideal Y k' q g E').boundary) j).mpr h_loc_7090) h_arg_9653
  rw [maximal_boundary_tower_eq, maximal_boundary_tower_eq, ideal_tower_eq_iterate,
    ideal_tower_eq_iterate, h_loc_21485]
  exact ReindexedSchemeTowerMap.compatible_blowups_of_reindexed_map c

private theorem smooth_of_pullback_square {X Y B Q : Scheme.{u}} {hm : Y ⟶ X}
    [AlgebraicGeometry.Smooth hm] {b : B ⟶ X} {a : Q ⟶ B} {b' : Q ⟶ Y}
    (hsq : IsPullback a b' b hm) : AlgebraicGeometry.Smooth a :=
  MorphismProperty.of_isPullback hsq.flip inferInstance

theorem smooth_pullback_ideal_condition
    (h_arg_190 : BoundaryIntersectionBounds.{u}) (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (_hq : h ≫ T.structure_morphism_to_spec = q) (E' : List Y.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E')
    (hT' : BlowupSequence.IsBoundaryCompatibleGapBasis ((T.pullback_scheme_data Y q h).with_boundary E')) :
    compatible_blowup_sequences h
      (invariant_ideal_sheaf_locus hinv ((T.pullback_scheme_data Y q h).with_boundary E')).toBlowupSequence_1
      (invariant_ideal_sheaf_locus hinv T).toBlowupSequence_1 := by
  have : AlgebraicGeometry.Flat h := inferInstance
  have double_block_equiv_1 : SchemeOverField.boundary_list_relation E' (T.boundary.map fun D => D.comap h) := hE.symm
  have polynomial_relation_iff : BlowupSequence.IsBoundaryCompatibleGapBasis (T.induced_scheme_with_ideal Y T.base q h E') := hT'
  have h_loc_11950 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structure_morphism_to_spec = pB →
      ∀ (rational_matrix_size_bound : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@SchemeOverField.mk T.base T.instField B pB rational_matrix_size_bound T.mult EB).theta_value_entry_nonvanishing →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b h →
          ∀ (A : B.IdealSheafData) (z : ↥Q), ideal_order_at (A.comap a) z = ideal_order_at A (a z) := by
    intro B b pB polynomial_estimate_of_embedding_weights rational_matrix_size_bound EB hvalid Q a b' hsq A z
    have : CharZero T.base := hvalid.charZero
    have : AlgebraicGeometry.Smooth pB := hvalid.smooth
    have : AlgebraicGeometry.Smooth a := smooth_of_pullback_square hsq
    exact ideal_order_at_smooth_comap T.base pB a A z
  exact flat_pullback_ideal_condition h_arg_190 hinv T Y T.base q h E' hT double_block_equiv_1 polynomial_relation_iff h_loc_11950

end SchemeGeometry_7

end
