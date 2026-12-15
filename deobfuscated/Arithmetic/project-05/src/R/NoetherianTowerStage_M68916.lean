import Mathlib
import R.SchemeResolutionProperty_M25534
import R.TransitionIsBlowup_M98547
import R.MemOrderAtLeastLocus_M29553
import R.DifferentialBasisOfUnitDet_M20108
import R.IdealOrderAtSmoothComap_M55916
import R.FlatBaseChangeCompatible_M04576
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.ContDiffClmApplyOfContDiff_M10244
import R.ExistsFixedSlTriple_M06201
import R.SmoothCenterHypotheses_M37205
import R.BoundaryConditionOfIntersectionBounds_M41112
import R.TowerCenterCertificate_M72912
import R.SmoothCenterInvariantComparison_M32318
import R.BoundaryIdealFactorization_M28420
import R.ExistsRootReflectionMatrix_M99844
import R.TowerDimLe_M81764
import R.TerminalOrderLeTowerLength_M03391
import R.LintegralWeightedMeasureLe_M77298
import R.ExistsPrimeLeOfDerivativeDetNotMem_M16430
import R.DerivationCompatibilityOfBasis_M93968
import R.ExistsIndependentLinearProjections_M37445
import R.BoundaryIntersectionBounds_M42939
import R.IntegralLieBracketBasis_M20838
import R.IsBoundaryCompatibleGapBasis_M63390
import R.ExistsBoundAfterMatrixMap_M81686
import R.EventuallySiegelFamilyEstimate_M85715
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem noetherian_tower_stage (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (u : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) (i : ℕ) (hi : i ≤ u.length) :
    AlgebraicGeometry.IsNoetherian (u.obj i) := by
  have hlen : i ≤ u.boundary_tower_of_maximal.length := hi.trans_eq (IdealSheafTowerWithProjections.induced_tower_length u).symm
  have h := IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hT u.boundary_tower_of_maximal i hlen
  rwa [IdealSheafTowerWithProjections.boundary_tower_obj_eq] at h

private theorem reindexed_map_of_length_zero {X Y : Scheme.{u}} (g : Y ⟶ X)
    (exists_chain_preimage : AlgebraicGeometry.Flat g) (h_loc_14320 : BlowupSequence_1 X) (sU : BlowupSequence_1 Y)
    (hD : h_loc_14320.length = 0) (hU : sU.length = 0) :
    Nonempty (ReindexedSchemeTowerMap g sU h_loc_14320) := by
  have := exists_chain_preimage
  refine ⟨ReindexedSchemeTowerMap.polynomial_system (ReindexedSchemeTowerMap.tower_map_avoiding_centers g (SchemeTowerOver.to_scheme_tower h_loc_14320) ?_
    (SchemeTowerOver.to_scheme_tower sU) ?_)⟩
  · intro i hi
    rw [SchemeTowerOver.to_scheme_tower_length h_loc_14320, hD] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · exact (SchemeTowerOver.to_scheme_tower_length sU).trans hU

private theorem initial_boundary_tower_length (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : (S : SchemeOverField.{u}) → S.dim ≤ T.dim → S.UltrafilterSpecialization) :
    (ideal_sheaf_tower_1 hinv T rc 0).boundary_tower_of_maximal.toBlowupSequence_1.length = 0 := by
  have h : (ideal_sheaf_tower_1 hinv T rc 0).length = 0 := by
    rw [ideal_sheaf_tower_zero, ideal_sheaf_tower_length]
  exact (IdealSheafTowerWithProjections.induced_tower_length (ideal_sheaf_tower_1 hinv T rc 0)).trans h

private theorem append_boundary_sequence {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealSheafTowerWithProjections p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (σ : IdealBoundarySequence (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (hm : (IdealSheafTowerWithProjections.compatible_tower_of_centers σ).SchemeTowerIdealConditions (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length)) :
    extend_ideal_tower_1 s J μ σ ≠ none := by
  have he : extend_ideal_tower_1 s J μ σ = some ((IdealSheafTowerWithProjections.compatible_tower_of_centers σ).ideal_sheaf_tower_of_centers
      (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) hm) := by
    unfold extend_ideal_tower_1
    exact dif_pos hm
  rw [he]
  exact Option.some_ne_none _

private theorem ideal_tower_base_change_2 {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ X}
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : IdealSheafTowerWithProjections p I m E) (s' : IdealSheafTowerWithProjections q I' m' E') (hm : m' = m)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (exists_chain_preimage : AlgebraicGeometry.Flat g)
    (hI : I' = I.comap g)
    (hE : SchemeOverField.boundary_list_relation E' (E.map fun D => D.comap g))
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j)) :
    s'.ideal s'.length = (s.ideal s.length).comap c.terminal_tower_map ∧
      SchemeOverField.boundary_list_relation (s'.boundary s'.length)
        ((s.boundary s.length).map fun D => D.comap c.terminal_tower_map) := by
  subst hm
  have := exists_chain_preimage
  exact ReindexedSchemeTowerMap.flat_pullback_ideal_property s s' c hI hE hN hN'

private theorem gap_basis_induction (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (n : ℕ) (A B : scheme_parameter_type.{u}) (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (h_le_52 : T'.dim ≤ n)
    (h_loc_2456 : T'.mult = T.mult) (h_loc_13933 : T'.ideal = T.ideal.comap g)
    (h_loc_8609 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (hcont : admissible_ideal_tower T s) :
    (admissible_ideal_tower T' s' ∧ Nonempty (ReindexedSchemeTowerMap g
        (ideal_sheaf_tower_of_spec hinv T' (dimension_induction_specialization T' A) s').boundary_tower_of_maximal.toBlowupSequence_1
        (ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A) s).boundary_tower_of_maximal.toBlowupSequence_1)) ∨
      Nonempty (ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1
        (ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A) s).boundary_tower_of_maximal.toBlowupSequence_1) := by
  classical
  obtain ⟨h_arg_14246, h_arg_13134⟩ :=
    ideal_tower_base_change_2 s s' h_loc_2456 c hbc.flat h_loc_13933 h_loc_8609
      (noetherian_tower_stage T hT s) (noetherian_tower_stage T' hT' s')
  have hle : ideal_sheaf_tower_length_1 T' s' ≤ ideal_sheaf_tower_length_1 T s :=
    gap_basis_comparison hG hinv n A T T' g hT hT' hdim h_le_52 h_loc_2456 h_loc_13933 h_loc_8609 hbc
      s s' c h_arg_14246 h_arg_13134
  have hNM : terminal_ideal T' s' = (terminal_ideal T s).comap c.terminal_tower_map :=
    smooth_center_invariant_comparison hG hinv n A T T' g hT hT' hdim h_le_52 h_loc_2456 h_loc_13933
      h_loc_8609 hbc s s' c h_arg_14246 h_arg_13134
  have blo_104 : (tower_end_with_ideal T s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)).theta_value_entry_nonvanishing :=
    normalized_gap_basis_of_admissible_tower hG hT s hcont
  have h_ne_146 : order_at_least_locus ((terminal_ideal T s).comap c.terminal_tower_map) (ideal_sheaf_tower_length_1 T s) = ∅ →
      Nonempty (ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1
        (ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A) s).boundary_tower_of_maximal.toBlowupSequence_1) := by
    intro hempty
    have hL : ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A) s
        = extend_tower_with_ideals hinv T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s) := rfl
    rw [hL]
    exact bounded_gap_basis_compatibility hG hinv n A B hspec T T' g hT hT' hdim h_le_52
      h_loc_2456 h_loc_13933 h_loc_8609 hbc s s' c h_arg_14246 h_arg_13134 (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
      blo_104 hempty
  by_cases hcont' : admissible_ideal_tower T' s'
  · by_cases heq : ideal_sheaf_tower_length_1 T' s' = ideal_sheaf_tower_length_1 T s
    · refine Or.inl ⟨hcont', ?_⟩
      refine tower_extension_compatible hG hinv n A B hspec T T' g hT hT' hdim
        h_le_52 h_loc_2456 h_loc_13933 h_loc_8609 hbc s s' c h_arg_14246 h_arg_13134 hcont hcont' heq ?_
      intro h h'
      refine iff_of_false ?_ ?_
      · exact append_boundary_sequence s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s) _
          (admissible_tower_dim_bound hG hspec hT hdim s hcont)
      · have h_loc_17844 := admissible_tower_dim_bound hG hspec hT' h_le_52 s' hcont'
        rw [hNM, heq] at h_loc_17844
        exact append_boundary_sequence s' ((terminal_ideal T s).comap c.terminal_tower_map) (ideal_sheaf_tower_length_1 T s) _
          h_loc_17844
    · refine Or.inr (h_ne_146 ?_)
      exact gap_basis_transform_comparison hG hinv n A T T' g hT hT'
        hdim h_le_52 h_loc_2456 h_loc_13933 h_loc_8609 hbc s s' c h_arg_14246 h_arg_13134 (lt_of_le_of_ne hle heq)
  · refine Or.inr (h_ne_146 ?_)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact gap_basis_transform_comparison hG hinv n A T T' g hT hT'
        hdim h_le_52 h_loc_2456 h_loc_13933 h_loc_8609 hbc s s' c h_arg_14246 h_arg_13134 hlt
    · have h1 : T'.mult ≤ ideal_sheaf_tower_length_1 T' s' := by
        rw [h_loc_2456, heq]
        exact ((terminal_order_locus_nonempty T s).1 hcont).1
      have h2 : ¬ (order_at_least_locus (terminal_ideal T' s') (ideal_sheaf_tower_length_1 T' s')).Nonempty := fun hx =>
        hcont' ((terminal_order_locus_nonempty T' s').2 ⟨h1, hx⟩)
      have h3 := Set.not_nonempty_iff_eq_empty.mp h2
      rw [hNM, heq] at h3
      exact h3

theorem gap_basis_specialization (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (n : ℕ) (A B : scheme_parameter_type.{u}) (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (h_le_52 : T'.dim ≤ n)
    (h_loc_2456 : T'.mult = T.mult) (h_loc_13933 : T'.ideal = T.ideal.comap g)
    (h_loc_8609 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec) (f : ℕ) :
    ∃ (f' : ℕ) (c : ReindexedSchemeTowerMap g
        (ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) f').boundary_tower_of_maximal.toBlowupSequence_1
        (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f).boundary_tower_of_maximal.toBlowupSequence_1),
      (ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) f').ideal
          (ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) f').length =
        ((ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f).ideal
          (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f).length).comap c.terminal_tower_map ∧
      SchemeOverField.boundary_list_relation
        ((ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) f').boundary
          (ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) f').length)
        (((ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f).boundary
          (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f).length).map fun D => D.comap c.terminal_tower_map) := by
  classical
  have key : ∀ j : ℕ, ∃ f' : ℕ, Nonempty (ReindexedSchemeTowerMap g
      (ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) f').boundary_tower_of_maximal.toBlowupSequence_1
      (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) j).boundary_tower_of_maximal.toBlowupSequence_1) := by
    intro j
    induction j with
    | zero =>
        exact ⟨0, reindexed_map_of_length_zero g hbc.flat _ _
          (initial_boundary_tower_length hinv T (dimension_induction_specialization T A))
          (initial_boundary_tower_length hinv T' (dimension_induction_specialization T' A))⟩
    | succ j ih =>
        obtain ⟨f', hc⟩ := ih
        obtain ⟨c⟩ := hc
        by_cases hcont : admissible_ideal_tower T (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) j)
        · rcases gap_basis_induction hG hinv n A B hspec T T' g hT hT' hdim h_le_52 h_loc_2456
            h_loc_13933 h_loc_8609 hbc (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) j)
            (ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) f') c hcont with ⟨hcont', hcmp⟩ | hcmp
          · refine ⟨f' + 1, ?_⟩
            rw [ideal_tower_succ hinv T (dimension_induction_specialization T A) j hcont,
              ideal_tower_succ hinv T' (dimension_induction_specialization T' A) f' hcont']
            exact hcmp
          · refine ⟨f', ?_⟩
            rw [ideal_tower_succ hinv T (dimension_induction_specialization T A) j hcont]
            exact hcmp
        · refine ⟨f', ?_⟩
          rw [tower_succ_eq_of_not_admissible hinv T (dimension_induction_specialization T A) j hcont]
          exact ⟨c⟩
  obtain ⟨f', hc⟩ := key f
  obtain ⟨c⟩ := hc
  refine ⟨f', c, ?_⟩
  exact ideal_tower_base_change_2 (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f)
    (ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) f') h_loc_2456 c hbc.flat h_loc_13933 h_loc_8609
    (noetherian_tower_stage T hT (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f))
    (noetherian_tower_stage T' hT' (ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) f'))

private theorem normalized_boundary_pullback_compatibility (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (exists_chain_preimage : AlgebraicGeometry.Flat g)
    (h_loc_2456 : T'.mult = T.mult) (h_loc_13933 : T'.ideal = T.ideal.comap g)
    (h_loc_8609 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1) :
    s'.ideal s'.length = (s.ideal s.length).comap c.terminal_tower_map ∧
      SchemeOverField.boundary_list_relation (s'.boundary s'.length)
        ((s.boundary s.length).map fun D => D.comap c.terminal_tower_map) := by
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    have h := IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hT s.boundary_tower_of_maximal i
      (by rw [IdealSheafTowerWithProjections.induced_tower_length]; exact hi)
    rwa [IdealSheafTowerWithProjections.boundary_tower_obj_eq] at h
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    have h := IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hT' s'.boundary_tower_of_maximal j
      (by rw [IdealSheafTowerWithProjections.induced_tower_length]; exact hj)
    rwa [IdealSheafTowerWithProjections.boundary_tower_obj_eq] at h
  exact ideal_tower_base_change_2 s s' h_loc_2456 c exists_chain_preimage h_loc_13933 h_loc_8609 hN hN'

private theorem terminal_ideal_smooth_center (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u})
    (hT : T.theta_value_entry_nonvanishing) (A : scheme_parameter_type.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hcont : ideal_tower_condition T s) (K : (s.obj s.length).IdealSheafData) (ν : ℕ)
    (hK : terminal_ideal_sheaf T s = K) (hν : T.mult * ideal_tower_length T s = ν)
    (h : (tower_end_with_ideal T s K ν).dim ≤ T.dim) :
    ¬ (extend_ideal_tower_1 s K ν (dimension_induction_specialization T A (tower_end_with_ideal T s K ν) h) = none) := by
  subst hK
  subst hν
  exact append_boundary_sequence s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)
    (dimension_induction_specialization T A (tower_end_with_ideal T s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)) h)
    (terminal_specialization_condition hG hT A s hcont)

private theorem gap_basis_dimension_step (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (n : ℕ) (A B : scheme_parameter_type.{u}) (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (h_le_52 : T'.dim ≤ n)
    (h_loc_2456 : T'.mult = T.mult) (h_loc_13933 : T'.ideal = T.ideal.comap g)
    (h_loc_8609 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec) :
    Nonempty (ReindexedSchemeTowerMap g
      (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)).boundary_tower_of_maximal.toBlowupSequence_1
      (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)).boundary_tower_of_maximal.toBlowupSequence_1) := by
  obtain ⟨f₁, c, hI, hB⟩ := gap_basis_specialization hG hinv n A B hspec T T' g hT
    hT' hdim h_le_52 h_loc_2456 h_loc_13933 h_loc_8609 hbc (ideal_sheaf_order (boundary_adjusted_ideal T.boundary T.ideal) + 1)
  have hei_109 : ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A)
      (ideal_sheaf_order (boundary_adjusted_ideal T.boundary T.ideal) + 1) = ideal_tower_of_specialization hinv T (dimension_induction_specialization T A) :=
    (ideal_tower_order_bound hinv T (dimension_induction_specialization T A)).symm
  have h_loc_7632 : ¬ admissible_ideal_tower T (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A)
      (ideal_sheaf_order (boundary_adjusted_ideal T.boundary T.ideal) + 1)) := by
    rw [hei_109]
    exact admissible_tower_of_dimension_induction hG hinv hspec hT hdim
  have h_loc_12158 : ¬ admissible_ideal_tower T' (ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) f₁) := by
    intro hc
    exact h_loc_7632 (smooth_center_base_change hG hinv n A T T' g hT hT' hdim h_le_52 h_loc_2456 h_loc_13933
      h_loc_8609 hbc
      (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_sheaf_order (boundary_adjusted_ideal T.boundary T.ideal) + 1))
      (ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) f₁) c hI hB hc)
  have h1 : ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A)
      (max f₁ (ideal_sheaf_order (boundary_adjusted_ideal T'.boundary T'.ideal) + 1))
      = ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) f₁ :=
    ideal_tower_eventually_constant hinv T' (dimension_induction_specialization T' A) f₁ h_loc_12158
      (max f₁ (ideal_sheaf_order (boundary_adjusted_ideal T'.boundary T'.ideal) + 1)) (le_max_left _ _)
  have h2 : ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A)
      (max f₁ (ideal_sheaf_order (boundary_adjusted_ideal T'.boundary T'.ideal) + 1))
      = ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A) :=
    adjusted_order_bound hG hinv hspec hT' h_le_52
      (max f₁ (ideal_sheaf_order (boundary_adjusted_ideal T'.boundary T'.ideal) + 1)) (le_max_right _ _)
  have height_linear_forms_le : ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) f₁ = ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A) :=
    h1.symm.trans h2
  refine ⟨?_⟩
  rw [← height_linear_forms_le, ← hei_109]
  exact c

theorem normalized_gap_reduction_1 (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (n : ℕ) (A B : scheme_parameter_type.{u}) (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (h_le_52 : T'.dim ≤ n)
    (h_loc_2456 : T'.mult = T.mult) (h_loc_13933 : T'.ideal = T.ideal.comap g)
    (h_loc_8609 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec) (f : ℕ) :
    ∃ (f' : ℕ) (c : ReindexedSchemeTowerMap g
        (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A))
          f').boundary_tower_of_maximal.toBlowupSequence_1
        (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A))
          f).boundary_tower_of_maximal.toBlowupSequence_1),
      (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f').ideal
          (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f').length =
        ((iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) f).ideal
          (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) f).length).comap
            c.terminal_tower_map ∧
      SchemeOverField.boundary_list_relation
        ((iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f').boundary
          (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f').length)
        (((iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) f).boundary
          (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) f).length).map
            fun D => D.comap c.terminal_tower_map) := by
  have exists_chain_preimage : AlgebraicGeometry.Flat g := hbc.flat
  have key : ∀ m : ℕ, ∃ f' : ℕ, Nonempty (ReindexedSchemeTowerMap g
      (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A))
        f').boundary_tower_of_maximal.toBlowupSequence_1
      (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A))
        m).boundary_tower_of_maximal.toBlowupSequence_1) := by
    intro m
    induction m with
    | zero =>
        exact ⟨0, gap_basis_dimension_step hG hinv n A B hspec T T' g hT hT' hdim h_le_52 h_loc_2456
          h_loc_13933 h_loc_8609 hbc⟩
    | succ m ih =>
        obtain ⟨f₁, hc⟩ := ih
        obtain ⟨c⟩ := hc
        by_cases hcont : ideal_tower_condition T
            (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m)
        · obtain ⟨hI, hB⟩ := normalized_boundary_pullback_compatibility T T' g hT hT' exists_chain_preimage h_loc_2456 h_loc_13933 h_loc_8609
            (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m)
            (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f₁) c
          have h_loc_8009 := iterate_resolution_succ hinv T (dimension_induction_specialization T A)
            (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m hcont
          have hle := gap_basis_boundary_comparison hG hinv n A T T' g hT hT' hdim h_le_52 h_loc_2456
            h_loc_13933 h_loc_8609 hbc
            (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m)
            (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f₁) c hI hB
          rcases hle.lt_or_eq with hlt | heq
          · have blo_104 := terminal_stage_normalized hG hT
              (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m) hcont
            have hempty := smooth_tower_extension hG hinv n A
              T T' g hT hT' hdim h_le_52 h_loc_2456 h_loc_13933 h_loc_8609 hbc
              (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m)
              (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f₁) c hI hB
              hlt
            refine ⟨f₁, ?_⟩
            rw [h_loc_8009]
            exact bounded_gap_basis_compatibility hG hinv n A B hspec T T' g hT hT'
              hdim h_le_52 h_loc_2456 h_loc_13933 h_loc_8609 hbc
              (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m)
              (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f₁) c hI hB
              (terminal_ideal_sheaf T
                (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m))
              (T.mult * ideal_tower_length T
                (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m)) blo_104 hempty
          · have h_loc_1567 : (1 : ℕ) ≤ ideal_tower_length T
                (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m) := hcont
            have hcont' : ideal_tower_condition T'
                (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f₁) := by
              show (1 : ℕ) ≤ ideal_tower_length T'
                (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f₁)
              exact le_trans h_loc_1567 heq.ge
            have h_loc_7666 := gap_basis_order_comparison hG hinv n A T T' g hT hT' hdim
              h_le_52 h_loc_2456 h_loc_13933 h_loc_8609 hbc
              (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m)
              (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f₁) c hI hB
              heq
            have h_loc_11663 : T'.mult * ideal_tower_length T'
                (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f₁)
                = T.mult * ideal_tower_length T
                  (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m) := by
              rw [h_loc_2456, heq]
            refine ⟨f₁ + 1, ?_⟩
            rw [h_loc_8009, iterate_resolution_succ hinv T' (dimension_induction_specialization T' A)
              (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f₁ hcont']
            refine tower_extension_base_change hG hinv n A B hspec T T' g hT hT'
              hdim h_le_52 h_loc_2456 h_loc_13933 h_loc_8609 hbc
              (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m)
              (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f₁) c hI hB
              hcont hcont' heq ?_
            intro h h'
            refine iff_of_false ?_ ?_
            · exact terminal_ideal_smooth_center hG T hT A
                (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m) hcont
                (terminal_ideal_sheaf T
                  (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m))
                (T.mult * ideal_tower_length T
                  (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m))
                rfl rfl h
            · exact terminal_ideal_smooth_center hG T' hT' A
                (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f₁) hcont'
                ((terminal_ideal_sheaf T
                  (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m)).comap
                    c.terminal_tower_map)
                (T.mult * ideal_tower_length T
                  (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m))
                h_loc_7666 h_loc_11663 h'
        · refine ⟨f₁, ?_⟩
          rw [iterate_tower_succ_eq hinv T (dimension_induction_specialization T A)
            (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m hcont]
          exact ⟨c⟩
  obtain ⟨f', hn⟩ := key f
  obtain ⟨c⟩ := hn
  exact ⟨f', c, normalized_boundary_pullback_compatibility T T' g hT hT' exists_chain_preimage h_loc_2456 h_loc_13933 h_loc_8609
    (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) f)
    (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f') c⟩

private theorem terminal_transform_structure_map (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing) (σ : T.UltrafilterSpecialization)
    (j : ℕ) (hj : j ≤ σ.toBlowupSequence_1.length) (z : ↥(σ.toBlowupSequence_1.extend_by_product j))
    (hz : z ∈ order_at_least_locus (σ.ideal j) T.mult) :
    (σ.toBlowupSequence_1.structure_morphism_to_spec j).base z ∈ order_at_least_locus T.ideal T.mult := by
  have com_102 : ∀ l ≤ σ.toBlowupSequence_1.length, (T.hom_congruence_of_trace_nondegenerate σ l).theta_value_entry_nonvanishing := by
    intro l hl
    exact hG.scheme_data_4.normalized_gap_basis_spec T hT σ l hl
  have hsub := IdealBoundarySequence.order_locus_stage_subset
    (boundary_condition_of_intersection_bounds hG.scheme_data_4)
    T σ com_102 T.mult le_rfl 0 j (Nat.zero_le j) hj
  have h0 : (σ.toBlowupSequence_1.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le j)).base z ∈ order_at_least_locus (σ.ideal 0) T.mult := hsub hz
  rw [σ.eq_zero_of_pderiv_closed, hinv.order_at_least_locus_comap_smooth σ.toBlowupSequence_1.isoZero T.ideal T.mult] at h0
  have hcomp : (σ.toBlowupSequence_1.structure_morphism_to_spec j).base z
      = (σ.toBlowupSequence_1.isoZero.hom).base ((σ.toBlowupSequence_1.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le j)).base z) := by
    rw [BlowupSequence_1.structure_morphism_eq_descend]
    simp
  rw [hcomp]
  exact h0

private theorem center_support_condition {X Y : Scheme.{u}} (g : Y ⟶ X)
    (exists_chain_preimage : AlgebraicGeometry.Flat g) (h_loc_14320 : BlowupSequence_1 X) (sU : BlowupSequence_1 Y)
    (hU : sU.length = 0)
    (h_loc_24891 : ∀ i : ℕ, i < h_loc_14320.length → ∀ z : ↥(h_loc_14320.extend_by_product i), z ∈ (h_loc_14320.center i).support →
      ∀ y : ↥Y, g.base y ≠ (h_loc_14320.structure_morphism_to_spec i).base z) :
    Nonempty (ReindexedSchemeTowerMap g sU h_loc_14320) := by
  have := exists_chain_preimage
  refine ⟨ReindexedSchemeTowerMap.polynomial_system (ReindexedSchemeTowerMap.tower_map_avoiding_centers g (SchemeTowerOver.to_scheme_tower h_loc_14320) ?_
    (SchemeTowerOver.to_scheme_tower sU) ?_)⟩
  · intro i hi z hz y
    rw [SchemeTowerOver.to_scheme_tower_length h_loc_14320] at hi
    have h_loc_10773 : (SchemeTowerOver.to_scheme_tower h_loc_14320).proj i = h_loc_14320.structure_morphism_to_spec i :=
      (SchemeTowerOver.structure_morphism_eq_proj (SchemeTowerOver.to_scheme_tower h_loc_14320) i).symm.trans
        (SchemeTowerOver.to_tower_structure_morphism h_loc_14320 i)
    rw [h_loc_10773]
    exact h_loc_24891 i hi z hz y
  · exact (SchemeTowerOver.to_scheme_tower_length sU).trans hU

private theorem reindexed_map_of_eq {T T' : SchemeOverField.{u}} (g : T'.scheme ⟶ T.scheme)
    (S₁ S₂ : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (R₁ R₂ : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hS : S₁ = S₂) (hR : R₁ = R₂)
    (hex : ∃ c : ReindexedSchemeTowerMap g S₁.boundary_tower_of_maximal.toBlowupSequence_1 R₁.boundary_tower_of_maximal.toBlowupSequence_1,
      S₁.ideal S₁.length = (R₁.ideal R₁.length).comap c.terminal_tower_map ∧
      SchemeOverField.boundary_list_relation (S₁.boundary S₁.length)
        ((R₁.boundary R₁.length).map fun D => D.comap c.terminal_tower_map)) :
    ∃ c : ReindexedSchemeTowerMap g S₂.boundary_tower_of_maximal.toBlowupSequence_1 R₂.boundary_tower_of_maximal.toBlowupSequence_1,
      S₂.ideal S₂.length = (R₂.ideal R₂.length).comap c.terminal_tower_map ∧
      SchemeOverField.boundary_list_relation (S₂.boundary S₂.length)
        ((R₂.boundary R₂.length).map fun D => D.comap c.terminal_tower_map) := by
  subst hS
  subst hR
  exact hex

private theorem terminal_boundary_gap_basis (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν)
    (h : BlowupSequence.IsBoundaryCompatibleGapBasis (tower_end_with_ideal T s J μ)) :
    BlowupSequence.IsBoundaryCompatibleGapBasis (tower_end_with_ideal T s K ν) := by
  subst hJK
  subst hμν
  exact h

private theorem terminal_boundary_base_change (hinv : IdealSheafLocusInvariance.{u})
    (T T' : SchemeOverField.{u})
    (S : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (S' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (f : S'.obj S'.length ⟶ S.obj S.length)
    (J : (S.obj S.length).IdealSheafData) (μ : ℕ)
    (K₁ K₂ : (S'.obj S'.length).IdealSheafData) (ν₁ ν₂ : ℕ)
    (hK : K₁ = K₂) (hν : ν₁ = ν₂)
    (h : compatible_blowup_sequences f (invariant_ideal_sheaf_locus hinv (tower_end_with_ideal T' S' K₁ ν₁)).toBlowupSequence_1
      (invariant_ideal_sheaf_locus hinv (tower_end_with_ideal T S J μ)).toBlowupSequence_1) :
    compatible_blowup_sequences f (invariant_ideal_sheaf_locus hinv (tower_end_with_ideal T' S' K₂ ν₂)).toBlowupSequence_1
      (invariant_ideal_sheaf_locus hinv (tower_end_with_ideal T S J μ)).toBlowupSequence_1 := by
  subst hK
  subst hν
  exact h

private theorem ideal_tower_specialization (hinv : IdealSheafLocusInvariance.{u})
    (exists_homogeneous_specialization : BoundaryIntersectionBounds.{u})
    (n : ℕ) (A : scheme_parameter_type.{u}) (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec)
    (S : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (S' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g S'.boundary_tower_of_maximal.toBlowupSequence_1 S.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_loc_2456 : T'.mult = T.mult)
    (h_arg_3551 : S'.ideal S'.length = (S.ideal S.length).comap c.terminal_tower_map)
    (h_loc_8551 : SchemeOverField.boundary_list_relation (S'.boundary S'.length)
      ((S.boundary S.length).map fun D => D.comap c.terminal_tower_map))
    (h_loc_4361 : BlowupSequence.IsBoundaryCompatibleGapBasis (tower_end_with_ideal T S (S.ideal S.length) T.mult))
    (h_loc_9828 : BlowupSequence.IsBoundaryCompatibleGapBasis
      (tower_end_with_ideal T' S' (S'.ideal S'.length) T'.mult)) :
    compatible_blowup_sequences c.terminal_tower_map
      (invariant_ideal_sheaf_locus hinv (tower_end_with_ideal T' S' (S'.ideal S'.length) T'.mult)).toBlowupSequence_1
      (invariant_ideal_sheaf_locus hinv (tower_end_with_ideal T S (S.ideal S.length) T.mult)).toBlowupSequence_1 := by
  have h_loc_13833 := BoundaryIntersectionBounds.terminal_complexity_le_dim exists_homogeneous_specialization T hT S
  have h_loc_8428 := BoundaryIntersectionBounds.terminal_scheme_data_condition exists_homogeneous_specialization T hT S
  have h_loc_19487 : BlowupSequence.IsBoundaryCompatibleGapBasis
      (tower_end_with_ideal T' S' ((S.ideal S.length).comap c.terminal_tower_map) T.mult) :=
    terminal_boundary_gap_basis T' S' (S'.ideal S'.length)
      ((S.ideal S.length).comap c.terminal_tower_map) T'.mult T.mult h_arg_3551 h_loc_2456 h_loc_9828
  have h_loc_3471 := hbc.parameter_ideal_condition (ReindexedSchemeTowerMap.reindexed_boundary_comparison g S S' c h_loc_13833 h_loc_8428) h_loc_4361
    (S'.boundary S'.length) h_loc_8551.symm h_loc_19487
  exact terminal_boundary_base_change hinv T T' S S' c.terminal_tower_map (S.ideal S.length)
    T.mult ((S.ideal S.length).comap c.terminal_tower_map) (S'.ideal S'.length) T.mult T'.mult h_arg_3551.symm
    h_loc_2456.symm h_loc_3471

private theorem gap_basis_compatibility_1 (hG : SmoothCenterHypotheses_1.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (n : ℕ)
    (A B : scheme_parameter_type.{u}) (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (h_le_52 : T'.dim ≤ n)
    (h_loc_2456 : T'.mult = T.mult) (h_loc_13933 : T'.ideal = T.ideal.comap g)
    (h_loc_8609 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec) :
    compatible_blowup_sequences g (specialization_of_locus_invariance hinv T' (dimension_induction_specialization T' A)).toBlowupSequence_1
      (specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).toBlowupSequence_1 := by
  classical
  by_cases hemp : order_at_least_locus T'.ideal T'.mult = ∅
  · have hU : (specialization_of_locus_invariance hinv T' (dimension_induction_specialization T' A)).toBlowupSequence_1.length = 0 :=
      specialization_length_zero_of_empty hinv T' A hemp
    have h_loc_24891 : ∀ i : ℕ, i < (specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).toBlowupSequence_1.length →
        ∀ z : ↥((specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).toBlowupSequence_1.extend_by_product i),
          z ∈ ((specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).toBlowupSequence_1.center i).support →
          ∀ y : ↥T'.scheme,
            g.base y ≠ ((specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).toBlowupSequence_1.structure_morphism_to_spec i).base z := by
      intro i hi z hz y hcon
      have hz' : z ∈ order_at_least_locus ((specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).ideal i) T.mult :=
        (specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).invariant_boundary_lt_eq i hi hz
      have hlo_102 := terminal_transform_structure_map hG hinv T hT (specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)) i
        (le_of_lt hi) z hz'
      rw [← hcon] at hlo_102
      have h_loc_14567 := flat_rule_ideal hinv A n T hT g T'.base T'.structure_morphism_to_spec hbc T.ideal y
      have hmem : y ∈ order_at_least_locus T'.ideal T'.mult := by
        rw [mem_order_at_least_locus, h_loc_13933, h_loc_2456, h_loc_14567]
        exact (mem_order_at_least_locus T.ideal T.mult (g.base y)).1 hlo_102
      rw [hemp] at hmem
      simp only [Set.mem_empty_iff_false] at hmem
    obtain ⟨cc⟩ := center_support_condition g hbc.flat
      (specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).toBlowupSequence_1
      (specialization_of_locus_invariance hinv T' (dimension_induction_specialization T' A)).toBlowupSequence_1 hU h_loc_24891
    exact cc.compatible_blowups_of_reindexed_map
  · have h_loc_2101 : (order_at_least_locus T'.ideal T'.mult).Nonempty := Set.nonempty_iff_ne_empty.2 hemp
    have h_ne_zero_192 : (order_at_least_locus T.ideal T.mult).Nonempty := by
      rcases Set.eq_empty_or_nonempty (order_at_least_locus T.ideal T.mult) with h | h
      · exfalso
        apply hemp
        rw [h_loc_13933, h_loc_2456]
        exact flat_scheme_rule_transfer hinv A n T hT g T'.base T'.structure_morphism_to_spec hbc h
      · exact h
    obtain ⟨f', hc⟩ := normalized_gap_reduction_1 hG hinv n A B hspec T T' g hT hT'
      hdim h_le_52 h_loc_2456 h_loc_13933 h_loc_8609 hbc (ideal_tower_length T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) + 1)
    have h_loc_6079 : ¬ ideal_tower_condition T
        (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A))
          (ideal_tower_length T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) + 1)) := by
      rw [← specialization_tower_order_bound hinv T (dimension_induction_specialization T A)]
      exact specialization_tower_condition hG hinv hspec hT hdim
    have h_loc_224 : ¬ ideal_tower_condition T'
        (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f') := by
      obtain ⟨c0, h1, h2⟩ := hc
      intro hcont
      exact h_loc_6079 (smooth_center_compatibility hG hinv n A T T' g hT hT' hdim h_le_52 h_loc_2456
        h_loc_13933 h_loc_8609 hbc _ _ c0 h1 h2 hcont)
    have h_loc_8931 : ¬ ideal_tower_condition T'
        (iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A))
          (ideal_tower_length T' (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) + 1)) := by
      rw [← specialization_tower_order_bound hinv T' (dimension_induction_specialization T' A)]
      exact specialization_tower_condition hG hinv hspec hT' h_le_52
    have h_loc_17872 : iterate_ideal_sheaf_tower_1 hinv T' (dimension_induction_specialization T' A) (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f'
        = tower_of_specialization hinv T' (dimension_induction_specialization T' A) := by
      rw [specialization_tower_order_bound hinv T' (dimension_induction_specialization T' A)]
      rcases le_total f' (ideal_tower_length T' (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) + 1) with h | h
      · exact (iterate_tower_stabilizes hinv T' (dimension_induction_specialization T' A)
          (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) f' h_loc_224 _ h).symm
      · exact iterate_tower_stabilizes hinv T' (dimension_induction_specialization T' A)
          (ideal_tower_of_specialization hinv T' (dimension_induction_specialization T' A)) _ h_loc_8931 f' h
    obtain ⟨c, h_arg_3551, h_loc_8551⟩ := reindexed_map_of_eq g _ _ _ _ h_loc_17872
      (specialization_tower_order_bound hinv T (dimension_induction_specialization T A)).symm hc
    have h_loc_4361 : BlowupSequence.IsBoundaryCompatibleGapBasis
        (tower_end_with_ideal T (tower_of_specialization hinv T (dimension_induction_specialization T A))
          ((tower_of_specialization hinv T (dimension_induction_specialization T A)).ideal (tower_of_specialization hinv T (dimension_induction_specialization T A)).length) T.mult) :=
      specialization_tower_end hG hinv hspec hT hdim
    have h_loc_9828 : BlowupSequence.IsBoundaryCompatibleGapBasis
        (tower_end_with_ideal T' (tower_of_specialization hinv T' (dimension_induction_specialization T' A))
          ((tower_of_specialization hinv T' (dimension_induction_specialization T' A)).ideal
            (tower_of_specialization hinv T' (dimension_induction_specialization T' A)).length) T'.mult) :=
      specialization_tower_end hG hinv hspec hT' h_le_52
    have hIP := ideal_tower_specialization hinv hG.scheme_data_4 n A
      T T' g hT hbc (tower_of_specialization hinv T (dimension_induction_specialization T A)) (tower_of_specialization hinv T' (dimension_induction_specialization T' A)) c h_loc_2456
      h_arg_3551 h_loc_8551 h_loc_4361 h_loc_9828
    obtain ⟨cc⟩ := hIP.nonempty_reindexed_tower_map
    rw [locus_invariance_tower_eq hinv T (dimension_induction_specialization T A) h_ne_zero_192, locus_invariance_tower_eq hinv T' (dimension_induction_specialization T' A) h_loc_2101,
      reindexed_tower_maps_compatible hinv T A, reindexed_tower_maps_compatible hinv T' A]
    exact base_change_ideal_compatibility g (tower_of_specialization hinv T (dimension_induction_specialization T A)) (terminal_specialization_tower hinv T A)
      (tower_of_specialization hinv T' (dimension_induction_specialization T' A)) (terminal_specialization_tower hinv T' A) hinv c
      (ReindexedSchemeTowerMap.toData_1 cc)

theorem base_field_change_condition (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u}) (n : ℕ)
    (A B : scheme_parameter_type.{u}) (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n)
    {Y : Scheme.{u}} (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation E' (T.boundary.map fun D => D.comap g))
    (hT' : (SchemeOverField.mk k' Y q (T.ideal.comap g) T.mult E').theta_value_entry_nonvanishing)
    (h_le_52 : (SchemeOverField.mk k' Y q (T.ideal.comap g) T.mult E').dim ≤ n)
    (hbc : FlatSchemeRule hinv A n T g k' q) :
    compatible_blowup_sequences g
      (specialization_of_locus_invariance hinv (SchemeOverField.mk k' Y q (T.ideal.comap g) T.mult E')
        (dimension_induction_specialization (SchemeOverField.mk k' Y q (T.ideal.comap g) T.mult E') A)).toBlowupSequence_1
      (specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).toBlowupSequence_1 :=
  gap_basis_compatibility_1 hG hinv n A B hspec T
    (SchemeOverField.mk k' Y q (T.ideal.comap g) T.mult E') g hT hT' hdim h_le_52 rfl rfl hE hbc

theorem normalized_basis_pullback_bound (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (n : ℕ) (A B : scheme_parameter_type.{u}) (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n)
    {Y : Scheme.{u}} (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation E' (T.boundary.map fun D => D.comap g))
    (hT' : ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E').theta_value_entry_nonvanishing)
    (h_le_52 : ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E').dim ≤ n)
    (hbc : FlatSchemeRule hinv A n T g k' q) :
    compatible_blowup_sequences g
      (specialization_of_locus_invariance hinv ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E')
        (dimension_induction_specialization ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E') A)).toBlowupSequence_1
      (specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).toBlowupSequence_1 := by
  have polynomial_relation_iff : (SchemeOverField.mk k' Y q (T.ideal.comap g) T.mult E').theta_value_entry_nonvanishing := hT'
  have h_le_2497 : (SchemeOverField.mk k' Y q (T.ideal.comap g) T.mult E').dim ≤ n := h_le_52
  exact base_field_change_condition hG hinv n A B hspec T hT hdim k' q g E' hE polynomial_relation_iff h_le_2497 hbc

end SchemeGeometry_7

end
