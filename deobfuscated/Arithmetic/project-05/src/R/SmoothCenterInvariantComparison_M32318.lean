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
import R.BoundaryIdealFactorization_M28420
import R.ExistsRootReflectionMatrix_M99844
import R.TowerDimLe_M81764
import R.TerminalOrderLeTowerLength_M03391
import R.LintegralWeightedMeasureLe_M77298
import R.ExistsPrimeLeOfDerivativeDetNotMem_M16430
import R.TowerOfCentersLength_M04346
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

private def relative_scheme_diagram {T : SchemeOverField.{u}} {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) : RelativeSchemeDiagram T g where
  underlying_scheme_1 := T.scheme
  ambient_scheme := Y
  constant_arity_term := 𝟙 T.scheme
  structure_morphism_to_spec := T.structure_morphism_to_spec
  ideal := T.ideal
  mult := T.mult
  boundary := T.boundary
  left := g
  top := 𝟙 Y
  comp_structure_morphism_1 := Category.id_comp T.structure_morphism_to_spec
  dim_le := le_rfl
  isPullback := (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  valid := hT

theorem flat_rule_ideal (hinv : IdealSheafLocusInvariance.{u}) (F : scheme_parameter_type.{u}) (n : ℕ)
    (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (hbc : FlatSchemeRule hinv F n T g k' q)
    (A : T.scheme.IdealSheafData) (y : ↥Y) :
    ideal_order_at (A.comap g) y = ideal_order_at A (g.base y) :=
  RelativeSchemeDiagram.order_comap_left (relative_scheme_diagram g hT) hT hbc.order A y

theorem flat_scheme_rule_transfer (hinv : IdealSheafLocusInvariance.{u})
    (F : scheme_parameter_type.{u}) (n : ℕ) (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (hbc : FlatSchemeRule hinv F n T g k' q)
    (h : order_at_least_locus T.ideal T.mult = ∅) :
    order_at_least_locus (T.ideal.comap g) T.mult = ∅ := by
  refine Set.eq_empty_of_subset_empty ?_
  intro y hy
  have hy' := (mem_order_at_least_locus (T.ideal.comap g) T.mult y).1 hy
  rw [flat_rule_ideal hinv F n T hT g k' q hbc T.ideal y] at hy'
  have hmem := (mem_order_at_least_locus T.ideal T.mult _).2 hy'
  rw [h] at hmem
  simp only [Set.mem_empty_iff_false] at hmem

private theorem stage_normalized_gap_basis (T : SchemeOverField.{u}) (s : T.UltrafilterSpecialization) (i : ℕ) :
    T.hom_congruence_of_trace_nondegenerate s i =
      SchemeOverField.mk T.base (s.extend_by_product i) (s.structure_morphism_to_spec i ≫ T.structure_morphism_to_spec) (s.ideal i) T.mult
        (s.boundary i) := rfl

theorem BoundaryIntersectionBounds.terminal_complexity_le_dim (exists_homogeneous_specialization : BoundaryIntersectionBounds.{u})
    (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    scheme_complexity (s.obj s.length) ≤ T.dim :=
  exists_homogeneous_specialization.stage_dimension_le T hT s.boundary_tower_of_maximal s.length le_rfl

theorem BoundaryIntersectionBounds.terminal_scheme_data_condition (exists_homogeneous_specialization : BoundaryIntersectionBounds.{u}) (T : SchemeOverField.{u})
    (hT : T.theta_value_entry_nonvanishing) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (SchemeOverField.mk T.base (s.obj s.length) (s.proj s.length ≫ T.structure_morphism_to_spec)
      (s.ideal s.length) T.mult (s.boundary s.length)).theta_value_entry_nonvanishing := by
  have h := exists_homogeneous_specialization.normalized_gap_basis_spec T hT s.boundary_tower_of_maximal s.length le_rfl
  rw [stage_normalized_gap_basis T s.boundary_tower_of_maximal s.length,
    tower_boundary_eq s s.length] at h
  exact h

private theorem normalized_gap_basis_congr {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : X.IdealSheafData} {m₁ m₂ : ℕ}
    {E : List X.IdealSheafData} (hI : I₁ = I₂) (hm : m₁ = m₂)
    (h : (SchemeOverField.mk k X p I₁ m₁ E).theta_value_entry_nonvanishing) : (SchemeOverField.mk k X p I₂ m₂ E).theta_value_entry_nonvanishing := by
  subst hI
  subst hm
  exact h

def ReindexedSchemeTowerMap.reindexed_boundary_comparison {T T' : SchemeOverField.{u}} (g : T'.scheme ⟶ T.scheme)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (hdim : scheme_complexity (s.obj s.length) ≤ T.dim)
    (com_102 : (SchemeOverField.mk T.base (s.obj s.length) (s.proj s.length ≫ T.structure_morphism_to_spec)
      (s.ideal s.length) T.mult (s.boundary s.length)).theta_value_entry_nonvanishing) :
    RelativeSchemeDiagram T g where
  underlying_scheme_1 := s.obj s.length
  ambient_scheme := s'.obj s'.length
  constant_arity_term := s.proj s.length
  structure_morphism_to_spec := s.proj s.length ≫ T.structure_morphism_to_spec
  ideal := s.ideal s.length
  mult := T.mult
  boundary := s.boundary s.length
  left := c.terminal_tower_map
  top := s'.proj s'.length
  comp_structure_morphism_1 := rfl
  dim_le := hdim
  isPullback := by
    have h := c.terminal_square_is_pullback
    rwa [tower_boundary_eq, tower_boundary_eq] at h
  valid := com_102

theorem smooth_center_invariant_comparison (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (n : ℕ) (A : scheme_parameter_type.{u}) (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (h_arg_1931 : T.dim ≤ n) (h_arg_5851 : T'.dim ≤ n)
    (h_loc_2456 : T'.mult = T.mult) (h_arg_1174 : T'.ideal = T.ideal.comap g)
    (h_arg_2571 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_arg_14246 : s'.ideal s'.length = (s.ideal s.length).comap c.terminal_tower_map)
    (h_arg_13134 : SchemeOverField.boundary_list_relation (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.terminal_tower_map)) :
    terminal_ideal T' s' = (terminal_ideal T s).comap c.terminal_tower_map := by
  have exists_homogeneous_specialization := hG.scheme_data_4
  have h_loc_13833 := BoundaryIntersectionBounds.terminal_complexity_le_dim exists_homogeneous_specialization T hT s
  have h_loc_8428 := BoundaryIntersectionBounds.terminal_scheme_data_condition exists_homogeneous_specialization T hT s
  have h_loc_262 := BoundaryIntersectionBounds.terminal_scheme_data_condition exists_homogeneous_specialization T' hT' s'
  have h_loc_20773 := normalized_gap_basis_congr h_arg_14246 h_loc_2456 h_loc_262
  have h_loc_3471 := hbc.scheme_ideal_condition_4 (ReindexedSchemeTowerMap.reindexed_boundary_comparison g s s' c h_loc_13833 h_loc_8428)
    (s'.boundary s'.length) h_arg_13134.symm h_loc_20773
  have h0 : terminal_ideal T' s' = boundary_adjusted_ideal (s'.boundary s'.length) (s'.ideal s'.length) :=
    rfl
  have h1 : terminal_ideal T s = boundary_adjusted_ideal (s.boundary s.length) (s.ideal s.length) := rfl
  rw [h0, h1, h_arg_14246]
  exact h_loc_3471

theorem gap_basis_comparison (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (n : ℕ) (A : scheme_parameter_type.{u}) (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (h_le_52 : T'.dim ≤ n)
    (h_loc_2456 : T'.mult = T.mult) (h_loc_13933 : T'.ideal = T.ideal.comap g)
    (h_loc_8609 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_arg_14246 : s'.ideal s'.length = (s.ideal s.length).comap c.terminal_tower_map)
    (h_arg_13134 : SchemeOverField.boundary_list_relation (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.terminal_tower_map)) :
    ideal_sheaf_tower_length_1 T' s' ≤ ideal_sheaf_tower_length_1 T s := by
  have key : terminal_ideal T' s' = (terminal_ideal T s).comap c.terminal_tower_map :=
    smooth_center_invariant_comparison hG hinv n A T T' g hT hT' hdim h_le_52 h_loc_2456 h_loc_13933
      h_loc_8609 hbc s s' c h_arg_14246 h_arg_13134
  have hvalid : (SchemeOverField.mk T.base (s.obj s.length) (s.boundary_tower_of_maximal.boundary_structure_morphism s.length)
      (s.ideal s.length) T.mult (s.boundary s.length)).theta_value_entry_nonvanishing :=
    hG.scheme_data_4.normalized_gap_basis_spec T hT s.boundary_tower_of_maximal s.length le_rfl
  have h_loc_11950 : ∀ (J : (s.obj s.length).IdealSheafData) (y : ↥(s'.obj s'.length)),
      ideal_order_at (J.comap c.terminal_tower_map) y = ideal_order_at J (c.terminal_tower_map.base y) :=
    hbc.order (s.obj s.length) (s.boundary_tower_of_maximal.toBlowupSequence_1.structure_morphism_to_spec s.length)
      (s.boundary_tower_of_maximal.boundary_structure_morphism s.length) (s.ideal s.length) (s.boundary s.length) hvalid
      (IdealBoundarySequence.boundary_structure_map_eq s.boundary_tower_of_maximal s.length).symm
      (s'.obj s'.length) c.terminal_tower_map (s'.boundary_tower_of_maximal.toBlowupSequence_1.structure_morphism_to_spec s'.length)
      c.terminal_square_is_pullback
  have h_loc_3471 : ∀ y : ↥(s'.obj s'.length),
      ideal_order_at (terminal_ideal T' s') y ≤ (ideal_sheaf_tower_length_1 T s : ℕ∞) := by
    intro y
    have h1 : ideal_order_at (terminal_ideal T' s') y
        = ideal_order_at (terminal_ideal T s) (c.terminal_tower_map.base y) :=
      (congrArg (fun I : (s'.obj s'.length).IdealSheafData => ideal_order_at I y) key).trans
        (h_loc_11950 (terminal_ideal T s) y)
    exact le_of_eq_of_le h1
      (smooth_center_tower_local_property hG hT s (c.terminal_tower_map.base y))
  show sSup {m : ℕ | ∃ x : ↥(s'.obj s'.length), (m : ℕ∞) ≤ ideal_order_at (terminal_ideal T' s') x}
      ≤ ideal_sheaf_tower_length_1 T s
  refine csSup_le' ?_
  intro m hm
  obtain ⟨y, hy⟩ := hm
  have hcast : (m : ℕ∞) ≤ (ideal_sheaf_tower_length_1 T s : ℕ∞) := hy.trans (h_loc_3471 y)
  exact_mod_cast hcast

private theorem ideal_order_on_set_le {X : Scheme.{u}} (N : X.IdealSheafData) (S : Set ↥X)
    (K : ℕ) (h : ∀ m : ℕ, ∀ x ∈ S, (m : ℕ∞) ≤ ideal_order_at N x → m ≤ K) :
    ideal_order_on_set N S ≤ K := by
  unfold ideal_order_on_set
  refine csSup_le' ?_
  intro m hmem
  obtain ⟨x, hx, h_le_8669⟩ := hmem
  exact h m x hx h_le_8669

theorem gap_basis_boundary_comparison (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (n : ℕ) (A : scheme_parameter_type.{u}) (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (h_le_52 : T'.dim ≤ n)
    (h_loc_2456 : T'.mult = T.mult) (h_loc_13933 : T'.ideal = T.ideal.comap g)
    (h_loc_8609 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_arg_14246 : s'.ideal s'.length = (s.ideal s.length).comap c.terminal_tower_map)
    (h_arg_13134 : SchemeOverField.boundary_list_relation (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.terminal_tower_map)) :
    ideal_tower_length T' s' ≤ ideal_tower_length T s := by
  have exists_homogeneous_specialization := hG.scheme_data_4
  have h_loc_13833 := BoundaryIntersectionBounds.terminal_complexity_le_dim exists_homogeneous_specialization T hT s
  have h_loc_8428 := BoundaryIntersectionBounds.terminal_scheme_data_condition exists_homogeneous_specialization T hT s
  have h_loc_1788 : ∀ (h_arg_10408 : (s.obj s.length).IdealSheafData) (y : ↥(s'.obj s'.length)),
      ideal_order_at (h_arg_10408.comap c.terminal_tower_map) y = ideal_order_at h_arg_10408 (c.terminal_tower_map.base y) :=
    fun h_arg_10408 y =>
      RelativeSchemeDiagram.order_comap_left (ReindexedSchemeTowerMap.reindexed_boundary_comparison g s s' c h_loc_13833 h_loc_8428) hT
        hbc.order h_arg_10408 y
  have hNM : terminal_ideal T' s' = (terminal_ideal T s).comap c.terminal_tower_map :=
    smooth_center_invariant_comparison hG hinv n A T T' g hT hT' hdim h_le_52 h_loc_2456 h_loc_13933
      h_loc_8609 hbc s s' c h_arg_14246 h_arg_13134
  have h_loc_3471 : ideal_tower_length T' s' =
      ideal_order_on_set (terminal_ideal T' s') (order_at_least_locus (s'.ideal s'.length) T'.mult) := rfl
  rw [h_loc_3471]
  refine ideal_order_on_set_le _ _ _ ?_
  intro m x' hx' hm
  have hEq1 : ideal_order_at (s'.ideal s'.length) x' = ideal_order_at (s.ideal s.length) (c.terminal_tower_map.base x') :=
    (congrArg (fun I => ideal_order_at I x') h_arg_14246).trans (h_loc_1788 (s.ideal s.length) x')
  have h_loc_284 : ideal_order_at (terminal_ideal T' s') x'
      = ideal_order_at (terminal_ideal T s) (c.terminal_tower_map.base x') :=
    (congrArg (fun I => ideal_order_at I x') hNM).trans (h_loc_1788 (terminal_ideal T s) x')
  have h1 : ((T'.mult : ℕ) : ℕ∞) ≤ ideal_order_at (s'.ideal s'.length) x' :=
    (mem_order_at_least_locus _ _ _).1 hx'
  have h_loc_7779 : ((T.mult : ℕ) : ℕ∞) = ((T'.mult : ℕ) : ℕ∞) := by rw [h_loc_2456]
  have h3 : ((T.mult : ℕ) : ℕ∞) ≤ ideal_order_at (s.ideal s.length) (c.terminal_tower_map.base x') :=
    h_loc_7779.trans_le (h1.trans_eq hEq1)
  have h_loc_23743 : c.terminal_tower_map.base x' ∈ order_at_least_locus (s.ideal s.length) T.mult :=
    (mem_order_at_least_locus _ _ _).2 h3
  have hle := terminal_order_le_tower_length hG hT s (c.terminal_tower_map.base x') h_loc_23743
  have hfin : ((m : ℕ) : ℕ∞) ≤ ((ideal_tower_length T s : ℕ) : ℕ∞) := (hm.trans_eq h_loc_284).trans hle
  exact_mod_cast hfin

private theorem max_order_locus_nonempty {X : Scheme.{u}} (N : X.IdealSheafData)
    (x₀ : ↥X)
    (hbound : ∀ x : ↥X,
      ideal_order_at N x ≤ ((sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ ideal_order_at N y} : ℕ) : ℕ∞)) :
    (order_at_least_locus N (sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ ideal_order_at N y})).Nonempty := by
  have eva_108 : {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ ideal_order_at N y}.Nonempty := by
    refine ⟨0, x₀, ?_⟩
    simp
  have hbdd : BddAbove {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ ideal_order_at N y} := by
    refine ⟨sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ ideal_order_at N y}, ?_⟩
    intro m hm
    obtain ⟨y, hy⟩ := hm
    have h := hy.trans (hbound y)
    exact_mod_cast h
  obtain ⟨y, hy⟩ := Nat.sSup_mem eva_108 hbdd
  exact ⟨y, (mem_order_at_least_locus N _ y).2 hy⟩

theorem smooth_center_base_change (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (n : ℕ) (A : scheme_parameter_type.{u}) (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (h_le_52 : T'.dim ≤ n)
    (h_loc_2456 : T'.mult = T.mult) (h_loc_13933 : T'.ideal = T.ideal.comap g)
    (h_loc_8609 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_arg_14246 : s'.ideal s'.length = (s.ideal s.length).comap c.terminal_tower_map)
    (h_arg_13134 : SchemeOverField.boundary_list_relation (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.terminal_tower_map))
    (hcont : admissible_ideal_tower T' s') : admissible_ideal_tower T s := by
  have hle : ideal_sheaf_tower_length_1 T' s' ≤ ideal_sheaf_tower_length_1 T s :=
    gap_basis_comparison hG hinv n A T T' g hT hT' hdim h_le_52 h_loc_2456 h_loc_13933 h_loc_8609 hbc s s'
      c h_arg_14246 h_arg_13134
  unfold admissible_ideal_tower at hcont ⊢
  obtain ⟨h1, h2⟩ := hcont
  obtain ⟨x', -⟩ := h2
  rw [h_loc_2456] at h1
  refine ⟨le_trans h1 hle, ?_⟩
  have hbound : ∀ x : ↥(s.obj s.length),
      ideal_order_at (terminal_ideal T s) x ≤ ((ideal_sheaf_tower_length_1 T s : ℕ) : ℕ∞) :=
    fun x => smooth_center_tower_local_property hG hT s x
  exact max_order_locus_nonempty (terminal_ideal T s) (c.terminal_tower_map.base x') hbound

theorem smooth_center_compatibility (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (n : ℕ) (A : scheme_parameter_type.{u}) (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (h_le_52 : T'.dim ≤ n)
    (h_loc_2456 : T'.mult = T.mult) (h_loc_13933 : T'.ideal = T.ideal.comap g)
    (h_loc_8609 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_arg_14246 : s'.ideal s'.length = (s.ideal s.length).comap c.terminal_tower_map)
    (h_arg_13134 : SchemeOverField.boundary_list_relation (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.terminal_tower_map))
    (hcont : ideal_tower_condition T' s') : ideal_tower_condition T s := by
  have hle : ideal_tower_length T' s' ≤ ideal_tower_length T s :=
    gap_basis_boundary_comparison hG hinv n A T T' g hT hT' hdim h_le_52 h_loc_2456 h_loc_13933 h_loc_8609 hbc
      s s' c h_arg_14246 h_arg_13134
  unfold ideal_tower_condition at hcont ⊢
  omega

private theorem comap_sup_pow {A B : Scheme.{u}} (f : A ⟶ B) (N J : B.IdealSheafData)
    (a b : ℕ) : (N ^ a ⊔ J ^ b).comap f = (N.comap f) ^ a ⊔ (J.comap f) ^ b := by
  simp only [Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_pow]

private theorem sup_pow_eq_comap {A B : Scheme.{u}} (f : A ⟶ B)
    (N₁ N₂ : B.IdealSheafData) (M₁ M₂ : A.IdealSheafData) (a a' b b' : ℕ)
    (h₁ : M₁ = N₁.comap f) (h₂ : M₂ = N₂.comap f) (ha : a = a') (hb : b = b') :
    M₁ ^ a ⊔ M₂ ^ b = (N₁ ^ a' ⊔ N₂ ^ b').comap f := by
  subst h₁
  subst h₂
  subst ha
  subst hb
  exact (comap_sup_pow f N₁ N₂ _ _).symm

theorem gap_basis_order_comparison (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (n : ℕ) (A : scheme_parameter_type.{u}) (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (h_le_52 : T'.dim ≤ n)
    (h_loc_2456 : T'.mult = T.mult) (h_loc_13933 : T'.ideal = T.ideal.comap g)
    (h_loc_8609 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_arg_14246 : s'.ideal s'.length = (s.ideal s.length).comap c.terminal_tower_map)
    (h_arg_13134 : SchemeOverField.boundary_list_relation (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.terminal_tower_map))
    (h_arg_2890 : ideal_tower_length T' s' = ideal_tower_length T s) :
    terminal_ideal_sheaf T' s' = (terminal_ideal_sheaf T s).comap c.terminal_tower_map := by
  have hNM := smooth_center_invariant_comparison hG hinv n A T T' g hT hT' hdim h_le_52
    h_loc_2456 h_loc_13933 h_loc_8609 hbc s s' c h_arg_14246 h_arg_13134
  unfold terminal_ideal_sheaf
  exact sup_pow_eq_comap _ _ _ _ _ T'.mult T.mult (ideal_tower_length T' s') (ideal_tower_length T s)
    hNM h_arg_14246 h_loc_2456 h_arg_2890

private theorem tower_end_dim_bound (hinv : IdealSheafLocusInvariance.{u})
    (T : SchemeOverField.{u}) (rc : (S : SchemeOverField.{u}) → S.dim ≤ T.dim → S.UltrafilterSpecialization)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (tower_end_with_ideal T s J μ).dim ≤ T.dim)
    (h : extend_ideal_tower_1 s J μ (rc (tower_end_with_ideal T s J μ) hd) = none) :
    extend_tower_with_ideals hinv T rc s J μ = s := by
  have h1 : extend_tower_with_ideals hinv T rc s J μ = append_boundary_sequence_1 hinv s J μ (rc (tower_end_with_ideal T s J μ) hd) := by
    unfold extend_tower_with_ideals
    exact dif_pos hd
  rw [h1]
  unfold append_boundary_sequence_1
  rw [h]

private theorem tower_end_induction (hinv : IdealSheafLocusInvariance.{u})
    (T : SchemeOverField.{u}) (rc : (S : SchemeOverField.{u}) → S.dim ≤ T.dim → S.UltrafilterSpecialization)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (tower_end_with_ideal T s J μ).dim ≤ T.dim)
    (d : IdealSheafTowerWithProjections (s.proj s.length ≫ T.structure_morphism_to_spec) (s.ideal s.length) T.mult
      (s.boundary s.length))
    (h : extend_ideal_tower_1 s J μ (rc (tower_end_with_ideal T s J μ) hd) = some d) :
    extend_tower_with_ideals hinv T rc s J μ = s.append_reindexed_tower_maps d hinv := by
  have h1 : extend_tower_with_ideals hinv T rc s J μ = append_boundary_sequence_1 hinv s J μ (rc (tower_end_with_ideal T s J μ) hd) := by
    unfold extend_tower_with_ideals
    exact dif_pos hd
  rw [h1]
  unfold append_boundary_sequence_1
  rw [h]

private def tower_comparison_ideal (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hdim : scheme_complexity (s.obj s.length) ≤ T.dim)
    (blo_104 : (tower_end_with_ideal T s J μ).theta_value_entry_nonvanishing) :
    RelativeSchemeDiagram T g where
  underlying_scheme_1 := s.obj s.length
  ambient_scheme := s'.obj s'.length
  constant_arity_term := s.proj s.length
  structure_morphism_to_spec := s.proj s.length ≫ T.structure_morphism_to_spec
  ideal := J
  mult := μ
  boundary := s.boundary s.length
  left := c.terminal_tower_map
  top := s'.proj s'.length
  comp_structure_morphism_1 := rfl
  dim_le := hdim
  isPullback := by
    have h := c.terminal_square_is_pullback
    rwa [tower_boundary_eq, tower_boundary_eq] at h
  valid := blo_104

private theorem marked_ideal_pullback_congr {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k₁)} {q : Y ⟶ Spec (CommRingCat.of k₂)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    {I' : Y.IdealSheafData} {m' : ℕ} {E' : List Y.IdealSheafData}
    (s : IdealSheafTowerWithProjections p I m E) (s' : IdealSheafTowerWithProjections q I' m' E')
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (K : (s'.obj s'.length).IdealSheafData) (ν : ℕ)
    (f : s'.obj s'.length ⟶ s.obj s.length)
    (σ : IdealBoundarySequence (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (σ' : IdealBoundarySequence (s'.proj s'.length ≫ q) K ν (s'.boundary s'.length))
    (d : IdealSheafTowerWithProjections (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (d' : IdealSheafTowerWithProjections (s'.proj s'.length ≫ q) (s'.ideal s'.length) m' (s'.boundary s'.length))
    (h_loc_874 : extend_ideal_tower_1 s J μ σ = some d) (h_arg_12551 : extend_ideal_tower_1 s' K ν σ' = some d')
    (cc : ReindexedSchemeTowerMap f σ'.toBlowupSequence_1 σ.toBlowupSequence_1) :
    Nonempty (ReindexedSchemeTowerMap f d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) := by
  classical
  by_cases hm : (IdealSheafTowerWithProjections.compatible_tower_of_centers σ).SchemeTowerIdealConditions (s.proj s.length ≫ p)
      (s.ideal s.length) m (s.boundary s.length)
  · by_cases hm' : (IdealSheafTowerWithProjections.compatible_tower_of_centers σ').SchemeTowerIdealConditions (s'.proj s'.length ≫ q)
        (s'.ideal s'.length) m' (s'.boundary s'.length)
    · have he : extend_ideal_tower_1 s J μ σ = some ((IdealSheafTowerWithProjections.compatible_tower_of_centers σ).ideal_sheaf_tower_of_centers
          (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) hm) := by
        unfold extend_ideal_tower_1
        exact dif_pos hm
      have lie_bracket_eq_zero_of_ne : extend_ideal_tower_1 s' K ν σ' = some ((IdealSheafTowerWithProjections.compatible_tower_of_centers σ').ideal_sheaf_tower_of_centers
          (s'.proj s'.length ≫ q) (s'.ideal s'.length) m' (s'.boundary s'.length) hm') := by
        unfold extend_ideal_tower_1
        exact dif_pos hm'
      have h_diff_20 := Option.some.inj (h_loc_874.symm.trans he)
      have hdd' := Option.some.inj (h_arg_12551.symm.trans lie_bracket_eq_zero_of_ne)
      subst h_diff_20
      subst hdd'
      exact ⟨ReindexedSchemeTowerMap.toData_1 cc⟩
    · have hnone : extend_ideal_tower_1 s' K ν σ' = none := by
        unfold extend_ideal_tower_1
        exact dif_neg hm'
      exact absurd (h_arg_12551.symm.trans hnone) (Option.some_ne_none d')
  · have hnone : extend_ideal_tower_1 s J μ σ = none := by
      unfold extend_ideal_tower_1
      exact dif_neg hm
    exact absurd (h_loc_874.symm.trans hnone) (Option.some_ne_none d)

theorem normalized_gap_basis_invariance (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (n : ℕ) (A B : scheme_parameter_type.{u}) (h_arg_12281 : IdealSequenceCertificate (fun d => d ≤ n) A B)
    (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (h_arg_1931 : T.dim ≤ n) (h_le_52 : T'.dim ≤ n)
    (h_arg_166 : T'.mult = T.mult) (h_arg_1174 : T'.ideal = T.ideal.comap g)
    (h_arg_2571 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_arg_5495 : s'.ideal s'.length = (s.ideal s.length).comap c.terminal_tower_map)
    (h_arg_13134 : SchemeOverField.boundary_list_relation (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.terminal_tower_map))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (blo_104 : (tower_end_with_ideal T s J μ).theta_value_entry_nonvanishing)
    (hJ' : (tower_end_with_ideal T' s' (J.comap c.terminal_tower_map) μ).theta_value_entry_nonvanishing)
    (h_loc_11950 : ∀ x : ↥(s.obj s.length), ideal_order_at J x ≤ (μ : ℕ∞))
    (h_mem_44 : ∀ (h : (tower_end_with_ideal T s J μ).dim ≤ T.dim)
      (h' : (tower_end_with_ideal T' s' (J.comap c.terminal_tower_map) μ).dim ≤ T'.dim),
      extend_ideal_tower_1 s J μ (dimension_induction_specialization T A (tower_end_with_ideal T s J μ) h) = none ↔
        extend_ideal_tower_1 s' (J.comap c.terminal_tower_map) μ
          (dimension_induction_specialization T' A (tower_end_with_ideal T' s' (J.comap c.terminal_tower_map) μ) h') = none) :
    Nonempty (ReindexedSchemeTowerMap g
      (extend_tower_with_ideals hinv T' (dimension_induction_specialization T' A) s' (J.comap c.terminal_tower_map) μ).boundary_tower_of_maximal.toBlowupSequence_1
      (extend_tower_with_ideals hinv T (dimension_induction_specialization T A) s J μ).boundary_tower_of_maximal.toBlowupSequence_1) := by
  classical
  have exists_homogeneous_specialization := hG.scheme_data_4
  have h_loc_13833 : scheme_complexity (s.obj s.length) ≤ T.dim :=
    BoundaryIntersectionBounds.terminal_complexity_le_dim exists_homogeneous_specialization T hT s
  have h_le_4762 : scheme_complexity (s'.obj s'.length) ≤ T'.dim :=
    BoundaryIntersectionBounds.terminal_complexity_le_dim exists_homogeneous_specialization T' hT' s'
  have h_le_1444 : scheme_complexity (s'.obj s'.length) ≤ n := le_trans h_le_4762 h_le_52
  have hd : (tower_end_with_ideal T s J μ).dim ≤ T.dim := h_loc_13833
  have hd' : (tower_end_with_ideal T' s' (J.comap c.terminal_tower_map) μ).dim ≤ T'.dim := h_le_4762
  have hiff := h_mem_44 hd hd'
  cases hq : extend_ideal_tower_1 s J μ (dimension_induction_specialization T A (tower_end_with_ideal T s J μ) hd) with
  | none =>
      have rat_norm_inv_two_le_one : extend_ideal_tower_1 s' (J.comap c.terminal_tower_map) μ
          (dimension_induction_specialization T' A (tower_end_with_ideal T' s' (J.comap c.terminal_tower_map) μ) hd') = none := hiff.mp hq
      rw [tower_end_dim_bound hinv T (dimension_induction_specialization T A) s J μ hd hq,
        tower_end_dim_bound hinv T' (dimension_induction_specialization T' A) s' (J.comap c.terminal_tower_map) μ hd' rat_norm_inv_two_le_one]
      exact ⟨c⟩
  | some d =>
      cases hq' : extend_ideal_tower_1 s' (J.comap c.terminal_tower_map) μ
          (dimension_induction_specialization T' A (tower_end_with_ideal T' s' (J.comap c.terminal_tower_map) μ) hd') with
      | none => exact absurd (hq.symm.trans (hiff.mpr hq')) (Option.some_ne_none d)
      | some d' =>
          have h_loc_17530 : compatible_blowup_sequences c.terminal_tower_map
              (dimension_induction_specialization T' A (tower_end_with_ideal T' s' (J.comap c.terminal_tower_map) μ) hd').toBlowupSequence_1
              (dimension_induction_specialization T A (tower_end_with_ideal T s J μ) hd).toBlowupSequence_1 :=
            hbc.rule (tower_comparison_ideal T T' g s s' c J μ h_loc_13833 blo_104) h_loc_11950 (s'.boundary s'.length)
              h_arg_13134.symm hJ' h_le_1444
          obtain ⟨cc⟩ := h_loc_17530.nonempty_reindexed_tower_map
          obtain ⟨e⟩ := marked_ideal_pullback_congr s s' J μ (J.comap c.terminal_tower_map) μ
            c.terminal_tower_map (dimension_induction_specialization T A (tower_end_with_ideal T s J μ) hd)
            (dimension_induction_specialization T' A (tower_end_with_ideal T' s' (J.comap c.terminal_tower_map) μ) hd') d d' hq hq' cc
          rw [tower_end_induction hinv T (dimension_induction_specialization T A) s J μ hd d hq,
            tower_end_induction hinv T' (dimension_induction_specialization T' A) s' (J.comap c.terminal_tower_map) μ
              hd' d' hq']
          exact (base_change_ideal_compatibility g s d s' d' hinv c e).nonempty_reindexed_tower_map

private theorem triple_comp_base_apply {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (a : ↥A) : (f ≫ g ≫ h).base a = h.base (g.base (f.base a)) := rfl

private noncomputable def boundary_sequence_extension {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealSheafTowerWithProjections p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (σ : IdealBoundarySequence (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (hm : (IdealSheafTowerWithProjections.compatible_tower_of_centers σ).SchemeTowerIdealConditions (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length)) :
    IdealSheafTowerWithProjections (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) :=
  (IdealSheafTowerWithProjections.compatible_tower_of_centers σ).ideal_sheaf_tower_of_centers (s.proj s.length ≫ p) (s.ideal s.length) m
    (s.boundary s.length) hm

private theorem tower_end_sequence (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (blo_104 : (tower_end_with_ideal T s J μ).theta_value_entry_nonvanishing)
    (σ : IdealBoundarySequence (s.proj s.length ≫ T.structure_morphism_to_spec) J μ (s.boundary s.length))
    (j : ℕ) (hj : j ≤ σ.toBlowupSequence_1.length) (z : ↥(σ.toBlowupSequence_1.extend_by_product j))
    (hz : z ∈ order_at_least_locus (σ.ideal j) μ) :
    (σ.toBlowupSequence_1.structure_morphism_to_spec j).base z ∈ order_at_least_locus J μ := by
  have com_102 : ∀ l ≤ σ.toBlowupSequence_1.length, ((tower_end_with_ideal T s J μ).hom_congruence_of_trace_nondegenerate σ l).theta_value_entry_nonvanishing := by
    intro l hl
    exact hG.scheme_data_4.normalized_gap_basis_spec (tower_end_with_ideal T s J μ) blo_104 σ l hl
  have hsub := IdealBoundarySequence.order_locus_stage_subset
    (boundary_condition_of_intersection_bounds hG.scheme_data_4)
    (tower_end_with_ideal T s J μ) σ com_102 μ le_rfl 0 j (Nat.zero_le j) hj
  have h0 : (σ.toBlowupSequence_1.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le j)).base z ∈ order_at_least_locus (σ.ideal 0) μ := hsub hz
  rw [σ.eq_zero_of_pderiv_closed, hinv.order_at_least_locus_comap_smooth σ.toBlowupSequence_1.isoZero J μ] at h0
  have hcomp : (σ.toBlowupSequence_1.structure_morphism_to_spec j).base z
      = (σ.toBlowupSequence_1.isoZero.hom).base ((σ.toBlowupSequence_1.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le j)).base z) := by
    rw [BlowupSequence_1.structure_morphism_eq_descend]
    simp
  rw [hcomp]
  exact h0

private theorem append_normalized_sequence (hG : SmoothCenterHypotheses_1.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (blo_104 : (tower_end_with_ideal T s J μ).theta_value_entry_nonvanishing)
    (σ : IdealBoundarySequence (s.proj s.length ≫ T.structure_morphism_to_spec) J μ (s.boundary s.length))
    (hm : (IdealSheafTowerWithProjections.compatible_tower_of_centers σ).SchemeTowerIdealConditions (s.proj s.length ≫ T.structure_morphism_to_spec)
      (s.ideal s.length) T.mult (s.boundary s.length))
    (i : ℕ) (hi₀ : s.length ≤ i)
    (hi : i < (s.append_reindexed_tower_maps (boundary_sequence_extension s J μ σ hm) hinv).length)
    (z : ↥((s.append_reindexed_tower_maps (boundary_sequence_extension s J μ σ hm) hinv).obj i))
    (hz : z ∈ ((s.append_reindexed_tower_maps (boundary_sequence_extension s J μ σ hm) hinv).center i).support) :
    ∃ x : ↥(s.obj s.length), x ∈ order_at_least_locus J μ ∧
      ((s.append_reindexed_tower_maps (boundary_sequence_extension s J μ σ hm) hinv).proj i).base z = (s.proj s.length).base x := by
  have hdl : (boundary_sequence_extension s J μ σ hm).length = σ.toBlowupSequence_1.length := rfl
  rw [IdealSheafTowerWithProjections.append_length, hdl] at hi
  have h_loc_21865 : ∀ j : ℕ, (boundary_sequence_extension s J μ σ hm).proj j = σ.toBlowupSequence_1.structure_morphism_to_spec j := by
    intro j
    refine Eq.trans (IdealSheafTowerWithProjections.tower_projection_eq_structure_map (boundary_sequence_extension s J μ σ hm) j) ?_
    exact SchemeTowerOver.to_tower_structure_morphism σ.toBlowupSequence_1 j
  rcases Nat.eq_or_lt_of_le hi₀ with heq | hlt
  · subst heq
    have h_le_6533 : 0 < σ.toBlowupSequence_1.length := by omega
    have coordinate_height_bound_one : z ∈ ((s.initial_scheme_tower (boundary_sequence_extension s J μ σ hm)).center s.length).support := hz
    rw [IdealSheafTowerWithProjections.append_center_at_length_2 s (boundary_sequence_extension s J μ σ hm)] at coordinate_height_bound_one
    have hz2 := AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support.1 coordinate_height_bound_one
    have hz3 := AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support.1 hz2
    have h_loc_4792 : (σ.toBlowupSequence_1.isoZero.inv).base
        ((eqToHom (IdealSheafTowerWithProjections.extend_obj_of_le_length s (boundary_sequence_extension s J μ σ hm)
          (le_refl s.length))).base z) ∈ order_at_least_locus (σ.ideal 0) μ :=
      σ.invariant_boundary_lt_eq 0 h_le_6533 hz3
    have hx0 := tower_end_sequence hG hinv T s J μ blo_104 σ 0 (Nat.zero_le _) _ h_loc_4792
    refine ⟨(eqToHom (IdealSheafTowerWithProjections.extend_obj_of_le_length s (boundary_sequence_extension s J μ σ hm)
      (le_refl s.length))).base z, ?_, ?_⟩
    · rw [BlowupSequence_1.structure_morphism_zero] at hx0
      have hcan : ∀ u : ↥(s.obj s.length),
          (σ.toBlowupSequence_1.isoZero.hom).base ((σ.toBlowupSequence_1.isoZero.inv).base u) = u := by
        intro u
        simp
      rwa [hcan] at hx0
    · rw [IdealSheafTowerWithProjections.append_tower_proj,
        IdealSheafTowerWithProjections.extend_proj_of_le_length s (boundary_sequence_extension s J μ σ hm) (le_refl s.length)]
      exact AlgebraicGeometry.Scheme.Hom.comp_apply _ _ z
  · have h_loc_7430 : i - s.length < σ.toBlowupSequence_1.length := by omega
    have coordinate_height_bound_one : z ∈ ((s.initial_scheme_tower (boundary_sequence_extension s J μ σ         hm)).center i).support := hz
    rw [IdealSheafTowerWithProjections.concat_center_of_length_lt s (boundary_sequence_extension                          s J μ σ hm) hlt] at coordinate_height_bound_one
    have hz2 := AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support.1 coordinate_height_bound_one
    have hz3 : ((eqToHom (IdealSheafTowerWithProjections.concat_obj_of_length_lt_1                   s (boundary_sequence_extension s J μ σ hm)
        hlt)).base z) ∈ order_at_least_locus (σ.ideal (i - s.length))    μ :=
      σ.invariant_boundary_lt_eq (i - s.length) h_loc_7430 hz2
    have hx0 := tower_end_sequence hG hinv T s J                       μ blo_104 σ (i - s.length)
      (le_of_lt h_loc_7430) _ hz3
    refine ⟨_, hx0, ?_⟩
    rw [IdealSheafTowerWithProjections.append_tower_proj,
      IdealSheafTowerWithProjections.concat_proj_of_length_lt s (boundary_sequence_extension s J                        μ σ hm) hlt, h_loc_21865]
    exact triple_comp_base_apply _ _ _ z

private theorem tower_extension_flat_rule (hG : SmoothCenterHypotheses_1.{u})
    (hinv : IdealSheafLocusInvariance.{u})
    (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme) (hT : T.theta_value_entry_nonvanishing)
    (n : ℕ) (A : scheme_parameter_type.{u})
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (blo_104 : (tower_end_with_ideal T s J μ).theta_value_entry_nonvanishing)
    (hempty : order_at_least_locus (J.comap c.terminal_tower_map) μ = ∅)
    (σ : IdealBoundarySequence (s.proj s.length ≫ T.structure_morphism_to_spec) J μ (s.boundary s.length))
    (hm : (IdealSheafTowerWithProjections.compatible_tower_of_centers σ).SchemeTowerIdealConditions (s.proj s.length ≫ T.structure_morphism_to_spec)
      (s.ideal s.length) T.mult (s.boundary s.length))
    (D : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hD : D = s.append_reindexed_tower_maps (boundary_sequence_extension s J μ σ hm) hinv)
    (i : ℕ) (hi₀ : s.length ≤ i) (hi : i < D.length)
    (z : ↥(D.obj i)) (hz : z ∈ (D.center i).support) (y : ↥T'.scheme) :
    g.base y ≠ ((D.proj i).base z) := by
  subst hD
  obtain ⟨x, hx, h_loc_10773⟩ :=
    append_normalized_sequence hG hinv T s J μ blo_104 σ hm i hi₀ hi z hz
  intro hcon
  rw [h_loc_10773] at hcon
  have hsq : IsPullback c.terminal_tower_map (s'.proj s'.length) (s.proj s.length) g := by
    have h := c.terminal_square_is_pullback
    rwa [tower_boundary_eq, tower_boundary_eq] at h
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback hsq x y hcon.symm
  have h_loc_13833 := BoundaryIntersectionBounds.terminal_complexity_le_dim hG.scheme_data_4 T hT s
  have h_loc_8428 := BoundaryIntersectionBounds.terminal_scheme_data_condition hG.scheme_data_4 T hT s
  have h_loc_11950 : ideal_order_at (J.comap c.terminal_tower_map) w = ideal_order_at J (c.terminal_tower_map.base w) :=
    RelativeSchemeDiagram.order_comap_left (ReindexedSchemeTowerMap.reindexed_boundary_comparison g s s' c h_loc_13833 h_loc_8428) hT
      hbc.order J w
  have hmem : w ∈ order_at_least_locus (J.comap c.terminal_tower_map) μ := by
    rw [mem_order_at_least_locus, h_loc_11950, hw]
    exact (mem_order_at_least_locus J μ x).1 hx
  rw [hempty] at hmem
  simp only [Set.mem_empty_iff_false] at hmem

theorem normalized_tower_comparison (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (n : ℕ) (A B : scheme_parameter_type.{u}) (h_arg_12281 : IdealSequenceCertificate (fun d => d ≤ n) A B)
    (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (h_arg_2124 : T'.theta_value_entry_nonvanishing) (h_arg_1931 : T.dim ≤ n) (h_arg_5851 : T'.dim ≤ n)
    (h_arg_166 : T'.mult = T.mult) (h_arg_1174 : T'.ideal = T.ideal.comap g)
    (h_arg_2571 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_arg_5495 : s'.ideal s'.length = (s.ideal s.length).comap c.terminal_tower_map)
    (h_arg_9665 : SchemeOverField.boundary_list_relation (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.terminal_tower_map))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (blo_104 : (tower_end_with_ideal T s J μ).theta_value_entry_nonvanishing)
    (hempty : order_at_least_locus (J.comap c.terminal_tower_map) μ = ∅)
    (i : ℕ) (hi₀ : s.length ≤ i) (hi : i < (extend_tower_with_ideals hinv T (dimension_induction_specialization T A) s J μ).length)
    (z : ↥((extend_tower_with_ideals hinv T (dimension_induction_specialization T A) s J μ).obj i))
    (hz : z ∈ ((extend_tower_with_ideals hinv T (dimension_induction_specialization T A) s J μ).center i).support) (y : ↥T'.scheme) :
    g.base y ≠ ((extend_tower_with_ideals hinv T (dimension_induction_specialization T A) s J μ).proj i).base z := by
  classical
  by_cases hd : (tower_end_with_ideal T s J μ).dim ≤ T.dim
  · by_cases hm : (IdealSheafTowerWithProjections.compatible_tower_of_centers (recursive_specialization_1 T (dimension_induction_specialization T A) s J μ hd)).SchemeTowerIdealConditions
        (s.proj s.length ≫ T.structure_morphism_to_spec) (s.ideal s.length) T.mult (s.boundary s.length)
    · exact tower_extension_flat_rule hG hinv T T' g hT n A hbc s s' c J μ blo_104 hempty
        (recursive_specialization_1 T (dimension_induction_specialization T A) s J μ hd) hm (extend_tower_with_ideals hinv T (dimension_induction_specialization T A) s J μ)
        (specialization_by_dimension_induction hinv T (dimension_induction_specialization T A) s J μ hd hm) i hi₀ hi z hz y
    · exfalso
      have hrs : extend_ideal_tower_1 s J μ (dimension_induction_specialization T A (tower_end_with_ideal T s J μ) hd) = none := by
        unfold extend_ideal_tower_1
        exact dif_neg hm
      have h1 : extend_tower_with_ideals hinv T (dimension_induction_specialization T A) s J μ
          = append_boundary_sequence_1 hinv s J μ (dimension_induction_specialization T A (tower_end_with_ideal T s J μ) hd) := by
        unfold extend_tower_with_ideals
        exact dif_pos hd
      have he : extend_tower_with_ideals hinv T (dimension_induction_specialization T A) s J μ = s := by
        rw [h1]
        unfold append_boundary_sequence_1
        rw [hrs]
      rw [he] at hi
      omega
  · exfalso
    have he : extend_tower_with_ideals hinv T (dimension_induction_specialization T A) s J μ = s := by
      unfold extend_tower_with_ideals
      exact dif_neg hd
    rw [he] at hi
    omega

private theorem extend_tower_eq_or (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : (S : SchemeOverField.{u}) → S.dim ≤ T.dim → S.UltrafilterSpecialization)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    extend_tower_with_ideals hinv T rc s J μ = s ∨
      ∃ t : IdealSheafTowerWithProjections (s.proj s.length ≫ T.structure_morphism_to_spec) (s.ideal s.length) T.mult
        (s.boundary s.length), extend_tower_with_ideals hinv T rc s J μ = s.append_reindexed_tower_maps t hinv := by
  unfold extend_tower_with_ideals
  by_cases hd : (tower_end_with_ideal T s J μ).dim ≤ T.dim
  · rw [dif_pos hd]
    unfold append_boundary_sequence_1
    cases h_loc_874 : extend_ideal_tower_1 s J μ (rc (tower_end_with_ideal T s J μ) hd) with
    | none => exact Or.inl rfl
    | some d => exact Or.inr ⟨d, rfl⟩
  · rw [dif_neg hd]
    exact Or.inl rfl

theorem bounded_gap_basis_compatibility (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (n : ℕ) (A B : scheme_parameter_type.{u}) (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (h_le_52 : T'.dim ≤ n)
    (h_loc_2456 : T'.mult = T.mult) (h_loc_13933 : T'.ideal = T.ideal.comap g)
    (h_loc_8609 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_arg_14246 : s'.ideal s'.length = (s.ideal s.length).comap c.terminal_tower_map)
    (h_arg_13134 : SchemeOverField.boundary_list_relation (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.terminal_tower_map))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (blo_104 : (tower_end_with_ideal T s J μ).theta_value_entry_nonvanishing)
    (hempty : order_at_least_locus (J.comap c.terminal_tower_map) μ = ∅) :
    Nonempty (ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1
      (extend_tower_with_ideals hinv T (dimension_induction_specialization T A) s J μ).boundary_tower_of_maximal.toBlowupSequence_1) := by
  rcases extend_tower_eq_or hinv T (dimension_induction_specialization T A) s J μ with heq | ⟨t, heq⟩
  · rw [heq]
    exact ⟨c⟩
  · have h_loc_19713 := normalized_tower_comparison hG hinv n A B hspec T T' g hT hT' hdim
      h_le_52 h_loc_2456 h_loc_13933 h_loc_8609 hbc s s' c h_arg_14246 h_arg_13134 J μ blo_104 hempty
    have h_loc_4417 : (s.append_reindexed_tower_maps t hinv).toSchemeTowerOver
        = s.toSchemeTowerOver.append_reindexed_tower_maps t.toSchemeTowerOver := by
      rw [IdealSheafTowerWithProjections.append_underlying_tower]
      rfl
    have hseq : (s.append_reindexed_tower_maps t hinv).boundary_tower_of_maximal.toBlowupSequence_1
        = (s.toSchemeTowerOver.append_reindexed_tower_maps t.toSchemeTowerOver).blowup_sequence_of_tower_with_centers :=
      congrArg (fun D : SchemeTowerOver T.scheme => D.blowup_sequence_of_tower_with_centers) h_loc_4417
    have h0 : ∀ i : ℕ, s.length ≤ i → i < (s.append_reindexed_tower_maps t hinv).length →
        ∀ z : ↥((s.append_reindexed_tower_maps t hinv).obj i), z ∈ ((s.append_reindexed_tower_maps t hinv).center i).support →
          ∀ y : ↥T'.scheme, g.base y ≠ ((s.append_reindexed_tower_maps t hinv).proj i).base z := by
      rw [← heq]
      exact h_loc_19713
    have h_loc_23187 : ∀ i : ℕ, s.length ≤ i → i < s.length + t.length →
        ∀ z : ↥((s.append_reindexed_tower_maps t hinv).obj i), z ∈ ((s.append_reindexed_tower_maps t hinv).center i).support →
          ∀ y : ↥T'.scheme, g.base y ≠ ((s.append_reindexed_tower_maps t hinv).proj i).base z := by
      intro i mul_vec_mem_kernel hi
      refine h0 i mul_vec_mem_kernel ?_
      rw [IdealSheafTowerWithProjections.append_length]
      exact hi
    have h_loc_10773 : ∀ i : ℕ,
        (s.append_reindexed_tower_maps t hinv).toSchemeTowerOver.proj i = (s.append_reindexed_tower_maps t hinv).proj i := by
      intro i
      rw [IdealSheafTowerWithProjections.tower_projection_eq_structure_map]
      exact (SchemeTowerOver.structure_morphism_eq_proj (s.append_reindexed_tower_maps t hinv).toSchemeTowerOver i).symm
    have key : ∀ i : ℕ, s.toSchemeTowerOver.length ≤ i →
        i < s.toSchemeTowerOver.length + t.toSchemeTowerOver.length →
        ∀ z : ↥((s.toSchemeTowerOver.append_reindexed_tower_maps t.toSchemeTowerOver).obj i),
          z ∈ ((s.toSchemeTowerOver.append_reindexed_tower_maps t.toSchemeTowerOver).center i).support →
          ∀ y : ↥T'.scheme,
            g.base y ≠ ((s.toSchemeTowerOver.append_reindexed_tower_maps t.toSchemeTowerOver).proj i).base z := by
      rw [← h_loc_4417]
      intro i mul_vec_mem_kernel hi z hz y
      rw [h_loc_10773 i]
      exact h_loc_23187 i mul_vec_mem_kernel hi z hz y
    rw [heq, hseq]
    exact ReindexedSchemeTowerMap.append_tail_point_condition g s'.toSchemeTowerOver s.toSchemeTowerOver
      t.toSchemeTowerOver c key

theorem tower_extension_compatible (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (n : ℕ) (A B : scheme_parameter_type.{u}) (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (h_le_52 : T'.dim ≤ n)
    (h_loc_2456 : T'.mult = T.mult) (h_loc_13933 : T'.ideal = T.ideal.comap g)
    (h_loc_8609 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_arg_14246 : s'.ideal s'.length = (s.ideal s.length).comap c.terminal_tower_map)
    (h_arg_13134 : SchemeOverField.boundary_list_relation (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.terminal_tower_map))
    (hcont : admissible_ideal_tower T s) (hcont' : admissible_ideal_tower T' s')
    (h_arg_2890 : ideal_sheaf_tower_length_1 T' s' = ideal_sheaf_tower_length_1 T s)
    (h_mem_44 : ∀ (h : (tower_end_with_ideal T s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)).dim ≤ T.dim)
      (h' : (tower_end_with_ideal T' s' ((terminal_ideal T s).comap c.terminal_tower_map)
        (ideal_sheaf_tower_length_1 T s)).dim ≤ T'.dim),
      extend_ideal_tower_1 s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
          (dimension_induction_specialization T A (tower_end_with_ideal T s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)) h) = none ↔
        extend_ideal_tower_1 s' ((terminal_ideal T s).comap c.terminal_tower_map) (ideal_sheaf_tower_length_1 T s)
          (dimension_induction_specialization T' A
            (tower_end_with_ideal T' s' ((terminal_ideal T s).comap c.terminal_tower_map) (ideal_sheaf_tower_length_1 T s)) h')
          = none) :
    Nonempty (ReindexedSchemeTowerMap g
      (ideal_sheaf_tower_of_spec hinv T' (dimension_induction_specialization T' A) s').boundary_tower_of_maximal.toBlowupSequence_1
      (ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A) s).boundary_tower_of_maximal.toBlowupSequence_1) := by
  have hNM : terminal_ideal T' s' = (terminal_ideal T s).comap c.terminal_tower_map :=
    smooth_center_invariant_comparison hG hinv n A T T' g hT hT' hdim h_le_52 h_loc_2456 h_loc_13933
      h_loc_8609 hbc s s' c h_arg_14246 h_arg_13134
  have blo_104 : (tower_end_with_ideal T s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)).theta_value_entry_nonvanishing :=
    normalized_gap_basis_of_admissible_tower hG hT s hcont
  have hJ' : (tower_end_with_ideal T' s' (terminal_ideal T' s') (ideal_sheaf_tower_length_1 T' s')).theta_value_entry_nonvanishing :=
    normalized_gap_basis_of_admissible_tower hG hT' s' hcont'
  rw [hNM, h_arg_2890] at hJ'
  have h_loc_11950 : ∀ x : ↥(s.obj s.length),
      ideal_order_at (terminal_ideal T s) x ≤ ((ideal_sheaf_tower_length_1 T s : ℕ) : ℕ∞) :=
    fun x => smooth_center_tower_local_property hG hT s x
  have key := normalized_gap_basis_invariance hG hinv n A B hspec T T' g hT hT' hdim h_le_52
    h_loc_2456 h_loc_13933 h_loc_8609 hbc s s' c h_arg_14246 h_arg_13134 (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
    blo_104 hJ' h_loc_11950 h_mem_44
  have hL : ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A) s
      = extend_tower_with_ideals hinv T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s) := rfl
  have hU : ideal_sheaf_tower_of_spec hinv T' (dimension_induction_specialization T' A) s'
      = extend_tower_with_ideals hinv T' (dimension_induction_specialization T' A) s' (terminal_ideal T' s') (ideal_sheaf_tower_length_1 T' s') := rfl
  rw [hNM, h_arg_2890] at hU
  rw [hL, hU]
  exact key

private theorem tower_end_with_ideal_congr (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : (S : SchemeOverField.{u}) → S.dim ≤ T.dim → S.UltrafilterSpecialization)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν) :
    extend_tower_with_ideals hinv T rc s J μ = extend_tower_with_ideals hinv T rc s K ν := by
  subst hJK
  subst hμν
  rfl

private theorem tower_end_normalized_congr (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν)
    (h : (tower_end_with_ideal T s J μ).theta_value_entry_nonvanishing) : (tower_end_with_ideal T s K ν).theta_value_entry_nonvanishing := by
  subst hJK
  subst hμν
  exact h

theorem tower_extension_base_change (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (n : ℕ) (A B : scheme_parameter_type.{u}) (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (h_le_52 : T'.dim ≤ n)
    (h_loc_2456 : T'.mult = T.mult) (h_loc_13933 : T'.ideal = T.ideal.comap g)
    (h_loc_8609 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_arg_14246 : s'.ideal s'.length = (s.ideal s.length).comap c.terminal_tower_map)
    (h_arg_13134 : SchemeOverField.boundary_list_relation (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.terminal_tower_map))
    (hcont : ideal_tower_condition T s) (hcont' : ideal_tower_condition T' s')
    (h_arg_2890 : ideal_tower_length T' s' = ideal_tower_length T s)
    (h_mem_44 : ∀ (h : (tower_end_with_ideal T s (terminal_ideal_sheaf T s)
        (T.mult * ideal_tower_length T s)).dim ≤ T.dim)
      (h' : (tower_end_with_ideal T' s' ((terminal_ideal_sheaf T s).comap c.terminal_tower_map)
        (T.mult * ideal_tower_length T s)).dim ≤ T'.dim),
      extend_ideal_tower_1 s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)
          (dimension_induction_specialization T A
            (tower_end_with_ideal T s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)) h) = none ↔
        extend_ideal_tower_1 s' ((terminal_ideal_sheaf T s).comap c.terminal_tower_map) (T.mult * ideal_tower_length T s)
          (dimension_induction_specialization T' A
            (tower_end_with_ideal T' s' ((terminal_ideal_sheaf T s).comap c.terminal_tower_map)
              (T.mult * ideal_tower_length T s)) h') = none) :
    Nonempty (ReindexedSchemeTowerMap g
      (specialized_ideal_tower hinv T' (dimension_induction_specialization T' A) s').boundary_tower_of_maximal.toBlowupSequence_1
      (specialized_ideal_tower hinv T (dimension_induction_specialization T A) s).boundary_tower_of_maximal.toBlowupSequence_1) := by
  have h_loc_9447 : terminal_ideal_sheaf T' s' = (terminal_ideal_sheaf T s).comap c.terminal_tower_map :=
    gap_basis_order_comparison hG hinv n A T T' g hT hT' hdim h_le_52 h_loc_2456 h_loc_13933
      h_loc_8609 hbc s s' c h_arg_14246 h_arg_13134 h_arg_2890
  have h_loc_24055 : T'.mult * ideal_tower_length T' s' = T.mult * ideal_tower_length T s := by
    rw [h_arg_2890, h_loc_2456]
  have blo_104 : (tower_end_with_ideal T s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)).theta_value_entry_nonvanishing :=
    terminal_stage_normalized hG hT s hcont
  have h_ne_zero_1191 : (tower_end_with_ideal T' s' (terminal_ideal_sheaf T' s') (T'.mult * ideal_tower_length T' s')).theta_value_entry_nonvanishing :=
    terminal_stage_normalized hG hT' s' hcont'
  have hJ' : (tower_end_with_ideal T' s' ((terminal_ideal_sheaf T s).comap c.terminal_tower_map)
      (T.mult * ideal_tower_length T s)).theta_value_entry_nonvanishing :=
    tower_end_normalized_congr T' s' (terminal_ideal_sheaf T' s')
      ((terminal_ideal_sheaf T s).comap c.terminal_tower_map) (T'.mult * ideal_tower_length T' s')
      (T.mult * ideal_tower_length T s) h_loc_9447 h_loc_24055 h_ne_zero_1191
  have h_loc_11950 := terminal_ideal_order_le hG hT s hcont
  have hA : specialized_ideal_tower hinv T (dimension_induction_specialization T A) s
      = extend_tower_with_ideals hinv T (dimension_induction_specialization T A) s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s) := rfl
  have hB0 : specialized_ideal_tower hinv T' (dimension_induction_specialization T' A) s'
      = extend_tower_with_ideals hinv T' (dimension_induction_specialization T' A) s' (terminal_ideal_sheaf T' s')
        (T'.mult * ideal_tower_length T' s') := rfl
  have hB : specialized_ideal_tower hinv T' (dimension_induction_specialization T' A) s'
      = extend_tower_with_ideals hinv T' (dimension_induction_specialization T' A) s' ((terminal_ideal_sheaf T s).comap c.terminal_tower_map)
        (T.mult * ideal_tower_length T s) :=
    hB0.trans
      (tower_end_with_ideal_congr hinv T' (dimension_induction_specialization T' A) s' (terminal_ideal_sheaf T' s')
        ((terminal_ideal_sheaf T s).comap c.terminal_tower_map) (T'.mult * ideal_tower_length T' s')
        (T.mult * ideal_tower_length T s) h_loc_9447 h_loc_24055)
  rw [hA, hB]
  exact normalized_gap_basis_invariance hG hinv n A B hspec T T' g hT hT' hdim h_le_52 h_loc_2456
    h_loc_13933 h_loc_8609 hbc s s' c h_arg_14246 h_arg_13134 (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)
    blo_104 hJ' h_loc_11950 h_mem_44

theorem gap_basis_transform_comparison (hG : SmoothCenterHypotheses_1.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (n : ℕ) (A : scheme_parameter_type.{u})
    (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (h_le_52 : T'.dim ≤ n)
    (h_loc_2456 : T'.mult = T.mult) (h_loc_13933 : T'.ideal = T.ideal.comap g)
    (h_loc_8609 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_arg_14246 : s'.ideal s'.length = (s.ideal s.length).comap c.terminal_tower_map)
    (h_arg_13134 : SchemeOverField.boundary_list_relation (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.terminal_tower_map))
    (hlt : ideal_sheaf_tower_length_1 T' s' < ideal_sheaf_tower_length_1 T s) :
    order_at_least_locus ((terminal_ideal T s).comap c.terminal_tower_map) (ideal_sheaf_tower_length_1 T s) = ∅ := by
  have hNM : terminal_ideal T' s' = (terminal_ideal T s).comap c.terminal_tower_map :=
    smooth_center_invariant_comparison hG hinv n A T T' g hT hT' hdim h_le_52 h_loc_2456 h_loc_13933
      h_loc_8609 hbc s s' c h_arg_14246 h_arg_13134
  refine Set.eq_empty_of_subset_empty ?_
  intro y hy
  have hy' := (mem_order_at_least_locus ((terminal_ideal T s).comap c.terminal_tower_map) (ideal_sheaf_tower_length_1 T s) y).1 hy
  rw [← hNM] at hy'
  have hle : ideal_order_at (terminal_ideal T' s') y ≤ ((ideal_sheaf_tower_length_1 T' s' : ℕ) : ℕ∞) :=
    smooth_center_tower_local_property hG hT' s' y
  have hcast : ((ideal_sheaf_tower_length_1 T s : ℕ) : ℕ∞) ≤ ((ideal_sheaf_tower_length_1 T' s' : ℕ) : ℕ∞) := hy'.trans hle
  have log_height_nat_cast_le_finrank_mul : ideal_sheaf_tower_length_1 T s ≤ ideal_sheaf_tower_length_1 T' s' := by exact_mod_cast hcast
  exact absurd log_height_nat_cast_le_finrank_mul (not_le.mpr hlt)

private theorem enat_le_of_mul_le (m p : ℕ) (hp : 1 ≤ p) (a : ℕ∞)
    (h : ((m * p : ℕ) : ℕ∞) ≤ ((p : ℕ) : ℕ∞) * a) : ((m : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · exact le_top
  · obtain ⟨a₀, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    have h' : m * p ≤ p * a₀ := by exact_mod_cast h
    have h'' : p * m ≤ p * a₀ := by
      rw [Nat.mul_comm p m]
      exact h'
    have hle : m ≤ a₀ := Nat.le_of_mul_le_mul_left h'' (by omega)
    exact_mod_cast hle

theorem smooth_tower_extension (hG : SmoothCenterHypotheses_1.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (n : ℕ) (A : scheme_parameter_type.{u})
    (T T' : SchemeOverField.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.theta_value_entry_nonvanishing) (hT' : T'.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (h_le_52 : T'.dim ≤ n)
    (h_loc_2456 : T'.mult = T.mult) (h_loc_13933 : T'.ideal = T.ideal.comap g)
    (h_loc_8609 : SchemeOverField.boundary_list_relation T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatSchemeRule hinv A n T g T'.base T'.structure_morphism_to_spec)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (s' : IdealSheafTowerWithProjections T'.structure_morphism_to_spec T'.ideal T'.mult T'.boundary)
    (c : ReindexedSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_arg_14246 : s'.ideal s'.length = (s.ideal s.length).comap c.terminal_tower_map)
    (h_arg_13134 : SchemeOverField.boundary_list_relation (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.terminal_tower_map))
    (hlt : ideal_tower_length T' s' < ideal_tower_length T s) :
    order_at_least_locus ((terminal_ideal_sheaf T s).comap c.terminal_tower_map) (T.mult * ideal_tower_length T s) = ∅ := by
  have exists_homogeneous_specialization := hG.scheme_data_4
  have h_loc_20773 := BoundaryIntersectionBounds.terminal_scheme_data_condition exists_homogeneous_specialization T' hT' s'
  have hchar : CharZero T'.base := h_loc_20773.charZero
  have hsmooth : AlgebraicGeometry.Smooth (s'.proj s'.length ≫ T'.structure_morphism_to_spec) := h_loc_20773.smooth
  have hm1 : 1 ≤ T.mult := hT.one_le_mult
  have hp1 : 1 ≤ ideal_tower_length T s := by omega
  have hNM : terminal_ideal T' s' = (terminal_ideal T s).comap c.terminal_tower_map :=
    smooth_center_invariant_comparison hG hinv n A T T' g hT hT' hdim h_le_52 h_loc_2456 h_loc_13933
      h_loc_8609 hbc s s' c h_arg_14246 h_arg_13134
  have h_le_7061 : (terminal_ideal_sheaf T s).comap c.terminal_tower_map
      = terminal_ideal T' s' ^ T.mult ⊔ s'.ideal s'.length ^ ideal_tower_length T s := by
    unfold terminal_ideal_sheaf
    rw [hNM, h_arg_14246]
    exact comap_sup_pow c.terminal_tower_map (terminal_ideal T s) (s.ideal s.length) T.mult
      (ideal_tower_length T s)
  rw [h_le_7061]
  refine Set.eq_empty_of_subset_empty ?_
  intro x hx
  exfalso
  have hx0 : ((T.mult * ideal_tower_length T s : ℕ) : ℕ∞)
      ≤ ideal_order_at (terminal_ideal T' s' ^ T.mult ⊔ s'.ideal s'.length ^ ideal_tower_length T s) x :=
    (mem_order_at_least_locus _ _ _).1 hx
  have hsup : ideal_order_at (terminal_ideal T' s' ^ T.mult ⊔ s'.ideal s'.length ^ ideal_tower_length T s) x
      = min (ideal_order_at (terminal_ideal T' s' ^ T.mult) x)
        (ideal_order_at (s'.ideal s'.length ^ ideal_tower_length T s) x) :=
    order_sup_eq_min_1 _ _ x
  have stable_subspace_of_commuting_span := le_trans hx0 (le_of_eq hsup)
  have h_loc_6434 : ((T.mult * ideal_tower_length T s : ℕ) : ℕ∞)
      ≤ ideal_order_at (terminal_ideal T' s' ^ T.mult) x := le_trans stable_subspace_of_commuting_span (min_le_left _ _)
  have hxI : ((T.mult * ideal_tower_length T s : ℕ) : ℕ∞)
      ≤ ideal_order_at (s'.ideal s'.length ^ ideal_tower_length T s) x := le_trans stable_subspace_of_commuting_span (min_le_right _ _)
  have h_le_8392 : ideal_order_at (s'.ideal s'.length ^ ideal_tower_length T s) x
      = ((ideal_tower_length T s : ℕ) : ℕ∞) * ideal_order_at (s'.ideal s'.length) x :=
    ideal_order_pow T'.base (s'.proj s'.length ≫ T'.structure_morphism_to_spec) (s'.ideal s'.length)
      (ideal_tower_length T s) x
  have h_exists_167 : ideal_order_at (terminal_ideal T' s' ^ T.mult) x
      = ((T.mult : ℕ) : ℕ∞) * ideal_order_at (terminal_ideal T' s') x :=
    ideal_order_pow T'.base (s'.proj s'.length ≫ T'.structure_morphism_to_spec) (terminal_ideal T' s') T.mult x
  have hA : ((T.mult : ℕ) : ℕ∞) ≤ ideal_order_at (s'.ideal s'.length) x :=
    enat_le_of_mul_le T.mult (ideal_tower_length T s) hp1 (ideal_order_at (s'.ideal s'.length) x)
      (le_trans hxI (le_of_eq h_le_8392))
  have h_loc_13719 : ((T'.mult : ℕ) : ℕ∞) = ((T.mult : ℕ) : ℕ∞) := by rw [h_loc_2456]
  have hmem : x ∈ order_at_least_locus (s'.ideal s'.length) T'.mult :=
    (mem_order_at_least_locus _ _ _).2 (h_loc_13719.trans_le hA)
  have hb := terminal_order_le_tower_length hG hT' s' x hmem
  have h_loc_7171 : ((T.mult * ideal_tower_length T s : ℕ) : ℕ∞)
      ≤ ((T.mult : ℕ) : ℕ∞) * ideal_order_at (terminal_ideal T' s') x :=
    le_trans h_loc_6434 (le_of_eq h_exists_167)
  have h_loc_24527 : ((ideal_tower_length T s * T.mult : ℕ) : ℕ∞)
      ≤ ((T.mult : ℕ) : ℕ∞) * ideal_order_at (terminal_ideal T' s') x := by
    rw [Nat.mul_comm (ideal_tower_length T s) T.mult]
    exact h_loc_7171
  have hC : ((ideal_tower_length T s : ℕ) : ℕ∞) ≤ ideal_order_at (terminal_ideal T' s') x :=
    enat_le_of_mul_le (ideal_tower_length T s) T.mult hm1 (ideal_order_at (terminal_ideal T' s') x) h_loc_24527
  have hfin : ((ideal_tower_length T s : ℕ) : ℕ∞) ≤ ((ideal_tower_length T' s' : ℕ) : ℕ∞) := le_trans hC hb
  have log_height_nat_cast_le_finrank_mul : ideal_tower_length T s ≤ ideal_tower_length T' s' := by exact_mod_cast hfin
  omega

end SchemeGeometry_7

end
