import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.BlowupChartCoordinateApply_M68617
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.SmoothPullbackDifferentialIdeal_M29073
import R.PlaneInterpolationBound_M40628
import R.OrderLocusSubsetSupport_M99909
import R.MatrixMeasureMulLe_M80962
import R.ChartCoordinateConditionIff_M88869
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.AppendObjRight_M78032
import R.AppendIsoHomOfLe_M54386
import R.BoundaryIdealFactorization_M28420
import R.EventuallySiegelFamilyEstimate_M11996
import R.IdealMorphismTransport_M92362
import R.ResolutionStepOfSmooth_M49351
import R.IdealSpecializationAxioms_M37858
import R.GapBasisMembership_M80040
import R.StageSupportSubset_M59956
import R.CubicSplittingHeightTransfer_M17238
import R.FiniteTypeSchemeReduction_M23214
import R.ProjectionLocallyOfFiniteType_M62783
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.EmptyOrderLocusComap_M47902
import R.ProperCenterCondition_M47130
import R.CartesianSchemeTowerMap_M00782
import R.ProperCenterBoundaryCompatibility_M89651
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem smooth_chart_pullback (k : Type u) [Field k] {P Y : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ) :
    ideal_sheaf_transform k (g ≫ p) (A.comap g) μ = (ideal_sheaf_transform k p A μ).comap g := by
  unfold ideal_sheaf_transform
  exact smooth_pullback_differential_ideal k p g (μ - 1) A

private theorem restrict_comap_factorization {P Y : Scheme.{u}} (g : Y ⟶ P) (J : P.IdealSheafData)
    (U : P.Opens) (V : Y.Opens) (hVU : V ≤ (TopologicalSpace.Opens.map g.base).obj U) :
    restrict_ideal_sheaf (J.comap g) V =
      (restrict_ideal_sheaf J U).comap (Y.homOfLE hVU ≫ morphismRestrict g U) := by
  have key : V.ι ≫ g = (Y.homOfLE hVU ≫ morphismRestrict g U) ≫ U.ι := by
    rw [Category.assoc, AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  unfold SchemeGeometry_7.restrict_ideal_sheaf
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, key]

private theorem pullback_etale_coordinate_chart {k : Type u} [Field k] {P Y : Scheme.{u}}
    {p : P ⟶ Spec (CommRingCat.of k)} (g : Y ⟶ P) [AlgebraicGeometry.Etale g]
    {U : P.Opens} {V : Y.Opens} (hVU : V ≤ (TopologicalSpace.Opens.map g.base).obj U) {n : ℕ}
    (c : EtaleCoordinateChart p U n) (j : Fin n) :
    ((EtaleCoordinateChart.pullback_etale_chart g c).exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 {j} =
      (c.coordinate_stratum_ideal_1 {j}).comap (Y.homOfLE hVU ≫ morphismRestrict g U) := by
  unfold SchemeGeometry_7.EtaleCoordinateChart.coordinate_stratum_ideal_1
  simp [EtaleCoordinateChart.restrict_scalars_map_matrix, EtaleCoordinateChart.pullback_etale_chart_map]

theorem ideal_sheaf_order_condition_1.etale_ideal_pullback (k : Type u) [Field k] [CharZero k]
    {P Y : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Etale g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A H : P.IdealSheafData) (μ : ℕ)
    (h : ideal_sheaf_order_condition_1 k p A μ H) :
    ideal_sheaf_order_condition_1 k (g ≫ p) (A.comap g) μ (H.comap g) := by
  rw [locally_top_or_coordinate] at h ⊢
  intro y
  obtain ⟨U, h_loc_14748, hyU, h_mem_2233⟩ := h (g.base y)
  have h_mem_2551 : y ∈ (TopologicalSpace.Opens.map g.base).obj U := hyU
  obtain ⟨V, h_loc_11180, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset h_mem_2551
  refine ⟨V, h_loc_11180, hyV, ?_⟩
  rcases h_mem_2233 with ⟨hdisj, htop⟩ | ⟨n, c, j, h_loc_18213, parabolic_automorphism_and_mul_inv⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [order_at_least_locus_comap_smooth k p g A μ, Set.disjoint_left]
      intro a ha h_subset_92
      have ha' : g.base a ∈ order_at_least_locus A μ := ha
      exact Set.disjoint_left.mp hdisj ha' (hVU h_subset_92)
    · rw [restrict_comap_factorization g H U V hVU, htop, Scheme.IdealSheafData.comap_top]
  · refine Or.inr ⟨n, (EtaleCoordinateChart.pullback_etale_chart g c).exists_algebraically_closed_lift hVU, j, ?_, ?_⟩
    · rw [restrict_comap_factorization g H U V hVU, h_loc_18213, pullback_etale_coordinate_chart g hVU c j]
    · refine (coordinate_condition_iff_le _ _ _ _ _ j).mpr ?_
      rw [smooth_chart_pullback k p g A μ,
        restrict_comap_factorization g (ideal_sheaf_transform k p A μ) U V hVU,
        pullback_etale_coordinate_chart g hVU c j]
      exact Scheme.IdealSheafData.comap_mono _ ((coordinate_condition_iff_le _ _ _ _ c j).mp parabolic_automorphism_and_mul_inv)

namespace SchemeModification

def tower_scheme_resolution_condition : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ → NonemptyOrderLocus A μ →
      ideal_multiplicity_condition k p (relative_ideal_filtration k p A μ) (multiplicity_bound μ)

def boundary_resolution_condition_1 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (Y : Scheme.{u}) (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ →
      ∀ H : P.IdealSheafData, ideal_sheaf_order_condition_1 k p A μ H →
        ideal_sheaf_order_condition_1 k (g ≫ p) (A.comap g) μ (H.comap g)

theorem locally_noetherian_tower_obj (h_arg_5373 : ProperCenterCondition.{u}) (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary) :
    ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i) := by
  intro i hi
  have h_loc_7548 : AlgebraicGeometry.IsNoetherian (s.boundary_tower_of_maximal.extend_by_product i) :=
    IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hV s.boundary_tower_of_maximal i
      (s.le_boundary_tower_length hi)
  show AlgebraicGeometry.IsLocallyNoetherian (s.boundary_tower_of_maximal.extend_by_product i)
  infer_instance

theorem terminal_scheme_empty_boundary (h_loc_6437 : ProperCenterCondition.{u}) (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec)) :
    (SchemeAlgebra.tower_terminal_scheme S s hft ([] : List (s.obj s.length).IdealSheafData) 0).theta_value_entry_nonvanishing := by
  refine BlowupSequence_2.tower_boundary_extension h_loc_6437 S hV s hft [] 0 ?_
  have h_loc_9611 : (S.hom_congruence_of_trace_nondegenerate s.boundary_tower_of_maximal s.length).theta_value_entry_nonvanishing :=
    SchemeOverField.theta_value_entry_nonvanishing.hom_congruence_of_trace_nondegenerate scheme_ideal_principle hV s.boundary_tower_of_maximal s.length
      (s.le_boundary_tower_length (le_refl s.length))
  have h := h_loc_9611.scheme_compatibility
  rw [SchemeOverField.stage_structure_morphism_2, SchemeOverField.stage_boundary_1,
    IdealBoundarySequence.boundary_structure_map_eq, IdealSheafTowerWithProjections.boundary_tower_structure_map] at h
  exact h

theorem terminal_order_disjoint_take_zero (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary) :
    ∀ D ∈ (s.boundary s.length).take 0,
      order_at_least_locus (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
  intro D hD
  simp at hD

private theorem exists_index_of_mem_take {α : Type*} :
    ∀ (L : List α) (n : ℕ) (D : α), D ∈ L.take n →
      ∃ i, ∃ hi : i < L.length, i < n ∧ L.get ⟨i, hi⟩ = D := by
  intro L
  induction L with
  | nil =>
    intro n D hD
    simp at hD
  | cons a t ih =>
    intro n D hD
    cases n with
    | zero => simp at hD
    | succ m =>
      have hD' : D ∈ a :: t.take m := hD
      rcases List.mem_cons.mp hD' with rfl | h_loc_10948
      · exact ⟨0, by simp, Nat.succ_pos m, rfl⟩
      · obtain ⟨i, hi, combine_arithmetic_bounds, h_loc_13102⟩ := ih m D h_loc_10948
        exact ⟨i + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ combine_arithmetic_bounds, h_loc_13102⟩

theorem terminal_order_locus_disjoint_boundary_prefix (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary) (n : ℕ)
    (h : BlowupSequence_2.tower_stage_condition_1 S s n) :
    ∀ D ∈ (s.boundary s.length).take n,
      order_at_least_locus (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
  intro D hD
  obtain ⟨i, hi, combine_arithmetic_bounds, h_loc_13102⟩ := exists_index_of_mem_take (s.boundary s.length) n D hD
  have key := h i combine_arithmetic_bounds hi
  rw [h_loc_13102] at key
  exact key

theorem terminal_boundary_drop_zero_length (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary) (j : ℕ)
    (hj : j < S.boundary.length) :
    j < (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length := by
  have h1 : s.transform_ideal_list_2 S.boundary s.length = s.boundary s.length :=
    IdealSheafTowerWithProjections.transform_list_eq_boundary s s.length le_rfl
  have h2 : s.transform_ideal_list_2 S.boundary s.length
      = S.boundary.map (s.toSchemeTowerOver.eventually_siegel_family_estimate s.length) ++
        s.transform_ideal_list_2 ([] : List S.scheme.IdealSheafData) s.length :=
    SchemeTowerOver.tower_transform_list_eq_append s.toSchemeTowerOver S.boundary s.length
  have h5 : S.boundary.length ≤ (s.boundary s.length).length := by
    rw [← h1, h2]
    simp only [List.length_append, List.length_map]
    omega
  simp only [List.nil_append, List.drop_zero]
  omega

theorem pullback_order_bound (S : SchemeOverField.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    [AlgebraicGeometry.Smooth q] (hV : S.theta_value_entry_nonvanishing)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞)) :
    ∀ x : ↥(SchemeConstructions.pullback_scheme_with_ideal_along S q).scheme,
      ideal_order_at (SchemeConstructions.pullback_scheme_with_ideal_along S q).ideal x ≤ (((SchemeConstructions.pullback_scheme_with_ideal_along S q).mult : ℕ) : ℕ∞) := by
  have : CharZero S.base := hV.charZero
  have : AlgebraicGeometry.Smooth S.structure_morphism_to_spec := hV.smooth
  intro x
  have h : ideal_order_at (S.ideal.comap q) x = ideal_order_at S.ideal (q x) :=
    ideal_order_at_smooth_comap S.base S.structure_morphism_to_spec q S.ideal x
  exact le_trans (le_of_eq h) (hO (q x))

abbrev transformed_ideal_tower_1 (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (A : ℕ → scheme_parameter_type.{u}) (S : SchemeOverField.{u}) (n : ℕ) :
    IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary :=
  SchemeGeometry_1.iterated_ideal_tower hinv T (fun S' _ i => A i S') S n

theorem induction_of_splitting_height (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → scheme_parameter_type.{u})
    (B : scheme_parameter_type.{u}) (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T : SchemeOverField.{u}) (h_le_7061 : P T.dim) (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞)) (h_loc_13833 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData) (hH : ideal_sheaves_over_field S.structure_morphism_to_spec [H])
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    BlowupSequence_2.tower_stage_condition S H (transformed_ideal_tower_1 hinv T A S j) j := by
  revert hj
  induction j with
  | zero =>
      intro _
      show BlowupSequence_2.tower_stage_condition S H (transformed_ideal_tower_1 hinv T A S 0) 0
      have h0 : transformed_ideal_tower_1 hinv T A S 0
          = ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary :=
        SchemeAlgebra.specialization_induction_step hinv T (fun S' _ i => A i S') S
      have h1 : (transformed_ideal_tower_1 hinv T A S 0).toSchemeTowerOver = SchemeTowerOver.empty S.scheme :=
        Eq.trans
          (congrArg
            (fun s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary => s.toSchemeTowerOver) h0)
          (ideal_tower_eq_empty S.structure_morphism_to_spec S.ideal S.mult S.boundary)
      have hlen : (transformed_ideal_tower_1 hinv T A S 0).length = 0 :=
        Eq.trans (congrArg (fun d : SchemeTowerOver S.scheme => d.length) h1)
          (SchemeTowerOver.empty_length S.scheme)
      refine And.intro ?_ (And.intro ?_ ?_)
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · intro i hi
        exact absurd hi (by omega)
      · exact BlowupSequence_2.initial_transform_over_field S (transformed_ideal_tower_1 hinv T A S 0) H hH
  | succ n ih =>
      intro hj
      show BlowupSequence_2.tower_stage_condition S H (transformed_ideal_tower_1 hinv T A S (n + 1)) (n + 1)
      have hjn : n < S.boundary.length := Nat.lt_of_succ_le hj
      have key : BlowupSequence_2.tower_stage_condition S H
          (SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S' _ i => A i S') S
            (transformed_ideal_tower_1 hinv T A S n) [] 0 n) (n + 1) :=
        BlowupSequence_2.boundary_base_change_sequence h_loc_6437 hinv P hmono A B hspec T h_le_7061 S hV hO
          h_loc_13833 H hH (transformed_ideal_tower_1 hinv T A S n) n hjn (ih (Nat.le_of_succ_le hj))
      have exists_square_parameter_configuration : transformed_ideal_tower_1 hinv T A S (n + 1)
          = SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S' _ i => A i S') S
              (transformed_ideal_tower_1 hinv T A S n) [] 0 n :=
        SchemeAlgebra.boundary_specialization_induction_step hinv T (fun S' _ i => A i S') S n
      rw [exists_square_parameter_configuration]
      exact key

private theorem scheme_data_compatible_of_length_zero {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : BlowupSequence_1 X') (s : BlowupSequence_1 X) (ht : t.length = 0) (hs : s.length = 0) :
    scheme_data_compatible g t s :=
  CartesianSchemeTowerMap.blowup_sequence_pullback_compatibility
    { comp := fun i hi =>
        eqToHom (congrArg t.extend_by_product (by omega : i = 0)) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
          eqToHom (congrArg s.extend_by_product (by omega : (0 : ℕ) = i))
      comp_zero := by simp
      pullback := fun i hi => absurd hi (by omega)
      length_eq := by rw [ht, hs]
      center_eq := fun i hi => absurd hi (by omega) }

private theorem initial_boundary_tower_length_1 (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (A : ℕ → scheme_parameter_type.{u}) (S : SchemeOverField.{u}) :
    (transformed_ideal_tower_1 hinv T A S 0).boundary_tower_of_maximal.toBlowupSequence_1.length = 0 := by
  have h0 : transformed_ideal_tower_1 hinv T A S 0 = ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary :=
    SchemeAlgebra.specialization_induction_step hinv T (fun S' _ i => A i S') S
  have h1 : (transformed_ideal_tower_1 hinv T A S 0).toSchemeTowerOver = SchemeTowerOver.empty S.scheme :=
    Eq.trans
      (congrArg
        (fun s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary => s.toSchemeTowerOver) h0)
      (ideal_tower_eq_empty S.structure_morphism_to_spec S.ideal S.mult S.boundary)
  have hlen : (transformed_ideal_tower_1 hinv T A S 0).length = 0 :=
    Eq.trans (congrArg (fun d : SchemeTowerOver S.scheme => d.length) h1)
      (SchemeTowerOver.empty_length S.scheme)
  exact hlen

private theorem terminal_scheme_extra_boundary (h_loc_6437 : ProperCenterCondition.{u}) (S : SchemeOverField.{u})
    (hV : S.theta_value_entry_nonvanishing) (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).dim ≤ S.dim := by
  have h : scheme_complexity (s.boundary_tower_of_maximal.extend_by_product s.length) ≤ S.dim :=
    h_loc_6437.specialization_stage_spec S hV s.boundary_tower_of_maximal s.length
      (s.le_boundary_tower_length (le_refl s.length))
  show scheme_complexity (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).scheme ≤ S.dim
  rw [SchemeAlgebra.terminal_tower_underlying_scheme]
  exact h

private theorem pullback_boundary_length_1 (S : SchemeOverField.{u}) {X' : Scheme.{u}}
    (g : X' ⟶ S.scheme) : (SchemeConstructions.pullback_scheme_with_ideal_along S g).boundary.length = S.boundary.length := by
  show (List.map (fun D : S.scheme.IdealSheafData => D.comap g) S.boundary).length
      = S.boundary.length
  simp

private theorem pullback_boundary_eq_map_comap (U : SchemeOverField.{u}) {Y : Scheme.{u}}
    (qq : Y ⟶ Spec (CommRingCat.of U.base)) (h : Y ⟶ U.scheme)
    (L : List U.scheme.IdealSheafData) (hL : U.boundary = L) :
    (U.pullback_scheme_data Y qq h).boundary = L.map (fun Isr_100 => Isr_100.comap h) := by
  subst hL
  rfl

private theorem normalized_of_boundary_eq (U : SchemeOverField.{u}) (hU : U.theta_value_entry_nonvanishing)
    (L : List U.scheme.IdealSheafData) (hL : U.boundary = L) : (U.with_boundary L).theta_value_entry_nonvanishing := by
  subst hL
  exact hU

private theorem boundary_of_length_zero {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData)
    (b : BlowupSequence_1 X) (h : (SchemeTowerOver.to_scheme_tower b).SchemeTowerIdealConditions p I m E) (hb : b.length = 0) :
    ((SchemeTowerOver.to_scheme_tower b).ideal_sheaf_tower_of_centers p I m E h).length = 0 := hb

private theorem order_le_mult_of_admissible (T : SchemeOverField.{u}) (h : T.admissible_scheme_with_ideal) :
    ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞) := h

private theorem terminal_boundary_decomposition (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (E : (s.obj s.length).IdealSheafData)
    (inst : AlgebraicGeometry.LocallyOfFiniteType
      (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).structure_morphism_to_spec)
    (h : @ideal_sheaf_order_condition_1 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.structure_morphism_to_spec) hft (SchemeConstructions.terminal_ideal_sheaf_1 S s hft) (multiplicity_bound S.mult) E) :
    @ideal_sheaf_order_condition_1 (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).base
      (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).instField
      (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).scheme
      (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).structure_morphism_to_spec inst
      (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).ideal
      (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).mult E := h

private theorem pullback_scheme_condition (h_loc_6437 : ProperCenterCondition.{u})
    (S : SchemeOverField.{u})
    (hV : S.theta_value_entry_nonvanishing) (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (finite_place_sum : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 S.base S.structure_morphism_to_spec S.ideal S.mult finite_place_sum)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec)) :
    @ideal_sheaf_order_condition_1 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.structure_morphism_to_spec) hft (SchemeConstructions.terminal_ideal_sheaf_1 S s hft) (multiplicity_bound S.mult)
      (SchemeGeometry_1.terminal_transform s finite_place_sum) := by
  have := hV.charZero
  have := hV.smooth
  have := hV.membership_eq
  have := BlowupSequence_2.smooth_tower_stages h_loc_6437 S hV s s.length (le_refl s.length)
  have := hft
  have h1 : ideal_sheaf_order_condition_1 S.base (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length)
      S.mult (SchemeGeometry_1.iterated_ideal_transform s finite_place_sum s.length) :=
    proper_center_boundary_compatibility h_loc_6437 S hV hO finite_place_sum hH s s.length (le_refl s.length)
  rw [SchemeConstructions.terminal_ideal_eq_1, SchemeGeometry_1.terminal_transform_eq_iterate]
  exact BlowupSequence_2.positive_mark_ideal_resolution h_loc_6437 S.base
    (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length) S.mult hV.one_le_mult
    (fun x => SchemeConstructions.terminal_ideal_order_bound h_loc_6437 S hV hO s x)
    (SchemeGeometry_1.iterated_ideal_transform s finite_place_sum s.length) h1

private theorem smooth_pullback_tower_comparison (h_loc_5708 : boundary_resolution_condition_1.{u})
    (h_loc_6437 : ProperCenterCondition.{u}) (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    {X' : Scheme.{u}} (g : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth g]
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (t : IdealSheafTowerWithProjections (SchemeConstructions.pullback_scheme_with_ideal_along S g).structure_morphism_to_spec (SchemeConstructions.pullback_scheme_with_ideal_along S g).ideal
      (SchemeConstructions.pullback_scheme_with_ideal_along S g).mult (SchemeConstructions.pullback_scheme_with_ideal_along S g).boundary)
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_loc_16636 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (h_finite_37 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (SchemeConstructions.pullback_scheme_with_ideal_along S g).structure_morphism_to_spec))
    (finite_place_sum : (s.obj s.length).IdealSheafData)
    (h : @ideal_sheaf_order_condition_1 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.structure_morphism_to_spec) h_loc_16636 (SchemeConstructions.terminal_ideal_sheaf_1 S s h_loc_16636) (multiplicity_bound S.mult) finite_place_sum)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).theta_value_entry_nonvanishing) :
    @ideal_sheaf_order_condition_1 (SchemeConstructions.pullback_scheme_with_ideal_along S g).base (SchemeConstructions.pullback_scheme_with_ideal_along S g).instField
      (t.obj t.length) (t.proj t.length ≫ (SchemeConstructions.pullback_scheme_with_ideal_along S g).structure_morphism_to_spec) h_finite_37
      (SchemeConstructions.terminal_ideal_sheaf_1 (SchemeConstructions.pullback_scheme_with_ideal_along S g) t h_finite_37)
      (multiplicity_bound (SchemeConstructions.pullback_scheme_with_ideal_along S g).mult) (finite_place_sum.comap D.terminal_tower_map) := by
  have := hV.charZero
  have := BlowupSequence_2.smooth_tower_stages h_loc_6437 S hV s s.length (le_refl s.length)
  have := h_loc_16636
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (SchemeConstructions.terminal_stage_map S g s t D) :=
    SchemeConstructions.smooth_terminal_stage_map S g s t D
  have h_loc_21817 : AlgebraicGeometry.LocallyOfFiniteType
      (SchemeConstructions.terminal_stage_map S g s t D ≫ (s.proj s.length ≫ S.structure_morphism_to_spec)) := by
    rw [SchemeConstructions.pullback_tower_structure_map S g s t D]
    exact h_finite_37
  have key := h_loc_5708 S.base (s.obj s.length) (s.proj s.length ≫ S.structure_morphism_to_spec) (t.obj t.length)
    (SchemeConstructions.terminal_stage_map S g s t D) (SchemeConstructions.terminal_ideal_sheaf_1 S s h_loc_16636) (multiplicity_bound S.mult)
    (one_le_multiplicity_bound S.mult) finite_place_sum h
  exact @ideal_data_congr S.base S.instField (t.obj t.length)
    (SchemeConstructions.terminal_stage_map S g s t D ≫ (s.proj s.length ≫ S.structure_morphism_to_spec))
    (t.proj t.length ≫ (SchemeConstructions.pullback_scheme_with_ideal_along S g).structure_morphism_to_spec) h_loc_21817 h_finite_37
    ((SchemeConstructions.terminal_ideal_sheaf_1 S s h_loc_16636).comap (SchemeConstructions.terminal_stage_map S g s t D))
    (SchemeConstructions.terminal_ideal_sheaf_1 (SchemeConstructions.pullback_scheme_with_ideal_along S g) t h_finite_37)
    (finite_place_sum.comap (SchemeConstructions.terminal_stage_map S g s t D)) (finite_place_sum.comap (SchemeConstructions.terminal_stage_map S g s t D))
    (multiplicity_bound S.mult)
    (SchemeConstructions.pullback_tower_structure_map S g s t D)
    (SchemeConstructions.pullback_terminal_boundary_decomposition S g s t D h_loc_16636 h_finite_37 extra keep hVc) rfl key

private theorem normalized_pullback_tower_compatibility (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u})
    (S : SchemeOverField.{u}) {X' : Scheme.{u}} (g : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] (hV' : (SchemeConstructions.pullback_scheme_with_ideal_along S g).theta_value_entry_nonvanishing)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (t : IdealSheafTowerWithProjections (SchemeConstructions.pullback_scheme_with_ideal_along S g).structure_morphism_to_spec (SchemeConstructions.pullback_scheme_with_ideal_along S g).ideal
      (SchemeConstructions.pullback_scheme_with_ideal_along S g).mult (SchemeConstructions.pullback_scheme_with_ideal_along S g).boundary)
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_mem_1729 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (h_loc_18819 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (h_loc_16636 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (h_finite_37 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (SchemeConstructions.pullback_scheme_with_ideal_along S g).structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).theta_value_entry_nonvanishing) :
    (SchemeAlgebra.tower_terminal_scheme (SchemeConstructions.pullback_scheme_with_ideal_along S g) t h_finite_37
      (SchemeConstructions.transport_boundary_list S g s t D extra) keep).theta_value_entry_nonvanishing := by
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (SchemeConstructions.terminal_stage_map S g s t D) :=
    SchemeConstructions.smooth_terminal_stage_map S g s t D
  have h_loc_9611 : ((SchemeConstructions.pullback_scheme_with_ideal_along S g).hom_congruence_of_trace_nondegenerate t.boundary_tower_of_maximal t.length).theta_value_entry_nonvanishing :=
    SchemeOverField.theta_value_entry_nonvanishing.hom_congruence_of_trace_nondegenerate scheme_ideal_principle hV' t.boundary_tower_of_maximal t.length
      (t.le_boundary_tower_length (le_refl t.length))
  have h_loc_9268 := h_loc_9611.quasi_compact
  rw [SchemeOverField.stage_structure_morphism_2, IdealBoundarySequence.boundary_structure_map_eq,
    IdealSheafTowerWithProjections.boundary_tower_structure_map] at h_loc_9268
  have h_loc_897 : AlgebraicGeometry.QuasiCompact
      (SchemeConstructions.terminal_stage_map S g s t D ≫ (s.proj s.length ≫ S.structure_morphism_to_spec)) := by
    rw [SchemeConstructions.pullback_tower_structure_map S g s t D]
    exact h_loc_9268
  have hpb := @SchemeMorphisms.IdealSpecializationAxioms.scheme_condition_of_normalized_gap combine_arithmetic_bounds
    (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep) hVc (t.obj t.length)
    (SchemeConstructions.terminal_stage_map S g s t D ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec)
    (SchemeConstructions.terminal_stage_map S g s t D) eval2_smul_of_is_homogeneous h_loc_897 rfl
  have h_loc_17100 : ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).pullback_scheme_data (t.obj t.length)
      (SchemeConstructions.terminal_stage_map S g s t D ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec)
      (SchemeConstructions.terminal_stage_map S g s t D)).boundary
      = (extra ++ (s.boundary s.length).drop keep).map
          (fun Isr_100 => Isr_100.comap (SchemeConstructions.terminal_stage_map S g s t D)) :=
    pullback_boundary_eq_map_comap (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep)
      (SchemeConstructions.terminal_stage_map S g s t D ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec)
      (SchemeConstructions.terminal_stage_map S g s t D) _
      (SchemeAlgebra.terminal_boundary_bound S s h_loc_16636 extra keep)
  have h_loc_8084 : (extra ++ (s.boundary s.length).drop keep).map
        (fun Isr_100 => Isr_100.comap (SchemeConstructions.terminal_stage_map S g s t D))
      = SchemeConstructions.transport_boundary_list S g s t D extra ++ (t.boundary t.length).drop keep := by
    rw [List.map_append, List.map_drop, SchemeConstructions.terminal_boundary_eq_map S g s t D h_mem_1729 h_loc_18819]
  rw [← SchemeConstructions.pullback_boundary_prefix_compatibility S g s t D h_loc_16636 h_finite_37 extra keep hVc]
  exact normalized_of_boundary_eq _ hpb _ (h_loc_17100.trans h_loc_8084)

private theorem boundary_base_change_induction (h_loc_6437 : ProperCenterCondition.{u})
    (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u}) (h_le_66 : tower_scheme_resolution_condition.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T : SchemeOverField.{u}) (h_le_7061 : P T.dim) (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞)) (h_loc_13833 : S.dim ≤ T.dim)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (keep : ℕ) (decode_assignment E2 : (s.obj s.length).IdealSheafData)
    (hV1 : (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).theta_value_entry_nonvanishing)
    (hV2 : (SchemeAlgebra.tower_terminal_scheme S s hft [E2] keep).theta_value_entry_nonvanishing)
    (hR1 : @ideal_sheaf_order_condition_1 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.structure_morphism_to_spec) hft (SchemeConstructions.terminal_ideal_sheaf_1 S s hft) (multiplicity_bound S.mult) decode_assignment)
    (h_le_389 : @ideal_sheaf_order_condition_1 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.structure_morphism_to_spec) hft (SchemeConstructions.terminal_ideal_sheaf_1 S s hft) (multiplicity_bound S.mult) E2)
    (hsep : ∀ Isr_100 ∈ (s.boundary s.length).take keep,
      order_at_least_locus (s.ideal s.length) S.mult ∩ (Isr_100.support : Set ↥(s.obj s.length)) = ∅) :
    (SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S' _ i => A i S') S s [decode_assignment] keep
        0).boundary_tower_of_maximal.toBlowupSequence_1.isomorphic_blowup_sequences
      (SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S' _ i => A i S') S s [E2] keep
        0).boundary_tower_of_maximal.toBlowupSequence_1 := by
  classical
  have h_le_6682 : (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).dim ≤ T.dim :=
    le_trans (terminal_scheme_extra_boundary h_loc_6437 S hV s hft [decode_assignment] keep) h_loc_13833
  have h_le_2497 : (SchemeAlgebra.tower_terminal_scheme S s hft [E2] keep).dim ≤ T.dim :=
    le_trans (terminal_scheme_extra_boundary h_loc_6437 S hV s hft [E2] keep) h_loc_13833
  have hj1 : 0 < ([decode_assignment] ++ (s.boundary s.length).drop keep).length := by simp
  have hj2 : 0 < ([E2] ++ (s.boundary s.length).drop keep).length := by simp
  obtain ⟨h_loc_20576, hc1, -⟩ := SchemeConstructions.specialization_by_dimension_induction h_loc_6437 hinv T P A B 0 (hspec 0)
    (fun S' _ i => A i S') (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [decode_assignment] keep hft h_le_6682
    (hmono _ _ h_le_6682 h_le_7061) hV1 hj1 hsep
  obtain ⟨h_loc_10163, nor_101, -⟩ := SchemeConstructions.specialization_by_dimension_induction h_loc_6437 hinv T P A B 0 (hspec 0)
    (fun S' _ i => A i S') (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [E2] keep hft h_le_2497
    (hmono _ _ h_le_2497 h_le_7061) hV2 hj2 hsep
  rw [hc1, nor_101]
  by_cases eva_108 : (order_at_least_locus (s.ideal s.length) S.mult).Nonempty
  · have := hV.charZero
    have := BlowupSequence_2.smooth_tower_stages h_loc_6437 S hV s s.length (le_refl s.length)
    have := hft
    have hmax : NonemptyOrderLocus (s.ideal s.length) S.mult :=
      SchemeConstructions.proper_center_of_nonempty_order_locus h_loc_6437 S hV hO s eva_108
    have h_loc_18394 : (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).boundary
        = decode_assignment :: (s.boundary s.length).drop keep :=
      SchemeAlgebra.terminal_boundary_bound S s hft [decode_assignment] keep
    have hA1 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).structure_morphism_to_spec],
        ideal_sheaf_order_condition_1 (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).base
          (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).structure_morphism_to_spec
          (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).ideal
          (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).mult decode_assignment := by
      intro inst
      exact terminal_boundary_decomposition S s hft [decode_assignment] keep decode_assignment inst hR1
    have hA2 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).structure_morphism_to_spec],
        ideal_sheaf_order_condition_1 (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).base
          (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).structure_morphism_to_spec
          (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).ideal
          (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).mult E2 := by
      intro inst
      exact terminal_boundary_decomposition S s hft [decode_assignment] keep E2 inst h_le_389
    have h_loc_18956 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).structure_morphism_to_spec],
        ideal_multiplicity_condition (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).base
          (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).structure_morphism_to_spec
          (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).ideal
          (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep).mult := by
      intro inst
      rw [SchemeAlgebra.tower_finite_type_reduction, SchemeConstructions.terminal_scheme_with_extra_boundary, SchemeConstructions.terminal_ideal_eq_1]
      exact h_le_66 S.base (s.obj s.length) (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length)
        S.mult hV.one_le_mult hmax
    have h_loc_5482 := SchemeMorphisms_1.initial_boundary_compatibility combine_arithmetic_bounds P hmono (A 0) B (hspec 0)
      (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep) hV1 (hmono _ _ h_le_6682 h_le_7061)
      (order_le_mult_of_admissible _
        (SchemeConstructions.normalized_scheme_center h_loc_6437 S hV hV.one_le_mult hO s hft [decode_assignment] keep hV1))
      (fun _ => SchemeConstructions.boundary_sequence_finite_type_criterion h_loc_6437 S hV hV.one_le_mult hO s hft [decode_assignment] keep hV1)
      h_loc_18956 ((s.boundary s.length).drop keep) decode_assignment E2 h_loc_18394 hV2 hA1 hA2
    refine IdealSheafTowerWithProjections.append_terminal_ideal_tower s _ _ hinv ?_
    exact BlowupSequence_1.isomorphic_blowup_sequences.trans
      (SchemeTowerOver.tower_of_centers_compatible
        (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep)).toBlowupSequence_1)
      (BlowupSequence_1.isomorphic_blowup_sequences.trans h_loc_5482
        (BlowupSequence_1.isomorphic_blowup_sequences.symm
          (SchemeTowerOver.tower_of_centers_compatible
            (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [E2] keep)).toBlowupSequence_1)))
  · have hempty : order_at_least_locus (s.ideal s.length) S.mult = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp eva_108
    have level_ne_one : (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep)).length = 0 :=
      SchemeConstructions.terminal_ideal_order_bound_1 h_loc_6437 P 0 (A 0) B (hspec 0) S hV hV.one_le_mult hO s hft
        [decode_assignment] keep (hmono _ _ h_le_6682 h_le_7061) hV1 hj1 hempty
    have exc_100 : (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [E2] keep)).length = 0 :=
      SchemeConstructions.terminal_ideal_order_bound_1 h_loc_6437 P 0 (A 0) B (hspec 0) S hV hV.one_le_mult hO s hft
        [E2] keep (hmono _ _ h_le_2497 h_le_7061) hV2 hj2 hempty
    have e1 := IdealSheafTowerWithProjections.extend_terminal_ideal_tower s _ hinv
      (boundary_of_length_zero (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length) S.mult
        (s.boundary s.length) (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [decode_assignment] keep)).toBlowupSequence_1
        h_loc_20576 level_ne_one)
    have e2 := IdealSheafTowerWithProjections.extend_terminal_ideal_tower s _ hinv
      (boundary_of_length_zero (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length) S.mult
        (s.boundary s.length) (A 0 (SchemeAlgebra.tower_terminal_scheme S s hft [E2] keep)).toBlowupSequence_1
        h_loc_10163 exc_100)
    exact BlowupSequence_1.isomorphic_blowup_sequences.trans e1 (BlowupSequence_1.isomorphic_blowup_sequences.symm e2)

theorem specialization_of_downward_closed (h_loc_6437 : ProperCenterCondition.{u}) (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u})
    (h_le_66 : tower_scheme_resolution_condition.{u}) (h_loc_5708 : boundary_resolution_condition_1.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T : SchemeOverField.{u}) (h_le_7061 : P T.dim)
    (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞)) (h_loc_13833 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 S.base S.structure_morphism_to_spec S.ideal S.mult H)
    (h_arg_9574 : ideal_sheaves_over_field S.structure_morphism_to_spec [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.Flat q] [AlgebraicGeometry.Surjective q]
    (hV' : (SchemeConstructions.pullback_scheme_with_ideal_along S q).theta_value_entry_nonvanishing) (h_le_52 : (SchemeConstructions.pullback_scheme_with_ideal_along S q).dim ≤ T.dim)
    (H' : (SchemeConstructions.pullback_scheme_with_ideal_along S q).scheme.IdealSheafData)
    (h_le_7456 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (SchemeConstructions.pullback_scheme_with_ideal_along S q).structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 (SchemeConstructions.pullback_scheme_with_ideal_along S q).base (SchemeConstructions.pullback_scheme_with_ideal_along S q).structure_morphism_to_spec
        (SchemeConstructions.pullback_scheme_with_ideal_along S q).ideal (SchemeConstructions.pullback_scheme_with_ideal_along S q).mult H')
    (h_arg_14400 : ideal_sheaves_over_field (SchemeConstructions.pullback_scheme_with_ideal_along S q).structure_morphism_to_spec [H']) :
    scheme_data_compatible q
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S' _ i => A i S') (SchemeConstructions.pullback_scheme_with_ideal_along S q)
        H').boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S' _ i => A i S') S H).boundary_tower_of_maximal.toBlowupSequence_1 := by
  classical
  have h_loc_12522 := pullback_order_bound S q hV hO
  have h_loc_6009 : (SchemeConstructions.pullback_scheme_with_ideal_along S q).boundary.length = S.boundary.length :=
    pullback_boundary_length_1 S q
  have key : ∀ n : ℕ, n ≤ S.boundary.length →
      scheme_data_compatible q
        (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) n).boundary_tower_of_maximal.toBlowupSequence_1
        (transformed_ideal_tower_1 hinv T A S n).boundary_tower_of_maximal.toBlowupSequence_1 := by
    intro n
    induction n with
    | zero =>
        intro _
        exact scheme_data_compatible_of_length_zero q _ _
          (initial_boundary_tower_length_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q))
          (initial_boundary_tower_length_1 hinv T A S)
    | succ m ih =>
        intro hm
        have hm' : m < S.boundary.length := lt_of_lt_of_le (Nat.lt_succ_self m) hm
        have D := (ih (le_of_lt hm')).tower_map_condition
        have h_loc_16636 := BlowupSequence_2.projection_locally_of_finite_type h_loc_6437 S hV
          (transformed_ideal_tower_1 hinv T A S m) (transformed_ideal_tower_1 hinv T A S m).length le_rfl
        have h_finite_37 := BlowupSequence_2.projection_locally_of_finite_type h_loc_6437
          (SchemeConstructions.pullback_scheme_with_ideal_along S q) hV' (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) m)
          (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) m).length le_rfl
        have hdim : (SchemeAlgebra.tower_terminal_scheme S (transformed_ideal_tower_1 hinv T A S m) h_loc_16636
            ([] : List ((transformed_ideal_tower_1 hinv T A S m).obj
              (transformed_ideal_tower_1 hinv T A S m).length).IdealSheafData) 0).dim ≤ T.dim :=
          le_trans (terminal_scheme_extra_boundary h_loc_6437 S hV (transformed_ideal_tower_1 hinv T A S m) h_loc_16636 [] 0) h_loc_13833
        have h_loc_22232 : (SchemeAlgebra.tower_terminal_scheme (SchemeConstructions.pullback_scheme_with_ideal_along S q)
            (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) m) h_finite_37
            ([] : List ((transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) m).obj
              (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) m).length).IdealSheafData)
            0).dim ≤ T.dim :=
          le_trans (terminal_scheme_extra_boundary h_loc_6437 (SchemeConstructions.pullback_scheme_with_ideal_along S q) hV'
            (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) m) h_finite_37 [] 0) h_le_52
        have hres := SchemeConstructions.specialization_boundary_induction S q (transformed_ideal_tower_1 hinv T A S m)
          (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) m) D h_loc_6437 hinv T P A B m (hspec m)
          (fun S' _ i => A i S') (fun _ _ _ => rfl) [] 0 h_loc_16636 h_finite_37 hV hV.one_le_mult hO
          (locally_noetherian_tower_obj h_loc_6437 S hV (transformed_ideal_tower_1 hinv T A S m)) hV' h_loc_12522
          (locally_noetherian_tower_obj h_loc_6437 (SchemeConstructions.pullback_scheme_with_ideal_along S q) hV'
            (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) m))
          hdim (hmono _ _ hdim h_le_7061)
          (terminal_scheme_empty_boundary h_loc_6437 S hV (transformed_ideal_tower_1 hinv T A S m) h_loc_16636)
          (terminal_boundary_drop_zero_length S (transformed_ideal_tower_1 hinv T A S m) m hm')
          (terminal_order_disjoint_take_zero S (transformed_ideal_tower_1 hinv T A S m))
          h_loc_22232 (hmono _ _ h_loc_22232 h_le_7061)
          (terminal_scheme_empty_boundary h_loc_6437 (SchemeConstructions.pullback_scheme_with_ideal_along S q) hV'
            (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) m) h_finite_37)
          (terminal_boundary_drop_zero_length (SchemeConstructions.pullback_scheme_with_ideal_along S q)
            (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) m) m (by rw [h_loc_6009]; exact hm'))
          (terminal_order_disjoint_take_zero (SchemeConstructions.pullback_scheme_with_ideal_along S q)
            (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) m))
        have e1 : transformed_ideal_tower_1 hinv T A S (m + 1)
            = SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S' _ i => A i S') S
              (transformed_ideal_tower_1 hinv T A S m) [] 0 m :=
          SchemeAlgebra.boundary_specialization_induction_step hinv T (fun S' _ i => A i S') S m
        have e2 : transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) (m + 1)
            = SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S' _ i => A i S') (SchemeConstructions.pullback_scheme_with_ideal_along S q)
              (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) m) [] 0 m :=
          SchemeAlgebra.boundary_specialization_induction_step hinv T (fun S' _ i => A i S') (SchemeConstructions.pullback_scheme_with_ideal_along S q) m
        rw [e1, e2]
        exact hres.elim fun D' => D'.blowup_sequence_pullback_compatibility
  have h_loc_22358 := BlowupSequence_2.projection_locally_of_finite_type h_loc_6437 S hV
    (transformed_ideal_tower_1 hinv T A S S.boundary.length)
    (transformed_ideal_tower_1 hinv T A S S.boundary.length).length le_rfl
  have h_finite_68 := BlowupSequence_2.projection_locally_of_finite_type h_loc_6437 (SchemeConstructions.pullback_scheme_with_ideal_along S q) hV'
    (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length)
    (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length).length le_rfl
  have hTS := induction_of_splitting_height h_loc_6437 hinv P hmono A B hspec T h_le_7061 S hV hO
    h_loc_13833 H h_arg_9574 S.boundary.length le_rfl
  have h_loc_13214 := induction_of_splitting_height h_loc_6437 hinv P hmono A B hspec T h_le_7061
    (SchemeConstructions.pullback_scheme_with_ideal_along S q) hV' h_loc_12522 h_le_52 H' h_arg_14400 (SchemeConstructions.pullback_scheme_with_ideal_along S q).boundary.length le_rfl
  rw [h_loc_6009] at h_loc_13214
  have h_loc_19276 := proper_center_of_order_condition h_loc_6437 S hV hO H
    (@hH hV.membership_eq) (transformed_ideal_tower_1 hinv T A S S.boundary.length) hTS.2.2
    (transformed_ideal_tower_1 hinv T A S S.boundary.length).length le_rfl
  rw [← SchemeGeometry_1.terminal_transform_eq_iterate] at h_loc_19276
  have h_loc_7312 := BlowupSequence_2.tower_boundary_extension h_loc_6437 S hV
    (transformed_ideal_tower_1 hinv T A S S.boundary.length) h_loc_22358
    [SchemeGeometry_1.terminal_transform (transformed_ideal_tower_1 hinv T A S S.boundary.length) H]
    S.boundary.length h_loc_19276
  have h_loc_6716 := proper_center_of_order_condition h_loc_6437 (SchemeConstructions.pullback_scheme_with_ideal_along S q) hV' h_loc_12522 H'
    (@h_le_7456 hV'.membership_eq)
    (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length) h_loc_13214.2.2
    (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length).length le_rfl
  rw [← SchemeGeometry_1.terminal_transform_eq_iterate, h_loc_6009] at h_loc_6716
  have h_loc_14571 := BlowupSequence_2.tower_boundary_extension h_loc_6437 (SchemeConstructions.pullback_scheme_with_ideal_along S q) hV'
    (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length) h_finite_68
    [SchemeGeometry_1.terminal_transform
      (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length) H']
    S.boundary.length h_loc_6716
  rw [SchemeAlgebra.invariant_tower_eq_extension, SchemeAlgebra.invariant_tower_eq_extension, h_loc_6009]
  have D := (key S.boundary.length le_rfl).tower_map_condition
  have h_loc_24440 : (SchemeAlgebra.tower_terminal_scheme S (transformed_ideal_tower_1 hinv T A S S.boundary.length) h_loc_22358
      [SchemeGeometry_1.terminal_transform (transformed_ideal_tower_1 hinv T A S S.boundary.length) H]
      S.boundary.length).dim ≤ T.dim :=
    le_trans (terminal_scheme_extra_boundary h_loc_6437 S hV (transformed_ideal_tower_1 hinv T A S S.boundary.length) h_loc_22358
      [SchemeGeometry_1.terminal_transform (transformed_ideal_tower_1 hinv T A S S.boundary.length) H]
      S.boundary.length) h_loc_13833
  have h_loc_578 := normalized_pullback_tower_compatibility combine_arithmetic_bounds S q hV'
    (transformed_ideal_tower_1 hinv T A S S.boundary.length)
    (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length) D
    (locally_noetherian_tower_obj h_loc_6437 S hV (transformed_ideal_tower_1 hinv T A S S.boundary.length))
    (locally_noetherian_tower_obj h_loc_6437 (SchemeConstructions.pullback_scheme_with_ideal_along S q) hV'
      (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length))
    h_loc_22358 h_finite_68
    [SchemeGeometry_1.terminal_transform (transformed_ideal_tower_1 hinv T A S S.boundary.length) H]
    S.boundary.length h_loc_7312
  have h_loc_8697 : (SchemeAlgebra.tower_terminal_scheme (SchemeConstructions.pullback_scheme_with_ideal_along S q)
      (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length) h_finite_68
      (SchemeConstructions.transport_boundary_list S q (transformed_ideal_tower_1 hinv T A S S.boundary.length)
        (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length) D
        [SchemeGeometry_1.terminal_transform (transformed_ideal_tower_1 hinv T A S S.boundary.length) H])
      S.boundary.length).dim ≤ T.dim :=
    le_trans (terminal_scheme_extra_boundary h_loc_6437 (SchemeConstructions.pullback_scheme_with_ideal_along S q) hV'
      (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length) h_finite_68 _
      S.boundary.length) h_le_52
  have h_le_4222 := SchemeConstructions.specialization_boundary_induction S q
      (transformed_ideal_tower_1 hinv T A S S.boundary.length)
      (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length) D h_loc_6437 hinv T P A B 0
      (hspec 0) (fun S' _ i => A i S') (fun _ _ _ => rfl)
      [SchemeGeometry_1.terminal_transform (transformed_ideal_tower_1 hinv T A S S.boundary.length) H]
      S.boundary.length
      h_loc_22358 h_finite_68 hV hV.one_le_mult hO
      (locally_noetherian_tower_obj h_loc_6437 S hV (transformed_ideal_tower_1 hinv T A S S.boundary.length)) hV' h_loc_12522
      (locally_noetherian_tower_obj h_loc_6437 (SchemeConstructions.pullback_scheme_with_ideal_along S q) hV'
        (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length))
      h_loc_24440 (hmono _ _ h_loc_24440 h_le_7061) h_loc_7312 (by simp)
      (terminal_order_locus_disjoint_boundary_prefix S (transformed_ideal_tower_1 hinv T A S S.boundary.length) S.boundary.length hTS.1)
      h_loc_8697 (hmono _ _ h_loc_8697 h_le_7061) h_loc_578 (by simp)
      (terminal_order_locus_disjoint_boundary_prefix (SchemeConstructions.pullback_scheme_with_ideal_along S q)
        (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length) S.boundary.length
        h_loc_13214.1)
  have h_loc_19302 := pullback_scheme_condition h_loc_6437 S hV hO H hH
    (transformed_ideal_tower_1 hinv T A S S.boundary.length) h_loc_22358
  have h_loc_666 := pullback_scheme_condition h_loc_6437 (SchemeConstructions.pullback_scheme_with_ideal_along S q) hV' h_loc_12522 H' h_le_7456
    (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length) h_finite_68
  have h_loc_6600 := smooth_pullback_tower_comparison h_loc_5708 h_loc_6437 S hV q
    (transformed_ideal_tower_1 hinv T A S S.boundary.length)
    (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length) D h_loc_22358 h_finite_68
    (SchemeGeometry_1.terminal_transform (transformed_ideal_tower_1 hinv T A S S.boundary.length) H) h_loc_19302
    [SchemeGeometry_1.terminal_transform (transformed_ideal_tower_1 hinv T A S S.boundary.length) H]
    S.boundary.length h_loc_7312
  have he := boundary_base_change_induction h_loc_6437 combine_arithmetic_bounds h_le_66 hinv P hmono A B hspec T h_le_7061
    (SchemeConstructions.pullback_scheme_with_ideal_along S q) hV' h_loc_12522 h_le_52
    (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length) h_finite_68 S.boundary.length
    ((SchemeGeometry_1.terminal_transform (transformed_ideal_tower_1 hinv T A S S.boundary.length) H).comap D.terminal_tower_map)
    (SchemeGeometry_1.terminal_transform
      (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length) H')
    h_loc_578 h_loc_14571 h_loc_6600 h_loc_666
    (terminal_order_locus_disjoint_boundary_prefix (SchemeConstructions.pullback_scheme_with_ideal_along S q)
      (transformed_ideal_tower_1 hinv T A (SchemeConstructions.pullback_scheme_with_ideal_along S q) S.boundary.length) S.boundary.length h_loc_13214.1)
  exact h_le_4222.elim fun D' => scheme_data_compatible.scheme_data_compatible_of_equivalent D'.blowup_sequence_pullback_compatibility he

end SchemeModification

end SchemeGeometry_7

end
