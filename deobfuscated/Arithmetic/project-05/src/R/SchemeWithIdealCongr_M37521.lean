import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.BlowupChartCoordinateApply_M68617
import R.RestrictCoordinateIdeal_M86799
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.ExistsBoundaryCoordinateChart_M37355
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.ExistsAffineOpenNeighborhood_M95754
import R.PlaneInterpolationBound_M40628
import R.OrderLocusSubsetSupport_M99909
import R.MatrixMeasureMulLe_M80962
import R.ChartCoordinateConditionIff_M88869
import R.NonemptyOrderLocus_M10459
import R.IdealSheafMulMono_M23363
import R.StableUnderBaseChangedEndomorphism_M91027
import R.AppendObjRight_M78032
import R.EventuallySiegelFamilyEstimate_M11996
import R.SurjectiveOfFiniteLocalIdeals_M69294
import R.IdealSpecializationAxioms_M37858
import R.StageSupportSubset_M59956
import R.CubicSplittingHeightTransfer_M17238
import R.FiniteTypeSchemeReduction_M23214
import R.ProjectionLocallyOfFiniteType_M62783
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.EmptyOrderLocusComap_M47902
import R.GapIdealCenterAdmissibility_M35643
import R.ProperCenterCondition_M47130
import R.ProperCenterBoundaryCompatibility_M89651
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

private theorem relative_filtration_of_eq_one (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (pp : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth pp]
    [AlgebraicGeometry.LocallyOfFiniteType pp] (I : X.IdealSheafData) (m : ℕ) (hm : m = 1) :
    relative_ideal_filtration k pp I m = I := by
  subst hm
  exact relative_ideal_filtration_one k pp I

private theorem scheme_with_ideal_congr {k : Type u} [Field k] {X : Scheme.{u}}
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData}
    (hp : p = p') (hI : I = I') (hm : m = m') (hE : E = E') :
    SchemeOverField.mk k X p I m E = SchemeOverField.mk k X p' I' m' E' := by
  subst hp
  subst hI
  subst hm
  subst hE
  rfl

private theorem terminal_projection_comp_structure (S : SchemeOverField.{u}) :
    (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).proj
        (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length ≫ S.structure_morphism_to_spec
      = S.structure_morphism_to_spec :=
  Category.id_comp S.structure_morphism_to_spec

private theorem terminal_tower_extra_boundary (S : SchemeOverField.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).proj
        (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length ≫ S.structure_morphism_to_spec))
    (extra : List ((ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).obj
      (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (SchemeAlgebra.tower_terminal_scheme S (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary) hft
      extra keep).structure_morphism_to_spec = S.structure_morphism_to_spec := by
  rw [SchemeAlgebra.terminal_scheme_property]
  exact terminal_projection_comp_structure S

private theorem terminal_structure_map_comp (S : SchemeOverField.{u}) (hcz : CharZero S.base)
    (h1 : S.mult = 1)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).proj
        (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length ≫ S.structure_morphism_to_spec))
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth
      ((ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).proj
        (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length ≫ S.structure_morphism_to_spec))
    (extra : List ((ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).obj
      (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (SchemeAlgebra.tower_terminal_scheme S (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary) hft
      extra keep).ideal = S.ideal := by
  have := hcz
  have := hft
  have := eval2_smul_of_is_homogeneous
  rw [SchemeConstructions.terminal_scheme_with_extra_boundary]
  exact Eq.trans
    (relative_filtration_of_eq_one S.base
      ((ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).proj
        (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length ≫ S.structure_morphism_to_spec)
      ((ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).ideal
        (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length) S.mult h1)
    (constant_tower_ideal S.structure_morphism_to_spec S.ideal S.mult S.boundary
      (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length)

private theorem terminal_boundary_extension (S : SchemeOverField.{u}) (h1 : S.mult = 1)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).proj
        (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length ≫ S.structure_morphism_to_spec))
    (extra : List ((ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).obj
      (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (SchemeAlgebra.tower_terminal_scheme S (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary) hft
      extra keep).mult = 1 := by
  rw [SchemeAlgebra.tower_finite_type_reduction, h1]
  exact multiplicity_bound_one

private theorem tower_extra_boundary (S : SchemeOverField.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).proj
        (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length ≫ S.structure_morphism_to_spec))
    (extra : List ((ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).obj
      (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length).IdealSheafData) :
    (SchemeAlgebra.tower_terminal_scheme S (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary) hft
      extra S.boundary.length).boundary = extra := by
  have hB : (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).boundary
      (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length = S.boundary :=
    constant_tower_boundary S.structure_morphism_to_spec S.ideal S.mult S.boundary
      (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length
  have h_loc_14014 : List.drop S.boundary.length
      ((ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).boundary
        (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length) = [] := by
    rw [hB]
    simp
  rw [SchemeAlgebra.terminal_boundary_bound, h_loc_14014]
  exact List.append_nil extra

private theorem tower_final_projection_condition {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (t : IdealSheafTowerWithProjections
      ((ideal_sheaf_tower p I m E).proj (ideal_sheaf_tower p I m E).toSchemeTowerOver.length ≫ p)
      ((ideal_sheaf_tower p I m E).ideal (ideal_sheaf_tower p I m E).toSchemeTowerOver.length) m
      ((ideal_sheaf_tower p I m E).boundary (ideal_sheaf_tower p I m E).toSchemeTowerOver.length))
    (hinv : IdealSheafLocusInvariance.{u}) :
    ((ideal_sheaf_tower p I m E).append_reindexed_tower_maps t hinv).blowup_sequence_of_tower_with_centers.isomorphic_blowup_sequences t.blowup_sequence_of_tower_with_centers := by
  have h_loc_3471 := IdealSheafTowerWithProjections.tower_terminal_structure p I m E t hinv
  have e1 := IdealSheafTowerWithProjections.maximal_boundary_tower ((ideal_sheaf_tower p I m E).append_reindexed_tower_maps t hinv)
  have e2 := IdealSheafTowerWithProjections.maximal_boundary_tower t
  rw [e1, e2] at h_loc_3471
  exact h_loc_3471

private theorem ideal_order_one_condition (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData)
    (h_loc_11950 : ∀ x : ↥P, ideal_order_at A x ≤ ((1 : ℕ) : ℕ∞)) :
    relative_differential_ideal k p A = ⊤ := by
  have hempty : order_at_least_locus A 2 = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have h2 : ((2 : ℕ) : ℕ∞) ≤ ideal_order_at A x := (mem_order_at_least_locus A 2 x).1 hx
    have h21 : ((2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := le_trans h2 (h_loc_11950 x)
    have h_ne_zero_751 : (2 : ℕ) ≤ 1 := by exact_mod_cast h21
    omega
  have h := order_locus_iterate k p A (r := 1) (m := 2) (by norm_num)
  rw [hempty] at h
  have h1 : order_at_least_locus (iterate_ideal_sheaf_1 k p 1 A) 1 = ∅ := h
  have h_loc_11490 : relative_differential_ideal k p A = iterate_ideal_sheaf_1 k p 1 A := rfl
  rw [h_loc_11490]
  refine (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty _).2 ?_
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hy1 : y ∈ order_at_least_locus (iterate_ideal_sheaf_1 k p 1 A) 1 :=
    (order_one_locus_iff_support _ y).2 hy
  rw [h1] at hy1
  exact hy1

private theorem ideal_order_condition_of_mult_one (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : m = 1)
    (h_loc_11950 : ∀ x : ↥P, ideal_order_at A x ≤ ((1 : ℕ) : ℕ∞)) :
    ideal_multiplicity_condition k p A m := by
  subst hm
  unfold SchemeGeometry_7.ideal_multiplicity_condition
  rw [ideal_order_one_condition k p A h_loc_11950]
  have parabolic_automorphism_and_mul_inv : ideal_sheaf_transform k p A 1 = A := rfl
  rw [parabolic_automorphism_and_mul_inv]
  simp

private theorem etale_chart_restriction {X Y : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : Y.Opens} {n : ℕ} (c : EtaleCoordinateChart p U n)
    (φ : (V : Scheme.{u}) ⟶ (U : Scheme.{u}))
    (hcs : (φ ≫ c.map) ≫ structure_morphism k n = V.ι ≫ q)
    (he : AlgebraicGeometry.Etale (φ ≫ c.map)) (S : Finset (Fin n)) :
    (⟨φ ≫ c.map, hcs, he⟩ : EtaleCoordinateChart q V n).coordinate_stratum_ideal_1 S = (c.coordinate_stratum_ideal_1 S).comap φ := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap]
  show (coordinate_ideal_sheaf k n S).comap (φ ≫ c.map)
      = ((coordinate_ideal_sheaf k n S).comap c.map).comap φ
  rw [Scheme.IdealSheafData.comap_comp]

theorem ideal_order_on_support {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A D : P.IdealSheafData)
    (h_loc_84 : ∀ x : ↥P, x ∈ D.support →
      ∃ (U : P.Opens) (n : ℕ) (c : EtaleCoordinateChart p U n) (j : Fin n),
        x ∈ U ∧ restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 ({j} : Finset (Fin n)))
    (hDA : D ≤ A) :
    ideal_sheaf_order_condition_1 k p A 1 D := by
  intro x
  by_cases hx : x ∈ D.support
  · obtain ⟨U, n, c, j, hxU, h_loc_18213⟩ := h_loc_84 x hx
    obtain ⟨V, h_loc_11180, hxV, hVU⟩ :
        ∃ V : P.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x ∈ V ∧ V ≤ U :=
      exists_isAffineOpen_mem_and_subset hxU
    refine ⟨V, h_loc_11180, hxV, Or.inr ⟨n, c.exists_algebraically_closed_lift hVU, j, ?_, ?_⟩⟩
    · exact restrict_coordinate_ideal hVU c D ({j} : Finset (Fin n)) h_loc_18213
    · rw [coordinate_mem_iff_stratum_le,
        ← restrict_coordinate_ideal hVU c D ({j} : Finset (Fin n)) h_loc_18213,
        restrict_ideal_sheaf_eq_comap_1, restrict_ideal_sheaf_eq_comap_1]
      exact Scheme.IdealSheafData.comap_mono _ hDA
  · have hclosed : IsClosed ((D.support : Set ↥P)) := D.support.isClosed
    obtain ⟨V, h_loc_11180, hxV, hVW⟩ :
        ∃ V : P.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x ∈ V ∧
          V ≤ (⟨((D.support : Set ↥P))ᶜ, hclosed.isOpen_compl⟩ : P.Opens) :=
      exists_isAffineOpen_mem_and_subset hx
    have hdisj : Disjoint ((D.support : Set ↥P)) ((V : Set ↥P)) := by
      rw [Set.disjoint_right]
      intro y hyV h_mem_1263
      exact (hVW hyV) h_mem_1263
    have htop : restrict_ideal_sheaf D V = ⊤ :=
      (SchemeGeometry_7.restrict_eq_top_iff_disjoint_support _ _).mpr
        (fun y hyV h_mem_1263 => Set.disjoint_left.mp hdisj h_mem_1263 hyV)
    refine ⟨V, h_loc_11180, hxV, Or.inl ⟨?_, htop⟩⟩
    rw [Set.disjoint_left]
    intro y hy hyV
    have h1 : y ∈ D.support :=
      (one_le_ideal_order_iff_mem_support D y).1
        (le_trans ((one_le_ideal_order_iff_mem_support A y).2 ((order_one_locus_iff_support A y).1 hy))
          (ideal_order_antitone_2 hDA y))
    exact (Set.disjoint_left.mp hdisj h1) hyV

theorem ideal_sheaf_order_condition_1.pullback_order_one_condition {k : Type u} [Field k] [CharZero k]
    {P P' : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] {A H : P.IdealSheafData}
    (hH : ideal_sheaf_order_condition_1 k p A 1 H) (g : P' ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (hg : SchemeConstructions_1.cubic_splitting_scheme_morphism_condition g) :
    ideal_sheaf_order_condition_1 k (g ≫ p) (A.comap g) 1 (H.comap g) := by
  have : AlgebraicGeometry.Smooth (g ≫ p) := inferInstance
  intro x'
  obtain ⟨U₀, h_arg_9068, h_loc_16264⟩ := hg x'
  have := h_loc_16264
  obtain ⟨U, _, hxU, h_mem_2233⟩ := hH (g.base x')
  have h_mem_402 : x' ∈ (g ⁻¹ᵁ U) := hxU
  obtain ⟨V, h_loc_11180, hxV, hVW⟩ :
      ∃ V : P'.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x' ∈ V ∧ V ≤ U₀ ⊓ (g ⁻¹ᵁ U) :=
    exists_isAffineOpen_mem_and_subset (⟨h_arg_9068, h_mem_402⟩ : x' ∈ U₀ ⊓ (g ⁻¹ᵁ U))
  have h_le_2878 : V ≤ U₀ := le_trans hVW inf_le_left
  have h_le_1752 : V ≤ (g ⁻¹ᵁ U) := le_trans hVW inf_le_right
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = P'.homOfLE h_le_1752 ≫ (g ∣_ U) := ⟨_, rfl⟩
  have hfac : V.ι ≫ g = φ ≫ U.ι := by
    rw [hφ, Category.assoc, morphismRestrict_ι, ← Category.assoc, P'.homOfLE_ι]
  have h_loc_22006 : AlgebraicGeometry.IsOpenImmersion (V.ι ≫ g) := by
    have hrw : V.ι ≫ g = P'.homOfLE h_le_2878 ≫ (U₀.ι ≫ g) := by
      rw [← Category.assoc, P'.homOfLE_ι]
    rw [hrw]
    infer_instance
  have : AlgebraicGeometry.IsOpenImmersion (φ ≫ U.ι) := by
    rw [← hfac]
    exact h_loc_22006
  have : AlgebraicGeometry.IsOpenImmersion φ :=
    AlgebraicGeometry.IsOpenImmersion.of_comp φ U.ι
  have : AlgebraicGeometry.Etale φ := inferInstance
  have h_loc_14940 : ∀ J : P.IdealSheafData,
      restrict_ideal_sheaf (J.comap g) V = (restrict_ideal_sheaf J U).comap φ := by
    intro J
    rw [restrict_ideal_sheaf_eq_comap_1, restrict_ideal_sheaf_eq_comap_1, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, hfac]
  refine ⟨V, h_loc_11180, hxV, ?_⟩
  rcases h_mem_2233 with ⟨hdisj, htop⟩ | ⟨n, c, j, h_loc_18213, parabolic_automorphism_and_mul_inv⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [order_at_least_locus_comap_smooth k p g A 1, Set.disjoint_left]
      intro y hy hyV
      exact (Set.disjoint_left.mp hdisj hy) (h_le_1752 hyV)
    · rw [h_loc_14940 H, htop]
      simp
  · have := c.scheme_compatibility_2
    have hcs : (φ ≫ c.map) ≫ structure_morphism k n = V.ι ≫ (g ≫ p) := by
      rw [Category.assoc, c.scheme_relation, ← Category.assoc, ← hfac, Category.assoc]
    have he : AlgebraicGeometry.Etale (φ ≫ c.map) := inferInstance
    refine Or.inr ⟨n, ⟨φ ≫ c.map, hcs, he⟩, j, ?_, ?_⟩
    · rw [h_loc_14940 H, h_loc_18213, etale_chart_restriction c φ hcs he]
    · rw [coordinate_mem_iff_stratum_le, etale_chart_restriction c φ hcs he, h_loc_14940 A]
      exact Scheme.IdealSheafData.comap_mono _ ((coordinate_mem_iff_stratum_le k p A c j).1 parabolic_automorphism_and_mul_inv)

private theorem tower_terminal_locally_of_finite_type (h_loc_6437 : ProperCenterCondition.{u})
    (S : SchemeOverField.{u}) (h_mem_2400 : S.theta_value_entry_nonvanishing)
    (h_loc_11950 : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).proj
        (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length ≫ S.structure_morphism_to_spec))
    (L : List ((ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).obj
      (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) (D : SchemeOverField.{u})
    (h_loc_10294 : SchemeAlgebra.tower_terminal_scheme S
      (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary) hft L keep = D)
    (h_loc_10553 : D.theta_value_entry_nonvanishing) :
    ∀ h_finite_74 : AlgebraicGeometry.LocallyOfFiniteType D.structure_morphism_to_spec, D.finite_type_ideal_condition h_finite_74 := by
  subst h_loc_10294
  intro h_finite_74
  exact SchemeConstructions.boundary_sequence_finite_type_criterion h_loc_6437 S h_mem_2400 h_mem_2400.one_le_mult h_loc_11950
    (ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary) hft L keep h_loc_10553

private theorem smooth_scheme_ideal_condition (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (exists_preimage_of_mem_degree_zero B : scheme_parameter_type.{u})
    (h_loc_1807 : BoundaryBaseChangeCompatibility P 0 exists_preimage_of_mem_degree_zero B) (S : SchemeOverField.{u})
    [CharZero S.base] [AlgebraicGeometry.Smooth S.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType S.structure_morphism_to_spec]
    (h_mem_2400 : S.theta_value_entry_nonvanishing) (hP : P S.dim)
    (h_loc_11950 : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hm1 : S.mult = 1) (H₁ H₂ : S.scheme.IdealSheafData) (noe_100 : S.boundary = [H₁])
    (hD : ∀ h_finite_74 : AlgebraicGeometry.LocallyOfFiniteType S.structure_morphism_to_spec, S.finite_type_ideal_condition h_finite_74)
    (hV₂ : (S.with_boundary [H₂]).theta_value_entry_nonvanishing)
    (hH₁ : ideal_sheaf_order_condition_1 S.base S.structure_morphism_to_spec S.ideal S.mult H₁)
    (hH₂ : ideal_sheaf_order_condition_1 S.base S.structure_morphism_to_spec S.ideal S.mult H₂) :
    (exists_preimage_of_mem_degree_zero S).toBlowupSequence_1.isomorphic_blowup_sequences (exists_preimage_of_mem_degree_zero (S.with_boundary [H₂])).toBlowupSequence_1 := by
  have h_le_66 : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structure_morphism_to_spec],
      ideal_multiplicity_condition S.base S.structure_morphism_to_spec S.ideal S.mult := by
    intro _i
    refine ideal_order_condition_of_mult_one S.base S.structure_morphism_to_spec S.ideal S.mult hm1 ?_
    intro x
    have hx := h_loc_11950 x
    rw [hm1] at hx
    exact hx
  exact SchemeMorphisms_1.initial_boundary_compatibility combine_arithmetic_bounds P hmono exists_preimage_of_mem_degree_zero B h_loc_1807 S h_mem_2400 hP h_loc_11950 hD h_le_66
    [] H₁ H₂ noe_100 hV₂ (by intro _i; exact hH₁) (by intro _i; exact hH₂)

namespace SchemeAlgebra

private theorem boundary_base_change_compatibility (h_loc_6437 : ProperCenterCondition.{u})
    (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T : SchemeOverField.{u}) (h : SchemeConstructions_1.CubicSplittingHeightData P T)
    (noe_100 : T.boundary = []) (h_loc_2456 : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hadm : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 T.base T.structure_morphism_to_spec T.ideal T.mult
        (AlgebraicGeometry.Scheme.Hom.ker e))
    (hV : (T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).theta_value_entry_nonvanishing)
    (s : IdealSheafTowerWithProjections (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
      (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
    (hs : s = ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
      (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      (s.proj s.length ≫ (scheme_transform T h.valid).structure_morphism_to_spec))
    (hVc : (tower_terminal_scheme (scheme_transform T h.valid) s hft
      [SchemeGeometry_1.terminal_transform s (normalized_gap_ideal T h.valid)]
      (scheme_transform T h.valid).boundary.length).theta_value_entry_nonvanishing)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.to_scheme_tower (A 0 (tower_terminal_scheme (scheme_transform T h.valid) s hft
        [SchemeGeometry_1.terminal_transform s (normalized_gap_ideal T h.valid)]
        (scheme_transform T h.valid).boundary.length)).toBlowupSequence_1).SchemeTowerIdealConditions
      (s.proj s.length ≫ (scheme_transform T h.valid).structure_morphism_to_spec) (s.ideal s.length)
      (scheme_transform T h.valid).mult (s.boundary s.length))
    (heq : transformed_ideal_tower T h.valid hinv (SchemeConstructions_1.specialization_by_dimension A T)
      = s.append_reindexed_tower_maps ((SchemeTowerOver.to_scheme_tower (A 0 (tower_terminal_scheme (scheme_transform T h.valid) s hft
          [SchemeGeometry_1.terminal_transform s (normalized_gap_ideal T h.valid)]
          (scheme_transform T h.valid).boundary.length)).toBlowupSequence_1).ideal_sheaf_tower_of_centers
        (s.proj s.length ≫ (scheme_transform T h.valid).structure_morphism_to_spec) (s.ideal s.length)
        (scheme_transform T h.valid).mult (s.boundary s.length) uniform_intermediate_valuation_condition_1) hinv) :
    scheme_data_compatible (normalized_scheme_projection T h.valid)
      (transformed_ideal_tower T h.valid hinv (SchemeConstructions_1.specialization_by_dimension A T)).blowup_sequence_of_tower_with_centers
      (A 0 (T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e])).toBlowupSequence_1 := by
  have := h.valid.membership_eq
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  subst hs
  have := hft
  have h_loc_8573 : (scheme_transform T h.valid).theta_value_entry_nonvanishing :=
    BlowupSequence_2.gap_ideal_center_admissibility h_loc_6437 P T h
  have h_finite_47 : AlgebraicGeometry.LocallyOfFiniteType (scheme_transform T h.valid).structure_morphism_to_spec :=
    h_loc_8573.membership_eq
  have h_loc_10494 : AlgebraicGeometry.Smooth (scheme_transform T h.valid).structure_morphism_to_spec := h_loc_8573.smooth
  have h_loc_12636 : CharZero (scheme_transform T h.valid).base := h_loc_8573.charZero
  have h_loc_17903 : CharZero
      ((T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_scheme_data
        (scheme_transform T h.valid).scheme (scheme_transform T h.valid).structure_morphism_to_spec
        (normalized_scheme_projection T h.valid)).base := h.valid.charZero
  have h_loc_13097 : AlgebraicGeometry.Smooth
      ((T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_scheme_data
        (scheme_transform T h.valid).scheme (scheme_transform T h.valid).structure_morphism_to_spec
        (normalized_scheme_projection T h.valid)).structure_morphism_to_spec := h_loc_8573.smooth
  have h_finite_88 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_scheme_data
        (scheme_transform T h.valid).scheme (scheme_transform T h.valid).structure_morphism_to_spec
        (normalized_scheme_projection T h.valid)).structure_morphism_to_spec := h_loc_8573.membership_eq
  have h_loc_3803 := BlowupSequence_2.transform_order_le_mult h_loc_6437 P T h
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth
      ((ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
          (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).proj
        (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
          (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).length ≫
        (scheme_transform T h.valid).structure_morphism_to_spec) :=
    BlowupSequence_2.smooth_tower_stages h_loc_6437 (scheme_transform T h.valid) h_loc_8573
      (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
        (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
      (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
        (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).length le_rfl
  have := eval2_smul_of_is_homogeneous
  have h_loc_400 : gap_basis_ideal T h.valid = T.ideal :=
    relative_filtration_of_eq_one T.base T.structure_morphism_to_spec T.ideal T.mult h_loc_2456
  have h_loc_2905 : (scheme_transform T h.valid).mult = 1 := by
    rw [scheme_transform_mult]
    show SchemeGeometry_7.multiplicity_bound T.mult = 1
    rw [h_loc_2456]
    exact multiplicity_bound_one
  have h_loc_10793 : (scheme_transform T h.valid).ideal = T.ideal.comap (normalized_scheme_projection T h.valid) := by
    rw [normalized_projection_ideal, h_loc_400]
  have hqc : AlgebraicGeometry.QuasiCompact (scheme_transform T h.valid).structure_morphism_to_spec :=
    h_loc_8573.quasi_compact
  have hsurj : AlgebraicGeometry.Surjective (normalized_scheme_projection T h.valid) :=
    surjective_of_finite_local_ideals T h.valid (h_loc_6437.normalized_gap_condition_4 T h.valid h.smooth_ideal_reduction)
  have h_finite_110 : AlgebraicGeometry.LocallyOfFiniteType
      ((ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary).proj
        (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary).length ≫ T.structure_morphism_to_spec) := by
    have hx : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec :=
      h.valid.membership_eq
    rw [terminal_projection_comp_structure T]
    exact hx
  have h_loc_13799 : AlgebraicGeometry.Smooth
      ((ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary).proj
        (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary).length ≫ T.structure_morphism_to_spec) := by
    have hx : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := h.valid.smooth
    rw [terminal_projection_comp_structure T]
    exact hx
  have h_loc_6664 : List.drop 0
      ((ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary).boundary
        (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary).length) = [] :=
    (congrArg (List.drop 0)
        (constant_tower_boundary T.structure_morphism_to_spec T.ideal T.mult T.boundary
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary).length)).trans
      ((congrArg (List.drop 0) noe_100).trans rfl)
  have h_loc_1213 : (tower_terminal_scheme T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) h_finite_110
      [AlgebraicGeometry.Scheme.Hom.ker e] 0).boundary
      = [AlgebraicGeometry.Scheme.Hom.ker e] := by
    rw [terminal_boundary_bound, h_loc_6664]
    exact List.append_nil [AlgebraicGeometry.Scheme.Hom.ker e]
  have h_loc_24059 : tower_terminal_scheme T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) h_finite_110
      [AlgebraicGeometry.Scheme.Hom.ker e] 0
      = T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e] :=
    scheme_with_ideal_congr
      (terminal_tower_extra_boundary T h_finite_110 [AlgebraicGeometry.Scheme.Hom.ker e] 0)
      (terminal_structure_map_comp T h.valid.charZero h_loc_2456 h_finite_110 h_loc_13799
        [AlgebraicGeometry.Scheme.Hom.ker e] 0)
      ((terminal_boundary_extension T h_loc_2456 h_finite_110
        [AlgebraicGeometry.Scheme.Hom.ker e] 0).trans h_loc_2456.symm)
      h_loc_1213
  have h_loc_10976 := tower_terminal_locally_of_finite_type h_loc_6437 T h.valid h.smooth_ideal_reduction h_finite_110
    [AlgebraicGeometry.Scheme.Hom.ker e] 0
    (T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]) h_loc_24059 hV
  have hpb := SchemeMorphisms_1.normalized_gap_dimension_induction combine_arithmetic_bounds P hmono (A 0) B (hspec 0)
    (T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]) hV h.dimension_condition h.smooth_ideal_reduction h_loc_10976
    (Nat.succ_pos 0) (scheme_transform T h.valid).scheme (scheme_transform T h.valid).structure_morphism_to_spec
    (normalized_scheme_projection T h.valid) (etale_normalized_projection T h.valid) hqc
    (normalized_structure_morphism T h.valid).symm (fun x _ => hsurj.1 x)
  have h_loc_10941 : (tower_terminal_scheme (scheme_transform T h.valid)
      (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
        (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (normalized_scheme_projection T h.valid)]
      (scheme_transform T h.valid).boundary.length).boundary
      = [(AlgebraicGeometry.Scheme.Hom.ker e).comap (normalized_scheme_projection T h.valid)] :=
    tower_extra_boundary (scheme_transform T h.valid) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (normalized_scheme_projection T h.valid)]
  have h_loc_21623 : tower_terminal_scheme (scheme_transform T h.valid)
      (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
        (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (normalized_scheme_projection T h.valid)]
      (scheme_transform T h.valid).boundary.length
      = (T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_scheme_data
          (scheme_transform T h.valid).scheme (scheme_transform T h.valid).structure_morphism_to_spec
          (normalized_scheme_projection T h.valid) :=
    scheme_with_ideal_congr
      (terminal_tower_extra_boundary (scheme_transform T h.valid) hft
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (normalized_scheme_projection T h.valid)]
        (scheme_transform T h.valid).boundary.length)
      ((terminal_structure_map_comp (scheme_transform T h.valid) h_loc_12636 h_loc_2905 hft eval2_smul_of_is_homogeneous
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (normalized_scheme_projection T h.valid)]
        (scheme_transform T h.valid).boundary.length).trans h_loc_10793)
      ((terminal_boundary_extension (scheme_transform T h.valid) h_loc_2905 hft
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (normalized_scheme_projection T h.valid)]
        (scheme_transform T h.valid).boundary.length).trans h_loc_2456.symm)
      h_loc_10941
  have h_loc_16229 := tower_terminal_locally_of_finite_type h_loc_6437 (scheme_transform T h.valid) h_loc_8573
    h_loc_3803 hft
    [(AlgebraicGeometry.Scheme.Hom.ker e).comap (normalized_scheme_projection T h.valid)]
    (scheme_transform T h.valid).boundary.length
    ((T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_scheme_data
      (scheme_transform T h.valid).scheme (scheme_transform T h.valid).structure_morphism_to_spec
      (normalized_scheme_projection T h.valid)) h_loc_21623 hpb.1
  have h_loc_25099 : (tower_terminal_scheme (scheme_transform T h.valid)
      (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
        (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary) hft
      [SchemeGeometry_1.terminal_transform
        (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
          (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
        (normalized_gap_ideal T h.valid)]
      (scheme_transform T h.valid).boundary.length).boundary
      = [SchemeGeometry_1.terminal_transform
        (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
          (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
        (normalized_gap_ideal T h.valid)] :=
    tower_extra_boundary (scheme_transform T h.valid) hft
      [SchemeGeometry_1.terminal_transform
        (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
          (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
        (normalized_gap_ideal T h.valid)]
  have h_loc_16003 : tower_terminal_scheme (scheme_transform T h.valid)
      (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
        (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary) hft
      [SchemeGeometry_1.terminal_transform
        (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
          (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
        (normalized_gap_ideal T h.valid)]
      (scheme_transform T h.valid).boundary.length
      = ((T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_scheme_data
          (scheme_transform T h.valid).scheme (scheme_transform T h.valid).structure_morphism_to_spec
          (normalized_scheme_projection T h.valid)).with_boundary
        [SchemeGeometry_1.terminal_transform
          (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
            (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
          (normalized_gap_ideal T h.valid)] :=
    scheme_with_ideal_congr
      (terminal_tower_extra_boundary (scheme_transform T h.valid) hft
        [SchemeGeometry_1.terminal_transform
          (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
            (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
          (normalized_gap_ideal T h.valid)]
        (scheme_transform T h.valid).boundary.length)
      ((terminal_structure_map_comp (scheme_transform T h.valid) h_loc_12636 h_loc_2905 hft eval2_smul_of_is_homogeneous
        [SchemeGeometry_1.terminal_transform
          (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
            (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
          (normalized_gap_ideal T h.valid)]
        (scheme_transform T h.valid).boundary.length).trans h_loc_10793)
      ((terminal_boundary_extension (scheme_transform T h.valid) h_loc_2905 hft
        [SchemeGeometry_1.terminal_transform
          (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
            (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
          (normalized_gap_ideal T h.valid)]
        (scheme_transform T h.valid).boundary.length).trans h_loc_2456.symm)
      h_loc_25099
  have hV₂ : ((((T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_scheme_data
        (scheme_transform T h.valid).scheme (scheme_transform T h.valid).structure_morphism_to_spec
        (normalized_scheme_projection T h.valid)).with_boundary
      [SchemeGeometry_1.terminal_transform
        (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
          (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
        (normalized_gap_ideal T h.valid)])).theta_value_entry_nonvanishing := by
    rw [← h_loc_16003]
    exact hVc
  have hcmp : AlgebraicGeometry.LocallyOfFiniteType (normalized_scheme_projection T h.valid ≫ T.structure_morphism_to_spec) := by
    rw [← normalized_structure_morphism T h.valid]
    exact h_finite_47
  have h_loc_21803 : ideal_sheaf_order_condition_1 T.base T.structure_morphism_to_spec T.ideal 1
      (AlgebraicGeometry.Scheme.Hom.ker e) := by
    have hx := hadm
    rw [h_loc_2456] at hx
    exact hx
  have hlo_102 := ideal_sheaf_order_condition_1.pullback_order_one_condition T.structure_morphism_to_spec h_loc_21803
    (normalized_scheme_projection T h.valid) (SchemeGeometry_4.normalized_projection_condition T h.valid)
  have hA1 : ∀ m : ℕ, m = 1 →
      @ideal_sheaf_order_condition_1 T.base _ (scheme_transform T h.valid).scheme
        (scheme_transform T h.valid).structure_morphism_to_spec h_finite_47
        (T.ideal.comap (normalized_scheme_projection T h.valid)) m
        ((AlgebraicGeometry.Scheme.Hom.ker e).comap (normalized_scheme_projection T h.valid)) := by
    rintro m rfl
    exact @ideal_data_congr T.base _ (scheme_transform T h.valid).scheme
      (normalized_scheme_projection T h.valid ≫ T.structure_morphism_to_spec) (scheme_transform T h.valid).structure_morphism_to_spec hcmp h_finite_47
      (T.ideal.comap (normalized_scheme_projection T h.valid)) (T.ideal.comap (normalized_scheme_projection T h.valid))
      ((AlgebraicGeometry.Scheme.Hom.ker e).comap (normalized_scheme_projection T h.valid))
      ((AlgebraicGeometry.Scheme.Hom.ker e).comap (normalized_scheme_projection T h.valid)) 1
      (normalized_structure_morphism T h.valid).symm rfl rfl hlo_102
  have hbase := BlowupSequence_2.gap_basis_membership h_loc_6437 P T h
  have h_loc_1023 : ∀ m : ℕ, (scheme_transform T h.valid).mult = m →
      ideal_sheaf_order_condition_1 (scheme_transform T h.valid).base
        ((ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
            (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).proj
          (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
            (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).length ≫
          (scheme_transform T h.valid).structure_morphism_to_spec)
        ((ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
            (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).ideal
          (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
            (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).length) m
        (SchemeGeometry_1.terminal_transform
          (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
            (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
          (normalized_gap_ideal T h.valid)) := by
    rintro m rfl
    exact proper_center_boundary_compatibility h_loc_6437 (scheme_transform T h.valid) h_loc_8573 h_loc_3803
      (normalized_gap_ideal T h.valid) hbase
      (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
        (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
      (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
        (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).length le_rfl
  have hA2 : ∀ m : ℕ, m = 1 →
      @ideal_sheaf_order_condition_1 T.base _ (scheme_transform T h.valid).scheme
        (scheme_transform T h.valid).structure_morphism_to_spec h_finite_47
        (T.ideal.comap (normalized_scheme_projection T h.valid)) m
        (SchemeGeometry_1.terminal_transform
          (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
            (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
          (normalized_gap_ideal T h.valid)) := by
    rintro m rfl
    exact @ideal_data_congr T.base _ (scheme_transform T h.valid).scheme
      ((ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
          (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).proj
        (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
          (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).length ≫
        (scheme_transform T h.valid).structure_morphism_to_spec)
      (scheme_transform T h.valid).structure_morphism_to_spec hft h_finite_47
      ((ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
          (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).ideal
        (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
          (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).length)
      (T.ideal.comap (normalized_scheme_projection T h.valid))
      (SchemeGeometry_1.terminal_transform
        (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
          (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
        (normalized_gap_ideal T h.valid))
      (SchemeGeometry_1.terminal_transform
        (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
          (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
        (normalized_gap_ideal T h.valid)) 1
      (terminal_projection_comp_structure (scheme_transform T h.valid))
      ((constant_tower_ideal (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
        (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary
        (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
          (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).length).trans
        h_loc_10793)
      rfl (h_loc_1023 1 h_loc_2905)
  have h_loc_6308 : P ((T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_scheme_data
      (scheme_transform T h.valid).scheme (scheme_transform T h.valid).structure_morphism_to_spec
      (normalized_scheme_projection T h.valid)).dim :=
    hmono _ _ (h_loc_6437.transform_dim_le T h.valid) h.dimension_condition
  have h_loc_9731 : ∀ x : ↥(((T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_scheme_data
      (scheme_transform T h.valid).scheme (scheme_transform T h.valid).structure_morphism_to_spec
      (normalized_scheme_projection T h.valid)).scheme),
      ideal_order_at (((T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_scheme_data
        (scheme_transform T h.valid).scheme (scheme_transform T h.valid).structure_morphism_to_spec
        (normalized_scheme_projection T h.valid)).ideal) x ≤
      (((((T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_scheme_data
        (scheme_transform T h.valid).scheme (scheme_transform T h.valid).structure_morphism_to_spec
        (normalized_scheme_projection T h.valid)).mult) : ℕ) : ℕ∞) := by
    intro x
    show ideal_order_at (T.ideal.comap (normalized_scheme_projection T h.valid)) x ≤ ((T.mult : ℕ) : ℕ∞)
    rw [ideal_order_at_smooth_comap T.base T.structure_morphism_to_spec (normalized_scheme_projection T h.valid) T.ideal x]
    exact h.smooth_ideal_reduction _
  have h_loc_21673 : (((T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_scheme_data
      (scheme_transform T h.valid).scheme (scheme_transform T h.valid).structure_morphism_to_spec
      (normalized_scheme_projection T h.valid)).mult) = 1 := h_loc_2456
  have h_loc_20296 : (((T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_scheme_data
      (scheme_transform T h.valid).scheme (scheme_transform T h.valid).structure_morphism_to_spec
      (normalized_scheme_projection T h.valid)).boundary)
      = [(AlgebraicGeometry.Scheme.Hom.ker e).comap (normalized_scheme_projection T h.valid)] := rfl
  have h_loc_4500 := smooth_scheme_ideal_condition combine_arithmetic_bounds P hmono (A 0) B (hspec 0)
    ((T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_scheme_data
      (scheme_transform T h.valid).scheme (scheme_transform T h.valid).structure_morphism_to_spec (normalized_scheme_projection T h.valid))
    hpb.1 h_loc_6308 h_loc_9731 h_loc_21673
    ((AlgebraicGeometry.Scheme.Hom.ker e).comap (normalized_scheme_projection T h.valid))
    (SchemeGeometry_1.terminal_transform
      (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
        (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
      (normalized_gap_ideal T h.valid))
    h_loc_20296 h_loc_16229 hV₂ (hA1 T.mult h_loc_2456) (hA2 T.mult h_loc_2456)
  have h_loc_5482 : (transformed_ideal_tower T h.valid hinv (SchemeConstructions_1.specialization_by_dimension A T)).blowup_sequence_of_tower_with_centers.isomorphic_blowup_sequences
      (A 0 (tower_terminal_scheme (scheme_transform T h.valid)
        (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
          (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary) hft
        [SchemeGeometry_1.terminal_transform
          (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
            (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
          (normalized_gap_ideal T h.valid)]
        (scheme_transform T h.valid).boundary.length)).toBlowupSequence_1 := by
    rw [heq]
    refine BlowupSequence_1.isomorphic_blowup_sequences.trans
      (tower_final_projection_condition (scheme_transform T h.valid).structure_morphism_to_spec
        (scheme_transform T h.valid).ideal (scheme_transform T h.valid).mult
        (scheme_transform T h.valid).boundary
        ((SchemeTowerOver.to_scheme_tower (A 0 (tower_terminal_scheme (scheme_transform T h.valid)
            (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
              (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary) hft
            [SchemeGeometry_1.terminal_transform
              (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
                (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
              (normalized_gap_ideal T h.valid)]
            (scheme_transform T h.valid).boundary.length)).toBlowupSequence_1).ideal_sheaf_tower_of_centers
          ((ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
              (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).proj
            (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
              (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).length ≫
            (scheme_transform T h.valid).structure_morphism_to_spec)
          ((ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
              (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).ideal
            (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
              (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).length)
          (scheme_transform T h.valid).mult
          ((ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
              (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).boundary
            (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
              (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary).length) uniform_intermediate_valuation_condition_1)
        hinv) ?_
    exact SchemeTowerOver.tower_of_centers_compatible _
  have h_loc_17143 : HEq ((A 0 (tower_terminal_scheme (scheme_transform T h.valid)
        (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
          (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary) hft
        [SchemeGeometry_1.terminal_transform
          (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
            (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
          (normalized_gap_ideal T h.valid)]
        (scheme_transform T h.valid).boundary.length)).toBlowupSequence_1)
      ((A 0 (((T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_scheme_data
          (scheme_transform T h.valid).scheme (scheme_transform T h.valid).structure_morphism_to_spec
          (normalized_scheme_projection T h.valid)).with_boundary
        [SchemeGeometry_1.terminal_transform
          (ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
            (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary)
          (normalized_gap_ideal T h.valid)])).toBlowupSequence_1) := by
    rw [h_loc_16003]
  have hcast := eq_of_heq h_loc_17143
  rw [hcast] at h_loc_5482
  exact hpb.2.scheme_data_compatible_of_equivalent (h_loc_4500.trans h_loc_5482.symm)

theorem boundary_specialization_compatibility
    (h_loc_6437 : ProperCenterCondition.{u}) (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T : SchemeOverField.{u}) (h : SchemeConstructions_1.CubicSplittingHeightData P T)
    (noe_100 : T.boundary = []) (h_loc_2456 : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hadm : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 T.base T.structure_morphism_to_spec T.ideal T.mult
        (AlgebraicGeometry.Scheme.Hom.ker e))
    (hV : (T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).theta_value_entry_nonvanishing) :
    scheme_data_compatible (normalized_scheme_projection T h.valid)
      (transformed_ideal_tower T h.valid hinv (SchemeConstructions_1.specialization_by_dimension A T)).blowup_sequence_of_tower_with_centers
      (A 0 (T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e])).toBlowupSequence_1 := by
  have h_le_6888 : (scheme_transform T h.valid).boundary = [] :=
    (normalized_projection_boundary T h.valid).trans
      ((congrArg
          (List.map (fun D : T.scheme.IdealSheafData => D.comap (normalized_scheme_projection T h.valid)))
          noe_100).trans List.map_nil)
  have h_loc_9923 : (scheme_transform T h.valid).boundary.length = 0 := congrArg List.length h_le_6888
  have hs : BlowupSequence_2.transformed_ideal_sheaf_tower T h.valid hinv A
      = ideal_sheaf_tower (scheme_transform T h.valid).structure_morphism_to_spec (scheme_transform T h.valid).ideal
          (scheme_transform T h.valid).mult (scheme_transform T h.valid).boundary := by
    show SchemeGeometry_1.iterated_ideal_tower hinv T (SchemeConstructions_1.specialization_by_dimension A T)
        (scheme_transform T h.valid) ((scheme_transform T h.valid).boundary.length) = _
    rw [h_loc_9923]
    exact specialization_induction_step hinv T (SchemeConstructions_1.specialization_by_dimension A T) _
  obtain ⟨hft, hVc, _, uniform_intermediate_valuation_condition_1, heq, _⟩ :=
    BlowupSequence_2.splitting_height_specialization h_loc_6437 hinv P hmono A B hspec T h
  exact boundary_base_change_compatibility h_loc_6437 combine_arithmetic_bounds hinv P hmono A B hspec T h noe_100 h_loc_2456
    e hadm hV (BlowupSequence_2.transformed_ideal_sheaf_tower T h.valid hinv A) hs hft hVc uniform_intermediate_valuation_condition_1 heq

theorem boundary_locus_invariance
    (h_loc_6437 : ProperCenterCondition.{u}) (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T : SchemeOverField.{u}) (h : SchemeConstructions_1.CubicSplittingHeightData P T)
    (noe_100 : T.boundary = []) (h_loc_2456 : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (h_loc_84 : ∀ x : ↥T.scheme, x ∈ (AlgebraicGeometry.Scheme.Hom.ker e).support →
      ∃ (U : T.scheme.Opens) (n : ℕ) (c : EtaleCoordinateChart T.structure_morphism_to_spec U n) (j : Fin n),
        x ∈ U ∧ restrict_ideal_sheaf (AlgebraicGeometry.Scheme.Hom.ker e) U =
          c.coordinate_stratum_ideal_1 ({j} : Finset (Fin n)))
    (hle : AlgebraicGeometry.Scheme.Hom.ker e ≤ T.ideal)
    (hV : (T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).theta_value_entry_nonvanishing) :
    scheme_data_compatible (normalized_scheme_projection T h.valid)
      (transformed_ideal_tower T h.valid hinv (SchemeConstructions_1.specialization_by_dimension A T)).blowup_sequence_of_tower_with_centers
      (A 0 (T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e])).toBlowupSequence_1 := by
  have := h.valid.membership_eq
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  refine boundary_specialization_compatibility h_loc_6437 combine_arithmetic_bounds hinv P hmono A B hspec T h noe_100
    h_loc_2456 e ?_ hV
  intro h_arg_11984
  have : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec := h_arg_11984
  rw [h_loc_2456]
  exact ideal_order_on_support T.structure_morphism_to_spec T.ideal
    (AlgebraicGeometry.Scheme.Hom.ker e) h_loc_84 hle

theorem boundary_compatibility_shift
    (h_loc_6437 : ProperCenterCondition.{u}) (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T : SchemeOverField.{u}) (h : SchemeConstructions_1.CubicSplittingHeightData P T)
    (noe_100 : T.boundary = []) (h_loc_2456 : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (height_ratio_le : ideal_sheaf_over_field_condition T.structure_morphism_to_spec (AlgebraicGeometry.Scheme.Hom.ker e))
    (J : Y.IdealSheafData) (blo_104 : T.ideal = ideal_sheaf_image_1 e J)
    (hV : (T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).theta_value_entry_nonvanishing) :
    scheme_data_compatible (normalized_scheme_projection T h.valid)
      (transformed_ideal_tower T h.valid hinv (SchemeConstructions_1.specialization_by_dimension A T)).blowup_sequence_of_tower_with_centers
      (A 0 (T.with_boundary [AlgebraicGeometry.Scheme.Hom.ker e])).toBlowupSequence_1 := by
  have := h.valid.membership_eq
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  refine boundary_locus_invariance h_loc_6437 combine_arithmetic_bounds hinv P hmono A B hspec T h noe_100 h_loc_2456
    e ?_ ?_ hV
  · intro x hx
    exact exists_boundary_coordinate_chart T.structure_morphism_to_spec
      (AlgebraicGeometry.Scheme.Hom.ker e) height_ratio_le x hx
  · rw [blo_104, ideal_sheaf_image_eq_kernel]
    intro U
    exact AlgebraicGeometry.Scheme.Hom.le_ker_comp ..

end SchemeAlgebra

end SchemeGeometry_7
