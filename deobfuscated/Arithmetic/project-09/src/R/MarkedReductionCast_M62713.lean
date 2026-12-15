import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.IdealSheafPullbackEqComap_M66304
import R.MemOrderAtLeastLocus_M29553
import R.PlaneInterpolationBound_M40628
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.MarkedTransformMono_M09352
import R.MarkedIdealReductionOfTwoLe_M44920
import R.CubicSplittingHeightTransfer_M17238
import R.CubicSplittingHeightTransfer_M97270
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.CartesianSchemeTowerMap_M00782
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

private theorem marked_reduction_cast {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ μ' : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : μ = μ')
    (c : MarkedIdealReduction W p N μ Mem Z) : MarkedIdealReduction W p N μ' Mem Z := by
  subst h
  exact c

private theorem marked_reduction_congr_structure {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : p = p')
    (c : MarkedIdealReduction W p N μ Mem Z) : MarkedIdealReduction W p' N μ Mem Z := by
  subst h
  exact c

private theorem product_extension_locus_eq_union {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : IdealBoundarySequence p I m E) (t : ℕ) :
    IdealBoundarySequence.product_extension_locus s t
      = ⋃ D ∈ s.boundary t, (↑D.support : Set ↥(s.extend_by_product t)) := by
  ext x
  rw [IdealBoundarySequence.mem_product_locus_iff_boundary_support]
  constructor
  · rintro ⟨D, hD, hx⟩
    exact Set.mem_iUnion₂.2 ⟨D, hD, hx⟩
  · intro hx
    obtain ⟨D, hD, hx⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨D, hD, hx⟩

private theorem flat_base_change_tower {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : SchemeTowerOver X}
    (hf : AlgebraicGeometry.Flat g)
    (s : IdealSheafTowerWithProjections q (I.comap g) m (List.map (fun A => A.comap g) E))
    (D : CartesianSchemeTowerMap g s.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
    (h_loc_1758 : ∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i))
    (h_loc_18819 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (i : ℕ) (hi : i ≤ s.length) :
    s.boundary i = List.map (fun A => A.comap (s.tower_component_map D i hi)) (d.transform_ideal_list_2 E i) := by
  have := hf
  exact IdealSheafTowerWithProjections.flat_tower_transform_compatibility s D h_loc_1758 h_loc_18819 i hi

private theorem smooth_flat_base_change_tower {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : SchemeTowerOver X}
    (hf : AlgebraicGeometry.Flat g) (hs : AlgebraicGeometry.Surjective g)
    (s : IdealSheafTowerWithProjections q (I.comap g) m (List.map (fun A => A.comap g) E))
    (D : CartesianSchemeTowerMap g s.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
    (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.Surjective (s.tower_component_map D i hi) := by
  have := hf
  have := hs
  exact IdealSheafTowerWithProjections.surjective_stage_of_tower s D i hi

theorem union_support_comap_eq_preimage {X Y : Scheme.{u}} (f : X ⟶ Y)
    (l : List Y.IdealSheafData) :
    (⋃ J ∈ l.map (fun D => D.comap f), (↑J.support : Set ↥X)) =
      (⇑f) ⁻¹' (⋃ J ∈ l, (↑J.support : Set ↥Y)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨J, blo_104, hx⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 blo_104
    exact Set.mem_preimage.2 (Set.mem_iUnion₂.2
      ⟨D, hD, (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support ..).mp hx⟩)
  · intro hx
    obtain ⟨D, hD, hx⟩ := Set.mem_iUnion₂.1 (Set.mem_preimage.1 hx)
    exact Set.mem_iUnion₂.2
      ⟨D.comap f, List.mem_map.2 ⟨D, hD, rfl⟩,
        (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support ..).mpr hx⟩

namespace SchemeConstructions_1

private theorem transformed_boundary_mono {X : Scheme.{u}} (d : SchemeTowerOver X)
    (E E' : List X.IdealSheafData) (h_loc_108 : ∀ D ∈ E, D ∈ E') :
    ∀ (t : ℕ) (D : (d.obj t).IdealSheafData), D ∈ d.transform_ideal_list_2 E t → D ∈ d.transform_ideal_list_2 E' t := by
  intro t
  induction t with
  | zero =>
      intro D hD
      rw [SchemeTowerOver.transform_list_zero] at hD ⊢
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hD
      exact List.mem_map.2 ⟨A, h_loc_108 A hA, rfl⟩
  | succ t ih =>
      intro D hD
      rw [SchemeTowerOver.boundary_succ] at hD ⊢
      rcases List.mem_append.1 hD with hmem | hmem
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hmem
        exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨A, ih A hA, rfl⟩))
      · exact List.mem_append.2 (Or.inr hmem)

theorem mem_transformed_original_boundary (T : SchemeOverField.{u}) (d : SchemeTowerOver T.scheme) (t : ℕ)
    (D : (d.obj t).IdealSheafData)
    (hD : D ∈ d.transform_ideal_list_2 (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary t) :
    D ∈ d.transform_ideal_list_2 T.boundary t := by
  refine transformed_boundary_mono d _ _ ?_ t D hD
  intro A hA
  rw [SchemeGeometry_1.reduced_boundary_eq_filter] at hA
  exact (List.mem_filter.1 hA).1

section

variable (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop) (A : ℕ → scheme_parameter_type.{u})
  (B : scheme_parameter_type.{u})

theorem tower_conditions_of_pullback_compatibility (h_loc_6437 : ProperCenterCondition hinv P A) (hd : SchemeInductionRules hinv P A B)
    (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T) (bounded_field_representation_one : T.mult = 1)
    (d : SchemeTowerOver T.scheme)
    (uniform_intermediate_valuation_condition_1 : d.SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hpb : scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection T h.valid)
      (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers)
    (t : ℕ) (ht : t < d.length) :
    MarkedIdealReduction ((d.ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal.extend_by_product t)
      (IdealBoundarySequence.boundary_structure_morphism
        (d.ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal t)
      ((d.ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal.ideal t)
      T.mult
      (IdealBoundarySequence.product_extension_locus
        (d.ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal t)
      ((d.ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal.center t) := by
  classical
  have exists_chain_preimage := hd.structure_map_flat T h
  have h_loc_15702 := hd.surjective_of_finite_local_ideals T h
  have h_loc_16192 : SchemeAlgebra.gap_basis_ideal T h.valid = T.ideal :=
    hd.multiplicity_one_case T h.valid bounded_field_representation_one
  have hmul : SchemeAlgebra.boundary_length_1 T = T.mult := by
    show multiplicity_bound T.mult = T.mult
    rw [bounded_field_representation_one]
    exact multiplicity_bound_one
  have h_mem_428 : CartesianSchemeTowerMap (SchemeAlgebra.normalized_scheme_projection T h.valid)
      (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).boundary_tower_of_maximal.toBlowupSequence_1
      d.blowup_sequence_of_tower_with_centers := hpb.tower_map_condition
  have hlen : (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).length = d.length :=
    IdealSheafTowerWithProjections.cartesian_tower_length_eq _ h_mem_428
  have htu : t ≤ (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).length := by omega
  have h_lt_964 : t < (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).length := by omega
  have hN := hd.cubic_splitting_tower_criterion T h d hpb
  have height_ratio_le : ∀ i < d.length, ∃ B',
      pullback_ideal_sheaf (d.map i) (d.center i) ^ (SchemeAlgebra.boundary_length_1 T) * B' =
        (d.ideal_transform_tower (SchemeAlgebra.gap_basis_ideal T h.valid) (SchemeAlgebra.boundary_length_1 T) i).comap
          (d.map i) := by
    rw [h_loc_16192, hmul]
    exact uniform_intermediate_valuation_condition_1.1
  have local_valuation_transfer_of_variable_family := IdealSheafTowerWithProjections.exists_transform_factor
    (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)) h_mem_428 height_ratio_le t htu
  have h_mem_2130 := IdealSheafTowerWithProjections.cartesian_center_eq_comap
    (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)) h_mem_428 t h_lt_964
  have noe_100 := flat_base_change_tower exists_chain_preimage
    (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)) h_mem_428 hN.1 hN.2 t htu
  have h_loc_15186 := tower_map_compatibility (SchemeAlgebra.normalized_scheme_projection T h.valid)
    (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers
    (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).boundary_tower_of_maximal.toBlowupSequence_1.length
    (fun i hi => h_mem_428.comp i hi) h_mem_428.comp_zero (fun i hi => h_mem_428.pullback i hi) t
    (IdealSheafTowerWithProjections.le_boundary_tower_length _ htu)
  have hw : (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).boundary_tower_of_maximal.structure_morphism_to_spec t ≫
      SchemeAlgebra.normalized_scheme_projection T h.valid =
      h_mem_428.comp t (IdealSheafTowerWithProjections.le_boundary_tower_length _ htu) ≫ d.proj t := by
    rw [← SchemeTowerOver.structure_morphism_eq_proj]
    exact h_loc_15186.w.symm
  have hw' : (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).boundary_tower_of_maximal.structure_morphism_to_spec t ≫
      SchemeAlgebra.normalized_scheme_projection T h.valid =
      ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).tower_component_map h_mem_428 t htu) ≫
        d.proj t := hw
  have hcs := SchemeAlgebra.normalized_structure_morphism T h.valid
  have e1 : (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).boundary_tower_of_maximal.structure_morphism_to_spec t ≫
      (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec =
      ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).tower_component_map h_mem_428 t htu) ≫
        (d.proj t ≫ T.structure_morphism_to_spec) :=
    (congrArg (fun φ =>
        (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).boundary_tower_of_maximal.structure_morphism_to_spec t ≫ φ)
        hcs).trans
      (((Category.assoc _ _ _).symm).trans
        ((congrArg (fun φ => φ ≫ T.structure_morphism_to_spec) hw').trans (Category.assoc _ _ _)))
  have hci : d.ideal_transform_tower (SchemeAlgebra.gap_basis_ideal T h.valid)
      (SchemeAlgebra.scheme_transform T h.valid).mult t = d.ideal_transform_tower T.ideal T.mult t := by
    rw [h_loc_16192, SchemeAlgebra.scheme_transform_mult, hmul]
  have e2 : (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).boundary_tower_of_maximal.ideal t =
      (((d.ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal.ideal t).comap
        ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).tower_component_map h_mem_428 t htu)) := by
    simp only [IdealSheafTowerWithProjections.boundary_tower_ideal_eq, SchemeTowerOver.tower_ideal_eq_transform]
    exact local_valuation_transfer_of_variable_family.trans (congrArg (fun J => J.comap
      ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).tower_component_map h_mem_428 t htu)) hci)
  have spe_100 : (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).boundary_tower_of_maximal.center t =
      (((d.ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal.center t).comap
        ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).tower_component_map h_mem_428 t htu)) := by
    simp only [IdealSheafTowerWithProjections.boundary_tower_center_eq, SchemeTowerOver.tower_of_centers_center]
    exact h_mem_2130
  have finite_prime_condition_of_max_valuation_diff : IdealBoundarySequence.product_extension_locus
      (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).boundary_tower_of_maximal t =
      ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).tower_component_map h_mem_428 t htu) ⁻¹'
        IdealBoundarySequence.product_extension_locus
          (d.ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal t := by
    simp only [product_extension_locus_eq_union, IdealSheafTowerWithProjections.boundary_tower_of_maximal_boundary,
      SchemeTowerOver.tower_of_centers_boundary]
    rw [noe_100]
    exact union_support_comap_eq_preimage _ _
  have hp : IdealBoundarySequence.boundary_structure_morphism
      (d.ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal t
      = d.proj t ≫ T.structure_morphism_to_spec := by
    simp only [IdealBoundarySequence.boundary_structure_map_eq, IdealSheafTowerWithProjections.boundary_tower_structure_map,
      SchemeTowerOver.ideal_tower_proj_1]
    rfl
  refine marked_reduction_congr_structure hp.symm ?_
  refine hd.field_scheme_comparison T.base
      ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).obj t) _ _
      ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).tower_component_map h_mem_428 t htu) ?_ ?_
      _ _ _ _ ?_
  · exact hd.cubic_height_tower_condition T h d h_mem_428 t htu
  · exact smooth_flat_base_change_tower exists_chain_preimage h_loc_15702
      (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)) h_mem_428 t htu
  · have hc : MarkedIdealReduction
        ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).boundary_tower_of_maximal.extend_by_product t)
        ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).boundary_tower_of_maximal.structure_morphism_to_spec t ≫
          (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec)
        ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).boundary_tower_of_maximal.ideal t) 1
        (IdealBoundarySequence.product_extension_locus
          (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).boundary_tower_of_maximal t)
        ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).boundary_tower_of_maximal.center t) :=
      h_loc_6437.cert T h bounded_field_representation_one t h_lt_964
    rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff] at hc
    exact marked_reduction_cast bounded_field_representation_one.symm hc

theorem combined_loci_stage_bound (h_loc_6437 : ProperCenterCondition hinv P A) (hd : SchemeInductionRules hinv P A B)
    (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) (hdim : P T.dim)
    (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (t : ℕ) (ht : t < (combine_ideal_sheaf_loci hinv A T).length) :
    MarkedIdealReduction ((combine_ideal_sheaf_loci hinv A T).extend_by_product t)
      (IdealBoundarySequence.boundary_structure_morphism (combine_ideal_sheaf_loci hinv A T) t)
      ((combine_ideal_sheaf_loci hinv A T).ideal t)
      T.mult
      (IdealBoundarySequence.product_extension_locus (combine_ideal_sheaf_loci hinv A T) t)
      ((combine_ideal_sheaf_loci hinv A T).center t) := by
  classical
  rcases Nat.lt_or_ge T.mult 2 with par_101 | par_101
  · have bounded_field_representation_one : T.mult = 1 := le_antisymm (by omega) wed_100.one_le_mult
    by_cases hemp : order_at_least_locus T.ideal T.mult = ∅
    · have h0 := combined_length_zero hinv P A T wed_100 hdim h_loc_11950 hemp
      omega
    · have hyp : CubicSplittingHeightData P T := ⟨hdim, h_loc_11950, Set.nonempty_iff_ne_empty.2 hemp, wed_100⟩
      obtain ⟨d, hm', h_loc_25035, heq⟩ := exists_compatible_scheme_tower hinv P A B h_loc_6437 hd T hyp
      have h_loc_13576 : (SchemeGeometry_1.cubic_splitting_height_transfer T).mult = 1 := by
        rw [SchemeGeometry_1.normalize_boundary_mult]; exact bounded_field_representation_one
      have h_loc_13147 : CubicSplittingHeightData P (SchemeGeometry_1.cubic_splitting_height_transfer T) := hyp.cubic_splitting_height_transfer hd
      have h_loc_18299 := hd.ideal_sheaf_tower_spec (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147 d h_loc_25035
      have h_loc_16192 : SchemeAlgebra.gap_basis_ideal (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147.valid =
          (SchemeGeometry_1.cubic_splitting_height_transfer T).ideal :=
        hd.multiplicity_one_case (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147.valid h_loc_13576
      have hmul : SchemeAlgebra.boundary_length_1 (SchemeGeometry_1.cubic_splitting_height_transfer T)
          = (SchemeGeometry_1.cubic_splitting_height_transfer T).mult := by
        show multiplicity_bound (SchemeGeometry_1.cubic_splitting_height_transfer T).mult = (SchemeGeometry_1.cubic_splitting_height_transfer T).mult
        rw [h_loc_13576]
        exact multiplicity_bound_one
      rw [h_loc_16192, hmul] at h_loc_18299
      have h_le_1053 : t < d.length := by
        rw [heq] at ht
        rw [IdealSheafTowerWithProjections.induced_tower_length, SchemeTowerOver.ideal_tower_of_centers_length] at ht
        exact ht
      have h_loc_16015 := tower_conditions_of_pullback_compatibility hinv P A B h_loc_6437 hd (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_13147 h_loc_13576 d
        h_loc_18299 h_loc_25035 t h_le_1053
      have hsub : IdealBoundarySequence.product_extension_locus
          (d.ideal_sheaf_tower_of_centers (SchemeGeometry_1.cubic_splitting_height_transfer T).structure_morphism_to_spec (SchemeGeometry_1.cubic_splitting_height_transfer T).ideal
            (SchemeGeometry_1.cubic_splitting_height_transfer T).mult (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary h_loc_18299).boundary_tower_of_maximal t ⊆
          IdealBoundarySequence.product_extension_locus
            (d.ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary hm').boundary_tower_of_maximal t := by
        simp only [product_extension_locus_eq_union, IdealSheafTowerWithProjections.boundary_tower_of_maximal_boundary,
          SchemeTowerOver.tower_of_centers_boundary]
        intro x hx
        obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 hx
        exact Set.mem_iUnion₂.2 ⟨D, mem_transformed_original_boundary T d t D hD, hxD⟩
      have hfin := marked_reduction_of_subset hsub h_loc_16015
      rw [heq]
      exact marked_reduction_cast (SchemeGeometry_1.normalize_boundary_mult T) hfin
  · exact MarkedIdealReduction.marked_ideal_reduction_of_two_le _ _ _ _ _ _ par_101

end

end SchemeConstructions_1

end SchemeGeometry_7
