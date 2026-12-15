import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.MemOrderAtLeastLocus_M29553
import R.PlaneInterpolationBound_M40628
import R.NonemptyOrderLocus_M10459
import R.IdealSheafMulMono_M23363
import R.StableUnderBaseChangedEndomorphism_M91027
import R.AppendObjRight_M78032
import R.BoundaryIdealFactorization_M28420
import R.TransformBoundaryLength_M91976
import R.EventuallySiegelFamilyEstimate_M11996
import R.CubicSplittingHeightTransfer_M17238
import R.TerminalBoundaryBound_M96559
import R.ProperCenterCondition_M47130
import R.CartesianSchemeTowerMap_M00782
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace CartesianSchemeTowerMap

theorem smooth_tower_map_component {X' X : Scheme.{u}} {g : X' ⟶ X} [AlgebraicGeometry.Smooth g]
    {t : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (D : CartesianSchemeTowerMap g t s)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Smooth (D.comp i hi) := by
  have hsq : IsPullback (D.comp i hi) (t.structure_morphism_to_spec i) (s.structure_morphism_to_spec i) g :=
    tower_map_compatibility g t s t.length D.comp D.comp_zero
      D.pullback i hi
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) := inferInstance
  exact hbc.of_isPullback hsq.flip ‹AlgebraicGeometry.Smooth g›

end CartesianSchemeTowerMap

namespace IdealSheafTowerWithProjections

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem tower_proj_congr (u : IdealSheafTowerWithProjections p I m E) {i j : ℕ} (h : i = j) :
    u.proj i = eqToHom (congrArg (fun n => u.obj n) h) ≫ u.proj j := by
  subst h
  simp

theorem ideal_eq_comap_of_index_eq (u : IdealSheafTowerWithProjections p I m E) {i j : ℕ} (h : i = j) :
    u.ideal i = (u.ideal j).comap (eqToHom (congrArg (fun n => u.obj n) h)) := by
  subst h
  simp

theorem boundary_eq_map_of_index_eq (u : IdealSheafTowerWithProjections p I m E) {i j : ℕ} (h : i = j) :
    u.boundary i =
      (u.boundary j).map (fun A => A.comap (eqToHom (congrArg (fun n => u.obj n) h))) := by
  subst h
  simp

end IdealSheafTowerWithProjections

theorem scheme_data_compatible.ideal_morphism_transport {X' X : Scheme.{u}} {φ : X' ⟶ X} {B₁ B₂ : BlowupSequence_1 X'}
    {C₁ C₂ : BlowupSequence_1 X} (h₁ : B₁ = B₂) (h₂ : C₁ = C₂)
    (hh : scheme_data_compatible φ B₁ C₁) : scheme_data_compatible φ B₂ C₂ := by
  subst h₁
  subst h₂
  exact hh

theorem CartesianSchemeTowerMap.cartesian_tower_map_congr {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : BlowupSequence_1 X'} {s s' : BlowupSequence_1 X} (h₁ : t = t') (h₂ : s = s')
    (h : Nonempty (CartesianSchemeTowerMap g t s)) : Nonempty (CartesianSchemeTowerMap g t' s') := by
  subst h₁
  subst h₂
  exact h

namespace SchemeConstructions

@[reducible] noncomputable def pullback_scheme_with_ideal_along (S : SchemeOverField.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ S.scheme) : SchemeOverField.{u} :=
  S.pullback_scheme_data Y (g ≫ S.structure_morphism_to_spec) g

variable (S : SchemeOverField.{u}) {Y : Scheme.{u}} (g : Y ⟶ S.scheme)
  (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
  (t : IdealSheafTowerWithProjections (pullback_scheme_with_ideal_along S g).structure_morphism_to_spec (pullback_scheme_with_ideal_along S g).ideal (pullback_scheme_with_ideal_along S g).mult
      (pullback_scheme_with_ideal_along S g).boundary)
  (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)

include D in
theorem tower_length_eq : t.length = s.length :=
  D.length_eq

noncomputable def terminal_stage_map : t.obj t.length ⟶ s.obj s.length :=
  D.terminal_tower_map

theorem terminal_stage_map_eq : terminal_stage_map S g s t D = D.terminal_tower_map := rfl

@[reducible] noncomputable def transport_boundary_list (L : List (s.obj s.length).IdealSheafData) :
    List (t.obj t.length).IdealSheafData :=
  L.map (fun A => A.comap (terminal_stage_map S g s t D))

private theorem tower_transport_comp_structure {X : Scheme.{u}} (s : BlowupSequence_1 X) {a b : ℕ}
    (h : a = b) :
    eqToHom (congrArg (fun n => s.extend_by_product n) h) ≫ s.structure_morphism_to_spec b = s.structure_morphism_to_spec a := by
  subst h
  simp

private theorem terminal_map_naturality {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (D : CartesianSchemeTowerMap g t s) :
    D.terminal_tower_map ≫ s.structure_morphism_to_spec s.length = t.structure_morphism_to_spec t.length ≫ g := by
  have key := tower_map_compatibility g t s t.length D.comp D.comp_zero
    D.pullback t.length le_rfl
  rw [CartesianSchemeTowerMap.terminal_tower_map_eq, Category.assoc, tower_transport_comp_structure s D.length_eq]
  exact key.w

theorem terminal_map_comp_structure :
    terminal_stage_map S g s t D ≫ (s.proj s.length ≫ S.structure_morphism_to_spec) =
      t.proj t.length ≫ (g ≫ S.structure_morphism_to_spec) := by
  have h2 : terminal_stage_map S g s t D ≫ s.proj s.length = t.proj t.length ≫ g := by
    rw [IdealSheafTowerWithProjections.tower_projection_eq_structure_map s s.length,
      IdealSheafTowerWithProjections.tower_projection_eq_structure_map t t.length]
    exact terminal_map_naturality D
  have h3 : (terminal_stage_map S g s t D ≫ s.proj s.length) ≫ S.structure_morphism_to_spec
      = (t.proj t.length ≫ g) ≫ S.structure_morphism_to_spec :=
    congrArg (fun φ : t.obj t.length ⟶ S.scheme => φ ≫ S.structure_morphism_to_spec) h2
  exact (Category.assoc _ _ _).symm.trans (h3.trans (Category.assoc _ _ _))

theorem pullback_tower_structure_map :
    terminal_stage_map S g s t D ≫ (s.proj s.length ≫ S.structure_morphism_to_spec) =
      t.proj t.length ≫ (pullback_scheme_with_ideal_along S g).structure_morphism_to_spec := by
  have h : g ≫ S.structure_morphism_to_spec = (pullback_scheme_with_ideal_along S g).structure_morphism_to_spec :=
    (SchemeOverField.pullback_structure_morphism S Y (g ≫ S.structure_morphism_to_spec) g).symm
  refine (terminal_map_comp_structure S g s t D).trans ?_
  exact congrArg (fun f => t.proj t.length ≫ f) h

private theorem comap_transport_index
    (F : ℕ → Scheme.{u}) (J : ∀ n : ℕ, (F n).IdealSheafData) {a b : ℕ} (hab : a = b)
    {Z : Scheme.{u}} (f : Z ⟶ F a) :
    (J a).comap f = (J b).comap (f ≫ eqToHom (congrArg F hab)) := by
  subst hab
  simp

theorem terminal_ideal_eq_comap :
    t.ideal t.length = (s.ideal s.length).comap (terminal_stage_map S g s t D) := by
  have hL : t.length = s.length := D.length_eq
  have key := IdealSheafTowerWithProjections.exists_transform_factor (I := S.ideal) (m := S.mult) (E := S.boundary)
    (d := s.toSchemeTowerOver) t D s.ideal_sheaf_tower_spec.exists_pow_eq_point t.length le_rfl
  refine key.trans ?_
  rw [s.ideal_transform_tower_eq_stage t.length hL.le]
  exact comap_transport_index s.obj s.ideal hL _

private theorem flat_tower_ideal_transfer {transfer_of_algebraic_independent_images : Type u} [Field transfer_of_algebraic_independent_images] {h_arg_13572 vector_action_mul_apply : Scheme.{u}}
    {qq : h_arg_13572 ⟶ Spec (CommRingCat.of transfer_of_algebraic_independent_images)} {gg : h_arg_13572 ⟶ vector_action_mul_apply} [AlgebraicGeometry.Flat gg]
    {II : vector_action_mul_apply.IdealSheafData} {mm : ℕ} {block_sum_equiv : List vector_action_mul_apply.IdealSheafData} {exists_continuous_polynomial_divided_difference : SchemeTowerOver vector_action_mul_apply}
    (tt : IdealSheafTowerWithProjections qq (II.comap gg) mm (block_sum_equiv.map fun A => A.comap gg))
    (block_diagonal_sum : CartesianSchemeTowerMap gg tt.boundary_tower_of_maximal.toBlowupSequence_1 exists_continuous_polynomial_divided_difference.blowup_sequence_of_tower_with_centers)
    (h_loc_1758 : ∀ i ≤ exists_continuous_polynomial_divided_difference.length, AlgebraicGeometry.IsLocallyNoetherian (exists_continuous_polynomial_divided_difference.obj i))
    (h_loc_18819 : ∀ i ≤ tt.length, AlgebraicGeometry.IsLocallyNoetherian (tt.obj i))
    (i j : ℕ) (hi : i ≤ tt.length) (hij : i = j) :
    tt.boundary i =
      (exists_continuous_polynomial_divided_difference.transform_ideal_list_2 block_sum_equiv j).map
        (fun A => A.comap (tt.tower_component_map block_diagonal_sum i hi ≫ eqToHom (congrArg (fun n => exists_continuous_polynomial_divided_difference.obj n) hij))) := by
  subst hij
  simp only [eqToHom_refl, Category.comp_id]
  exact tt.flat_tower_transform_compatibility block_diagonal_sum h_loc_1758 h_loc_18819 i hi

theorem terminal_boundary_eq_map [AlgebraicGeometry.Flat g]
    (h_mem_1729 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (h_loc_18819 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i)) :
    t.boundary t.length =
      (s.boundary s.length).map (fun A => A.comap (terminal_stage_map S g s t D)) := by
  have hlen : t.length = s.length := D.length_eq
  have key := flat_tower_ideal_transfer (exists_continuous_polynomial_divided_difference := s.toSchemeTowerOver) (II := S.ideal) (mm := S.mult)
    (block_sum_equiv := S.boundary) (gg := g) t D h_mem_1729 h_loc_18819 t.length s.length le_rfl hlen
  rw [IdealSheafTowerWithProjections.transform_list_eq_boundary s s.length le_rfl] at key
  exact key

private theorem smooth_comp_eq_to_hom {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (h : Y = Y')
    (hf : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.Smooth (f ≫ eqToHom h) := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  exact hf

private theorem smooth_terminal_tower_map {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth g] {t : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (D : CartesianSchemeTowerMap g t s) : AlgebraicGeometry.Smooth D.terminal_tower_map := by
  rw [CartesianSchemeTowerMap.terminal_tower_map_eq]
  exact smooth_comp_eq_to_hom _ _ (CartesianSchemeTowerMap.smooth_tower_map_component D t.length le_rfl)

theorem smooth_terminal_stage_map [AlgebraicGeometry.Smooth g] :
    AlgebraicGeometry.Smooth (terminal_stage_map S g s t D) := by
  rw [terminal_stage_map_eq]
  exact smooth_terminal_tower_map D

private theorem surjective_comp_eq_to_hom {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (hf : AlgebraicGeometry.Surjective f) (h : Y = Z) :
    AlgebraicGeometry.Surjective (f ≫ eqToHom h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact hf

private theorem surjective_terminal_tower_map {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g] {t : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (D : CartesianSchemeTowerMap g t s) : AlgebraicGeometry.Surjective D.terminal_tower_map := by
  rw [CartesianSchemeTowerMap.terminal_tower_map_eq]
  exact surjective_comp_eq_to_hom _
    (tower_comparison_over_base g t s t.length D.comp D.comp_zero D.pullback
      t.length le_rfl) _

theorem surjective_terminal_stage_map [AlgebraicGeometry.Surjective g] :
    AlgebraicGeometry.Surjective (terminal_stage_map S g s t D) := by
  rw [terminal_stage_map_eq]
  exact surjective_terminal_tower_map D

private theorem ideal_tower_congr (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} {p q : X ⟶ Spec (CommRingCat.of k)} (hpq : p = q)
    (hp : AlgebraicGeometry.LocallyOfFiniteType p)
    (hq : AlgebraicGeometry.LocallyOfFiniteType q)
    {I J : X.IdealSheafData} (hIJ : I = J) {m n : ℕ} (hmn : m = n) :
    @relative_ideal_filtration k _ _ X p hp I m = @relative_ideal_filtration k _ _ X q hq J n := by
  subst hpq
  subst hIJ
  subst hmn
  rfl

theorem pullback_terminal_boundary_decomposition [AlgebraicGeometry.Smooth g]
    (h_loc_16636 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (h_finite_37 : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (pullback_scheme_with_ideal_along S g).structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).theta_value_entry_nonvanishing) :
    (terminal_ideal_sheaf_1 S s h_loc_16636).comap (terminal_stage_map S g s t D) = terminal_ideal_sheaf_1 (pullback_scheme_with_ideal_along S g) t h_finite_37 := by
  have h_loc_13633 : terminal_stage_map S g s t D ≫ (s.proj s.length ≫ S.structure_morphism_to_spec)
      = t.proj t.length ≫ (pullback_scheme_with_ideal_along S g).structure_morphism_to_spec := pullback_tower_structure_map S g s t D
  have local_valuation_transfer_of_variable_family : t.ideal t.length = (s.ideal s.length).comap (terminal_stage_map S g s t D) :=
    terminal_ideal_eq_comap S g s t D
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structure_morphism_to_spec) := by
    have h0 := hVc.smooth
    rwa [terminal_scheme_identity S s h_loc_16636 extra keep] at h0
  have := h_loc_16636
  have := h_finite_37
  have := smooth_terminal_stage_map S g s t D
  have : AlgebraicGeometry.LocallyOfFiniteType
      (terminal_stage_map S g s t D ≫ (s.proj s.length ≫ S.structure_morphism_to_spec)) := by
    rw [h_loc_13633]
    exact h_finite_37
  rw [terminal_ideal_eq_1, terminal_ideal_eq_1,
    ← smooth_scheme_pullback S.base (s.proj s.length ≫ S.structure_morphism_to_spec) (terminal_stage_map S g s t D)
      (s.ideal s.length) S.mult]
  exact ideal_tower_congr S.base h_loc_13633 _ _ local_valuation_transfer_of_variable_family.symm
    (SchemeOverField.pullback_mult S Y (g ≫ S.structure_morphism_to_spec) g).symm

theorem pullback_boundary_prefix_compatibility [AlgebraicGeometry.Smooth g]
    (h_loc_16636 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (h_finite_37 : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (pullback_scheme_with_ideal_along S g).structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).theta_value_entry_nonvanishing) :
    ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).pullback_scheme_data (t.obj t.length)
          (terminal_stage_map S g s t D ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec)
          (terminal_stage_map S g s t D)).with_boundary
        (@List.append (t.obj t.length).IdealSheafData (transport_boundary_list S g s t D extra)
          ((t.boundary t.length).drop keep)) =
      SchemeAlgebra.tower_terminal_scheme (pullback_scheme_with_ideal_along S g) t h_finite_37 (transport_boundary_list S g s t D extra) keep := by
  have h_loc_4400 : terminal_stage_map S g s t D ≫ (s.proj s.length ≫ S.structure_morphism_to_spec)
      = t.proj t.length ≫ (pullback_scheme_with_ideal_along S g).structure_morphism_to_spec := pullback_tower_structure_map S g s t D
  have h_loc_13933 : (terminal_ideal_sheaf_1 S s h_loc_16636).comap (terminal_stage_map S g s t D) = terminal_ideal_sheaf_1 (pullback_scheme_with_ideal_along S g) t h_finite_37 :=
    pullback_terminal_boundary_decomposition S g s t D h_loc_16636 h_finite_37 extra keep hVc
  simp only [SchemeAlgebra.tower_terminal_scheme, SchemeOverField.pullback_scheme_data, SchemeOverField.with_boundary]
  congr 1

private theorem map_comap_list_comp {X₁ X₂ : Scheme.{u}} (f : X₁ ⟶ X₂)
    (E has_normalized_inverse_data : List X₂.IdealSheafData) (h_arg_12464 : List X₁.IdealSheafData) (n : ℕ)
    (h : h_arg_12464 = has_normalized_inverse_data.map (fun A' => A'.comap f)) :
    List.map (fun Isr_100 : X₂.IdealSheafData => Isr_100.comap f) (E ++ has_normalized_inverse_data.drop n)
      = List.map (fun Isr_100 : X₂.IdealSheafData => Isr_100.comap f) E ++ h_arg_12464.drop n := by
  subst h
  rw [List.map_append, List.map_drop]

private theorem finite_type_ideal_boundary_transfer {P : ℕ → Prop} {sec_103 : ℕ} {A B : scheme_parameter_type.{u}}
    (hspec : BoundaryBaseChangeCompatibility P sec_103 A B) (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim)
    (hO : T.admissible_scheme_with_ideal)
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec) (hD : T.finite_type_ideal_condition hft)
    (h_loc_6251 : sec_103 < T.boundary.length)
    (upper_half_plane_quadruple : Scheme.{u}) (q : upper_half_plane_quadruple ⟶ Spec (CommRingCat.of T.base)) (h : upper_half_plane_quadruple ⟶ T.scheme)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth h) (finite_family_of_valuation_bound : AlgebraicGeometry.Surjective h)
    (hq : h ≫ T.structure_morphism_to_spec = q) (E' : List upper_half_plane_quadruple.IdealSheafData)
    (hbe : SchemeOverField.boundary_list_relation (T.pullback_scheme_data upper_half_plane_quadruple q h).boundary E')
    (h_loc_24431 : List.take (sec_103 + 1) E' = List.take (sec_103 + 1) (T.pullback_scheme_data upper_half_plane_quadruple q h).boundary)
    (hV2 : ((T.pullback_scheme_data upper_half_plane_quadruple q h).with_boundary E').theta_value_entry_nonvanishing)
    (hP2 : P ((T.pullback_scheme_data upper_half_plane_quadruple q h).with_boundary E').dim)
    (h_loc_2182 : ((T.pullback_scheme_data upper_half_plane_quadruple q h).with_boundary E').admissible_scheme_with_ideal)
    (h_finite_74 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.pullback_scheme_data upper_half_plane_quadruple q h).with_boundary E').structure_morphism_to_spec)
    (analytic_norm_bound_eq : ((T.pullback_scheme_data upper_half_plane_quadruple q h).with_boundary E').finite_type_ideal_condition h_finite_74)
    (h_arg_3942 : sec_103 < ((T.pullback_scheme_data upper_half_plane_quadruple q h).with_boundary E').boundary.length) :
    scheme_data_compatible h (A ((T.pullback_scheme_data upper_half_plane_quadruple q h).with_boundary E')).toBlowupSequence_1
      (A T).toBlowupSequence_1 := by
  have := eval2_smul_of_is_homogeneous
  have := finite_family_of_valuation_bound
  exact hspec.char_zero_scheme_condition T hV hP hO hD h_loc_6251 upper_half_plane_quadruple q h hq E' hbe h_loc_24431 hV2 hP2 h_loc_2182 analytic_norm_bound_eq h_arg_3942

theorem specialization_boundary_induction [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g]
    (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (P : ℕ → Prop) (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u}) (j : ℕ)
    (hspec : BoundaryBaseChangeCompatibility P j (A j) B)
    (rc : (S' : SchemeOverField.{u}) → S'.dim ≤ T.dim → ℕ → S'.UltrafilterSpecialization)
    (hrc : ∀ (S' : SchemeOverField.{u}) (h : S'.dim ≤ T.dim) (i : ℕ), rc S' h i = A i S')
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (h_loc_16636 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (h_finite_37 : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (pullback_scheme_with_ideal_along S g).structure_morphism_to_spec))
    (hV : S.theta_value_entry_nonvanishing) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (h_mem_1729 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hV' : (pullback_scheme_with_ideal_along S g).theta_value_entry_nonvanishing)
    (h_loc_12522 : ∀ x : ↥(pullback_scheme_with_ideal_along S g).scheme,
      ideal_order_at (pullback_scheme_with_ideal_along S g).ideal x ≤ (((pullback_scheme_with_ideal_along S g).mult : ℕ) : ℕ∞))
    (h_loc_18819 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hdim : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).dim ≤ T.dim)
    (hP : P (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).dim)
    (hVc : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).theta_value_entry_nonvanishing)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ Isr_100 ∈ (s.boundary s.length).take keep,
      order_at_least_locus (s.ideal s.length) S.mult ∩ (Isr_100.support : Set ↥(s.obj s.length)) = ∅)
    (h_le_52 : (SchemeAlgebra.tower_terminal_scheme (pullback_scheme_with_ideal_along S g) t h_finite_37
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.terminal_tower_map) keep).dim ≤ T.dim)
    (hP' : P (SchemeAlgebra.tower_terminal_scheme (pullback_scheme_with_ideal_along S g) t h_finite_37
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.terminal_tower_map) keep).dim)
    (h_arg_1056 : (SchemeAlgebra.tower_terminal_scheme (pullback_scheme_with_ideal_along S g) t h_finite_37
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.terminal_tower_map) keep).theta_value_entry_nonvanishing)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.terminal_tower_map)
      ((t.boundary t.length).drop keep)).length)
    (h_loc_24606 : ∀ Isr_100 ∈ (t.boundary t.length).take keep,
      order_at_least_locus (t.ideal t.length) (pullback_scheme_with_ideal_along S g).mult ∩
        (Isr_100.support : Set ↥(t.obj t.length)) = ∅) :
    Nonempty (CartesianSchemeTowerMap g
      (SchemeGeometry_1.extend_tower_with_ideals hinv T rc (pullback_scheme_with_ideal_along S g) t
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.terminal_tower_map)
        keep j).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.extend_tower_with_ideals hinv T rc S s extra keep j).boundary_tower_of_maximal.toBlowupSequence_1) := by
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (terminal_stage_map S g s t D) := smooth_terminal_stage_map S g s t D
  have finite_family_of_valuation_bound : AlgebraicGeometry.Surjective (terminal_stage_map S g s t D) := surjective_terminal_stage_map S g s t D
  have h_loc_2456 : (pullback_scheme_with_ideal_along S g).mult = S.mult :=
    SchemeOverField.pullback_mult S Y (g ≫ S.structure_morphism_to_spec) g
  have hm' : 1 ≤ (pullback_scheme_with_ideal_along S g).mult := le_of_le_of_eq hm h_loc_2456.symm
  have hb1 : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).boundary
      = extra ++ (s.boundary s.length).drop keep := rfl
  have noe_100 : ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).pullback_scheme_data (t.obj t.length)
        (terminal_stage_map S g s t D ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec)
        (terminal_stage_map S g s t D)).boundary
      = transport_boundary_list S g s t D extra ++ (t.boundary t.length).drop keep := by
    refine (SchemeOverField.pullback_boundary_eq_map (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep)
        (t.obj t.length)
        (terminal_stage_map S g s t D ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec)
        (terminal_stage_map S g s t D)).trans ?_
    exact map_comap_list_comp (terminal_stage_map S g s t D) extra (s.boundary s.length)
      (t.boundary t.length) keep (terminal_boundary_eq_map S g s t D h_mem_1729 h_loc_18819)
  have hbe : SchemeOverField.boundary_list_relation
      ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).pullback_scheme_data (t.obj t.length)
        (terminal_stage_map S g s t D ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec)
        (terminal_stage_map S g s t D)).boundary
      (transport_boundary_list S g s t D extra ++ (t.boundary t.length).drop keep) := by
    have hrefl : ∀ L L' : List (t.obj t.length).IdealSheafData,
        L = L' → SchemeOverField.boundary_list_relation L L' := by
      rintro L L' rfl
      exact SchemeOverField.boundary_list_relation.exists_root_reflection_matrix L
    exact hrefl _ _ noe_100
  have h_loc_24431 : List.take (j + 1) (transport_boundary_list S g s t D extra ++ (t.boundary t.length).drop keep)
      = List.take (j + 1)
          (((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).pullback_scheme_data (t.obj t.length)
            (terminal_stage_map S g s t D ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec)
            (terminal_stage_map S g s t D)).boundary) :=
    congrArg (fun l => List.take (j + 1) l) noe_100.symm
  have hlo_102 : ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).pullback_scheme_data (t.obj t.length)
        (terminal_stage_map S g s t D ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec)
        (terminal_stage_map S g s t D)).with_boundary
        (transport_boundary_list S g s t D extra ++ (t.boundary t.length).drop keep)
      = SchemeAlgebra.tower_terminal_scheme (pullback_scheme_with_ideal_along S g) t h_finite_37
          (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.terminal_tower_map) keep :=
    pullback_boundary_prefix_compatibility S g s t D h_loc_16636 h_finite_37 extra keep hVc
  have h_loc_15053 : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).admissible_scheme_with_ideal :=
    normalized_scheme_center h_loc_6437 S hV hm hO s h_loc_16636 extra keep hVc
  have hD1 := boundary_sequence_finite_type_criterion h_loc_6437 S hV hm hO s h_loc_16636 extra keep hVc
  have h_lt_428 : j < (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).boundary.length := by
    rw [hb1]
    exact hj
  have h_loc_10302 := normalized_scheme_center h_loc_6437 (pullback_scheme_with_ideal_along S g) hV' hm' h_loc_12522 t h_finite_37
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.terminal_tower_map) keep h_arg_1056
  have h_loc_2864 := boundary_sequence_finite_type_criterion h_loc_6437 (pullback_scheme_with_ideal_along S g) hV' hm' h_loc_12522 t h_finite_37
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.terminal_tower_map) keep h_arg_1056
  have h_gt_5 : ∀ T' : SchemeOverField.{u},
      T' = SchemeAlgebra.tower_terminal_scheme (pullback_scheme_with_ideal_along S g) t h_finite_37
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.terminal_tower_map) keep →
      T'.theta_value_entry_nonvanishing ∧ P T'.dim ∧ T'.admissible_scheme_with_ideal ∧ j < T'.boundary.length ∧
        ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T'.structure_morphism_to_spec, T'.finite_type_ideal_condition hft := by
    rintro T' rfl
    exact ⟨h_arg_1056, hP', h_loc_10302, hj', fun _ => h_loc_2864⟩
  obtain ⟨hV2, hP2, h_loc_2182, h_arg_3942, analytic_norm_bound_eq⟩ := h_gt_5 _ hlo_102
  have h0 := finite_type_ideal_boundary_transfer hspec (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep)
      hVc hP h_loc_15053 _ hD1 h_lt_428 (t.obj t.length)
      (terminal_stage_map S g s t D ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec)
      (terminal_stage_map S g s t D) eval2_smul_of_is_homogeneous finite_family_of_valuation_bound rfl
      (transport_boundary_list S g s t D extra ++ (t.boundary t.length).drop keep) hbe h_loc_24431
      hV2 hP2 h_loc_2182 hV2.membership_eq (analytic_norm_bound_eq hV2.membership_eq) h_arg_3942
  have h_loc_23532 : scheme_data_compatible (terminal_stage_map S g s t D)
      (A j (SchemeAlgebra.tower_terminal_scheme (pullback_scheme_with_ideal_along S g) t h_finite_37
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.terminal_tower_map) keep)).toBlowupSequence_1
      (A j (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep)).toBlowupSequence_1 :=
    scheme_data_compatible.ideal_morphism_transport (eq_of_heq ((A j).tower_heq_of_eq hlo_102)) rfl h0
  obtain ⟨h_arg_8806, h_loc_12097, -⟩ := specialization_by_dimension_induction h_loc_6437 hinv T P A B j hspec rc hrc S hV hm hO s
    extra keep h_loc_16636 hdim hP hVc hj hsep
  obtain ⟨h_loc_22301, h_loc_24518, -⟩ := specialization_by_dimension_induction h_loc_6437 hinv T P A B j hspec rc hrc (pullback_scheme_with_ideal_along S g)
    hV' hm' h_loc_12522 t (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.terminal_tower_map) keep
    h_finite_37 h_le_52 hP' h_arg_1056 hj' h_loc_24606
  rw [h_loc_12097, h_loc_24518]
  refine ⟨(IdealSheafTowerWithProjections.compare_ideal_boundary_towers g s _ t _ hinv D ?_).tower_map_condition⟩
  exact (scheme_data_compatible.ideal_morphism_transport
    (SchemeTowerOver.associated_tower_eq _ _ _ _ _ h_loc_22301).symm
    (SchemeTowerOver.associated_tower_eq _ _ _ _ _ h_arg_8806).symm
    ((h_loc_23532.scheme_data_compatible_of_equivalent (SchemeTowerOver.tower_of_centers_compatible _).symm).scheme_data_of_compatible_sequence
      (SchemeTowerOver.tower_of_centers_compatible _).symm)).tower_map_condition

end SchemeConstructions

end SchemeGeometry_7

end
