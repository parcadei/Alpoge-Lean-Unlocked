import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafPullbackEqComap_M66304
import R.LaurentCoefficientBound_M09965
import R.EtaleCoordinateChart_M97060
import R.IdealBoundaryOfSmoothCenter_M97966
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.MemSupportComapOfMemSupport_M17658
import R.MatrixMeasureMulLe_M80962
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.OrderLocusSubsetOfPowLe_M14553
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeTowerOver

private theorem exists_transform_factor_1 {X : Scheme.{u}} (d : SchemeTowerOver X)
    (K A : X.IdealSheafData) (m l : ℕ) (hbase : K ^ m ≤ A ^ (m - l)) (t : ℕ)
    (ht : t ≤ d.length)
    (h_arg_6081 : ∀ i < t, ∃ B : (d.obj (i + 1)).IdealSheafData,
      pullback_ideal_sheaf (d.map i) (d.center i) ^ m * B = (d.ideal_transform_tower A m i).comap (d.map i))
    (h_arg_2901 : ∀ i < t, ∃ B : (d.obj (i + 1)).IdealSheafData,
      pullback_ideal_sheaf (d.map i) (d.center i) ^ (m - l) * B =
        (d.ideal_transform_tower K (m - l) i).comap (d.map i)) :
    d.ideal_transform_tower K (m - l) t ^ m ≤ d.ideal_transform_tower A m t ^ (m - l) := by
  revert ht h_arg_6081 h_arg_2901
  induction t with
  | zero =>
      intro _ _ _
      rw [SchemeTowerOver.ideal_transform_tower_zero, SchemeTowerOver.ideal_transform_tower_zero,
        ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_pow]
      exact Scheme.IdealSheafData.comap_mono (f := d.isoZero.hom) hbase
  | succ n ih =>
      intro ht h_arg_6081 h_arg_2901
      have hn : n < d.length := lt_of_lt_of_le (Nat.lt_succ_self n) ht
      have h_loc_21380 : ideal_sheaf_condition_3 (pullback_ideal_sheaf (d.map n) (d.center n)) :=
        pullback_ideal_sheaf_condition (d.boundary_lt_eq n hn)
      exact controlled_transform_factorization d K A m l n h_loc_21380
        (h_arg_2901 n (Nat.lt_succ_self n)) (h_arg_6081 n (Nat.lt_succ_self n))
        (ih (le_of_lt hn) (fun i hi => h_arg_6081 i (Nat.lt_succ_of_lt hi))
          (fun i hi => h_arg_2901 i (Nat.lt_succ_of_lt hi)))

theorem tower_step_noetherian {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (d : SchemeTowerOver X) (p : X ⟶ Spec (CommRingCat.of k)) (A : X.IdealSheafData) (n t : ℕ)
    (ht : t < d.length) [AlgebraicGeometry.IsLocallyNoetherian (d.obj (t + 1))]
    [AlgebraicGeometry.Smooth (d.proj t ≫ p)]
    (E : List (d.obj t).IdealSheafData)
    (hE : boundary_resolution_condition (d.proj t ≫ p) (d.center t) E)
    (h_loc_11950 : ↑(d.center t).support ⊆ order_at_least_locus (d.ideal_transform_tower A n t) n) :
    ∃ B : (d.obj (t + 1)).IdealSheafData,
      pullback_ideal_sheaf (d.map t) (d.center t) ^ n * B = (d.ideal_transform_tower A n t).comap (d.map t) := by
  have hle : d.ideal_transform_tower A n t ≤ d.center t ^ n :=
    ideal_boundary_of_smooth_center (d.proj t ≫ p) (d.center t) (d.ideal_transform_tower A n t) E hE n h_loc_11950
  obtain ⟨B, hB, -⟩ :=
    exists_unique_ideal_transform (d.map t) (d.center t) (d.ideal_transform_tower A n t) n
      (d.boundary_lt_eq t ht) hle
  exact ⟨B, hB⟩

end SchemeTowerOver

namespace SchemeGeometry

theorem boundary_replacement_reduction
    (hres : scheme_resolution_property_3.{u}) (hno : noetherian_of_ideal_morphism_condition.{u})
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
    (j : ℕ) (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (h_loc_19390 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec I₀ T.mult)
    (l : ℕ) (hl : l < T.mult) (t : ℕ) (ht : t ≤ s.length)
    (h_arg_6081 : ∀ i < t, ∃ B : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map i)
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult i).comap
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map i))
    (h_arg_2378 : ∀ i < t, ∃ B : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map i)
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l i).comap
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map i)) :
    resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
      (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t ^ (T.mult - l) := by
  have ht' : t ≤ (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).length := by
    rw [replace_boundary_sequence_1 hres hno T j hj I₀ E₀ s hpr]
    exact ht
  exact SchemeTowerOver.exists_transform_factor_1 (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr)
    (iterate_ideal_sheaf_1 T.base T.structure_morphism_to_spec l I₀) I₀ T.mult l
    (ideal_sheaf_order_condition.pow_le_span_bounded_monomials T.base T.structure_morphism_to_spec h_loc_19390 hl) t ht' h_arg_6081 h_arg_2378

end SchemeGeometry

end SchemeGeometry_7

end
