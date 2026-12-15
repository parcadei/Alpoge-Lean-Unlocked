import Mathlib
import R.FlatModelMap_M64701
import R.IndexedSchemeNoetherian_M86477
import R.IdealImageFlatBaseChange_M73430
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry_7

namespace FlatModelMap

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {h_arg_6751 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType h_arg_6751]
  {S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex} {S' : AffineSchemeModel k' Y' h_arg_6751}

private theorem map_ideal_eq_ker {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    I.map f = Scheme.Hom.ker (I.subschemeι ≫ f) := rfl

theorem reindexed_stage_ideal_comap (F : FlatModelMap S S') (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le) :
    S'.stage_ideal_sheaf j =
      (S.stage_ideal_sheaf (F.reindex j)).comap (F.reindexed_scheme_map j hj.le) := by
  have h1 : S'.stage_ideal_sheaf_2 j
      = (S.stage_ideal_sheaf_2 (F.reindex j)).comap (F.matrix_period_point j hj.le) := F.center_eq j hj
  have h2 : F.reindexed_scheme_map j hj.le ≫ S.stage_morphism (F.reindex j)
      = S'.stage_morphism j ≫ F.matrix_period_point j hj.le := F.reindexed_stage_naturality j hj.le
  calc S'.stage_ideal_sheaf j = (S'.stage_ideal_sheaf_2 j).comap (S'.stage_morphism j) := rfl
    _ = ((S.stage_ideal_sheaf_2 (F.reindex j)).comap (F.matrix_period_point j hj.le)).comap (S'.stage_morphism j) := by
        rw [h1]
    _ = (S.stage_ideal_sheaf_2 (F.reindex j)).comap (S'.stage_morphism j ≫ F.matrix_period_point j hj.le) := by
        simp [Scheme.IdealSheafData.comap_comp]
    _ = (S.stage_ideal_sheaf_2 (F.reindex j)).comap
          (F.reindexed_scheme_map j hj.le ≫ S.stage_morphism (F.reindex j)) := by rw [h2]
    _ = ((S.stage_ideal_sheaf_2 (F.reindex j)).comap (S.stage_morphism (F.reindex j))).comap
          (F.reindexed_scheme_map j hj.le) := by simp [Scheme.IdealSheafData.comap_comp]
    _ = (S.stage_ideal_sheaf (F.reindex j)).comap (F.reindexed_scheme_map j hj.le) := rfl

theorem stage_ideal_eq_comap (F : FlatModelMap S S') (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le) :
    S'.stage_ideal_2 j =
      (S.stage_ideal_2 (F.reindex j)).comap (F.reindexed_scheme_map j hj.le) := by
  have exists_chain_preimage : AlgebraicGeometry.Flat (F.reindexed_scheme_map j hj.le) := F.flat_reindexed_scheme_map j hj.le
  have h_loc_12189 : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme (F.reindex j)) :=
    S.indexed_scheme_noetherian_1 (F.reindex j) (F.norm_submatrix_equiv_le hj.le)
  have hqc : AlgebraicGeometry.QuasiCompact (S.indexed_open (F.reindex j)).ι :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hpb : IsPullback (F.reindexed_scheme_map j hj.le ∣_ S.indexed_open (F.reindex j))
      ((F.reindexed_scheme_map j hj.le ⁻¹ᵁ S.indexed_open (F.reindex j)).ι)
      (S.indexed_open (F.reindex j)).ι (F.reindexed_scheme_map j hj.le) :=
    AlgebraicGeometry.isPullback_morphismRestrict _ _
  have key := ideal_image_flat_base_change hpb
      ((S.stage_ideal_sheaf (F.reindex j)).comap (S.indexed_open (F.reindex j)).ι)
  have htrace : S'.stage_ideal_sheaf j
      = (S.stage_ideal_sheaf (F.reindex j)).comap (F.reindexed_scheme_map j hj.le) :=
    F.reindexed_stage_ideal_comap j hj
  have hcomap :
      ((S.stage_ideal_sheaf (F.reindex j)).comap (S.indexed_open (F.reindex j)).ι).comap
          (F.reindexed_scheme_map j hj.le ∣_ S.indexed_open (F.reindex j))
        = (S'.stage_ideal_sheaf j).comap
            ((F.reindexed_scheme_map j hj.le ⁻¹ᵁ S.indexed_open (F.reindex j)).ι) := by
    rw [htrace, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hpb.w]
  rw [S'.stage_ideal_eq_kernel j, S.stage_ideal_eq_kernel (F.reindex j),
    ← map_ideal_eq_ker (S'.indexed_open j).ι, ← map_ideal_eq_ker (S.indexed_open (F.reindex j)).ι,
    F.indexed_open_eq_preimage j hj, key, hcomap]

end FlatModelMap

end SchemeGeometry_7

end
