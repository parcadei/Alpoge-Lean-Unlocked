import P.IntegralThetaFamily_M09421
import P.ExistsValuationAdaptedCoordinates_M57733

namespace NumberFieldEmbeddings_1

open Eff_100 CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

theorem Isomorphic_1.group_iso_of_abelian_variety_iso {K : Equ_100} {A B : Abe_100 K} (h : Isomorphic_1 A B) :
    Nonempty (Grp.mk A.X ≅ Grp.mk B.X) := by
  obtain ⟨f, φ, h⟩ := h
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    is_dependent_over_set.lift_unique_1 (S := Set.univ) (Set.image_univ ▸ is_dependent_over_set.homogeneous_mem_span_of_degree_gt (algebraMap K Alg_100) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans ((congrArg WittCoordinateLift.hom (φ.map_add (.ofMul (P ≫ fst _ _)) (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm) mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one, _root_.mul_one]

theorem frobenius_lift_compatible_of_iso : arithmetic_geometry_reduction := fun _ _ _ _ _ h ⟨G, proper, smooth, ⟨ψ⟩⟩ =>
  ⟨G, proper, smooth, h.group_iso_of_abelian_variety_iso.map (· ≪≫ ψ)⟩

end NumberFieldEmbeddings_1
