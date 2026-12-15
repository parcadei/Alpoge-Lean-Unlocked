import Mathlib
import R.ReesConstantLocalization_M20593
import R.ReesDegreeOneMem_M25636

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

universe u

variable {R : Type u} [CommRing R]

private theorem rees_zero_algebra_map (I : Ideal R) (x : ↥(rees_graded_piece I 0)) :
    algebraMap ↥(rees_graded_piece I 0) ↥(reesAlgebra I) x = (x : ↥(reesAlgebra I)) := rfl

private theorem rees_zero_map_constant (I : Ideal R) (r : R) :
    algebraMap R ↥(reesAlgebra I) r =
      algebraMap ↥(rees_graded_piece I 0) ↥(reesAlgebra I) (rees_degree_zero_equiv I r) := by
  apply Subtype.ext
  rw [rees_zero_algebra_map, coe_rees_constant]
  rfl

private noncomputable def rees_generated_subalgebra (I : Ideal R) (s : Set ↥(reesAlgebra I)) :
    Subalgebra R ↥(reesAlgebra I) where
  toSubsemiring := (Algebra.adjoin ↥(rees_graded_piece I 0) s).toSubsemiring
  algebraMap_mem' := fun r => by
    rw [rees_zero_map_constant]
    exact Subalgebra.algebraMap_mem (Algebra.adjoin ↥(rees_graded_piece I 0) s) _

private theorem mem_adjoin_of_mem_subalgebra (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (x : ↥(reesAlgebra I)) (hx : x ∈ rees_generated_subalgebra I s) :
    x ∈ Algebra.adjoin ↥(rees_graded_piece I 0) s := hx

private theorem mem_subalgebra_of_mem_adjoin (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (x : ↥(reesAlgebra I)) (hx : x ∈ Algebra.adjoin ↥(rees_graded_piece I 0) s) :
    x ∈ rees_generated_subalgebra I s := hx

private theorem adjoin_le_rees_subalgebra (I : Ideal R) (s : Set ↥(reesAlgebra I)) :
    Algebra.adjoin R s ≤ rees_generated_subalgebra I s := by
  refine Algebra.adjoin_le ?_
  intro y hy
  rw [SetLike.mem_coe]
  exact mem_subalgebra_of_mem_adjoin I s y (Algebra.subset_adjoin hy)

private theorem rees_adjoin_eq_top (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (hs : Algebra.adjoin R s = ⊤) : Algebra.adjoin ↥(rees_graded_piece I 0) s = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Algebra.adjoin R s := by
    rw [hs]
    exact Algebra.mem_top
  exact mem_adjoin_of_mem_subalgebra I s x (adjoin_le_rees_subalgebra I s hx)

theorem finite_type_rees_over_degree_zero (I : Ideal R) [IsNoetherianRing R] :
    Algebra.FiniteType ↥(rees_graded_piece I 0) ↥(reesAlgebra I) := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType R ↥(reesAlgebra I)).out
  exact ⟨⟨s, rees_adjoin_eq_top I (↑s : Set ↥(reesAlgebra I)) hs⟩⟩

instance finite_type_rees_algebra_over_degree_zero (I : Ideal R) [IsNoetherianRing R] :
    Algebra.FiniteType ↥(rees_graded_piece I 0) ↥(reesAlgebra I) :=
  finite_type_rees_over_degree_zero I

private theorem proper_comp_iso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : AlgebraicGeometry.IsProper f) (hg : IsIso g) :
    AlgebraicGeometry.IsProper (f ≫ g) := by
  have := hf
  have := hg
  infer_instance

theorem proper_affine_blowup (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.IsProper (SchemeBlowup.ideal_scheme_morphism I) := by
  have hft : Algebra.FiniteType ↥(rees_graded_piece I 0) ↥(reesAlgebra I) :=
    finite_type_rees_over_degree_zero I
  have h1 : AlgebraicGeometry.IsProper (AlgebraicGeometry.Proj.toSpecZero (rees_graded_piece I)) :=
    inferInstance
  rw [SchemeBlowup.blowup_morphism_eq_proj_comp]
  exact proper_comp_iso _ _ h1 (isIso_SpecMap_iff.mpr (rees_degree_zero_equiv I).bijective)

instance proper_ideal_blowup (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.IsProper (SchemeBlowup.ideal_scheme_morphism I) :=
  proper_affine_blowup I

theorem blowup_locally_of_finite_type (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.LocallyOfFiniteType (SchemeBlowup.ideal_scheme_morphism I) := by
  have := proper_affine_blowup I
  infer_instance

instance locally_of_finite_type_ideal_blowup (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.LocallyOfFiniteType (SchemeBlowup.ideal_scheme_morphism I) :=
  blowup_locally_of_finite_type I

theorem blowup_universally_closed (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.UniversallyClosed (SchemeBlowup.ideal_scheme_morphism I) := by
  have := proper_affine_blowup I
  infer_instance

instance universally_closed_ideal_blowup (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.UniversallyClosed (SchemeBlowup.ideal_scheme_morphism I) :=
  blowup_universally_closed I

theorem blowup_quasi_compact (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.QuasiCompact (SchemeBlowup.ideal_scheme_morphism I) := by
  have := proper_affine_blowup I
  infer_instance

instance quasi_compact_ideal_blowup (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.QuasiCompact (SchemeBlowup.ideal_scheme_morphism I) :=
  blowup_quasi_compact I

end SchemeGeometry_7
