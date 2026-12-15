module
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace Corollaries_1


theorem algebraic_closure_automorphism_condition {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {h_loc_6927 : K ≃+* K} (hiso : ∀ x, ‖h_loc_6927 x‖ = ‖x‖)
    (σ' : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hσ' : ∀ x, σ' (algebraMap K (AlgebraicClosure K) x) = algebraMap K (AlgebraicClosure K) (h_loc_6927 x))
    (z : AlgebraicClosure K) :
    spectralNorm K (AlgebraicClosure K) (σ' z) = spectralNorm K (AlgebraicClosure K) z := by
  have hcomp : (algebraMap K (AlgebraicClosure K)).comp (h_loc_6927 : K →+* K) =
      (σ' : AlgebraicClosure K →+* AlgebraicClosure K).comp (algebraMap K (AlgebraicClosure K)) := by
    ext x
    exact (hσ' x).symm
  have stable_subspace_of_commuting_span := minpoly.map_eq_of_equiv_equiv hcomp z
  unfold spectralNorm
  rw [← stable_subspace_of_commuting_span]
  unfold spectralValue
  congr 1
  funext n
  have exists_weighted_homogeneous_monic_relation : (Polynomial.map (h_loc_6927 : K →+* K) (minpoly K z)).natDegree = (minpoly K z).natDegree :=
    Polynomial.natDegree_map_eq_of_injective (f := (h_loc_6927 : K →+* K)) h_loc_6927.injective _
  simp only [spectralValueTerms, exists_weighted_homogeneous_monic_relation, Polynomial.coeff_map, RingEquiv.coe_toRingHom, hiso]

end Corollaries_1
