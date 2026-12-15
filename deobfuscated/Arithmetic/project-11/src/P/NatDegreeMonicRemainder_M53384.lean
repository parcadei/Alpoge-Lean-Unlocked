import P.Value_M39105

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

variable {R : Type} [CommRing R]

def monic_remainder (g A : R[X][X]) (hg : g.Monic) : R[X][X] :=
  (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A)).charpoly

theorem monic_remainder_monic (g A : R[X][X]) (hg : g.Monic) : (monic_remainder g A hg).Monic := by
  exact Matrix.charpoly_monic _

theorem nat_degree_monic_remainder [Nontrivial R] (g A : R[X][X]) (hg : g.Monic) :
    (monic_remainder g A hg).natDegree = g.natDegree := by
  rw [monic_remainder, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rfl

theorem monic_remainder_eval_eq_zero {S : Type} [CommRing S] (g A : R[X][X]) (hg : g.Monic)
    (ψ : R →+* S) (t y : S) (hy : g.eval₂ (eval₂RingHom ψ t) y = 0) :
    (monic_remainder g A hg).eval₂ (eval₂RingHom ψ t) (A.eval₂ (eval₂RingHom ψ t) y) = 0 := by
  set φ : AdjoinRoot g →+* S := AdjoinRoot.lift (eval₂RingHom ψ t) y hy
  have hφ : φ.comp (algebraMap R[X] (AdjoinRoot g)) = eval₂RingHom ψ t :=
    AdjoinRoot.lift_comp_of hy
  have house_zero_2 : aeval (AdjoinRoot.mk g A) (monic_remainder g A hg) = 0 := by
    apply (injective_iff_map_eq_zero
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis)).mp
      (Algebra.leftMulMatrix_injective _)
    rw [← Polynomial.aeval_algHom_apply, monic_remainder, Matrix.aeval_self_charpoly]
  have h := congrArg φ house_zero_2
  rw [aeval_def, Polynomial.hom_eval₂, hφ, map_zero] at h
  simpa [φ, AdjoinRoot.lift_mk] using h

end ExplicitBounds_1.NumberFieldPlaces_1
