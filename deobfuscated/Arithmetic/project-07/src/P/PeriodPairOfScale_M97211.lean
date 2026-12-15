module
public import P.ModularTorsionCoordinate_M25666

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

noncomputable def period_pair_of_scale (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair where
  ω₁ := μ
  ω₂ := μ * τ
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h' : s • (1 : ℂ) + t • (τ : ℂ) = 0 := by
      have hm : μ * (s • (1 : ℂ) + t • (τ : ℂ)) = 0 := by
        rw [← h]
        simp only [Complex.real_smul]
        ring
      exact (mul_eq_zero.1 hm).resolve_left hμ
    exact LinearIndependent.pair_iff.1 (period_pair_of_tau τ).indep s t h'

end Corollaries_1
