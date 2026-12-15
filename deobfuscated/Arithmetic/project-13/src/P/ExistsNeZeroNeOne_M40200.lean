module

public import P.ExistsNonsingularDerivativeMatrix_M99009
public import P.ExistsRelationWithNonzeroConstant_M07851

@[expose] public section

noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem exists_ne_zero_ne_one (p : ℕ) [Fact p.Prime] : ∃ α : AlgebraicClosure (ZMod p), α ≠ 0 ∧ α ≠ 1 := by
  classical
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosure (ZMod p)))
  exact ⟨α, by simpa using hα⟩

end Ari_102.PrimeLocalAnalysis
