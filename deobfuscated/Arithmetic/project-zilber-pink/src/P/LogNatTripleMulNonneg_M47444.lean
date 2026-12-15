module

public import P.GeneratedSublatticeOfWeightParity_M54562
public import P.RationalBoundOfScaledAdjointPair_M40518

@[expose] public section

noncomputable section
namespace com_125.EquivariantRadialContraction
open Ari_102 Ari_102.DenseRationalPlaceSystem

theorem log_nat_triple_mul_nonneg (a b c : ℕ) : 0 ≤ Real.log ((a : ℝ) * b * c) := by
  have h : ((a : ℝ) * b * c) = ((a * b * c : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

end com_125.EquivariantRadialContraction
