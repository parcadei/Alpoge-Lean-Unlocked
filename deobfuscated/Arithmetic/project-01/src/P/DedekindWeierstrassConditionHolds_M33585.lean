import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.IntegralMatrixWitness_M45796
import P.ExistsIntegralAdjointSeparator_M11158

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.F

open residue_matrix_condition_6 Polynomial

theorem dedekind_weierstrass_condition_holds_5 : residue_matrix_condition_6.F.nonempty_frame_of_elliptic_curve := by
  intro K _ _ W _
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by simp [WeierstrassCurve.twoTorsionPolynomial]
  have commuting_matrix_polynomial_relation : (W.twoTorsionPolynomial.toPoly.map (algebraMap K (AlgebraicClosure K))).Splits :=
    IsAlgClosed.splits _
  obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three ha).1 commuting_matrix_polynomial_relation
  have hd : W.twoTorsionPolynomial.discr ≠ 0 :=
    W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic (isUnit_iff_ne_zero.2 two_ne_zero)
  obtain ⟨hxy, hxz, hyz⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha h3).1 hd
  have scaled_root_bound : ∀ t ∈ ({x, y, z} : Multiset (AlgebraicClosure K)),
      aeval t W.twoTorsionPolynomial.toPoly = 0 := by
    intro t ht
    rw [← h3, Cubic.map_roots, mem_roots'] at ht
    have := ht.2
    rwa [IsRoot.def, eval_map_algebraMap] at this
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (y - x) two_pos
  refine ⟨{ e := ![x, y, z], s := s, root := ?_, inj := ?_, sq := by simpa using hs }⟩
  · intro i
    fin_cases i
    · exact scaled_root_bound x (by simp)
    · exact scaled_root_bound y (by simp)
    · exact scaled_root_bound z (by simp)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all


end residue_matrix_condition_6.F
