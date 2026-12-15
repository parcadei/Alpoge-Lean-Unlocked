module

public import P.RationalAdjointSpan_M30052
import P.FieldValuedPoint_M62479

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem GaloisEquivariantPlaneData.eventually_plane_integral_estimate (P : GaloisEquivariantPlaneData p M) : ∀ᶠ n : ℕ in atTop,
    ((n + 2).choose 2 : ℕ) * M.paired_integrals_eq_diagonal - (n + 1) * (exists_separating_dot_product P.c.z P.c.R + ∑ j, ∑ a, exists_separating_dot_product (P.z j a) P.c.R) -
      p * (sum_prod_dot_product P.c.z P.c.R + ∑ j, ∑ a, sum_prod_dot_product (P.z j a) P.c.R) +
      (∑ j, sum_prod_dot_product (P.projective_coordinate j) ((p + 1) * P.c.R) + ∑ a, ∑ b, sum_prod_dot_product (P.residue_pair_value_1 a b) ((p + 1) * P.c.R)) ≤
    Fin_101.eta_100 (P.E n) := by
  let z : PolynomialGluing.discriminant_error_bound p → M.F := fun l => l.elim P.c.z fun x => P.z x.1 x.2
  have hz : ∀ l, is_bounded_integral_filtration (z l) P.c.R := fun l => by
    cases l with
    | none => exact P.c.int
    | some x => exact P.int x.1 x.2
  have star : ∀ j, (lift_projective_values p fun t => z (PolynomialGluing.projective_line_incidence (.inl j) t)) = projective_residue_function P.c.z P.z j := fun j =>
    congrArg (lift_projective_values p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  have off : ∀ a b, (lift_projective_values p fun t => z (PolynomialGluing.projective_line_incidence (.inr (a, b)) t)) = residue_point_family P.z a b := fun a b =>
    congrArg (lift_projective_values p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  filter_upwards [PolynomialGluing.eventually_plane_integral_estimate hz] with n hn
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, iInf_option, iInf_prod, star, off] at hn
  exact hn
end Ari_102.PrimeLocalAnalysis
