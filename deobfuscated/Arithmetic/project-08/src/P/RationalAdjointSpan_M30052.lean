module

public import P.PrimePowPos_M23016
public import P.MultiplierEqMinorCriterion_M90576

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

abbrev Mat_100 (n : ℕ) : Type := ↥(Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n)
def induced_adjoint_matrix (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : Matrix (Mat_100 n) (Mat_100 n) K := fun m m' =>
  (∏ r, (∑ i, MvPolynomial.C (g r i) * MvPolynomial.X i) ^ m'.1 r : MvPolynomial (Fin 3) K).coeff
    (Finsupp.equivFunOnFinite.symm m.1)
def rational_adjoint_subspace (g : Matrix (Fin 3) (Fin 3) K) (z : M.F) (R n : ℕ) : M.Sub (Mat_100 n) :=
  (deriv_eq_sum_of_weighted_sum fun m : Mat_100 n => z.step (R - m.1 0)).map (induced_adjoint_matrix g n)
def exists_separating_dot_product (x : M.F) (c : ℝ) : ℝ := c * M.paired_integrals_eq_diagonal - x.mul_volume_ball_le_lintegral_of_circle_average
def sum_prod_dot_product (x : M.F) (c : ℝ) : ℝ := (isi_100 x ^ 2 - (2 * c - 1) * x.mul_volume_ball_le_lintegral_of_circle_average + c * (c - 1) * M.paired_integrals_eq_diagonal) / 2

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
def projective_representative (j : OnePoint (ZMod p)) (a : ZMod p) : Matrix (Fin 3) (Fin 3) K :=
  j.elim !![algebraMap _ K a, 0, 1; 1, 0, 0; 0, 1, 0] fun s => !![algebraMap _ K a, 1, algebraMap _ K s; 1, 0, 0; 0, 0, 1]
def prime_field_projective_points (K : Type) [Field K] [Algebra (ZMod p) K] : Finset (OnePoint K) := Finset.univ.map (exists_intermediate_field_with_indep_generators p)
def lift_projective_values (y : OnePoint (ZMod p) → M.F) : OnePoint K → M.F := fun v => y (Function.invFun (exists_intermediate_field_with_indep_generators p) v)
variable {p}
def projective_residue_function (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : OnePoint K → M.F :=
  lift_projective_values p fun t => t.elim z₀ (z j)
def residue_point_family (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) : OnePoint K → M.F :=
  lift_projective_values p fun t => t.elim (z OnePoint.infty b) fun s => z s (a + s * b)

variable (p) in
structure GaloisEquivariantPlaneData (M : Fin_101.{0} K) where
  c : CoreHypotheses M
  z : OnePoint (ZMod p) → ZMod p → M.F
  int : ∀ j a, is_bounded_integral_filtration (z j a) c.R
namespace GaloisEquivariantPlaneData
variable (P : GaloisEquivariantPlaneData p M)
def E (n : ℕ) : M.Sub (Mat_100 n) := rational_adjoint_subspace 1 P.c.z P.c.R n ⊓ ⨅ j, ⨅ a, rational_adjoint_subspace (projective_representative p j a) (P.z j a) P.c.R n
variable [Infinite K]
def projective_coordinate (j : OnePoint (ZMod p)) : M.F := filtered_interpolant (prime_field_projective_points p K) (projective_residue_function P.c.z P.z j) P.c.R OnePoint.infty
def residue_pair_value_1 (a b : ZMod p) : M.F := filtered_interpolant (prime_field_projective_points p K) (residue_point_family P.z a b) P.c.R OnePoint.infty
def H (j : OnePoint (ZMod p)) : M.F := (projective_filtration_data (prime_field_projective_points p K) (projective_residue_function P.c.z P.z j) P.c.R).exi_107.matrix_action_value
  (projective_point_matrix OnePoint.infty) (by rw [det_projective_point_matrix]; exact one_ne_zero) P.c
def reindexed_weighted_element : M.F := filtered_interpolant (prime_field_projective_points p K) (lift_projective_values p P.H) ((p + 1) * P.c.R) OnePoint.infty ⊞₂ (p : ℝ≥0) • P.c.z'
end GaloisEquivariantPlaneData
end Ari_102.PrimeLocalAnalysis
