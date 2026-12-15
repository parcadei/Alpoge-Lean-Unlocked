module
public import P.OnePointFactorNeZero_M36251
public import P.ProjectiveFiltrationScaleBound_M53242
public import P.BoundedFiltrationResidue_M22073
public import P.TendstoSingleDepthWeight_M75561

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem matrix_action_weight_le_2 (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (prime_field_alg_closure P)} (hgx : g.map ι = projective_point_matrix x) {y : M.F} {n : ℕ} (hy : is_bounded_integral_filtration y n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.matrix_action_weight (toF g) y n ≤ TranscendentalParameter.estimate_of_single_depth_weight x (Z.map_105 y) (Z.transcendental_parameter_1 c) + Z.valuation_neighborhood_condition c x q := by
  have hd : (projective_point_matrix x).det ≠ 0 := by cases x <;> simp [projective_point_matrix, Matrix.det_fin_two]
  rw [Z.projective_matrix_estimate, FixedPairDecomposition.estimate_eq_of_bounded_filtration hd (Z.restrict_fixed_pair c) (Z.bounded_filtration_residue hy)]
  exact Z.matrix_action_weight_le_restriction c hg hgx hy hq

theorem bounded_filtration_point_estimate (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (prime_field_alg_closure P)} (hgx : g.map ι = projective_point_matrix x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * (n + 2) ≤ q) :
    c.estimate_of_single_depth_weight (toF g) z ≤ TranscendentalParameter.estimate_of_single_depth_weight x (Z.map_105 z) (Z.transcendental_parameter_1 c) + Z.valuation_neighborhood_condition c x q := by
  rw [Z.projective_matrix_estimate]
  exact Z.projective_filtration_scale_bound c hg hgx hlo hhi hq

end GradedCoefficientSystem
end com_125.Field
