module
public import P.MeasureMapDifferenceBound_M10757
public import P.BoundedFiltrationResidue_M22073
public import P.DepthWeightLePairing_M47583

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem matrix_action_weight_le_1 (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (prime_field_alg_closure P)} (hgx : g.map ι = projective_point_matrix x) {y : M.F} {n : ℕ} (hy : is_bounded_integral_filtration y n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.matrix_action_weight (toF g) y n ≤ matrix_family_bilinear_form (Z.map_105 y) (Z.residue_pair_value_2 c (matrix_coordinate_pair (projective_point_matrix x))) + Z.valuation_neighborhood_condition c x q := by
  have hG := Z.matrix_action_weight_le_restriction c hg hgx hy hq
  have hd : (projective_point_matrix x).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
  have hyR := Z.bounded_filtration_residue hy
  rw [← FixedPairDecomposition.estimate_eq_of_bounded_filtration hd (Z.restrict_fixed_pair c) hyR] at hG
  have hf := FixedPairDecomposition.depth_weight_le_pairing hd (Z.restrict_fixed_pair c) (Z.map_105 y)
  have he : Z.residue_pair_value_2 c (matrix_coordinate_pair (projective_point_matrix x)) = (Z.restrict_fixed_pair c).exi_113 (matrix_coordinate_pair (projective_point_matrix x)) := rfl
  rw [he]
  linarith

end GradedCoefficientSystem

end com_125.Field
