module
public import P.RestrictSiegelFamily_M42013
public import P.OnePointFactorNeZero_M86677
public import P.MapAddLeSup_M69789
public import P.PowUnit_M60539

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem restricted_family_degree_bound (𝔟 : SaturatedSiegelFamilyData M) : (Z.restrict_siegel_family 𝔟).divisor_degree_bound := by
  intro α β e
  have key : ∀ a b : O,
      (Z.red (𝔟.b e)).map (linear_form_mul_matrix (ι a) (ι b) e) ≤ Z.red (𝔟.b (e + 1)) := by
    intro a b
    have h1 := Z.relation_bound_map_int_matrix (linear_form_mul_matrix a b e) (𝔟.b e)
    rw [linear_form_map] at h1
    refine h1.trans (Z.red.monotone ?_)
    simp only [toF]
    rw [linear_form_map]
    exact 𝔟.sat.mul _ _ e
  have hsplit : linear_form_mul_matrix α β e = α • linear_form_mul_matrix (1 : prime_field_alg_closure P) 0 e + β • linear_form_mul_matrix (0 : prime_field_alg_closure P) 1 e := by
    ext i j
    simp only [linear_form_mul_matrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  show (Z.red (𝔟.b e)).map (linear_form_mul_matrix α β e) ≤ Z.red (𝔟.b (e + 1))
  rw [hsplit]
  refine (PolynomialMatrixMethods.map_add_le_sup _ _ _).trans (sup_le ?_ ?_)
  · refine (int_102.Sub.map_smul_le _ _ _).trans ?_
    simpa using key 1 0
  · refine (int_102.Sub.map_smul_le _ _ _).trans ?_
    simpa using key 0 1

end GradedCoefficientSystem

end com_125.Field
