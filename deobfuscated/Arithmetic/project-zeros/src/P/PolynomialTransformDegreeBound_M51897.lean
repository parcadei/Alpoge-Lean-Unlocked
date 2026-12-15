module
public import P.SemilinearDegreeTransfer_M75643
public import P.FiniteFiberMapEqModification_M81457
public import P.TangentMinorCrossIdentity_M64412
public import P.AdjointRelationOfTraceSqEq_M13756
public import P.PolynomialExpressionBoundMapOfMonomial_M22454

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.ring_lift_compatible
open Ari_102 Ari_102.weighted_atlas_transform Ari_102.PrimeLocalAnalysis MetricCone

section DifferentialExactness

variable {K : Type} [Field K] {M : Fin_101.{0} K}

def polynomial_pair_matrix_1 (F G : K[X]) (δ n : ℕ) : Matrix (Fin (δ * (n - 1) + 1)) (Fin n) K :=
  fun k i => (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))).coeff k

def transform_siegel_family_1 (F G : K[X]) (δ : ℕ) (a : Inv_100 M) : Inv_100 M := fun e =>
  ⨆ (n : ℕ) (u : K[X]) (_ : u.natDegree + (δ * (n - 1) + 1) ≤ e),
    ((a n).map (polynomial_pair_matrix_1 F G δ n)).map (rectangular_polynomial_matrix u (δ * (n - 1) + 1) e)

theorem polynomial_transform_degree_bound (F G : K[X]) (δ : ℕ) (a : Inv_100 M) : (transform_siegel_family_1 F G δ a).divisor_degree_bound := by
  intro α β e
  simp only [transform_siegel_family_1, Fin_101.map_isup]
  refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
  have hu' : ((C α * X + C β) * u).natDegree + (δ * (n - 1) + 1) ≤ e + 1 := by
    have h1 : ((C α * X + C β) * u).natDegree ≤ (C α * X + C β).natDegree + u.natDegree :=
      natDegree_mul_le
    have h2 : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le
    omega
  refine le_iSup_of_le n (le_iSup_of_le ((C α * X + C β) * u) (le_iSup_of_le hu' ?_))
  rw [int_102.Sub.ring_map_comp_compatible, weighted_atlas_transform.affine_matrix_eq_coeff_matrix, weighted_atlas_transform.PolynomialMatrixAction.polynomial_coefficient_matrix_mul _ hu]

def transform_model_data (F G : K[X]) (δ : ℕ) (𝔟 : SaturatedSiegelFamilyData M) : SaturatedSiegelFamilyData M := SaturatedSiegelFamilyData.gen _ (polynomial_transform_degree_bound F G δ 𝔟.b)

end DifferentialExactness

end ExtendedRiemannHypothesis_1.ring_lift_compatible
