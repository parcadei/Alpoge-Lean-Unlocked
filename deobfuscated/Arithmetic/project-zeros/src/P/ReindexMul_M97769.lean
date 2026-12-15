module

public import P.LieEquationLinearCombination_M28268
public import P.EqOfSquareCornerBounds_M47320
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open ExtendedRiemannHypothesis_1.PrimeReduction_3 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace modular_residue_condition_1

theorem reindex_mul {Γ : Type} (a b : configuration_permutation_subgroup) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex (a * b) Z = prime_power_lift_condition_reindex a (prime_power_lift_condition_reindex b Z) := by
  rfl

theorem reindex_inv_reindex_1 {Γ : Type} (a : configuration_permutation_subgroup) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex a⁻¹ (prime_power_lift_condition_reindex a Z) = Z := by
  rw [← reindex_mul, inv_mul_cancel]
  rfl

end modular_residue_condition_1

open modular_residue_condition_1 in
theorem modular_residue_property_1 : modular_residue_condition_1 := by
  intro h_loc_16342 p _ _ W _ D S U lam m hU hUI h_loc_2816 R h h' g v j height_cons_one_le_sum hvu hj hg0 hgh h_loc_25116
  have key := h_loc_16342 prime_residue_condition_valid p W D S U lam m hU hUI h_loc_2816 (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val height_cons_one_le_sum hvu hj hg0 hgh (fun l hl => by rw [reindex_mul, h_loc_25116 l hl, reindex_inv_reindex_1])
  rw [← key, smul_smul, mul_inv_cancel_left]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
