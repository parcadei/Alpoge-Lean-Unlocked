module
public import P.WeierstrassLocalBound_M46584
public import P.WeierstrassDiscriminantCriterion_M58329
public import P.SumSubgroupMulRight_M99894
public import P.FinitePlaceOrderNatCastNonneg_M45115
public import P.EllipticRelationDescent_M16216
public import P.ExponentialPeriodAndFourthPower_M75575
public import P.SummableThetaNorm_M88384
public import P.ModularDiscriminantEstimate_M64623
public import P.TorsionCongruenceDivisible_M02785
public import P.EquivOfTranscendenceBases_M44671
public import P.RepresentationSumOperatorApply_M73249

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 w_arith.Variants_1.is_surjective_mod_prime
open scoped MatrixGroups

private lemma pair_one_mul_eq_self {p : ℕ} (a : Fin 2 → ZMod p) : ![a 0, 1 * a 1] = a := by
  ext i
  fin_cases i <;> simp

theorem modular_matrix_curve_condition : weierstrass_arithmetic_condition_5 := by
  intro h_le_1485 h_loc_15771 h_arg_4026 h_le_5382 F _ _ W p n s k _ κ ρ ι τ μ e f ζ H x hΔ hp hT hS hW orbit_height he hf hζ hσ hH
    hx
  classical
  have h_loc_7044 : weierstrass_height_estimate_2 :=
    weierstrass_discriminant_criterion surjective_mod_prime_integrality_bound dedekind_weierstrass_bound_2 weierstrass_dedekind_property_2
      prime_weierstrass_model prime_residue_differential_criterion field_algebra_criterion_1 norm_conjugate_entry_le
      prime_residue_estimate_1 modular_discriminant_estimate
  have hprim : IsPrimitiveRoot ζ p := cyclotomic_weierstrass_value_realization.primitive_root_of_std_add_char ι ζ hζ
  refine h_loc_7044 h_le_1485 h_loc_15771 h_arg_4026 h_le_5382 F W p n s k κ ρ H ι τ μ f ζ hΔ hp hT hS hW orbit_height hf hζ ?_ ?_
  · intro σ h_loc_11317
    obtain ⟨t, g, ht, hact, com_102⟩ := hσ σ
    obtain rfl : t = 1 := cyclotomic_weierstrass_value_realization.eq_one_of_primitive_root_pow hprim (by rw [← ht, h_loc_11317])
    refine ⟨g, hH σ g fun a => ?_, com_102⟩
    rw [hact a, pair_one_mul_eq_self]
  · intro h0
    apply hx
    have h1 : subgroup_function_transform ρ H (period_coordinate_value κ τ) =
        representation_sum_operator ρ (Finset.univ.filter (· ∈ H)) (period_coordinate_value κ τ) := rfl
    rw [h1, h0]
    rfl

end Corollaries_1
