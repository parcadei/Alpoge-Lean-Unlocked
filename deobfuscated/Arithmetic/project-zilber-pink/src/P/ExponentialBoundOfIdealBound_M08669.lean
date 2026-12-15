import P.NumberFieldPolynomialCondition_M01500

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 NumberField translated_modular_norm

namespace FractionalIdealHeight

lemma number_field_constant_pos (F : Type) [Field F] [NumberField F] : 0 < twice_degree_sq_mul_exp_log_discriminant F := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  unfold twice_degree_sq_mul_exp_log_discriminant
  positivity

lemma ideal_norm_le_product_exp {F : Type} [Field F] [NumberField F] (u : 𝓞 F) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (log_residue_norm u) ^ w.mult := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [FractionalIdeal.absNorm_span_singleton, Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul,
    InfinitePlace.sum_mult_eq, log_residue_norm, mul_div_cancel₀ _ hd.ne', derivation_finset_prod,
    Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← Algebra.coe_norm_int]
  push_cast
  exact le_max_right _ _

end FractionalIdealHeight

theorem exponential_bound_of_ideal_bound : ∀ (_ : homogeneous_specialization_condition), number_field_polynomial_condition_20 := by
  intro h F _ _ u hu
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu
  obtain ⟨x, hx, hxw⟩ := h F (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) (fun _ => Real.exp (log_residue_norm u))
    (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]) (fun _ => Real.exp_pos _) (FractionalIdealHeight.ideal_norm_le_product_exp u)
  obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx
  have hcast : ((u * v : 𝓞 F) : F) = v • (u : F) := by
    rw [Algebra.smul_def]; push_cast; ring
  refine ⟨v, ?_, fun w => by rw [hcast]; exact hxw w⟩
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have h1 := (hxw w).1
  rw [zero_smul, map_zero] at h1
  exact absurd h1 (not_le.mpr (mul_pos (FractionalIdealHeight.number_field_constant_pos F) (Real.exp_pos _)))

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
