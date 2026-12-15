import P.TwiceDegreeSqMulExpLogDiscriminant_M92201

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 MvPolynomial NumberField translated_modular_norm

def homogeneous_specialization_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 →
    (∀ w, 0 < N w) → ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, twice_degree_sq_mul_exp_log_discriminant F * N w ≤ w u ∧ w u ≤ 3 * twice_degree_sq_mul_exp_log_discriminant F * N w

def number_field_polynomial_condition_20 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 →
    ∃ v : 𝓞 F, v ≠ 0 ∧ integer_size_condition (u * v) (Real.exp (log_residue_norm u))

def arithmetic_polynomial_condition_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ), 1 ≤ twice_degree_sq_mul_exp_log_discriminant F * c → integer_size_condition x c →
    (∀ φ : F →+* ℂ, house (x : F) ≤ 3 * ‖φ x‖) ∧ house (x : F) ≤ 3 * twice_degree_sq_mul_exp_log_discriminant F * c ∧
    Real.log (twice_degree_sq_mul_exp_log_discriminant F * c) ≤ log_residue_norm x ∧ log_residue_norm x ≤ Real.log (3 * twice_degree_sq_mul_exp_log_discriminant F * c)

def homogeneous_base_change_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ U V M : 𝓞 F,
    M * u = U * V ∧ M ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ log_residue_norm u ≤ log_residue_norm U ∧
    lie_hom_of_commutator U ≤ lie_hom_of_commutator u + Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) ∧ lie_hom_of_commutator V ≤ lie_hom_of_commutator u + Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) ∧
    lie_hom_of_commutator M ≤ Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) ∧ log_residue_norm M ≤ Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2)

def number_field_logarithmic_bounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    recursive_complexity_bound (degree_bound_of_function B k) F ≤ J →
    2 ≤ twice_degree_sq_mul_exp_log_discriminant F ∧ 0 < J ∧ recursive_complexity_bound (B (polynomial_complexity_step k)) F ≤ 2 * J ∧
    (B (polynomial_complexity_step k) : ℝ) * Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) ≤ J ∧ Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) ≤ J / 4

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
