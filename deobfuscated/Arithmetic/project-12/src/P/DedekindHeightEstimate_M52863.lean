module
public import P.PrimrecDegreeHeightBound_M36445
public import P.PolynomialBoundSpecOfAuxiliaryBounds_M89681
public import P.SexticHomogenizationEval_M67170
public import P.OneLeNaturalRadical_M39883

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

theorem dedekind_height_estimate {A : ℕ → ℕ → ℕ} (hA : ∀ d m : ℕ, EtaleSolution d (1 / ((m : ℝ) + 1)) (A d m)) :
    polynomial_bound_spec_2 (arithmetic_complexity_bound_2 ramification_height_degree_bound dedekind_height_bound_3 A) :=
  polynomial_bound_spec_of_auxiliary_bounds dedekind_height_bound_spec_1 hA

theorem computable_arithmetic_complexity_bound {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => arithmetic_complexity_bound_2 ramification_height_degree_bound dedekind_height_bound_3 A p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  computable_polynomial_bound_8 primrec_degree_height_bound.to_comp primrec_dedekind_height_bound.to_comp hA

theorem dedekind_bound_of_degree_and_height {C' : ℕ → ℕ → ℕ} (hC : ∀ d m : ℕ, SharpInequalityAt_1 d (1 / ((m : ℝ) + 1)) (C' d m)) :
    polynomial_bound_spec_4 (combined_arithmetic_bound_1 ramification_height_degree_bound dedekind_height_bound_3 C') :=
  integer_ring_bound_of_auxiliary_bounds dedekind_height_bound_spec_1 hC

theorem computable_combined_arithmetic_bound_2 {C' : ℕ → ℕ → ℕ} (hC : Computable₂ C') :
    Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      combined_arithmetic_bound_1 ramification_height_degree_bound dedekind_height_bound_3 C' p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  computable_integer_ring_bound_1 primrec_degree_height_bound.to_comp primrec_dedekind_height_bound.to_comp hC

theorem field_bound_of_degree_and_height (F : Type) [Field F] [NumberField F] {K : ℕ → ℕ} (hK : log_height_radical_bound F K) :
    separable_int_polynomial_estimate_condition F (combined_height_bound ramification_height_degree_bound dedekind_height_bound_3 K) :=
  number_field_bound_of_local_bounds F dedekind_height_bound_spec_1 hK

theorem computable_degree_height_bound_4 {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => combined_height_bound ramification_height_degree_bound dedekind_height_bound_3 K p.1 p.2.1 p.2.2 :=
  computable_number_field_bound_3 primrec_degree_height_bound.to_comp primrec_dedekind_height_bound.to_comp hK

theorem arithmetic_bound_of_height {K : ℕ → ℕ} (hK : ∀ m : ℕ, NaturalInequalityAt_1 (1 / ((m : ℝ) + 1)) (K m)) :
    uniform_polynomial_bound_condition_2 (combined_arithmetic_bound ramification_height_degree_bound dedekind_height_bound_3 K) :=
  combined_arithmetic_bound_spec dedekind_height_bound_spec_1 hK

theorem computable_combined_arithmetic_bound {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => combined_arithmetic_bound ramification_height_degree_bound dedekind_height_bound_3 K p.1 p.2.1 p.2.2 :=
  computable_combined_arithmetic_bound_1 primrec_degree_height_bound.to_comp primrec_dedekind_height_bound.to_comp hK

theorem integer_bound_of_natural_inequality {K : ℕ → ℕ} (hK : ∀ m : ℕ, NaturalInequalityAt_1 (1 / ((m : ℝ) + 1)) (K m)) :
    joint_polynomial_bound_condition (fun e H n => combined_arithmetic_bound ramification_height_degree_bound dedekind_height_bound_3 K e H n + 1) :=
  successor_bound_of_integer_estimate (arithmetic_bound_of_height hK)

theorem combined_bound_of_natural_inequality {K : ℕ → ℕ} (hK : ∀ m : ℕ, NaturalInequalityAt_1 (1 / ((m : ℝ) + 1)) (K m)) :
    ternary_polynomial_bound_spec (combined_arithmetic_bound ramification_height_degree_bound dedekind_height_bound_3 K) :=
  integer_bound_of_uniform_estimate (arithmetic_bound_of_height hK)

end Corollaries_1
