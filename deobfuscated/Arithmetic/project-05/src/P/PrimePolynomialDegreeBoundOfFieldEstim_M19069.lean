module
public import P.LogarithmicRadicalNonneg_M20338
public import P.MultipleMemSubgroup_M13448
public import P.ComputablePrimeBoundTransfer_M87019
public import P.SumRangeEqRec_M13991
public import P.FinitePlaceValuationNatCastLeOne_M20707
public import P.LogAbsDiscriminantNonneg_M62785
public import P.MapWeierstrassCubic_M77345
public import P.RatHeightEqLogMax_M77891
public import P.ComputableHeightOnePrimeBound_M30142
public import P.HeightSumLeSumHeightAddLogTwo_M14243
public import P.DedekindNumberFieldEstimate_M45733
public import P.ValuationGapOutsideSet_M00175
public import P.NumberFieldIdealEstimate_M39433

@[expose] public section

namespace IntegralModel

open AbcStatement_1 Corollaries_1 Polynomial

def prime_estimate_degree_bound (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := A d 0 + 5

def polynomial_degree_bound_of_function (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 20 * A d 3 + 100

def polynomial_degree_threshold_2 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 1000 * A d 49 + 5000

def polynomial_stage_bound (A : ℕ → ℕ → ℕ) (d k : ℕ) : ℕ :=
  dedekind_growth_bound (triple_step_prime_bound (degree_dependent_bound (prime_estimate_degree_bound A))) d k

def degree_parameter_bound_of_binary_function (A : ℕ → ℕ → ℕ) (d k : ℕ) : ℕ :=
  indexed_degree_growth_bound (polynomial_degree_bound_of_function A) d k

def polynomial_global_bound (A : ℕ → ℕ → ℕ) : ℕ := ideal_cutoff (polynomial_stage_bound A 1 3)

def polynomial_size_bound_3 (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := arithmetic_cutoff (fun n => integral_extension_bound_2 A 1 n 0) n

def polynomial_coefficient_bound_2 (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  height_one_prime_linear_factor_bound (fun n => integral_extension_bound_2 A 1 n 0) n

def polynomial_height_bound_4 (A : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  prime_height_cutoff (polynomial_degree_bound_of_function A) k H

private theorem etale_solution_of_reciprocal {A : ℕ → ℕ → ℕ} (hA : number_field_estimate A) (d n : ℕ) {ε : ℝ}
    (h : 1 / ((n : ℝ) + 1) = ε) : EtaleSolution d ε (A d n) :=
  h ▸ hA d n

theorem prime_bound_of_etale_unit {a : ℕ → ℕ} (ha : ∀ d, EtaleSolution d 1 (a d)) : prime_polynomial_growth_condition_2 (fun d => a d + 5) := by
  intro d
  have h := dedekind_number_field_estimate_7 d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

theorem prime_bound_of_etale_solution {a : ℕ → ℕ} (ha : ∀ d, EtaleSolution d (1 / 4) (a d)) :
    prime_polynomial_bound_spec_1 (fun d => 20 * a d + 100) := by
  intro d
  have h := dedekind_number_field_condition_41 d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

theorem prime_bound_of_etale_small {a : ℕ → ℕ} (ha : ∀ d, EtaleSolution d (1 / 50) (a d)) :
    polynomial_prime_threshold_spec (fun d => 1000 * a d + 5000) := by
  intro d
  have h := number_field_ideal_estimate_9 d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

variable {A : ℕ → ℕ → ℕ}

theorem prime_polynomial_growth_of_number_field_estimate (hA : number_field_estimate A) : prime_polynomial_growth_condition_2 (prime_estimate_degree_bound A) :=
  prime_bound_of_etale_unit (a := fun d => A d 0) fun d => etale_solution_of_reciprocal hA d 0 (by norm_num)

theorem prime_polynomial_bound_of_field_estimate (hA : number_field_estimate A) : prime_polynomial_bound_spec_1 (polynomial_degree_bound_of_function A) :=
  prime_bound_of_etale_solution (a := fun d => A d 3) fun d => etale_solution_of_reciprocal hA d 3 (by norm_num)

theorem polynomial_prime_threshold_spec_of_estimate (hA : number_field_estimate A) : polynomial_prime_threshold_spec (polynomial_degree_threshold_2 A) :=
  prime_bound_of_etale_small (a := fun d => A d 49) fun d => etale_solution_of_reciprocal hA d 49 (by norm_num)

theorem prime_polynomial_degree_bound_of_field_estimate (hA : number_field_estimate A) :
    prime_polynomial_degree_bound_spec (polynomial_stage_bound A) :=
  tower_sum_bound_spec
    (prime_bound_transfer (prime_bound_lift_spec (prime_polynomial_growth_of_number_field_estimate hA)))

theorem prime_polynomial_height_of_number_field_estimate (hA : number_field_estimate A) :
    prime_polynomial_height_bound_spec (degree_parameter_bound_of_binary_function A) :=
  binary_prime_bound_of_unary (prime_polynomial_bound_of_field_estimate hA)

theorem polynomial_bound_at_constant_of_field_estimate (hA : number_field_estimate A) : polynomial_bound_at_constant (polynomial_global_bound A) :=
  prime_bound_of_height_one_condition (prime_polynomial_degree_bound_of_field_estimate hA 1 3 le_rfl)

theorem polynomial_prime_bound_of_number_field_estimate (hA : number_field_estimate A) :
    prime_polynomial_parameter_bound_spec (integral_extension_bound_2 A) := prime_parameter_bound_of_number_field_estimate hA

private theorem height_one_bound_of_number_field_estimate (hA : number_field_estimate A) (n : ℕ) (hn : 3 ≤ n) :
    degree_height_estimate 1 n 1 (integral_extension_bound_2 A 1 n 0) :=
  prime_parameter_bound_of_number_field_estimate hA 1 n 0 1 hn (by norm_num)

theorem polynomial_size_growth_of_number_field_estimate (hA : number_field_estimate A) : growth_function_condition_2 (polynomial_size_bound_3 A) :=
  integer_bound_of_height_one_family (c := fun n => integral_extension_bound_2 A 1 n 0) (height_one_bound_of_number_field_estimate hA)

theorem polynomial_prime_count_spec_of_field_estimate (hA : number_field_estimate A) : polynomial_prime_count_spec (polynomial_coefficient_bound_2 A) :=
  prime_bound_of_height_one_family (c := fun n => integral_extension_bound_2 A 1 n 0) (height_one_bound_of_number_field_estimate hA)

theorem prime_polynomial_degree_of_number_field_estimate (hA : number_field_estimate A) :
    prime_polynomial_degree_condition (polynomial_height_bound_4 A) :=
  power_value_bound_spec (prime_polynomial_bound_of_field_estimate hA)

private theorem computable_fix_right (hA : Computable₂ A) (n : ℕ) : Computable fun d => A d n :=
  hA.comp Computable.id (Computable.const n)

theorem computable_polynomial_bound_13 (hA : Computable₂ A) : Computable (prime_estimate_degree_bound A) :=
  Primrec.nat_add.to_comp.comp (computable_fix_right hA 0) (Computable.const 5)

theorem computable_polynomial_bound_5 (hA : Computable₂ A) : Computable (polynomial_degree_bound_of_function A) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 20) (computable_fix_right hA 3)) (Computable.const 100)

theorem computable_polynomial_nat_bound (hA : Computable₂ A) : Computable (polynomial_degree_threshold_2 A) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 1000) (computable_fix_right hA 49))
    (Computable.const 5000)

theorem computable_binary_polynomial_nat_bound (hA : Computable₂ A) :
    Computable₂ (polynomial_stage_bound A) :=
  computable_tower_sum_bound
    (computable_prime_bound_transfer (computable_prime_bound_lift (computable_polynomial_bound_13 hA)))

theorem computable_polynomial_bound_4 (hA : Computable₂ A) :
    Computable₂ (degree_parameter_bound_of_binary_function A) :=
  computable_binary_prime_bound (computable_polynomial_bound_5 hA)

theorem computable_specialized_bound (hA : Computable₂ A) :
    Computable fun n => integral_extension_bound_2 A 1 n 0 := by
  have h : Computable fun n : ℕ => (fun p : ℕ × ℕ × ℕ => integral_extension_bound_2 A p.1 p.2.1 p.2.2)
      ((1 : ℕ), n, (0 : ℕ)) :=
    (computable_integral_bound_triple hA).comp
      ((Computable.const (1 : ℕ)).pair (Computable.id.pair (Computable.const (0 : ℕ))))
  exact h

theorem computable_diagonal_polynomial_bound (hA : Computable₂ A) : Computable (polynomial_size_bound_3 A) :=
  computable_height_one_integer_bound (computable_specialized_bound hA)

theorem computable_specialized_polynomial_bound (hA : Computable₂ A) : Computable (polynomial_coefficient_bound_2 A) :=
  computable_height_one_prime_bound (computable_specialized_bound hA)

theorem computable_combined_polynomial_bound (hA : Computable₂ A) :
    Computable₂ (polynomial_height_bound_4 A) :=
  computable_power_value_bound (computable_polynomial_bound_5 hA)

theorem dedekind_polynomial_condition_6 : prime_ideal_norm_condition := fun h d => by
  obtain ⟨a, ha⟩ := exists_etale_solution_family h
  exact ⟨_, prime_bound_of_etale_unit ha d⟩

theorem dedekind_arithmetic_bound_2 : superelliptic_of_uniform := fun hU => by
  obtain ⟨A, hA⟩ := exists_number_field_estimate hU
  exact ⟨fun d k hk => ⟨_, prime_polynomial_height_of_number_field_estimate hA d k hk⟩,
    fun d k hk => ⟨_, prime_polynomial_degree_bound_of_field_estimate hA d k hk⟩⟩

theorem dedekind_field_condition_31 : integral_cubic_point_bound_of_uniform := fun hU => by
  obtain ⟨A, hA⟩ := exists_number_field_estimate hU
  exact ⟨_, polynomial_bound_at_constant_of_field_estimate hA⟩

theorem dedekind_arithmetic_condition_43 : binary_form_height_bound_implication := fun hU d n ε hn hε => by
  obtain ⟨A, hA⟩ := exists_number_field_estimate hU
  refine ⟨_, prime_parameter_bound_of_number_field_estimate hA d n ⌈1 / ε⌉₊ ε hn ?_⟩
  have hN : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ ε * (⌈1 / ε⌉₊ : ℝ) := by
    calc (1 : ℝ) = ε * (1 / ε) := by field_simp
      _ ≤ ε * (⌈1 / ε⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hN hε.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem dedekind_number_field_condition_62 : dedekind_height_of_uniformity := fun hU n hn => by
  obtain ⟨A, hA⟩ := exists_number_field_estimate hU
  exact ⟨_, polynomial_size_growth_of_number_field_estimate hA n hn⟩

theorem dedekind_polynomial_estimate_2 : binary_form_solution_bound_of_uniform := fun hU n hn => by
  obtain ⟨A, hA⟩ := exists_number_field_estimate hU
  exact ⟨_, polynomial_prime_count_spec_of_field_estimate hA n hn⟩

theorem dedekind_field_bound_3 : polynomial_perfect_power_exponent_of_uniform := fun hU => by
  obtain ⟨A, hA⟩ := exists_number_field_estimate hU
  exact dedekind_hypothesis_of_prime_bound (prime_polynomial_degree_of_number_field_estimate hA)

theorem dedekind_field_estimate_2 : number_field_ramification_bound := fun h d => by
  obtain ⟨a, ha⟩ := exists_etale_solution_family h
  exact ⟨_, prime_bound_of_etale_small ha d⟩

end IntegralModel
