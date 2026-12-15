module
public import P.PolynomialValueSize_M23403

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

namespace prime_input_condition

theorem one_le_prime_polynomial_bound (z : ℕ) : 1 ≤ primorial_sq z :=
  Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (primorial_pos z).ne')

theorem prime_progression_count_bound (f : ℤ[X]) (z X : ℕ) :
    ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % primorial_sq z ∈ bounded_adjoint_lattice_of_intertwining f z}.card : ℝ) =
      ∑ a ∈ bounded_adjoint_lattice_of_intertwining f z,
        ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % primorial_sq z = a % primorial_sq z}.card : ℝ) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := (· % primorial_sq z)) (t := bounded_adjoint_lattice_of_intertwining f z)
    (fun p hp => (Finset.mem_filter.mp hp).2.2)]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  have h_loc_11852 : a % primorial_sq z = a :=
    Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  congr 2
  ext p
  simp only [Finset.mem_filter, h_loc_11852]
  constructor
  · rintro ⟨⟨hp, hpr, -⟩, h⟩
    exact ⟨hp, hpr, h⟩
  · rintro ⟨hp, hpr, h⟩
    exact ⟨⟨hp, hpr, by rw [h]; exact ha⟩, h⟩

end prime_input_condition

theorem prime_input_condition_holds : prime_input_condition := by
  intro h_arg_12415 f z
  have hQ := prime_input_condition.one_le_prime_polynomial_bound z
  have hlim : Filter.Tendsto (fun X : ℕ => ∑ a ∈ bounded_adjoint_lattice_of_intertwining f z,
      ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % primorial_sq z = a % primorial_sq z}.card : ℝ) *
        Real.log X / X)
      Filter.atTop (nhds (∑ _a ∈ bounded_adjoint_lattice_of_intertwining f z, 1 / ((primorial_sq z).totient : ℝ))) :=
    tendsto_finsetSum _ fun a ha => h_arg_12415 _ a hQ (Finset.mem_filter.mp ha).2.1
  have hsum : ∑ _a ∈ bounded_adjoint_lattice_of_intertwining f z, 1 / ((primorial_sq z).totient : ℝ) = polynomial_value_size f z := by
    rw [Finset.sum_const, nsmul_eq_mul, polynomial_value_size, mul_one_div]
  rw [← hsum]
  refine hlim.congr fun X => ?_
  rw [prime_input_condition.prime_progression_count_bound, Finset.sum_mul, Finset.sum_div]

end w_arith.FinitePolynomialEstimates
