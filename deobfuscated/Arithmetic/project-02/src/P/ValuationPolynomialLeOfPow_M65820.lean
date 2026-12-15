module
public import P.SmulLocalDerivative_M12131
public import P.DerivationCharPowEqZero_M10417

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial
open scoped WithZero
variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [Mie_100 k K] [CharP K p]

open Classical in
def valuation_parameter_function (x n g : K) : PadicComplexValuation k K → K := fun P => if P.1 x ≤ 1 ∧ P.1 n = 1 then 0 else g

theorem valuation_polynomial_le_of_pow {x : K} (hx : valuation_tuple_condition k x) {a b n m : k[X]} (hab : a * n + b * m = 1) {g : K}
    {N : ℕ} (hN : N ≤ 3 * p) (hg : ∀ P : PadicComplexValuation k K, P.1 x ≤ 1 → P.1 (g * aeval x n ^ N * aeval x m ^ p) ≤ 1) :
    valuation_scalar_value k x (valuation_parameter_function x (aeval x n) g) = valuation_scalar_value k x (local_derivative x (aeval x (a * n) ^ (3 * p) * g)) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K, ψ = aeval x (a * n) ^ (3 * p) := ⟨_, rfl⟩
  rw [← hψ]
  obtain ⟨α, hα⟩ : ∃ α : PadicComplexValuation k K → K, ∀ P, α P = valuation_parameter_function x (aeval x n) g P - local_derivative (k := k) x (ψ * g) P + ψ * g - g :=
    ⟨_, fun _ => rfl⟩
  have hab' : aeval x a * aeval x n + aeval x b * aeval x m = 1 := by simpa using congrArg (aeval x) hab
  have hfin : ∀ P : PadicComplexValuation k K, P.1 x ≤ 1 → P.1 (α P) ≤ 1 := by
    intro P hP
    have h_loc_5630 := hg P hP
    have hn1 := valuation_aeval_le_one_of_le_one_1 P hP n
    by_cases hn : P.1 (aeval x n) = 1
    · have h1 : aeval x (a * n) = 1 - aeval x b * aeval x m := by
        rw [map_mul]; exact eq_sub_of_add_eq hab'
      have h3 : ψ = (1 - (aeval x b * aeval x m) ^ p) ^ 3 := by
        rw [hψ, mul_comm 3 p, pow_mul, h1, sub_pow_char, one_pow]
      have e : α P = aeval x (-(b ^ p * (3 - 3 * (b * m) ^ p + (b * m) ^ p * (b * m) ^ p))) *
          (g * aeval x m ^ p) := by
        rw [hα]
        simp only [valuation_parameter_function, local_derivative, hP, hn, and_self, ↓reduceIte, map_neg, map_mul, map_sub, map_add, map_pow,
          map_ofNat]
        linear_combination g * h3
      have h_le_8841 : P.1 (g * aeval x m ^ p) ≤ 1 := by
        simpa only [map_mul, map_pow, hn, one_pow, mul_one] using h_loc_5630
      rw [e, map_mul]
      exact mul_le_one' (valuation_aeval_le_one_of_le_one_1 P hP _) h_le_8841
    · have hlt : P.1 (aeval x n) < 1 := lt_of_le_of_ne hn1 hn
      have hAN : P.1 (aeval x (a * n)) < 1 := by
        rw [map_mul, map_mul]
        calc P.1 (aeval x a) * P.1 (aeval x n) ≤ 1 * P.1 (aeval x n) :=
              mul_le_mul_left (valuation_aeval_le_one_of_le_one_1 P hP a) _
          _ < 1 := by rwa [one_mul]
      have h_le_2943 : P.1 (aeval x b * aeval x m) = 1 := by
        have : aeval x b * aeval x m = 1 - aeval x (a * n) := by rw [map_mul]; linear_combination hab'
        rw [this]
        exact Valuation.map_one_sub_of_lt _ hAN
      have ten_101 : aeval x n ^ (3 * p) = aeval x n ^ (3 * p - N) * aeval x n ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hN]
      have key : ψ * g * (aeval x b * aeval x m) ^ p =
          aeval x (a ^ (3 * p) * n ^ (3 * p - N) * b ^ p) * (g * aeval x n ^ N * aeval x m ^ p) := by
        simp only [hψ, map_mul, map_pow, mul_pow, ten_101]
        ring
      have e : α P = ψ * g := by
        rw [hα]
        simp only [valuation_parameter_function, local_derivative, hP, hn, and_false, ↓reduceIte]
        ring
      have wed_100 : P.1 (ψ * g) = P.1 (ψ * g * (aeval x b * aeval x m) ^ p) := by
        rw [map_mul P.1 (ψ * g), map_pow, h_le_2943, one_pow, mul_one]
      rw [e, wed_100, key, map_mul]
      exact mul_le_one' (valuation_aeval_le_one_of_le_one_1 P hP _) h_loc_5630
  have h_le_835 : α ∈ period_map_absolute_value_bound (relative_derivation_at k x) := by
    intro P
    by_cases hP : P.1 x ≤ 1
    · refine (hfin P hP).trans ?_
      have h := valuation_deriv_le_of_integral hx P hP
      rwa [rat_func_derivation_self_1 hx, map_one] at h
    · have h0 : α P = 0 := by
        rw [hα]
        simp [valuation_parameter_function, local_derivative, hP]
      simp [h0]
  have h_loc_25239 : α ∈ valuation_algebra_map k K := ⟨_, h_le_835⟩
  have hi := local_derivative_mem_valuation_algebra (k := k) x (ψ * g)
  have hsplit : valuation_parameter_function x (aeval x n) g = (α + local_derivative (k := k) x (ψ * g) + fun _ => g) - fun _ => ψ * g := by
    funext P
    simp only [Pi.add_apply, Pi.sub_apply, hα]
    ring
  rw [hsplit, valuation_scalar_value_sub hx (add_mem (add_mem h_loc_25239 hi) (constant_mem_valuation_algebra _)) (constant_mem_valuation_algebra _),
    valuation_scalar_add hx (add_mem h_loc_25239 hi) (constant_mem_valuation_algebra _), valuation_scalar_add hx h_loc_25239 hi, valuation_scalar_value_eq_zero hx h_le_835,
    valuation_scalar_const hx, valuation_scalar_const hx]
  ring

end w_arith.scalar_extension_condition_1
