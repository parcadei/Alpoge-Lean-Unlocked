import P.EncodingSizeBounds_M68112
import P.IsTermBinaryApply_M90886

noncomputable section
namespace w_arith.LevelSeven_1
open w_arith.PolyValuations w_arith.BaseValGeom

def Full_1 : Prop := ∀ M : ℕ, Odd M → {s : Fin 4 → ℤ | system_label_condition s ∧ Finset.univ.gcd s = 1 ∧
  ∀ i (l : ℕ), l.Prime → ¬ l ∣ M → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def differential_valuation_condition : Prop := ∀ c : Fin 4 → ℤ, {s : Fin 4 → ℤ | system_label_condition s ∧ ∃ (x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i ∧ s i = c i * x i ^ k i) ∧ Finset.univ.gcd x = 1 ∧
  ((∃ i, k i ≠ 8) ∨ ∀ i, Odd (c i))}.Finite

def prime_fiber_condition : Prop := quadruple_transfer_condition fun u => BoundedFiltration u (fun _ => {n | n = 0 ∨ 7 ≤ n}) →
  ¬ PrescribedLocalFactors u {s | system_label_condition s ∧ ∃ i j k, i ≠ j ∧ 2 ^ 7 ∣ s i ∧ 2 ^ 7 ∣ s j ∧ Odd (s k)}
def prime_fiber_bound_1 : Prop := quadruple_transfer_condition fun u => ∀ T, Cone T → BoundedFiltration u T →
  PrescribedLocalFactors u {s | system_label_condition s ∧ ∃ i j k, i ≠ j ∧ Even (s i) ∧ Even (s j) ∧ Odd (s k)} → ∀ i, 8 ∈ T i

def prime_set_condition_6 : Prop := regular_derivation_at_two_spec → excludes_valuation_order_seven → prime_fiber_condition
def prime_sum_bound : Prop := regular_derivation_at_two_spec → valuation_exponent_sum_dvd_eight_or_all_zero → prime_fiber_bound_1
def finite_prime_estimate_9 : Prop := GaloisEquivariantPlaneData → not_encoded_local_factors_of_adjoin_eq_top → ideal_growth_bound → not_odd_local_factors_of_seven_gap → prime_fiber_condition → Full_1
def local_equation_condition_1 : Prop := GaloisEquivariantPlaneData → not_encoded_local_factors_of_adjoin_eq_top → ideal_growth_bound → not_odd_local_factors_of_seven_gap → prime_fiber_bound_1 → Full_1 → differential_valuation_condition

end w_arith.LevelSeven_1
