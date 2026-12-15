module
public import P.FgAdjoinAndIsTranscendenceBasis_M81492

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (m) in
def successor_relation_term : RelationTerm (seven_component_weight (m + 1)) := ⟨(4, 0), Nat.succ_pos m⟩

variable (p K m) in
def lie_representation_of_adjoint_generation : Pol_101 K (seven_component_weight (m + 1)) := X (successor_relation_term m) ^ p ^ m - X (distinguished_relation_term_1 (m + 1))

theorem successor_term_normalization : ((p ^ m : ℕ) : ℝ) * exists_monic_division_degree_bound p (successor_relation_term m) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : exists_monic_division_degree_bound p (successor_relation_term m) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1) := rfl
  rw [this]
  push_cast
  field_simp
  ring

theorem distinguished_term_weight : exists_monic_division_degree_bound p (distinguished_relation_term_1 (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : exists_monic_division_degree_bound p (distinguished_relation_term_1 (m + 1)) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 1 := rfl
  rw [this, div_self (pow_ne_zero _ hp)]

theorem lie_rep_mem_weighted_subspace {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (abv_100 : ω 6 = 1) : lie_representation_of_adjoint_generation p K m ∈ weighted_polynomial_subspace p _ K ω 1 := by
  refine sub_mem ?_ ?_
  · have := weighted_coordinate_mem (p := p) (K := K) (ω := ω) (successor_relation_term m) (p ^ m)
    rwa [show ω (successor_relation_term m).1.1 = 1 from h4, one_mul, successor_term_normalization] at this
  · have := weighted_coordinate_mem (p := p) (K := K) (ω := ω) (distinguished_relation_term_1 (m + 1)) 1
    rwa [show ω (distinguished_relation_term_1 (m + 1)).1.1 = 1 from abv_100, distinguished_term_weight, pow_one, Nat.cast_one, mul_one, mul_one] at this

theorem seven_weight_mem_subspace {ω : Fin 7 → ℝ} (abv_100 : ω 6 = 1) (k : ℕ) :
    (X (distinguished_relation_term_1 (m + 1)) ^ k : Pol_101 K (seven_component_weight (m + 1))) ∈ weighted_polynomial_subspace p _ K ω k := by
  have := weighted_coordinate_mem (p := p) (K := K) (ω := ω) (distinguished_relation_term_1 (m + 1)) k
  rwa [show ω (distinguished_relation_term_1 (m + 1)).1.1 = 1 from abv_100, distinguished_term_weight, mul_one, mul_one] at this

theorem valuation_translation_variable {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : RelationTerm dep) (h : w.1.2 = 0) :
    trdeg_of_independent_coordinate_polynomials dep K (integer_witt_lift p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hX : (exists_universal_support_polynomial p dep K w.1.1).coeff w.1.2 = X w := by rw [← ev_variable (K := K), eval_elimination_coordinate]
  rw [trdeg_of_independent_coordinate_polynomials, ev_variable, ← hX, h, Pi.add_apply, WittVector.add_coeff_zero, WittCoordinateLift.map, WittVector.map_coeff, integer_witt_lift_coeff_zero]

theorem witt_lift_action [CharP K p] (z : Fin 3 → ℤ) : trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K (sig v e z)) (lie_representation_of_adjoint_generation p K m) = lie_representation_of_adjoint_generation p K m := by
  have hz : ((z 1 : ℤ) : K) ^ p ^ m = z 1 := map_intCast (iterateFrobenius K p m) (z 1)
  have h4 : trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K (sig v e z)) (X (successor_relation_term m)) = C (z 1 : K) + X (successor_relation_term m) := valuation_translation_variable (sig v e z) _ rfl
  have abv_100 : trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K (sig v e z)) (X (distinguished_relation_term_1 (m + 1))) = C (z 1 : K) + X (distinguished_relation_term_1 (m + 1)) :=
    valuation_translation_variable (sig v e z) _ rfl
  rw [lie_representation_of_adjoint_generation, map_sub, map_pow, h4, abv_100, add_pow_char_pow, ← map_pow, hz]
  ring

theorem residue_valuation_coefficient_bound [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    lie_representation_of_adjoint_generation p K m ^ i ∈ weight_filtration_submodule _ K (integer_witt_lift p K (sig v e z)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero tendsto_of_flat_valuation_transfer) θ := by
  show trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K (sig v e z)) (lie_representation_of_adjoint_generation p K m ^ i) ∈ weighted_polynomial_space p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero tendsto_of_flat_valuation_transfer) θ
  rw [map_pow, witt_lift_action]
  have h := lie_rep_mem_weighted_subspace (p := p) (K := K) (m := m) (ω := coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero tendsto_of_flat_valuation_transfer) (by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, tendsto_of_flat_valuation_transfer]) (by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, tendsto_of_flat_valuation_transfer])
  exact mem_filtration_of_lt (mem_weighted_space_of_strong_bound (pow_mem_weighted_polynomial_subspace h i)) (by simpa using hi)

theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : Pol_101 K (seven_component_weight (m + 1))}
    (hB : X (successor_relation_term m) ^ (p ^ m * k) * B ∈ uniform_projective_property p _ K N) :
    X (successor_relation_term m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, weight_filtration_submodule _ K (integer_witt_lift p K (sig v e z)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero tendsto_of_flat_valuation_transfer) θ) ⊓ uniform_projective_property p _ K N) ⊔
      (weighted_polynomial_space p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {6}) g ⊓ uniform_projective_property p _ K N) := by
  have hB' : B ∈ weight_filtration p _ K 1 (N - k) := by
    have := mem_weight_filtration_of_mul_pow hB
    rwa [Pi.one_apply, one_mul, Nat.cast_mul, mul_right_comm, successor_term_normalization, one_mul] at this
  have hx : (X (successor_relation_term m) ^ p ^ m : Pol_101 K (seven_component_weight (m + 1))) = lie_representation_of_adjoint_generation p K m + X (distinguished_relation_term_1 (m + 1)) := by rw [lie_representation_of_adjoint_generation, sub_add_cancel]
  rw [pow_mul, hx, add_pow, Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hN : lie_representation_of_adjoint_generation p K m ^ i * X (distinguished_relation_term_1 (m + 1)) ^ (k - i) * B ∈ uniform_projective_property p _ K N := by
    have h := mul_mem_filtration_add (pow_mem_weighted_polynomial_subspace (lie_rep_mem_weighted_subspace (p := p) (K := K) (m := m) (ω := 1) rfl rfl) i) (seven_weight_mem_subspace rfl (k - i))
    convert mul_mem_weight_filtration_of_mixed_mem (mem_weight_filtration_of_mem_unit_submodule h) hB' using 2
    rw [Nat.cast_sub hik]; ring
  by_cases hθ : θ < i
  · refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hN⟩
    rw [mul_assoc]
    exact mul_mem_weight_filtration_of_left_mem (coefficient_bound_nonneg _) (residue_valuation_coefficient_bound v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hN⟩
    rw [mul_comm (lie_representation_of_adjoint_generation p K m ^ i), mul_assoc]
    refine weighted_polynomial_space_mul (coefficient_bound_nonneg _) (mem_filtration_of_lt (mem_weighted_space_of_strong_bound (seven_weight_mem_subspace (by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]) (k - i))) ?_) _
    rw [Nat.cast_sub hik]
    linarith [not_lt.1 hθ]

omit [Fact p.Prime] in
theorem transform_relation_variable : transform_germ_unique K m v (X (relation_term_value m)) = X (successor_relation_term m) := rename_X _ _

theorem successor_variable_pow_dvd_transform {A : Pol_101 K (exponent_vector 3 (m + 1))} {s : ℝ} (hA : A ∈ filtered_polynomial_space p K m s) :
    X (successor_relation_term m) ^ (p ^ m * ⌊s⌋₊) ∣ transform_germ_unique K m v A := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← transform_relation_variable v, ← map_pow]
  refine map_dvd _ (x_pow_dvd_of_support fun a ha => ?_)
  have h1 : s ≤ (a (relation_term_value m) : ℝ) / (p : ℝ) ^ m := hA ha
  have h2 : (⌊s⌋₊ : ℝ) ≤ (a (relation_term_value m) : ℝ) / (p : ℝ) ^ m :=
    (Nat.cast_le.2 (Nat.floor_mono h1)).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity), mul_comm] at h2
  exact_mod_cast h2

end Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1
