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
  have h4 : seven_component_weight (m + 1) 4 = m + 1 := by simp [seven_component_weight]
  rw [exists_monic_division_degree_bound, show (successor_relation_term m).1 = (4, 0) from rfl, h4]
  push_cast
  field_simp
  ring

theorem distinguished_term_weight : exists_monic_division_degree_bound p (distinguished_relation_term_1 (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [exists_monic_division_degree_bound, show (distinguished_relation_term_1 (m + 1)).1 = (6, 0) from rfl, show seven_component_weight (m + 1) 6 = 1 by simp [seven_component_weight]]
  simp [hp]

theorem lie_rep_mem_weighted_subspace {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (abv_100 : ω 6 = 1) : lie_representation_of_adjoint_generation p K m ∈ weighted_polynomial_subspace p _ K ω 1 := by
  have hu := weighted_coordinate_mem (p := p) (K := K) (ω := ω) (successor_relation_term m) (p ^ m)
  have ho := weighted_coordinate_mem (p := p) (K := K) (ω := ω) (distinguished_relation_term_1 (m + 1)) 1
  rw [show (successor_relation_term m).1.1 = 4 from rfl, h4, one_mul, successor_term_normalization] at hu
  rw [show (distinguished_relation_term_1 (m + 1)).1.1 = 6 from rfl, abv_100, distinguished_term_weight, pow_one] at ho
  norm_num at ho
  exact sub_mem hu ho

theorem seven_weight_mem_subspace {ω : Fin 7 → ℝ} (abv_100 : ω 6 = 1) (k : ℕ) :
    (X (distinguished_relation_term_1 (m + 1)) ^ k : Pol_101 K (seven_component_weight (m + 1))) ∈ weighted_polynomial_subspace p _ K ω k := by
  have h := weighted_coordinate_mem (p := p) (K := K) (ω := ω) (distinguished_relation_term_1 (m + 1)) k
  rwa [show (distinguished_relation_term_1 (m + 1)).1.1 = 6 from rfl, abv_100, distinguished_term_weight, mul_one, mul_one] at h

theorem valuation_translation_variable {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : RelationTerm dep) (h : w.1.2 = 0) :
    trdeg_of_independent_coordinate_polynomials dep K (integer_witt_lift p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hd : 0 < dep w.1.1 := h ▸ w.2
  have hw : w = ⟨(w.1.1, 0), hd⟩ := Subtype.ext (Prod.ext rfl h)
  rw [trdeg_of_independent_coordinate_polynomials, ev, aeval_X, Pi.add_apply, h, WittVector.add_coeff_zero, WittCoordinateLift.map, WittVector.map_coeff, integer_witt_lift,
    ← WittVector.constantCoeff_apply, map_intCast, exists_universal_support_polynomial, WittVector.coeff_mk]
  simp only [hd, ↓reduceDIte, ← hw]

theorem witt_lift_action [CharP K p] (z : Fin 3 → ℤ) : trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K (sig v e z)) (lie_representation_of_adjoint_generation p K m) = lie_representation_of_adjoint_generation p K m := by
  have hc : ((z 1 : K)) ^ p ^ m = z 1 := by
    rw [← iterateFrobenius_def (p := p), map_intCast]
  have determinant_product_equations_of_pos : sig v e z (successor_relation_term m).1.1 = z 1 := rfl
  have dominates_ackermann_of_graded_generators : sig v e z (distinguished_relation_term_1 (m + 1)).1.1 = z 1 := rfl
  rw [lie_representation_of_adjoint_generation, map_sub, map_pow, valuation_translation_variable _ _ rfl, valuation_translation_variable _ _ rfl, add_pow_char_pow, determinant_product_equations_of_pos, dominates_ackermann_of_graded_generators,
    ← map_pow, hc]
  ring

theorem residue_valuation_coefficient_bound [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    lie_representation_of_adjoint_generation p K m ^ i ∈ weight_filtration_submodule _ K (integer_witt_lift p K (sig v e z)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero tendsto_of_flat_valuation_transfer) θ := by
  have h : lie_representation_of_adjoint_generation p K m ∈ weighted_polynomial_subspace p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero tendsto_of_flat_valuation_transfer) 1 := lie_rep_mem_weighted_subspace (by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, tendsto_of_flat_valuation_transfer]) (by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, tendsto_of_flat_valuation_transfer])
  rw [weight_filtration_submodule, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, witt_lift_action]
  exact mem_filtration_of_lt (mem_weighted_space_of_strong_bound (pow_mem_weighted_polynomial_subspace h i)) (by simpa using hi)

theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : Pol_101 K (seven_component_weight (m + 1))}
    (hB : X (successor_relation_term m) ^ (p ^ m * k) * B ∈ uniform_projective_property p _ K N) :
    X (successor_relation_term m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, weight_filtration_submodule _ K (integer_witt_lift p K (sig v e z)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero tendsto_of_flat_valuation_transfer) θ) ⊓ uniform_projective_property p _ K N) ⊔
      (weighted_polynomial_space p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {6}) g ⊓ uniform_projective_property p _ K N) := by
  have h1 : (1 : Fin 7 → ℝ) 4 = 1 := rfl
  have hB' : B ∈ uniform_projective_property p _ K (N - k) := by
    have h := mem_weight_filtration_of_mul_pow hB
    have hu := successor_term_normalization (p := p) (m := m)
    convert h using 2
    rw [show (successor_relation_term m).1.1 = 4 from rfl, h1]
    push_cast at hu ⊢
    linear_combination (k : ℝ) * hu
  have hX : X (successor_relation_term m) ^ (p ^ m) = lie_representation_of_adjoint_generation p K m + X (distinguished_relation_term_1 (m + 1)) := by rw [lie_representation_of_adjoint_generation, sub_add_cancel]
  rw [pow_mul, hX, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show lie_representation_of_adjoint_generation p K m ^ i * X (distinguished_relation_term_1 (m + 1)) ^ (k - i) * (k.choose i : Pol_101 K (seven_component_weight (m + 1))) * B =
    k.choose i • (lie_representation_of_adjoint_generation p K m ^ i * X (distinguished_relation_term_1 (m + 1)) ^ (k - i) * B) by rw [nsmul_eq_mul]; ring]
  refine nsmul_mem ?_ _
  have hT : lie_representation_of_adjoint_generation p K m ^ i * X (distinguished_relation_term_1 (m + 1)) ^ (k - i) * B ∈ uniform_projective_property p _ K N := by
    have h := mul_mem_weight_filtration_of_mixed_mem (mem_weight_filtration_of_mem_unit_submodule (mul_mem_filtration_add (pow_mem_weighted_polynomial_subspace (lie_rep_mem_weighted_subspace (ω := 1) h1 rfl) i)
      (seven_weight_mem_subspace (p := p) (K := K) (m := m) rfl (k - i)))) hB'
    convert h using 2
    rw [Nat.cast_sub hik]
    ring
  rcases lt_or_ge θ i with hθ | hθ
  · refine Submodule.mem_sup_left ⟨Submodule.mem_iInf _ |>.2 fun z => ?_, hT⟩
    rw [mul_assoc]
    exact mul_mem_weight_filtration_of_left_mem (coefficient_bound_nonneg tendsto_of_flat_valuation_transfer) (residue_valuation_coefficient_bound v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hT⟩
    have hg : g < ((k - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub hik]
      linarith
    have h := weighted_polynomial_space_mul (coefficient_bound_nonneg {6})
      (mem_filtration_of_lt (mem_weighted_space_of_strong_bound (seven_weight_mem_subspace (p := p) (K := K) (m := m) (by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]) (k - i))) hg)
      (lie_representation_of_adjoint_generation p K m ^ i * B)
    rwa [show X (distinguished_relation_term_1 (m + 1)) ^ (k - i) * (lie_representation_of_adjoint_generation p K m ^ i * B) =
      lie_representation_of_adjoint_generation p K m ^ i * X (distinguished_relation_term_1 (m + 1)) ^ (k - i) * B by ring] at h

omit [Fact p.Prime] in
theorem transform_relation_variable : transform_germ_unique K m v (X (relation_term_value m)) = X (successor_relation_term m) := by
  rw [transform_germ_unique, rename_X]
  rfl

theorem successor_variable_pow_dvd_transform {A : Pol_101 K (exponent_vector 3 (m + 1))} {s : ℝ} (hA : A ∈ filtered_polynomial_space p K m s) :
    X (successor_relation_term m) ^ (p ^ m * ⌊s⌋₊) ∣ transform_germ_unique K m v A := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by have := (Fact.out : p.Prime).pos; positivity
  have hA' : X (relation_term_value m) ^ (p ^ m * ⌊s⌋₊) ∣ A := by
    refine x_pow_dvd_of_support fun a ha => ?_
    have h1 : s * (p : ℝ) ^ m ≤ a (relation_term_value m) := (le_div_iff₀ hp).1 (hA ha)
    have h2 : ((p ^ m * ⌊s⌋₊ : ℕ) : ℝ) ≤ a (relation_term_value m) := by
      rcases le_or_gt 0 s with hs | hs
      · push_cast
        nlinarith [Nat.floor_le hs]
      · simp [Nat.floor_of_nonpos hs.le]
    exact_mod_cast h2
  simpa [transform_relation_variable] using map_dvd (transform_germ_unique K m v) hA'

end Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1
