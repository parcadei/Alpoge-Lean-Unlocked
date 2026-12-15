import P.ExistsPolynomialGlCurveOfNilpotent_M22463
import P.ExistsNonzeroIntegerSpecialization_M38878

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index aeval_sum_eq_zero_iff exists_integral_lift_of_integer augmented_weights augmented_exponent weighted_polynomial_atlas_transform augmented_variable_hom weighted_polynomial_submodule polynomial_relation_existence_condition mv_polynomial_presentation_condition)

def teichmuller_scaling_eval : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (N : ℕ)
  (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι Unit s => n)), F ∈ weighted_polynomial_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ N →
  ∀ (x : augmented_variable_index ι Unit s → witt_vector_ring p) (c : PrimeLocalAnalysis.padic_matrix_set_transform p),
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => WittVector.teichmuller p (c ^ augmented_exponent n k τ l) * x l) F =
        c ^ N * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x F

def transform_preserves_witt_evaluation : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ)
    [Fact p.Prime] (E : ℕ)
  (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι Unit s => n)) (x : augmented_variable_index ι Unit s → witt_vector_ring p),
      (x aeval_sum_eq_zero_iff).coeff 0 = 1 →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (weighted_polynomial_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ E F) = ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x F

def scaled_witt_evaluation_formula : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)) (x : augmented_variable_index ι Unit s → witt_vector_ring p) (v : witt_vector_ring p), 0 < n →
    (x aeval_sum_eq_zero_iff).coeff 0 = 1 → v * x aeval_sum_eq_zero_iff = 1 →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P) =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => v ^ exists_integral_lift_of_integer n k τ l * x (Sum.inl l)) P

def polynomial_ring_hypothesis : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)),
  augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (augmented_weights n k τ) E →
  ∀ (m : witt_vector_ring p) (z' : augmented_variable_index ι Unit s → witt_vector_ring p), m * z' aeval_sum_eq_zero_iff = 1 →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ z' (weighted_polynomial_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ E
        (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P)) = 0 →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => m ^ exists_integral_lift_of_integer n k τ l * z' (Sum.inl l)) P = 0

def prime_polynomial_reduction_2 : Prop := polynomial_relation_existence_condition → mv_polynomial_presentation_condition → teichmuller_scaling_eval → transform_preserves_witt_evaluation → scaled_witt_evaluation_formula → polynomial_ring_hypothesis

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial augmented_weights weighted_polynomial_atlas_transform augmented_variable_hom weighted_polynomial_submodule polynomial_relation_existence_condition mv_polynomial_presentation_condition integer_specialization_conversion_condition
  matrix_transform_condition_1 IsRelativeDerivation_1
  triple_packing_mul_cube augmented_witt_coordinate augmented_witt_coordinates exists_nonzero_integer_specialization constant_atlas_hypotheses)

section
variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ)
def lift_witt_polynomials (ρ : κ → MvPolynomial ι (witt_vector_ring p)) : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) :=
  fun i => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ i)
def indexed_padic_atlas (u : ℕ → ι) (g : ℕ → ℕ) : ℕ → Unit → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n :=
  fun j _ => disjoint_average_norm_dist_bounds p _ _ (X (u j)) ^ g j
end

def polynomial_family_weighted_degree_condition {ι κ : Type} (n k : ℕ) (τ : ι → ℝ) {R : Type} [CommSemiring R] (ρ : κ → MvPolynomial ι R)
    (E : κ → ℕ) : Prop :=
  ∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ E i) ∧ E i ≤
      (n + 1) * k ^ 3

def weighted_polynomial_hypothesis_1 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤
    k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (witt_vector_ring p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    polynomial_family_weighted_degree_condition n k τ ρ E →
  ∀ i < s, ∀ P ∈ ConstantTuple_1.witt_coordinate_submodule_1 p n k (lift_witt_polynomials p n ρ) τ γ (indexed_padic_atlas p n u g) i,
    augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (augmented_weights n k τ)
        (IsRelativeDerivation_1 n k γ i) ∧
    weighted_polynomial_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (IsRelativeDerivation_1 n k γ i)
        (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P) ∈
      null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k) (lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u)) (augmented_variable_weight_1 n k τ u) (transform_filtered_polynomial k γ)
        (indexed_padic_atlas p n (block_coordinate_index_1 s) g) (i + 1)

def is_polynomial_identity : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (WittVector.map (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ).toRingHom
      (lift_witt_polynomials p n ρ i)).coeff j =
    (augmented_witt_coordinate (ι := ι) (φ := Unit) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (E i) *
      eval₂ (WittVector.map C) (augmented_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) n)
          (weighted_homogenization (s := s) (exists_integral_lift_of_integer n k τ) (E i) (ρ i))).coeff j ∧
  exists_nonzero_integer_specialization (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn ((lift_witt_polynomials p n (relativeLogHeight_1 (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
    (eval₂ (WittVector.map C) (augmented_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) n)
        (weighted_homogenization (s := s) (exists_integral_lift_of_integer n k τ) (E i) (ρ i))).coeff j

def has_polynomial_representation : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (lift_witt_polynomials p n (relativeLogHeight_1 (s := s) n k τ E ρ u) (Sum.inl i)).coeff j ∈ weighted_polynomial_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ
      (E i * p ^ j)

def weighted_polynomial_bound_2 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → polynomial_family_weighted_degree_condition n k τ ρ E →
  ∀ c ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (lift_witt_polynomials p n ρ), ∀ A ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k,
    augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (c * A) ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (augmented_weights n k τ) (triple_packing_mul_cube n k) ∧
    weighted_polynomial_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (triple_packing_mul_cube n k)
        (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (c * A)) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k) (lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u)) * weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
          (2 * (triple_packing_mul_cube n k : ℝ))

def weighted_polynomial_reduction_2 : Prop := polynomial_relation_existence_condition → mv_polynomial_presentation_condition → integer_specialization_conversion_condition → matrix_transform_condition_1 → is_polynomial_identity → has_polynomial_representation →
    weighted_polynomial_bound_2

def is_polynomial_composition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
    (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_ring p))
      (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, g j ≤ k → ∀ A ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k,
    augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (indexed_padic_atlas p n u g j () * A) ∈
      weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (augmented_weights n k τ) (triple_packing_mul_cube n k) ∧
    weighted_polynomial_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (triple_packing_mul_cube n k)
        (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (indexed_padic_atlas p n u g j () * A)) ∈
      (Submodule.span _ {indexed_padic_atlas p n (block_coordinate_index_1 (ι := ι) s) g j ()} ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k) (lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u))) * weight_filtration_1 p _
            (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (2 * (triple_packing_mul_cube n k : ℝ))

def polynomial_depth_condition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), 1 ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (E : κ → ℕ)
      (j : Fin s),
  ((lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k) (lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u)) ∧
  ∀ a G : ℕ, ∃ α β γ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι Unit s => n),
    α ∈ weight_filtration_1 p _ _ 1 (2 * (a + G)) ∧ β ∈ weight_filtration_1 p _ _ 1 (2 * (a + G)) ∧ γ ∈ weight_filtration_1 p _ _ 1 (2 * (a + G)) ∧
    1 = constant_atlas_hypotheses p _ n hn ^ a * α + disjoint_average_norm_dist_bounds p _ _ (X (augmented_variable j () 0)) ^ G * β +
      ((lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) * γ

def packing_parameter_and_degree_bounds : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ),
    0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
  (∀ l, (exists_integral_lift_of_integer n k τ l : ℝ) ≤ packing_parameter_bound_1 n k * τ l + 1 ∧ exists_integral_lift_of_integer n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, (packing_parameter_bound_1 n k : ℝ) * γ i + n * k ≤ IsRelativeDerivation_1 n k γ i ∧ n * k + IsRelativeDerivation_1 n k γ i ≤ triple_packing_mul_cube n k ∧
      level_operator_weight n k * IsRelativeDerivation_1 n k γ i ≤ transform_filtered_polynomial k γ i) ∧
  4 * triple_packing_mul_cube n k + 2 * k ≤ trace_projected_ad_mul_ad k

def weighted_polynomial_comparison : Prop := polynomial_relation_existence_condition → mv_polynomial_presentation_condition → weighted_polynomial_bound_2 → is_polynomial_composition → polynomial_depth_condition → packing_parameter_and_degree_bounds → weighted_polynomial_hypothesis_1

def polynomial_witness_of_weight_and_ring : Prop := weighted_polynomial_hypothesis_1 → polynomial_ring_hypothesis → polynomial_witness_condition

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open w_arith.E.finsupp_integer_weight_compatibility (polynomial_relation_existence_condition mv_polynomial_presentation_condition integer_specialization_conversion_condition matrix_transform_condition_1)

theorem polynomial_presentation_reduction (hH : polynomial_relation_existence_condition) (hΦ : mv_polynomial_presentation_condition) (hB : integer_specialization_conversion_condition) (hW : matrix_transform_condition_1) (h_inj_100 : is_polynomial_identity)
    (h_loc_1282 : has_polynomial_representation)
    (hRT : weighted_polynomial_reduction_2) (h_le_7061 : is_polynomial_composition) (h_arg_8998 : polynomial_depth_condition) (hN : packing_parameter_and_degree_bounds) (hC : weighted_polynomial_comparison)
    (hSc : teichmuller_scaling_eval)
    (h_ne_79 : transform_preserves_witt_evaluation) (h_loc_7879 : scaled_witt_evaluation_formula) (hE : prime_polynomial_reduction_2) (h_loc_11628 : polynomial_witness_of_weight_and_ring) : polynomial_witness_condition :=
  h_loc_11628 (hC hH hΦ (hRT hH hΦ hB hW h_inj_100 h_loc_1282) h_le_7061 h_arg_8998 hN) (hE hH hΦ hSc h_ne_79 h_loc_7879)

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102

theorem prime_number_criterion : multivariate_polynomial_hypothesis_5 := by
  intro p _ q hq
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  rw [CharP.cast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p] at h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hq.symm h

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index augmented_exponent weighted_monomial_index weighted_polynomial_submodule)

variable {ι : Type} {s n : ℕ} {p : ℕ} [Fact p.Prime]

private theorem coeff_teichmuller_mul_augmented (k : ℕ) (τ : ι → ℝ) (x : augmented_variable_index ι Unit s → witt_vector_ring p)
    (c : PrimeLocalAnalysis.padic_matrix_set_transform p) (l : augmented_variable_index ι Unit s) (j : ℕ) :
    (WittVector.teichmuller p (c ^ augmented_exponent n k τ l) * x l).coeff j =
        c ^ (augmented_exponent n k τ l * p ^ j) * (x l).coeff j := by
  rw [MultivariatePolynomial_2.teichmuller_mul_coeff_2, ← pow_mul]

private theorem augmented_witt_evaluation_bound (k : ℕ) (τ : ι → ℝ) (x : augmented_variable_index ι Unit s → witt_vector_ring p)
    (c : PrimeLocalAnalysis.padic_matrix_set_transform p)
    (a : Mat_100 (fun _ : augmented_variable_index ι Unit s => n)) (r : PrimeLocalAnalysis.padic_matrix_set_transform p) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι Unit s => n)
        (fun l => WittVector.teichmuller p (c ^ augmented_exponent n k τ l) * x l) (monomial a r) =
      c ^ weighted_monomial_index p n k τ a * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι Unit s => n) x (monomial a r) := by
  simp only [ev, aeval_monomial, coeff_teichmuller_mul_augmented, mul_pow, Finsupp.prod_mul]
  have hw : (a.prod fun v e => (c ^ (augmented_exponent n k τ v.1.1 * p ^ v.1.2)) ^ e) = c ^ weighted_monomial_index p n k τ a := by
    simp only [w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  rw [hw]
  ring

theorem eval_teichmuller_smul_augmented : teichmuller_scaling_eval := by
  intro ι s n k τ p _ N F hF x c
  have hsupp : ∀ a ∈ F.support, weighted_monomial_index p n k τ a = N := fun a ha =>
    ((mem_restrictSupport_iff _).mp hF) ha
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [augmented_witt_evaluation_bound, hsupp a ha]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index aeval_sum_eq_zero_iff adjoint_relation_of_comparison)

private theorem projection_add_single_relation {ι : Type} {s n : ℕ} (hn : 0 < n) {p : ℕ} [Fact p.Prime]
    (x : augmented_variable_index ι Unit s → witt_vector_ring p) (hx : (x aeval_sum_eq_zero_iff).coeff 0 = 1) (b : Mat_100 (fun _ : augmented_variable_index ι Unit s => n))
    (e : ℕ) :
    ((b + Finsupp.single (adjoint_relation_of_comparison n hn) e).prod fun (i : RelationTerm (fun _ : augmented_variable_index ι Unit s => n)) (k : ℕ) =>
        (x i.1.1).coeff i.1.2 ^ k) =
      b.prod fun (i : RelationTerm (fun _ : augmented_variable_index ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k := by
  have hs := Finsupp.prod_single_index (a := adjoint_relation_of_comparison n hn) (b := e) (pow_zero ((x aeval_sum_eq_zero_iff).coeff 0))
    (h := fun (i : RelationTerm (fun _ : augmented_variable_index ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have h1 : (x (adjoint_relation_of_comparison (ι := ι) (φ := Unit) (s := s) n hn).1.1).coeff
      (adjoint_relation_of_comparison (ι := ι) (φ := Unit) (s := s) n hn).1.2 = 1 := hx
  erw [hs, h1, one_pow, mul_one]

theorem eval_eq_of_constant_coeff_one : transform_preserves_witt_evaluation := by
  intro ι s n k hn τ p _ E F x hx
  show ev _ _ x (∑ a ∈ F.support, monomial (a + Finsupp.single (adjoint_relation_of_comparison n hn) _) (F.coeff a)) = _
  conv_rhs => rw [F.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ev, aeval_monomial]
  congr 1
  exact projection_add_single_relation hn x hx a _

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index aeval_sum_eq_zero_iff exists_integral_lift_of_integer augmented_witt_coordinate augmented_variable_hom evaluation_comp_substitution eval_eq_of_truncate_eq exists_truncated_witt_eval)

theorem witt_eval_eq_eval_scaled_variables : scaled_witt_evaluation_formula := by
  intro ι s n k τ p _ P x v _ hx wed_100
  rw [show augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)
          (fun l => exists_universal_support_polynomial p (fun _ : augmented_variable_index ι Unit s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (Sum.inl l) *
        augmented_witt_coordinate (ι := ι) (φ := Unit) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (exists_integral_lift_of_integer n k τ l)) P from rfl, evaluation_comp_substitution]
  refine eval_eq_of_truncate_eq (fun l => ?_) P
  obtain ⟨b, hb1, hb2⟩ := exists_truncated_witt_eval (n := n) k τ x hx l
  have hinv : WittVector.truncate n v ^ exists_integral_lift_of_integer n k τ l * WittVector.truncate n
      (x aeval_sum_eq_zero_iff) ^ exists_integral_lift_of_integer n k τ l = 1 := by
    rw [← mul_pow, ← map_mul, wed_100, map_one, one_pow]
  have hb : b = WittVector.truncate n v ^ exists_integral_lift_of_integer n k τ l := by
    calc b = (WittVector.truncate n v ^ exists_integral_lift_of_integer n k τ l * WittVector.truncate n
          (x aeval_sum_eq_zero_iff) ^ exists_integral_lift_of_integer n k τ l) * b := by
          rw [hinv, one_mul]
      _ = WittVector.truncate n v ^ exists_integral_lift_of_integer n k τ l := by rw [mul_assoc, hb2, mul_one]
  change WittVector.truncate n (WittVector.map _ _) = _
  rw [hb1, hb, map_mul, map_pow, mul_comm]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index aeval_sum_eq_zero_iff exists_integral_lift_of_integer augmented_weights augmented_exponent weighted_polynomial_atlas_transform weighted_atlas_transform augmented_variable_hom weighted_polynomial_submodule adjoint_relation_of_comparison)

namespace prime_polynomial_reduction_2

variable {ι : Type} {s n k : ℕ} {p : ℕ} [Fact p.Prime]

theorem weighted_monomial_index_le_1 (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (a : Mat_100 (fun _ : augmented_variable_index ι Unit s => n))
    (h : finrank_adjoin_le_card_of_galois_labels p (augmented_weights n k τ) a ≤ E) : w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : augmented_variable_index ι Unit s, augmented_weights n k τ t = (augmented_exponent n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [augmented_weights, augmented_exponent]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * finrank_adjoin_le_card_of_galois_labels p (augmented_weights (m + 1) k τ) a := by
    simp only [w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, exists_monic_division_degree_bound]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  have h' : (w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p (m + 1) k τ a ≤ p ^ m * E)

theorem transform_mem_weighted_submodule (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι Unit s => n))
    (hF : ∀ a ∈ F.support, w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ a ≤ N) :
    weighted_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ N F ∈ weighted_polynomial_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ N := by
  refine Submodule.sum_mem _ fun a ha => ?_
  refine (MvPolynomial.mem_restrictSupport_iff _).2 fun b hb => ?_
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  show w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ _ = N
  have h1 : w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ (Finsupp.single (adjoint_relation_of_comparison (ι := ι) (φ := Unit) (s := s) n hn)
      (N - w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ a)) =
      N - w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ a := by
    show Finsupp.weight (fun v : RelationTerm (fun _ : augmented_variable_index ι Unit s => n) => augmented_exponent n k τ v.1.1 * p ^ v.1.2)
      (Finsupp.single _ _) = _
    rw [Finsupp.weight_single, smul_eq_mul]
    show _ * (1 * p ^ 0) = _
    rw [pow_zero, mul_one, mul_one]
  have h2 := hF a ha
  rw [show w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ (a + _) =
      w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ a + w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ _ from map_add _ _ _, h1]
  omega

end prime_polynomial_reduction_2

open prime_polynomial_reduction_2 in
theorem selected_coordinate_submodule : prime_polynomial_reduction_2 := by
  intro _ _ h_loc_8485 h_loc_15349 h_loc_7879 ι s n k hn τ p _ E P hP m z' h_le_8158 house_zero_2
  set c : PrimeLocalAnalysis.padic_matrix_set_transform p := (z' aeval_sum_eq_zero_iff).coeff 0 with h_arg_12545
  have parabolic_automorphism_and_mul_inv : m.coeff 0 * c = 1 := by
    rw [h_arg_12545, ← WittVector.mul_coeff_zero, h_le_8158, WittVector.one_coeff_zero]
  have hc : c ≠ 0 := by
    rintro h
    rw [h, mul_zero] at parabolic_automorphism_and_mul_inv
    exact zero_ne_one parabolic_automorphism_and_mul_inv
  have hcc : WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set x : augmented_variable_index ι Unit s → witt_vector_ring p := fun l =>
      WittVector.teichmuller p (c⁻¹ ^ augmented_exponent n k τ l) * z' l with hx
  have hxt : (x aeval_sum_eq_zero_iff).coeff 0 = 1 := by
    simp only [hx, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    rw [show augmented_exponent n k τ (aeval_sum_eq_zero_iff : augmented_variable_index ι Unit s) = 1 from rfl, pow_one, ← h_arg_12545, inv_mul_cancel₀ hc]
  have hW := transform_mem_weighted_submodule (k := k) hn τ (p ^ (n - 1) * E)
    (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P)
    fun a ha => weighted_monomial_index_le_1 hn τ E a (((Finsupp.mem_supported (PrimeLocalAnalysis.padic_matrix_set_transform p) _).mp hP) ha)
  have h1 := h_loc_8485 ι s n k τ p _ _ hW z' c⁻¹
  have h0 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ z' (weighted_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (p ^ (n - 1) * E)
      (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P)) = 0 := house_zero_2
  rw [h0, mul_zero] at h1
  have h2 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P) = 0 := by
    rw [← h_loc_15349 ι s n k hn τ p E _ x hxt]
    exact h1
  have wed_100 : (WittVector.teichmuller p c * m) * x aeval_sum_eq_zero_iff = 1 := by
    simp only [hx]
    rw [show augmented_exponent n k τ (aeval_sum_eq_zero_iff : augmented_variable_index ι Unit s) = 1 from rfl, pow_one,
      show WittVector.teichmuller p c * m * (WittVector.teichmuller p c⁻¹ * z' aeval_sum_eq_zero_iff) =
        (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) * (m * z' aeval_sum_eq_zero_iff) by
          ring, hcc, h_le_8158, one_mul]
  rw [h_loc_7879 ι s n k τ p P x _ hn hxt wed_100] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun y => ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ y P) (funext fun l => ?_)
  simp only [hx]
  rw [show augmented_exponent n k τ (Sum.inl l : augmented_variable_index ι Unit s) = exists_integral_lift_of_integer n k τ l from rfl, map_pow,
    show (WittVector.teichmuller p c * m) ^ exists_integral_lift_of_integer n k τ l *
        (WittVector.teichmuller p c⁻¹ ^ exists_integral_lift_of_integer n k τ l * z' (Sum.inl l)) =
      (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) ^ exists_integral_lift_of_integer n k τ l *
        (m ^ exists_integral_lift_of_integer n k τ l * z' (Sum.inl l)) by ring, hcc, one_pow, one_mul]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

end
