import P.ExistsIntegralLiftOfInteger_M71588
import P.EncodingSizeBounds_M89925
import Q.ArithmeticAction_M31110

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def augmented_weights (n k : ℕ) (τ : ι → ℝ) : augmented_variable_index ι φ s → ℝ
  | Sum.inl l => exists_integral_lift_of_integer n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def adjoint_relation_of_comparison (n : ℕ) (hn : 0 < n) : RelationTerm (fun _ : augmented_variable_index ι φ s => n) := ⟨(aeval_sum_eq_zero_iff, 0), hn⟩

def augmented_exponent (n k : ℕ) (τ : ι → ℝ) : augmented_variable_index ι φ s → ℕ
  | Sum.inl l => exists_integral_lift_of_integer n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def weighted_monomial_index (n k : ℕ) (τ : ι → ℝ) (a : Mat_100 (fun _ : augmented_variable_index ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : RelationTerm (fun _ : augmented_variable_index ι φ s => n) => augmented_exponent n k τ v.1.1 * p ^ v.1.2) a

def weighted_atlas_transform (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) :
    Pol_101 K (fun _ : augmented_variable_index ι φ s => n) :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single (adjoint_relation_of_comparison n hn) (N - weighted_monomial_index p n k τ a)) (F.coeff a)

def weighted_polynomial_atlas_transform (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) :
    Pol_101 K (fun _ : augmented_variable_index ι φ s => n) :=
  weighted_atlas_transform p K n k hn τ (p ^ (n - 1) * E) F

def augmented_witt_vector (n : ℕ) : WittVector p (Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(aeval_sum_eq_zero_iff, j), h.2⟩ else 0

def augmented_witt_coordinate (n transfer_of_algebraic_independent_images : ℕ) : WittVector p (Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((transfer_of_algebraic_independent_images + i - 1).choose i : ℤ) : ℤ) : WittVector p _) * augmented_witt_vector
      (ι := ι) (φ := φ) (s := s) p K n ^ i

def augmented_variable_hom (n k : ℕ) (τ : ι → ℝ) : Pol_101 K (fun _ : ι => n) →ₐ[K] Pol_101 K (fun _ : augmented_variable_index ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l => exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K (Sum.inl l) * augmented_witt_coordinate p K n
      (exists_integral_lift_of_integer n k τ l))

def IsRelativeDerivation_1 (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(packing_parameter_bound_1 n k : ℝ) * γ j⌉₊ + n * k

def padic_polynomial_transform_1 (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) : ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
    ι => n :=
  fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f
def augmented_witt_lift (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    WittCoordinateLift p (base_or_paired_fiber_index κ φ s) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : augmented_variable_index ι φ s => n) :=
  fun i => aeval (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (augmented_polynomial_family n k τ ρ u i)
def augmented_relation (n : ℕ) (g : ℕ → φ → ℕ) : ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : augmented_variable_index ι φ s => n :=
  fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (X (determinant_equations_of_special_linear s j f))) ^ g j f
end

end w_arith.E.finsupp_integer_weight_compatibility

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
def augmented_weight_submodule (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) :=
  restrictSupport K {a | weighted_monomial_index p n k τ a ≤ N}
def weighted_polynomial_submodule (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) :=
  restrictSupport K {a | weighted_monomial_index p n k τ a = N}
open Classical in
def exists_nonzero_integer_specialization (n : ℕ) (hn : 0 < n) : Pol_101 K (fun _ : augmented_variable_index ι φ s => n) →ₐ[K] Pol_101 K (fun _ : augmented_variable_index ι φ s => n) :=
  aeval fun v => if v = adjoint_relation_of_comparison n hn then 1 else X v
def algebraic_independent_rat : augmented_variable_index ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
def constant_atlas_hypotheses (n : ℕ) (hn : 0 < n) : Pol_101 K (fun _ : augmented_variable_index ι φ s => n) := X (adjoint_relation_of_comparison n hn) ^ p ^ (n - 1)
def augmented_witt_coordinates (n : ℕ) : WittCoordinateLift p (augmented_variable_index ι φ s) (Pol_101 K (fun _ : augmented_variable_index ι φ s => n))
  | Sum.inr (Sum.inl u) => 1 + augmented_witt_vector p K n
  | l => exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K l
end

def triple_packing_mul_cube (n k : ℕ) : ℕ := 3 * packing_parameter_bound_1 n k * k ^ 3

def polynomial_relation_existence_condition : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (N N' : ℕ) (F G : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)),
  (F ∈ augmented_weight_submodule p K n k τ N → G ∈ augmented_weight_submodule p K n k τ N' → weighted_atlas_transform p K n k hn τ (N + N') (F * G) =
      weighted_atlas_transform p K n k hn τ N F * weighted_atlas_transform p K n k hn τ N' G) ∧
  weighted_atlas_transform (ι := ι) (φ := φ) (s := s) p K n k hn τ N' 1 = X (adjoint_relation_of_comparison n hn) ^ N' ∧
  weighted_atlas_transform p K n k hn τ N (F + G) = weighted_atlas_transform p K n k hn τ N F + weighted_atlas_transform p K n k hn τ N G ∧
  (∀ c : K, weighted_atlas_transform p K n k hn τ N (c • F) = c • weighted_atlas_transform p K n k hn τ N F) ∧
  (F ∈ augmented_weight_submodule p K n k τ N → weighted_atlas_transform p K n k hn τ N F ∈ weighted_polynomial_submodule p K n k τ N) ∧
  (∀ d : ℝ, F ∈ weight_filtration_1 p _ K 1 d → weighted_atlas_transform p K n k hn τ N F ∈ weight_filtration_1 p _ K 1 (d + N / (p : ℝ) ^ (n - 1))) ∧
  (∀ d : ℝ, F ∈ weight_filtration_1 p _ K (algebraic_independent_rat (ι := ι) (φ := φ) (s := s)) d →
      weighted_atlas_transform p K n k hn τ N F ∈ weight_filtration_1 p _ K algebraic_independent_rat d) ∧
  (∀ E : ℕ, F ∈ weight_filtration_1 p _ K (augmented_weights n k τ) E ↔ F ∈ augmented_weight_submodule p K n k τ (p ^ (n - 1) * E)) ∧
  (G ∈ weighted_polynomial_submodule p K n k τ N → weighted_atlas_transform p K n k hn τ N (exists_nonzero_integer_specialization K n hn G) = G)

def mv_polynomial_presentation_condition : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (P : Pol_101 K (fun _ : ι => n)),
  augmented_variable_hom (s := s) (φ := φ) p K n k τ P ∈ restrictSupport K {a | a (adjoint_relation_of_comparison n hn) = 0} ∧
  augmented_variable_hom (s := s) (φ := φ) p K n k τ P ∈ weight_filtration_1 p _ K algebraic_independent_rat 0 ∧
  (∀ d e : ℝ, P ∈ weight_filtration_1 p _ K 1 d → P ∈ weight_filtration_1 p _ K (fun l => (exists_integral_lift_of_integer n k τ l : ℝ)) e →
    augmented_variable_hom (s := s) (φ := φ) p K n k τ P ∈ weight_filtration_1 p _ K (augmented_weights n k τ) (e + (n - 1) * d) ∧
    augmented_variable_hom (s := s) (φ := φ) p K n k τ P ∈ weight_filtration_1 p _ K 1 (n * d)) ∧
  ∀ U : MvPolynomial ι ℤ, augmented_variable_hom (s := s) (φ := φ) p K n k τ
      (disjoint_average_norm_dist_bounds p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
    disjoint_average_norm_dist_bounds p _ K (MvPolynomial.map (Int.castRingHom K) (rename (Sum.inl : ι → augmented_variable_index ι φ s) U))

def integer_specialization_conversion_condition : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ) (p : ℕ)
    [Fact p.Prime]
  (K : Type) [Field K] (transfer_of_algebraic_independent_images : ℕ), ∀ j < n,
  (augmented_witt_coordinate (ι := ι) (φ := φ) (s := s) p K n transfer_of_algebraic_independent_images).coeff j ∈ augmented_weight_submodule p K n k τ ((n - 1) * p ^ j) ⊓
    restrictSupport K {a : Mat_100 (fun _ : augmented_variable_index ι φ s => n) | ∀ v, a v ≠ 0 → v.1.1 = aeval_sum_eq_zero_iff ∧ 0 < v.1.2}

def matrix_transform_condition_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∀ a ∈ (WittVector.wittMul p j).support,
    ∀ b : Fin 2,
  (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0

def number_field_valuation_condition_174 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (p : ℕ)
      [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, ∀ f, (u j f).totalDegree ≤ k → g j f ≤ k → ∀ A ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k,
    augmented_variable_hom (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (padic_polynomial_transform_1 p n u g j f * A) ∈
      weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (augmented_weights n k τ) (triple_packing_mul_cube n k) ∧
    weighted_polynomial_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (triple_packing_mul_cube n k)
        (augmented_variable_hom (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (padic_polynomial_transform_1 p n u g j f * A)) ∈
      (Submodule.span _ {augmented_relation (s := s) p n g j f} ⊔ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k)
          (augmented_witt_lift (s := s) p n k τ ρ u)) *
        weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (2 * (triple_packing_mul_cube n k : ℝ))

def augmented_witt_coefficient_decomposition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (hn : 0 < n)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
  (j : Fin s) (f : φ)
  (a G : ℕ), ∃ α β γ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι φ s => n),
    α ∈ weight_filtration_1 p _ _ 1 (2 * (a + G)) ∧ β ∈ weight_filtration_1 p _ _ 1 (2 * (a + G)) ∧ γ ∈ weight_filtration_1 p _ _ 1 (2 * (a + G)) ∧
    1 = constant_atlas_hypotheses p _ n hn ^ a * α + disjoint_average_norm_dist_bounds p _ _ (X (augmented_variable j f 0)) ^ G * β +
      ((augmented_witt_lift (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) * γ

def augmented_witt_lift_coeff_membership : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
    0 < n → 1 ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (i : base_or_paired_fiber_index κ φ s),
  ((augmented_witt_lift (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (MvPolynomial.map (Int.castRingHom _) (augmented_polynomial_family n k τ ρ u i)) ∧
    ((augmented_witt_lift (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k)
        (augmented_witt_lift (s := s) p n k τ ρ u)

def height_bound_of_extension : Prop := polynomial_relation_existence_condition → mv_polynomial_presentation_condition → augmented_witt_lift_coeff_membership → number_field_valuation_condition_174

end w_arith.E.finsupp_integer_weight_compatibility

end

end

noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility

section exists_surjective_witt_lift
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

theorem iterate_verschiebung_coeff_eq_zero_1 (x : WittVector p R) :
    ∀ {i j : ℕ}, j < i → ((⇑(WittVector.verschiebung (p := p) (R := R)))^[i] x).coeff j = 0
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | i + 1, 0, _ => by
      rw [Function.iterate_succ_apply']
      exact WittVector.verschiebung_coeff_zero _
  | i + 1, j + 1, h => by
      rw [Function.iterate_succ_apply', WittVector.verschiebung_coeff_succ]
      exact iterate_verschiebung_coeff_eq_zero_1 x (by omega)

theorem verschiebung_pow_mem_range [CharP R p] (x : WittVector p R) :
    ∀ m : ℕ, ∃ y : WittVector p R,
      WittVector.verschiebung x ^ m = (⇑(WittVector.verschiebung (p := p) (R := R)))^[m] y
  | 0 => ⟨1, by simp⟩
  | m + 1 => by
      obtain ⟨y, hy⟩ := verschiebung_pow_mem_range x m
      refine ⟨WittVector.frobenius y * (⇑(WittVector.frobenius (p := p) (R := R)))^[m] x, ?_⟩
      have h := WittVector.iterate_verschiebung_mul y x m 1
      simp only [Function.iterate_one] at h
      rw [pow_succ, hy, h]

theorem truncate_verschiebung_pow [CharP R p] (n : ℕ) (x : WittVector p R) :
    WittVector.truncate n (WittVector.verschiebung x ^ n) = 0 := by
  obtain ⟨y, hy⟩ := verschiebung_pow_mem_range x n
  refine TruncatedWittVector.ext fun i => ?_
  rw [hy, WittVector.coeff_truncate, iterate_verschiebung_coeff_eq_zero_1 y i.2]
  simp

end exists_surjective_witt_lift

section binomial
variable {A : Type*} [CommRing A]

theorem one_add_pow_mul_negative_binomial_sum {m : A} {n : ℕ} (hm : m ^ n = 0) (k : ℕ) :
    (1 + m) ^ k * ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A) *
        m ^ i = 1 := by
  obtain _ | n := n
  · have hlo_156 : (1 : A) = 0 := by simpa using hm
    haveI := subsingleton_of_zero_eq_one hlo_156.symm
    exact Subsingleton.elim _ _
  let a : ℕ → ℕ → A := fun k i => (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A)
  have ha0 : ∀ k, a k 0 = 1 := fun k => by simp [a]
  have h_loc_6620 : ∀ k i, a (k + 1) (i + 1) + a (k + 1) i = a k (i + 1) := by
    intro k i
    simp only [a]
    rw [show k + 1 + (i + 1) - 1 = (k + i) + 1 by omega, show k + 1 + i - 1 = k + i by omega,
      show k + (i + 1) - 1 = k + i by omega, Nat.choose_succ_succ]
    push_cast
    ring
  have hz : ∀ i, a 0 (i + 1) = 0 := by
    intro i
    simp only [a]
    rw [show 0 + (i + 1) - 1 = i by omega, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)]
    simp
  have hsplit : ∀ k, ∑ i ∈ Finset.range (n + 1), a k i * m ^ i =
      ∑ i ∈ Finset.range n, a k (i + 1) * m ^ (i + 1) + 1 := by
    intro k
    rw [Finset.sum_range_succ', ha0, pow_zero, mul_one]
  have exists_square_parameter_configuration : ∀ k, (1 + m) * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
      ∑ i ∈ Finset.range (n + 1), a k i * m ^ i := by
    intro k
    have hshift : m * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
        ∑ i ∈ Finset.range n, a (k + 1) i * m ^ (i + 1) := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      have hlast : m * (a (k + 1) n * m ^ n) = 0 := by rw [mul_left_comm, ← pow_succ', hm, mul_zero]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [add_mul, one_mul, hshift, hsplit, hsplit, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h_loc_6620 k i]
    ring
  change (1 + m) ^ k * ∑ i ∈ Finset.range (n + 1), a k i * m ^ i = 1
  induction k with
  | zero =>
    rw [hsplit, pow_zero, one_mul]
    simp [hz]
  | succ k ih =>
    rw [pow_succ, mul_assoc, exists_square_parameter_configuration, ih]

end binomial

end w_arith.E.finsupp_integer_weight_compatibility

end

noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section projective_valuation_criterion

theorem eval_eq_of_truncate_eq {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    {z w : WittCoordinateLift p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : Pol_101 K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  have hc : (fun v : RelationTerm (fun _ : ι => n) => (z v.1.1).coeff v.1.2) = fun v =>
      (w v.1.1).coeff v.1.2 := by
    funext v
    have := congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
    simpa [WittVector.coeff_truncate] using this
  unfold ev
  rw [hc]

theorem evaluation_comp_substitution {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {h_loc_2562 : ι' → ℕ} (z : WittCoordinateLift p ι' K)
    (R : WittCoordinateLift p ι (Pol_101 K h_loc_2562)) (P : Pol_101 K dep) :
    ev K h_loc_2562 z (ev K dep R P) = ev K dep (WittCoordinateLift.map (ev K h_loc_2562 z).toRingHom R) P := by
  change (ev K h_loc_2562 z).comp (aeval fun v : RelationTerm dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, WittCoordinateLift.map, WittVector.map_coeff]
  rfl

end projective_valuation_criterion

section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]

theorem augmented_witt_evaluation [CharP K p] {n : ℕ} (x : WittCoordinateLift p (augmented_variable_index ι φ s) K) (hx : (x aeval_sum_eq_zero_iff).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K (fun _ : augmented_variable_index ι φ s => n) x).toRingHom
        (augmented_witt_vector (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x aeval_sum_eq_zero_iff) ∧
      WittVector.truncate n (WittVector.map (ev K (fun _ : augmented_variable_index ι φ s => n) x).toRingHom
        (augmented_witt_vector (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K := WittVector.mk p fun j =>
      if j + 1 < n then (x aeval_sum_eq_zero_iff).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K (fun _ : augmented_variable_index ι φ s => n) x).toRingHom
      (augmented_witt_vector (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext j
    rw [WittVector.map_coeff]
    rcases j with _ | j
    · simp [augmented_witt_vector, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [augmented_witt_vector, hy, WittVector.coeff_mk,
            dif_pos (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          if_pos h]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aeval_X _ _
      · simp [augmented_witt_vector, hy, h]
  refine ⟨?_, ?_⟩
  · rw [hV, ← map_one (WittVector.truncate n), ← map_add]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
    · rcases i with ⟨_ | i, hi⟩
      · simp [WittVector.verschiebung_coeff_zero, hx]
      · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
    · intro j
      rcases j with _ | j
      · exact Or.inr (WittVector.verschiebung_coeff_zero _)
      · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
  · rw [hV, ← map_pow, truncate_verschiebung_pow]

theorem exists_truncated_witt_eval [CharP K p] {n : ℕ} (k : ℕ) (τ : ι → ℝ) (x : WittCoordinateLift p (augmented_variable_index ι φ s) K)
    (hx : (x aeval_sum_eq_zero_iff).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K (fun _ : augmented_variable_index ι φ s => n) x).toRingHom
        (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K (Sum.inl l) * augmented_witt_coordinate (ι := ι) (φ := φ) (s := s) p K n
            (exists_integral_lift_of_integer n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧
          WittVector.truncate n (x aeval_sum_eq_zero_iff) ^ exists_integral_lift_of_integer n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := augmented_witt_evaluation (n := n) x hx
  refine ⟨∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((exists_integral_lift_of_integer n k τ l + i - 1).choose i : ℤ) : ℤ) :
      TruncatedWittVector p n K) * WittVector.truncate n
          (WittVector.map (ev K (fun _ : augmented_variable_index ι φ s => n) x).toRingHom
        (augmented_witt_vector (ι := ι) (φ := φ) (s := s) p K n)) ^ i, ?_, ?_⟩
  · rw [map_mul, map_mul]
    congr 1
    · refine TruncatedWittVector.ext fun i => ?_
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk,
          dif_pos i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [augmented_witt_coordinate, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact one_add_pow_mul_negative_binomial_sum hmn _

end scale

end w_arith.E.finsupp_integer_weight_compatibility

end

noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem null_of_index_le {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → Pol_101 K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end w_arith.E.finsupp_integer_weight_compatibility

end

noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem witt_eval_constant_coeff_pow {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p]
    (n : ℕ) (P : MvPolynomial σ ℤ) :
    ((aeval (exists_universal_support_polynomial p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      disjoint_average_norm_dist_bounds p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  classical
  haveI : CharP (Pol_101 K (fun _ : σ => n)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (Pol_101 K (fun _ : σ => n)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (disjoint_average_norm_dist_bounds p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (Pol_101 K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
            (aeval (exists_universal_support_polynomial p (fun _ : σ => n) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((disjoint_average_norm_dist_bounds p (fun _ : σ => n) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C)
            (((iterateFrobenius (Pol_101 K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
            (aeval (exists_universal_support_polynomial p (fun _ : σ => n) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, disjoint_average_norm_dist_bounds]
      rfl
  have := RingHom.congr_fun h P
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this.symm

theorem single_prime_power_weight {σ : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (v : RelationTerm (fun _ : σ => m + 1))
    (wed_100 : v.1.2 = 0) : finrank_adjoin_le_card_of_galois_labels p (1 : σ → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [exists_monic_division_degree_bound, wed_100, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem polynomial_degree_condition_holds_10 : augmented_witt_lift_coeff_membership := by
  intro ι κ φ _ _ _ n s k hn hk τ ρ u p _ i
  haveI : CharP (PrimeLocalAnalysis.padic_matrix_set_transform p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p)).injective p
  have h_loc_16210 := witt_eval_constant_coeff_pow p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (augmented_polynomial_family (s := s) n k τ ρ u i)
  refine ⟨h_loc_16210, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h_loc_3057 : 1 ≤ trace_projected_ad_mul_ad k := by
    have h_loc_9582 := Nat.one_le_pow 8 k hk
    unfold trace_projected_ad_mul_ad
    omega
  let v : RelationTerm (fun _ : base_or_paired_fiber_index κ φ s => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : base_or_paired_fiber_index κ φ s => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have exists_weighted_homogeneous_monic_relation := single_prime_power_weight (σ := base_or_paired_fiber_index κ φ s) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_filtration_iff_support (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact exists_weighted_homogeneous_monic_relation.ge
  · refine (mem_iff_support_weight_le (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [exists_weighted_homogeneous_monic_relation]
    exact_mod_cast h_loc_3057
  · simp only [AlgHom.toLinearMap_apply, map_pow, ev_variable, Nat.add_sub_cancel]
    rfl

end w_arith.E.finsupp_integer_weight_compatibility

end
