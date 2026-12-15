module
public import P.CommutingSpanInvolutionBound_M72417

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def constant_coeff_eq_lo_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ), (witt_polynomial_lift_3 p Φ).coeff 0 = lo p (local_pair_of_polynomial p Φ)

def auxiliary_vanishing_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ),
  (witt_polynomial_lift_3 p Φ).coeff 1 = lo p (pderiv 0 (local_pair_of_polynomial p Φ)) ^ p * X (commuting_span_involution_bound 0 1) + lo p (pderiv 1 (local_pair_of_polynomial p Φ)) ^ p * X (commuting_span_involution_bound 1 1) +
    lo p (local_relation_of_bivariate p Φ)

def auxiliary_polynomial_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ),
  IsWeightedHomogeneous (w_arith.Roth_1.wt a b) Ψ δ →
  exists_map_of_aeval_eq_zero_iff p a b (auxiliary_coeff_poly p b Ψ) = C (b : preserves_product_and_polynomial p) * X (commuting_span_involution_bound 1 0) ^ p * (witt_polynomial_lift_3 p Ψ).coeff 1 -
          C (δ : preserves_product_and_polynomial p) * (witt_polynomial_lift_3 p Ψ).coeff 0 ^ p * X (commuting_span_involution_bound 1 1) ∧
  exists_map_of_aeval_eq_zero_iff p a b (auxiliary_polynomial_coefficient p a Ψ) = C (a : preserves_product_and_polynomial p) * X (commuting_span_involution_bound 0 0) ^ p * (witt_polynomial_lift_3 p Ψ).coeff 1 -
          C (δ : preserves_product_and_polynomial p) * (witt_polynomial_lift_3 p Ψ).coeff 0 ^ p * X (commuting_span_involution_bound 0 1)

def mvpoly_elimination_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (x : Fin 2 → ℤ) (f : local_pair_relation p),
  aeval_mem_and_val_eq p a b x (Polynomial.C f) = eval (fun i => (x i : preserves_product_and_polynomial p)) f

def mvpoly_vanishing_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E : ℕ) (Q : auxiliary_coefficient_polynomial p), auxiliary_degree_condition p a b E Q →
  exists_map_of_aeval_eq_zero_iff p a b Q ∈ weight_filtration_1 p not_independent_of_single_generator (preserves_product_and_polynomial p) (real_exponent_pair a b) ((E : ℝ) / p)

def auxiliary_polynomial_condition_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ω : Fin 2 → ℝ) (n : ℕ) (F : Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator) (G A : ℕ → Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator)
  (w : ℝ) (g : ℕ → ℝ), F ∈ weighted_polynomial_subspace p not_independent_of_single_generator (preserves_product_and_polynomial p) ω w → (∀ j, G j ∈ weighted_polynomial_subspace p not_independent_of_single_generator (preserves_product_and_polynomial p) ω (g j)) →
  F = ∑ j ∈ Finset.range (n + 1), G j * A j →
  ∃ A' : ℕ → Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator, (∀ j, A' j ∈ weight_filtration_1 p not_independent_of_single_generator (preserves_product_and_polynomial p) ω (w - g j)) ∧ F = ∑ j ∈ Finset.range (n + 1), G j * A' j

def auxiliary_degree_condition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ),
  auxiliary_polynomial_transform_3 p b (auxiliary_coeff_poly p b Ψ) = -Polynomial.C (C (b : preserves_product_and_polynomial p) * X 1 ^ p * local_pair_of_polynomial p Ψ ^ (p - 1) * pderiv 0 (local_pair_of_polynomial p Ψ)) ∧
  (IsWeightedHomogeneous (w_arith.Roth_1.wt a b) Ψ δ → ∀ l m : ZMod p,
    ∃ g : local_pair_relation p, auxiliary_polynomial_transform_3 p b (residue_auxiliary_polynomial_1 p a b l m Ψ) = Polynomial.C (local_pair_of_polynomial p Ψ ^ (p - 1) * g))

def prime_iterate_derivative_identity : Prop := ∀ (p : ℕ) [Fact p.Prime] (b : ℕ) (f : auxiliary_coefficient_polynomial p),
  (auxiliary_polynomial_transform_3 p b)^[p] f = Polynomial.C (C (b : preserves_product_and_polynomial p) * X 1 ^ p) * Polynomial.derivative f

def polynomial_elimination_hypothesis_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E : ℕ) (f g : auxiliary_coefficient_polynomial p),
  (auxiliary_degree_condition p a b E f → auxiliary_degree_condition p a b (E - a) (auxiliary_polynomial_transform_3 p b f)) ∧ (auxiliary_polynomial_transform_3 p b f).natDegree ≤ f.natDegree ∧
  auxiliary_polynomial_transform_3 p b (f * g) = auxiliary_polynomial_transform_3 p b f * g + f * auxiliary_polynomial_transform_3 p b g ∧ auxiliary_polynomial_transform_3 p b (f + g) = auxiliary_polynomial_transform_3 p b f + auxiliary_polynomial_transform_3 p b g

def polynomial_substitution_condition_28 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (h : local_pair_relation p) (om Q : auxiliary_coefficient_polynomial p), local_pair_polynomial_condition p a b h om → auxiliary_polynomial_relation p a b h om 0 Q

def weighted_form_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r : ℕ) (h : local_pair_relation p) (om Q : auxiliary_coefficient_polynomial p),
  local_pair_polynomial_condition p a b h om → auxiliary_polynomial_relation p a b h om r Q → auxiliary_polynomial_relation p a b h om (r - 1) (auxiliary_polynomial_transform_3 p b Q)

def multivariate_polynomial_estimate_9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r k : ℕ) (h g : local_pair_relation p) (om Q : auxiliary_coefficient_polynomial p),
  auxiliary_polynomial_relation p a b h om r Q → auxiliary_polynomial_relation p a b h om (r + k) (Polynomial.C (h ^ k * g) * Q)

def auxiliary_relation_change_of_residues : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ r : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (l m l' m' : ZMod p) (Q : auxiliary_coefficient_polynomial p),
  Data_1 a b δ Φ → bivariate_degree_condition p a b Φ → δ + 2 < p →
  IsRelPrime (polynomial_pair_relation p l m Φ) (local_pair_of_polynomial p Φ) → (a = b ∨ l * m = 0) → IsRelPrime (polynomial_pair_relation p l' m' Φ) (local_pair_of_polynomial p Φ) → (a = b ∨ l' * m' = 0) →
  auxiliary_polynomial_relation p a b (local_pair_of_polynomial p Φ) (residue_auxiliary_polynomial_1 p a b l m Φ) r Q → auxiliary_polynomial_relation p a b (local_pair_of_polynomial p Φ) (residue_auxiliary_polynomial_1 p a b l' m' Φ) r Q

def local_pair_condition_of_weighted_homogeneous : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (l m : ZMod p),
  IsWeightedHomogeneous (w_arith.Roth_1.wt a b) Φ δ → IsRelPrime (polynomial_pair_relation p l m Φ) (local_pair_of_polynomial p Φ) → (a = b ∨ l * m = 0) →
  local_pair_polynomial_condition p a b (local_pair_of_polynomial p Φ) (residue_auxiliary_polynomial_1 p a b l m Φ)

def polynomial_elimination_condition_38 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (x : Fin 2 → ℤ), 0 < a → 0 < b → Nat.Coprime a b → a * b < p →
  ¬ (p : ℤ) ∣ x 0 * x 1 → local_pair_polynomial_condition p a b (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) (auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x))

def weighted_polynomial_condition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ),
  Data_1 a b δ Φ → bivariate_degree_condition p a b Φ → δ < p → ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ → IsRelPrime (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) (local_pair_of_polynomial p Φ)

def polynomial_reduction_condition_39 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E i : ℕ) (x : Fin 2 → ℤ) (Q : auxiliary_coefficient_polynomial p),
  0 < a → 0 < b → Nat.Coprime a b → a * b < p → ¬ (p : ℤ) ∣ x 0 * x 1 → auxiliary_degree_condition p a b E Q → i + 1 < p →
  auxiliary_polynomial_relation p a b (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) (auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x)) i Q →
  ¬ auxiliary_polynomial_relation p a b (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) (auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x)) (i + 1) Q →
  aeval_mem_and_val_eq p a b x ((auxiliary_polynomial_transform_3 p b)^[i] Q) ≠ 0


def polynomial_multiplicity_condition_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (b T : ℕ) (Q : auxiliary_coefficient_polynomial p), 0 < b → b < p → Q ≠ 0 → Q.natDegree = T → T < p →
  (exists_auxiliary_polynomial_degree_bound p b T Q).det ≠ 0

def weighted_degree_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b T r m : ℕ) (h : local_pair_relation p) (om Q : auxiliary_coefficient_polynomial p),
  local_pair_polynomial_condition p a b h om → Q.natDegree ≤ T → auxiliary_polynomial_relation p a b h om r Q →
  m + T * (T + 1) / 2 ≤ ∑ j ∈ Finset.range (T + 1), (r - p * j) → h ^ m ∣ (exists_auxiliary_polynomial_degree_bound p b T Q).det

def weighted_homogeneity_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T : ℕ) (Q : auxiliary_coefficient_polynomial p), auxiliary_degree_condition p a b E Q →
  ∃ w : ℕ, (exists_auxiliary_polynomial_degree_bound p b T Q).det.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) w ∧
    w ≤ ∑ j ∈ Finset.range (T + 1), (E - p * (a + b) * j)

def polynomial_support_condition_23 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b w r : ℕ) (f : local_pair_relation p) (h : Fin r → local_pair_relation p) (δ m : Fin r → ℕ),
  0 < a → 0 < b → f ≠ 0 → f.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) w →
  (∀ s, (h s).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (δ s) ∧ h s ^ m s ∣ f) →
  Pairwise (fun s t => IsRelPrime (h s) (h t)) → ∑ s, δ s * m s ≤ w

def polynomial_coefficient_condition_40 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T r : ℕ) (h : Fin r → local_pair_relation p) (om : Fin r → auxiliary_coefficient_polynomial p) (δ i : Fin r → ℕ)
  (Q : auxiliary_coefficient_polynomial p), 0 < a → 0 < b → b < p → Q ≠ 0 → Q.natDegree = T → T < p → auxiliary_degree_condition p a b E Q →
  (∀ s, (h s).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (δ s) ∧ local_pair_polynomial_condition p a b (h s) (om s) ∧ auxiliary_polynomial_relation p a b (h s) (om s) (i s) Q) →
  Pairwise (fun s t => IsRelPrime (h s) (h t)) →
  ∑ s, (δ s : ℤ) * (2 * ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) - T * (T + 1)) ≤
    (T + 1) * (2 * E - p * (a + b) * T)

def polynomial_system_bound_6 : Prop := ∀ a b w : ℕ, 0 < a → 0 < b → Nat.Coprime a b → w + 1 ≤ a * b * (iterated_twisted_derivation a b w + 1)

def polynomial_dimension_condition_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ E T n : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ),
  0 < a → 0 < b → Nat.Coprime a b → a * b ∣ δ → δ < p → IsWeightedHomogeneous (w_arith.Roth_1.wt a b) Φ δ → local_pair_of_polynomial p Φ ≠ 0 →
  IsRelPrime (polynomial_pair_relation p l m Φ) (local_pair_of_polynomial p Φ) → (a = b ∨ l * m = 0) →
  ∑ j ∈ Finset.range (T + 1), p * (n - j) * (δ / (a * b)) < ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then iterated_twisted_derivation a b (E - p * (a + b) * j) else 0) →
  ∃ Q : auxiliary_coefficient_polynomial p, Q ≠ 0 ∧ auxiliary_degree_condition p a b E Q ∧ Q.natDegree ≤ T ∧ auxiliary_polynomial_relation p a b (local_pair_of_polynomial p Φ) (residue_auxiliary_polynomial_1 p a b l m Φ) (p * n) Q

def DyadicScaleBounds : Prop := ∀ a b δ ν p : ℕ, 0 < a → a ≤ b → Nat.Coprime a b → a + b < δ → a * b ∣ δ → 1 ≤ ν →
  (δ + ν + 2) ^ 5 < p → ∃ T E : ℕ, 2 * δ * T ≤ (δ + ν + 2) ^ 3 ∧
  ∑ j ∈ Finset.range (T + 1), p * (ν - j) * (δ / (a * b)) < ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then iterated_twisted_derivation a b (E - p * (a + b) * j) else 0) ∧
  ∀ T' i : ℕ, T' ≤ T →
    (δ : ℤ) * (2 * ∑ j ∈ Finset.range (T' + 1), ((p * ν - p * j : ℕ) : ℤ) - T' * (T' + 1)) +
      (a * b : ℕ) * (2 * ∑ j ∈ Finset.range (T' + 1), ((i - p * j : ℕ) : ℤ) - T' * (T' + 1)) ≤
      (T' + 1) * (2 * E - p * (a + b) * T') →
    i + 1 < p ∧ ((E + i * (δ - a) : ℕ) : ℝ) ≤ p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1)

def mvpoly_degree_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ ν : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ),
  Data_1 a b δ Φ → bivariate_degree_condition p a b Φ → 1 ≤ ν → (δ + ν + 2) ^ 5 < p →
  IsRelPrime (polynomial_pair_relation p l m Φ) (local_pair_of_polynomial p Φ) → (a = b ∨ l * m = 0) → ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ →
  ∃ (Q : auxiliary_coefficient_polynomial p) (E T : ℕ), Q.natDegree ≤ T ∧ 2 * δ * T ≤ (δ + ν + 2) ^ 3 ∧ auxiliary_degree_condition p a b E Q ∧
    (E : ℝ) ≤ p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1) ∧
    auxiliary_polynomial_relation p a b (local_pair_of_polynomial p Φ) (residue_auxiliary_polynomial_1 p a b l m Φ) (p * ν) Q ∧ aeval_mem_and_val_eq p a b x Q ≠ 0

def auxiliary_support_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T mem_weight_of_fixed_of_mem_weight : ℕ) (u v : local_pair_relation p) (Q : auxiliary_coefficient_polynomial p), Q.natDegree ≤ T →
  ∃ c : ℕ → local_pair_relation p, Polynomial.C (u ^ T) * Q =
      ∑ j ∈ Finset.range (T + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j ∧
    (auxiliary_degree_condition p a b E Q → u.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) mem_weight_of_fixed_of_mem_weight →
      v.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (mem_weight_of_fixed_of_mem_weight + p * (a + b)) →
      ∀ j, (c j).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (E + T * mem_weight_of_fixed_of_mem_weight - j * (mem_weight_of_fixed_of_mem_weight + p * (a + b))))

def auxiliary_transform_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r T : ℕ) (h u v : local_pair_relation p) (c : ℕ → local_pair_relation p) (Q : auxiliary_coefficient_polynomial p),
  IsRelPrime u h → auxiliary_polynomial_relation p a b h (Polynomial.C u * Polynomial.X + Polynomial.C v) r Q → Q.natDegree ≤ T →
  Polynomial.C (u ^ T) * Q =
    ∑ j ∈ Finset.range (T + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j →
  ∀ j ≤ T, h ^ (r - p * j) ∣ c j

def dyadic_multivariate_degree_condition : Prop := ∀ (R : Type) [CommRing R] (A B β γ : R) (ν T : ℕ) (e : ℕ → R), ∃ A' : ℕ → R,
  ∑ j ∈ Finset.range (T + 1), A ^ (ν - j) * e j * (β * B + γ * A) ^ j =
    ∑ j ∈ Finset.range (ν + 1), A ^ (ν - j) * B ^ j * A' j

def determinant_mod_image_ideal_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b wf max_le_norm_shift_add K : ℕ) (f g : local_pair_relation p) (i : Fin 2), 0 < a → 0 < b → Nat.Coprime a b →
  f.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) wf → g.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) max_le_norm_shift_add → IsRelPrime f g →
  wf + max_le_norm_shift_add < w_arith.Roth_1.wt a b i * K + a + b → ∃ A B : local_pair_relation p, X i ^ K = A * f + B * g

def mvpoly_height_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), Data_1 a b δ Φ → bivariate_degree_condition p a b Φ →
  δ + 2 < p → ∃ (l₁ m₁ l₂ m₂ : ZMod p) (w₁ w₂ : ℕ), w₁ < δ ∧ w₂ < δ ∧
    IsRelPrime (polynomial_pair_relation p l₁ m₁ Φ) (local_pair_of_polynomial p Φ) ∧ (a = b ∨ l₁ * m₁ = 0) ∧ (polynomial_pair_relation p l₁ m₁ Φ).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) w₁ ∧
    IsRelPrime (polynomial_pair_relation p l₂ m₂ Φ) (local_pair_of_polynomial p Φ) ∧ (a = b ∨ l₂ * m₂ = 0) ∧ (polynomial_pair_relation p l₂ m₂ Φ).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) w₂ ∧
    IsRelPrime (polynomial_pair_relation p l₁ m₁ Φ) (polynomial_pair_relation p l₂ m₂ Φ)

def mvpoly_independence_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ ν E T : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (Q : auxiliary_coefficient_polynomial p),
  Data_1 a b δ Φ → bivariate_degree_condition p a b Φ → 1 ≤ ν → (δ + ν + 2) ^ 5 < p → Q.natDegree ≤ T → 2 * δ * T ≤ (δ + ν + 2) ^ 3 →
  auxiliary_degree_condition p a b E Q →
  (∀ l m : ZMod p, IsRelPrime (polynomial_pair_relation p l m Φ) (local_pair_of_polynomial p Φ) → (a = b ∨ l * m = 0) →
    auxiliary_polynomial_relation p a b (local_pair_of_polynomial p Φ) (residue_auxiliary_polynomial_1 p a b l m Φ) (p * ν) Q) →
  ∀ i : Fin 2, ∃ (K : ℕ) (A : ℕ → Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator), K ≤ (δ + ν + 2) ^ 3 ∧
    (∀ j, A j ∈ weight_filtration_1 p not_independent_of_single_generator (preserves_product_and_polynomial p) (real_exponent_pair a b) ((E : ℝ) / p + real_exponent_pair a b i * K - δ * ν)) ∧
    disjoint_average_norm_dist_bounds p not_independent_of_single_generator (preserves_product_and_polynomial p) (X i) ^ K * exists_map_of_aeval_eq_zero_iff p a b Q = ∑ j ∈ Finset.range (ν + 1),
      (witt_polynomial_lift_3 p Φ).coeff 0 ^ (p * (ν - j)) * (witt_polynomial_lift_3 p Φ).coeff 1 ^ j * A j

def auxiliary_coefficient_condition : Prop := ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), Data_1 a b δ Φ →
  ∃ D : ℤ, D ≠ 0 ∧ derivation_finset_prod D ≤ 8 * δ * (Real.log (max 1 (CompatibleTorsionAction Φ)) + δ) ∧
    ∀ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ D → δ < p → bivariate_degree_condition p a b Φ


def binary_polynomial_condition_1 : Prop := ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), Data_1 a b δ Φ → a * b ∣ δ

def multivariate_degree_condition_23 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ m w : ℕ) (h : local_pair_relation p), 0 < a → 0 < b → Nat.Coprime a b → a * b ∣ δ →
  h ≠ 0 → h.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) δ →
  ∃ L : local_pair_relation p →ₗ[preserves_product_and_polynomial p] (Fin (m * (δ / (a * b))) → preserves_product_and_polynomial p),
    ∀ f : local_pair_relation p, f.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) w → L f = 0 → h ^ m ∣ f

end w_arith.Roth_1.NaturalScalarFamilyCondition
