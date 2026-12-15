import P.SubmoduleBoundOfFiniteRingBounds_M14940
import P.Eval2PderivSumSmulMap_M87860

section
open ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open Finset Matrix denominator_number_field_valuation_condition

abbrev ExplicitConstantsForm_1 (n : ℕ) : Type := List (Fin n → ℚ) × List (List ((Fin n → ℚ) × List ℕ))

section
variable {s n g m j : ℕ} {f : Fin (s + 1) → ℤ} (k : ℕ) (ζ : GradedCoefficientSystem f) (y : paired_residue_indices (Fin g)
    (extension_degree_bound g k) → GradedCoefficientSystem f)

def graded_system_of_relations {r t : ℕ} (l : paired_residue_indices (Fin g) t) (b : paired_residue_indices (Fin g) r) : GradedCoefficientSystem f :=
  eval2_pderiv_sum_smul_map ζ y (integer_series_to_laurent l) ((extension_degree_bound g k / r) • integer_series_to_laurent b)

def graded_configuration_bound (Z : Finset (GradedCoefficientSystem f)) (κ : Fin n → GradedCoefficientSystem f) (δ : GradedCoefficientSystem f)
    (c : Finset (paired_residue_indices (Fin g) k))
    (v : Fin m → paired_residue_indices (Fin g) (16 * k * extension_degree_bound g k) → GradedCoefficientSystem f) (o : Fin m → GradedCoefficientSystem f)
    (F : Fin j → (Fin (polynomial_level_bound g (16 * k)) → Fin m) → GradedCoefficientSystem f) : Prop :=
  let M := extension_degree_bound g k
  let t := fun (b : paired_residue_indices (Fin g) (16 * k)) (l : paired_residue_indices (Fin g) (16 * k * M)) =>
    if ∀ a ∈ c, (k : ℤ) ∣ (integer_series_to_laurent b).1 ⬝ᵥ (integer_series_to_laurent a).2 - (integer_series_to_laurent b).2 ⬝ᵥ
      (integer_series_to_laurent a).1 then graded_system_of_relations k ζ y l b else 0
  let z := fun {r : ℕ} (b : paired_residue_indices (Fin g) r) => graded_system_of_relations k ζ y (0 : paired_residue_indices (Fin g) 1) b
  ((∃ a ∈ c, integer_series_to_laurent a = 0) ∧ finite_matrix_family_condition_2 ζ y) ∧ (matrix_complexity_1 (Sum.elim v t) = matrix_complexity_1 v ∧
    matrix_complexity_1 v = matrix_complexity_1 t) ∧
    ((∀ i l, ∑ μ, F i μ * ∏ a, v (μ a) l = 0) ∧ matrix_complexity_1 F +
      matrix_complexity_1 (fun l (μ : Fin (polynomial_level_bound g (16 * k)) → Fin m) => ∏ a,
        v (μ a) l) = m ^ polynomial_level_bound g (16 * k)) ∧
    (∀ l, integer_series_to_laurent l = 0 → ∀ i, v i l = o i) ∧
    (∀ a b : paired_residue_indices (Fin g) 8, graded_coefficient_compatibility Z relation_index_1
      (fun b' : paired_residue_indices (Fin g) 8 =>
        if SubmodulePreorder 2 (integer_series_to_laurent b') (integer_series_to_laurent b) then z b' else 0) (2 * δ) (z a)) ∧
    (∀ a b : paired_residue_indices (Fin g) (16 * k), SubmodulePreorder (16 * k / 9) (integer_series_to_laurent a) 0 →
      SubmodulePreorder (16 * k / 9) (integer_series_to_laurent b) 0 →
      graded_coefficient_compatibility Z relation_index_1
        (fun b' : paired_residue_indices (Fin g) (16 * k) =>
          if SubmodulePreorder (16 * k / 3) (integer_series_to_laurent b') (integer_series_to_laurent b) then z b' else 0) (3 * δ)
            (z a)) ∧
    ∀ l, ∀ a ∈ c, ∀ i i', (SubmodulePreorder (4 * M * k) (integer_series_to_laurent l) ((4 * M) • integer_series_to_laurent a) →
      graded_coefficient_relation Z κ (2 * δ) (v i l) (v i' l)) ∧
      (SubmodulePreorder (16 * M / 3 * k) (integer_series_to_laurent l) ((16 * M / 3) • integer_series_to_laurent a) →
        graded_coefficient_relation Z κ (3 * δ) (v i l) (v i' l))

instance (Z : Finset (GradedCoefficientSystem f)) (κ : Fin n → GradedCoefficientSystem f) (δ : GradedCoefficientSystem f)
    (c : Finset (paired_residue_indices (Fin g) k))
    (v : Fin m → paired_residue_indices (Fin g) (16 * k * extension_degree_bound g k) → GradedCoefficientSystem f) (o : Fin m → GradedCoefficientSystem f)
    (F : Fin j → (Fin (polynomial_level_bound g (16 * k)) → Fin m) → GradedCoefficientSystem f) :
      Decidable (graded_configuration_bound k ζ y Z κ δ c v o F) := by
  unfold graded_configuration_bound
  iterate 6 refine @instDecidableAnd _ _ inferInstance ?_
  infer_instance

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def graded_coefficient_principle (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → GradedCoefficientSystem f) → Prop) : Prop :=
  ∃ s ∈ range B, ∃ f ∈ Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B,
    ∃ κ ∈ Fintype.piFinset fun _ => graded_coefficients_of_rationals f (SignedPairingIdentities.exists_affine_denominator B), finite_lattice_configuration T H B κ ∧ P κ

instance (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → GradedCoefficientSystem f) → Prop) [∀ s f κ,
    Decidable (@P s f κ)] :
    Decidable (graded_coefficient_principle T H B P) := by
  unfold graded_coefficient_principle
  infer_instance

def IsNormalizedClassScaling (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (polynomial_level_bound g (16 * k)) → Fin m) → Fin n → ℚ) : Prop :=
      graded_coefficient_principle T H B fun {_ f} κ =>
  ∃ ζ ∈ graded_coefficients_of_rationals f (SignedPairingIdentities.exists_affine_denominator B), ∃ y ∈ Fintype.piFinset fun _ =>
    graded_coefficients_of_rationals f (SignedPairingIdentities.exists_affine_denominator B), ∃ c,
    ∃ v ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => graded_coefficients_of_rationals f (SignedPairingIdentities.exists_affine_denominator B),
      graded_configuration_bound k ζ y (eq_zero_of_infinite_zeros_fwd_diff f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i,
        F a μ i • κ i

instance (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (polynomial_level_bound g (16 * k)) → Fin m) → Fin n → ℚ) :
      Decidable (IsNormalizedClassScaling T δ g k H B o F) := by
  unfold IsNormalizedClassScaling
  infer_instance

def explicit_form_of_coordinates {d m j : ℕ} (o : Fin m → Fin n → ℚ) (F : Fin j → (Fin d → Fin m) → Fin n → ℚ) :
    ExplicitConstantsForm_1 n :=
  (List.ofFn o, List.ofFn fun a => List.ofFn fun c =>
    (F a (finFunctionFinEquiv.symm c), List.ofFn fun i => (finFunctionFinEquiv.symm c i : ℕ)))

def bounded_forms (δ : Fin n → ℚ) (b k H B : ℕ) : Finset (ExplicitConstantsForm_1 n) :=
  (range (b + 1) ×ˢ range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
    {x ∈ (Fintype.piFinset fun _ : Fin p.2.1 =>
      SignedPairingIdentities.bounded_rational_vectors T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2.2 =>
      Fintype.piFinset fun _ : Fin (polynomial_level_bound p.1 (16 * k)) → Fin p.2.1 =>
        SignedPairingIdentities.bounded_rational_vectors T ((H + 1) ^ (3 * n)) |
        IsNormalizedClassScaling T δ p.1 k H B x.1 x.2}.image fun x => explicit_form_of_coordinates x.1 x.2

def rational_vector_bound (δ : Fin n → ℚ) (b : ℕ) : ℕ :=
  n.factorial * (n * (∑ i, ∑ j, ∑ k, (T i j k).natAbs) ^ 2) ^ n +
    (SignedPairingIdentities.monomial_mul_matrix T δ).det.num.natAbs + (b + n) + 3

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

end

namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

def rational_configuration_complexity (D R c : ℕ) : ℕ := c * D.factorial * (c * D * R ^ (2 * D) + 1) ^ D

def matrix_index_bound_3 (A : ℕ) : ℕ :=
  let N := (2 * A + 1) ^ (A + 1) * A
  let D := A ^ N
  let R := (N + 1) * (N * D ^ 2 + 1) ^ N * (A.factorial * (A + 1))
  D + (2 * R) ^ D + rational_configuration_complexity D R A.factorial

def int_matrix_family_bound {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H : ℕ) : ℕ :=
  matrix_index_bound_3 (H + n + (2 * (∑ i, ∑ j, ∑ k, (T i j k).natAbs + 1)) ^ n)

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open denominator_number_field_valuation_condition

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def explicit_constant_family (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (ExplicitConstantsForm_1 n) :=
  let S := field_complexity_bound (b + n) (rational_vector_bound T δ b) E
  let k := (field_degree_bound_1 (b + n) S).factorial
  let H := field_degree_bound_3 (b + n) (rational_vector_bound T δ b) S + 2 * extension_degree_bound b k ^ 2
  bounded_forms T δ b k H (int_matrix_family_bound T H)

def explicit_constant_candidates (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (ExplicitConstantsForm_1 n) :=
  explicit_constant_family T (recursive_integrality_bound e C (b + n)) δ b

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
