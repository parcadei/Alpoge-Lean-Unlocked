import P.Bounded_M07340
import P.CoordinateDerivativeOfSimpleRoot_M83567
import P.Eval2PderivSumSmulMap_M17821
import P.ThetaValueCompatibility_M72561

namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open Finset Matrix ComplexArithmetic.K IntegralPolynomialModels_1 denominator_number_field_valuation_condition

abbrev ExplicitConstantsForm_1 (n : ℕ) : Type := List (Fin n → ℚ) × List (List ((Fin n → ℚ) × List ℕ))

section
variable {s n g m j : ℕ} {f : Fin (s + 1) → ℤ} (k : ℕ) (ζ : GradedCoefficientSystem f) (y : FiniteRelationWitnesses (Fin g) (extension_degree_bound g k) → GradedCoefficientSystem f)

def graded_system_of_relations {r t : ℕ} (l : FiniteRelationWitnesses (Fin g) t) (b : FiniteRelationWitnesses (Fin g) r) : GradedCoefficientSystem f :=
  eval2_pderiv_sum_smul_map ζ y (AdjointGeneratingTriple.up l) ((extension_degree_bound g k / r) • AdjointGeneratingTriple.up b)

def graded_coefficient_condition (Z : Finset (GradedCoefficientSystem f)) (κ : Fin n → GradedCoefficientSystem f) (δ : GradedCoefficientSystem f) (c : Finset (FiniteRelationWitnesses (Fin g) k))
    (v : Fin m → FiniteRelationWitnesses (Fin g) (16 * k * extension_degree_bound g k) → GradedCoefficientSystem f) (o : Fin m → GradedCoefficientSystem f)
    (F : Fin j → (Fin (polynomial_level_bound g (16 * k)) → Fin m) → GradedCoefficientSystem f) : Prop :=
  let M := extension_degree_bound g k
  let t := fun (b : FiniteRelationWitnesses (Fin g) (16 * k)) (l : FiniteRelationWitnesses (Fin g) (16 * k * M)) =>
    if ∀ a ∈ c, (k : ℤ) ∣ (AdjointGeneratingTriple.up b).1 ⬝ᵥ (AdjointGeneratingTriple.up a).2 - (AdjointGeneratingTriple.up b).2 ⬝ᵥ (AdjointGeneratingTriple.up a).1 then graded_system_of_relations k ζ y l b else 0
  let z := fun {r : ℕ} (b : FiniteRelationWitnesses (Fin g) r) => graded_system_of_relations k ζ y (0 : FiniteRelationWitnesses (Fin g) 1) b
  ((∃ a ∈ c, AdjointGeneratingTriple.up a = 0) ∧ finite_matrix_family_condition_2 ζ y) ∧ (matrix_complexity_1 (Sum.elim v t) = matrix_complexity_1 v ∧ matrix_complexity_1 v = matrix_complexity_1 t) ∧
    ((∀ i l, ∑ μ, F i μ * ∏ a, v (μ a) l = 0) ∧ matrix_complexity_1 F +
      matrix_complexity_1 (fun l (μ : Fin (polynomial_level_bound g (16 * k)) → Fin m) => ∏ a, v (μ a) l) = m ^ polynomial_level_bound g (16 * k)) ∧
    (∀ l, AdjointGeneratingTriple.up l = 0 → ∀ i, v i l = o i) ∧
    (∀ a b : FiniteRelationWitnesses (Fin g) 8, graded_coefficient_compatibility Z relation_index_1
      (fun b' : FiniteRelationWitnesses (Fin g) 8 => if SubmodulePreorder 2 (AdjointGeneratingTriple.up b') (AdjointGeneratingTriple.up b) then z b' else 0) (2 * δ) (z a)) ∧
    (∀ a b : FiniteRelationWitnesses (Fin g) (16 * k), SubmodulePreorder (16 * k / 9) (AdjointGeneratingTriple.up a) 0 → SubmodulePreorder (16 * k / 9) (AdjointGeneratingTriple.up b) 0 →
      graded_coefficient_compatibility Z relation_index_1
        (fun b' : FiniteRelationWitnesses (Fin g) (16 * k) => if SubmodulePreorder (16 * k / 3) (AdjointGeneratingTriple.up b') (AdjointGeneratingTriple.up b) then z b' else 0) (3 * δ) (z a)) ∧
    ∀ l, ∀ a ∈ c, ∀ i i', (SubmodulePreorder (4 * M * k) (AdjointGeneratingTriple.up l) ((4 * M) • AdjointGeneratingTriple.up a) → graded_coefficient_relation Z κ (2 * δ) (v i l) (v i' l)) ∧
      (SubmodulePreorder (16 * M / 3 * k) (AdjointGeneratingTriple.up l) ((16 * M / 3) • AdjointGeneratingTriple.up a) → graded_coefficient_relation Z κ (3 * δ) (v i l) (v i' l))

instance (Z : Finset (GradedCoefficientSystem f)) (κ : Fin n → GradedCoefficientSystem f) (δ : GradedCoefficientSystem f) (c : Finset (FiniteRelationWitnesses (Fin g) k))
    (v : Fin m → FiniteRelationWitnesses (Fin g) (16 * k * extension_degree_bound g k) → GradedCoefficientSystem f) (o : Fin m → GradedCoefficientSystem f)
    (F : Fin j → (Fin (polynomial_level_bound g (16 * k)) → Fin m) → GradedCoefficientSystem f) : Decidable (graded_coefficient_condition k ζ y Z κ δ c v o F) := by
  unfold graded_coefficient_condition
  iterate 6 refine @instDecidableAnd _ _ inferInstance ?_
  infer_instance

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def graded_coefficient_principle (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → GradedCoefficientSystem f) → Prop) : Prop :=
  ∃ s ∈ range B, ∃ f ∈ Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B,
    ∃ κ ∈ Fintype.piFinset fun _ => graded_coefficients_of_rationals f (bounded_rationals B), finite_lattice_configuration T H B κ ∧ P κ

instance (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → GradedCoefficientSystem f) → Prop) [∀ s f κ, Decidable (@P s f κ)] :
    Decidable (graded_coefficient_principle T H B P) := by
  unfold graded_coefficient_principle
  infer_instance

def IsNormalizedClassScaling (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (polynomial_level_bound g (16 * k)) → Fin m) → Fin n → ℚ) : Prop := graded_coefficient_principle T H B fun {_ f} κ =>
  ∃ ζ ∈ graded_coefficients_of_rationals f (bounded_rationals B), ∃ y ∈ Fintype.piFinset fun _ => graded_coefficients_of_rationals f (bounded_rationals B), ∃ c,
    ∃ v ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => graded_coefficients_of_rationals f (bounded_rationals B),
      graded_coefficient_condition k ζ y (eq_zero_of_infinite_zeros_fwd_diff f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i, F a μ i • κ i

instance (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (polynomial_level_bound g (16 * k)) → Fin m) → Fin n → ℚ) : Decidable (IsNormalizedClassScaling T δ g k H B o F) := by
  unfold IsNormalizedClassScaling
  infer_instance

def explicit_form_of_coordinates {d m j : ℕ} (o : Fin m → Fin n → ℚ) (F : Fin j → (Fin d → Fin m) → Fin n → ℚ) : ExplicitConstantsForm_1 n :=
  (List.ofFn o, List.ofFn fun a => List.ofFn fun c =>
    (F a (finFunctionFinEquiv.symm c), List.ofFn fun i => (finFunctionFinEquiv.symm c i : ℕ)))

def bounded_forms (δ : Fin n → ℚ) (b k H B : ℕ) : Finset (ExplicitConstantsForm_1 n) :=
  (range (b + 1) ×ˢ range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
    {x ∈ (Fintype.piFinset fun _ : Fin p.2.1 => box T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2.2 =>
      Fintype.piFinset fun _ : Fin (polynomial_level_bound p.1 (16 * k)) → Fin p.2.1 => box T ((H + 1) ^ (3 * n)) |
        IsNormalizedClassScaling T δ p.1 k H B x.1 x.2}.image fun x => explicit_form_of_coordinates x.1 x.2

def exists_computable_counterexample_bound (δ : Fin n → ℚ) (b k H : ℕ) : Part (Finset (ExplicitConstantsForm_1 n)) :=
  (Nat.rfind fun B => Part.some (decide (graded_coefficient_principle T H B fun _ => True))).map (bounded_forms T δ b k H)

def rational_vector_bound (δ : Fin n → ℚ) (b : ℕ) : ℕ :=
  n.factorial * (n * (∑ i, ∑ j, ∑ k, (T i j k).natAbs) ^ 2) ^ n + (exists_invertible_matrix_of_embeddings T δ).det.num.natAbs + (b + n) + 3

def enumerate_explicit_constants (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (ExplicitConstantsForm_1 n)) :=
  let S := field_complexity_bound (b + n) (rational_vector_bound T δ b) E
  let k := (field_degree_bound_1 (b + n) S).factorial
  exists_computable_counterexample_bound T δ b k (field_degree_bound_3 (b + n) (rational_vector_bound T δ b) S + 2 * extension_degree_bound b k ^ 2)

def compute_explicit_constants (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (ExplicitConstantsForm_1 n)) :=
  enumerate_explicit_constants T (recursive_integrality_bound e C (b + n)) δ b

open Eff_100

noncomputable def basis_coordinates_to_algebraic {K : Equ_100} (β : Module.Basis (Fin n) ℚ K) (v : Fin n → ℚ) : Alg_100 := (∑ i, v i • β i : K)

noncomputable def ExplicitConstantsForm_1.relative_differential_annulus_bound {K : Equ_100} (β : Module.Basis (Fin n) ℚ K) (x : ExplicitConstantsForm_1 n) : intermediate_field_type :=
  (x.1.map (basis_coordinates_to_algebraic β), x.2.map (·.map (Prod.map (basis_coordinates_to_algebraic β) id)))

def integrality_condition_6 : Prop := ∀ e C, NumberFieldPolynomials_2.degree_coefficient_bounds e C → ∀ (K : Equ_100) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (basis_coordinates_to_algebraic β δ) → ∃ out ∈ compute_explicit_constants T e C δ b,
      (∀ x ∈ out, ∃ A : Abe_100 K, ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A ∧ CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A) ∧
        ∀ A : Abe_100 K, ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A → ∃ x ∈ out, CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
