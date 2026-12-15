import P.ExplicitConstantCandidates_M38773
import P.DegreeBoundOfUniformization_M23438

namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open Finset ComplexArithmetic.K IntegralPolynomialModels_1 denominator_number_field_valuation_condition

section
variable {s n g k m m' : ℕ} {f : Fin (s + 1) → ℤ}

instance : DecidableEq (coordinate_index_type_1 g k) := inferInstance

instance : Fintype (coordinate_index_type_1 g k) := inferInstance

instance : DecidableEq (ExplicitConstantsForm_1 n) := inferInstance

def graded_pair_condition (q d : ℕ) (o : Fin m → GradedCoefficientSystem f) (v : Fin m → coordinate_index_type_1 g k → GradedCoefficientSystem f)
    (v' : Fin m' → coordinate_index_type_1 g k → GradedCoefficientSystem f) (S : Finset (coordinate_index_type_1 g k × coordinate_index_type_1 g k)) : Prop :=
  let exists_complementary_rank_minor := fun (x : S × Fin m' × Fin m') (u : Fin m' × (Fin d → Fin m)) => (∏ t, v (u.2 t) x.1.1.1) *
    ((if u.1 = x.2.1 then v' x.2.2 x.1.1.2 else 0) - if u.1 = x.2.2 then v' x.2.1 x.1.1.2 else 0)
  (∀ l, SubmodulePreorder q (AdjointGeneratingTriple.up l) 0 → ∃ l', (l, l') ∈ S) ∧
    ∃ i, matrix_complexity_1 (fun z : Option _ => z.elim (fun u => if u.1 = i then ∏ t, o (u.2 t) else 0) exists_complementary_rank_minor) ≠ matrix_complexity_1 exists_complementary_rank_minor

instance (q d : ℕ) (o : Fin m → GradedCoefficientSystem f) (v : Fin m → coordinate_index_type_1 g k → GradedCoefficientSystem f)
    (v' : Fin m' → coordinate_index_type_1 g k → GradedCoefficientSystem f) (S : Finset (coordinate_index_type_1 g k × coordinate_index_type_1 g k)) :
    Decidable (graded_pair_condition q d o v v' S) := @instDecidableAnd _ _ inferInstance inferInstance

def PrescribedLocalFactors (r : GradedCoefficientSystem f) (v : Fin m → coordinate_index_type_1 g k → GradedCoefficientSystem f) (l l' : coordinate_index_type_1 g k) : Prop :=
  ∀ i j, equivariant_period_action r (v i l) * v j l' = equivariant_period_action r (v j l) * v i l'

instance (r : GradedCoefficientSystem f) (v : Fin m → coordinate_index_type_1 g k → GradedCoefficientSystem f) (l l' : coordinate_index_type_1 g k) :
    Decidable (PrescribedLocalFactors r v l l') := by
  unfold PrescribedLocalFactors
  infer_instance

variable (f g k n) in
abbrev ValuedLinearData : Type := Σ m, ((Fin m → GradedCoefficientSystem f) × (Fin m → coordinate_index_type_1 g k → GradedCoefficientSystem f)) × ExplicitConstantsForm_1 n

instance : DecidableEq (ValuedLinearData n g k f) := @Sigma.instDecidableEqSigma _ _ _ fun _ => inferInstance

variable (Z : Finset (GradedCoefficientSystem f)) (κ : Fin n → GradedCoefficientSystem f) (q d : ℕ)

def specialization_criterion (x y : ValuedLinearData n g k f) : Prop := ∃ S : Finset (coordinate_index_type_1 g k × coordinate_index_type_1 g k),
  (∃ p ∈ S, AdjointGeneratingTriple.up p.1 = 0 ∧ AdjointGeneratingTriple.up p.2 = 0) ∧
    (∀ p ∈ S, ∃ p' ∈ S, SubmodulePreorder (16 * k * extension_degree_bound g k) (AdjointGeneratingTriple.up p'.1) (2 • AdjointGeneratingTriple.up p.1) ∧
      SubmodulePreorder (16 * k * extension_degree_bound g k) (AdjointGeneratingTriple.up p'.2) (2 • AdjointGeneratingTriple.up p.2)) ∧
    (∀ r ∈ Z, (∀ i, equivariant_period_action r (κ i) = κ i) →
      ∀ p ∈ S, ∃ p' ∈ S, PrescribedLocalFactors r x.2.1.2 p.1 p'.1 ∧ PrescribedLocalFactors r y.2.1.2 p.2 p'.2) ∧
    graded_pair_condition q d x.2.1.1 x.2.1.2 y.2.1.2 S ∧ graded_pair_condition q d y.2.1.1 y.2.1.2 x.2.1.2 (S.image Prod.swap)

instance (x y : ValuedLinearData n g k f) : Decidable (specialization_criterion Z κ q d x y) := @Fintype.decidableExistsFintype _ _
  (fun _ => @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)) _

def ExplicitConstantsForm_1.basis_coordinates_to_algebraic (x : ExplicitConstantsForm_1 n) : ℕ :=
  Encodable.encode (x.1.map List.ofFn, x.2.map (·.map (Prod.map List.ofFn id)))

def explicit_constant_set (L : Finset (ValuedLinearData n g k f)) : Finset (ExplicitConstantsForm_1 n) :=
  {x ∈ L | ∀ y ∈ L, specialization_criterion Z κ q d x y → x.2.2.basis_coordinates_to_algebraic ≤ y.2.2.basis_coordinates_to_algebraic}.image (·.2.2)

variable (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def graded_coefficient_bound (B : ℕ) (ζ : GradedCoefficientSystem f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (polynomial_level_bound g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m → coordinate_index_type_1 g k → GradedCoefficientSystem f) : Prop :=
  ∃ c : Finset _, (∀ a, SubmodulePreorder q (AdjointGeneratingTriple.up a) 0 → a ∈ c) ∧ ∃ y ∈ Fintype.piFinset fun _ => graded_coefficients_of_rationals f (bounded_rationals B),
    graded_coefficient_condition k ζ y (eq_zero_of_infinite_zeros_fwd_diff f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i, F a μ i • κ i

instance (B : ℕ) (ζ : GradedCoefficientSystem f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (polynomial_level_bound g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m → coordinate_index_type_1 g k → GradedCoefficientSystem f) :
    Decidable (graded_coefficient_bound κ q δ B ζ o F v) :=
  @Fintype.decidableExistsFintype _ _ (fun _ => @instDecidableAnd _ _ inferInstance inferInstance) _

variable (g k) in
def encode_role_coordinates (H B : ℕ) (ζ : GradedCoefficientSystem f) : Finset (ValuedLinearData n g k f) := (range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
  {x ∈ ((Fintype.piFinset fun _ : Fin p.1 => box T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2 =>
    Fintype.piFinset fun _ : Fin (polynomial_level_bound g (16 * k)) → Fin p.1 => box T ((H + 1) ^ (3 * n))) ×ˢ
      Fintype.piFinset fun _ : Fin p.1 => Fintype.piFinset fun _ : coordinate_index_type_1 g k => graded_coefficients_of_rationals f (bounded_rationals B) |
    graded_coefficient_bound κ q δ B ζ x.1.1 x.1.2 x.2}.image fun x => ⟨p.1, (fun a => ∑ i, x.1.1 a i • κ i, x.2), explicit_form_of_coordinates x.1.1 x.1.2⟩

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def explicit_form_families (g k q d H B : ℕ) : Finset (Finset (ExplicitConstantsForm_1 n)) := (range B).biUnion fun s =>
  (Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B).biUnion fun f =>
    {x ∈ (Fintype.piFinset fun _ : Fin n => graded_coefficients_of_rationals f (bounded_rationals B)) ×ˢ graded_coefficients_of_rationals f (bounded_rationals B) | finite_lattice_configuration T H B x.1 ∧
      x.2 ^ (2 * extension_degree_bound g k ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * extension_degree_bound g k ^ 2), x.2 ^ j ≠ 1}.image fun x =>
        explicit_constant_set (eq_zero_of_infinite_zeros_fwd_diff f B) x.1 q d (encode_role_coordinates g k x.1 q T δ H B x.2)

def flatten_form_family (S : Finset (Finset (ExplicitConstantsForm_1 n))) : Finset (ExplicitConstantsForm_1 n) :=
  {o ∈ S | ∀ o' ∈ S, ∑ x ∈ o, 2 ^ x.basis_coordinates_to_algebraic ≤ ∑ x ∈ o', 2 ^ x.basis_coordinates_to_algebraic}.biUnion id

def integrality_bound_1 (b n S k : ℕ) : ℕ :=
  let B := denominator_number_field_valuation_condition.uniformization_size_bound b n S (field_count_bound b k)
  let D := finite_height_bound b n k B + n * B * (2 * field_count_bound b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def bounded_explicit_forms (E b : ℕ) : Finset (ExplicitConstantsForm_1 n) :=
  let S := field_complexity_bound (b + n) (rational_vector_bound T δ b) E
  let q := (field_degree_bound_1 (b + n) S).factorial
  let d := 4 ^ computable_parameter_bound_1 (b + n) S (q * q)
  (range (b + 1)).biUnion fun g =>
    let k := q * q * (number_field_degree_bound_2 g q d).factorial
    let H := integrality_bound_1 (b + n) (rational_vector_bound T δ b) S k + 2 * extension_degree_bound g k ^ 2
    flatten_form_family (explicit_form_families T δ g k q d H (int_matrix_family_bound T H))

def bounded_integral_forms (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : Finset (ExplicitConstantsForm_1 n) :=
  bounded_explicit_forms T δ (recursive_integrality_bound e C (b + n)) b

open Eff_100

def eq_of_isomorphic_compatible_presentations : Prop := ∀ e C, NumberFieldPolynomials_2.degree_coefficient_bounds e C → ∀ (K : Equ_100) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (basis_coordinates_to_algebraic β δ) →
      (∀ x ∈ bounded_integral_forms T δ e C b, ∃ A : Abe_100 K, ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A ∧ CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A) ∧
        (∀ A : Abe_100 K, ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A → ∃ x ∈ bounded_integral_forms T δ e C b, CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A) ∧
          ∀ x ∈ bounded_integral_forms T δ e C b, ∀ y ∈ bounded_integral_forms T δ e C b, ∀ A B : Abe_100 K,
            CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A → CompatiblePolynomialPresentation (y.relative_differential_annulus_bound β) B → Isomorphic_1 A B → x = y

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
