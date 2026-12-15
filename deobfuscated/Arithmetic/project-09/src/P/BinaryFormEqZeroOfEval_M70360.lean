module
public import P.HomogeneousBinaryMap_M53531
public import P.PolynomialDependencyCondition_M08075

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def binary_form_eq_zero_of_eval : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (D : MvPolynomial (Fin 2) F), D.IsHomogeneous n → ∀ x : Fin (n + 1) → Fin 2 → F,
    pair_family_condition x → (∀ k, eval (x k) D = 0) → D = 0

def binary_map_forms_rel_prime : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousBinaryMap F δ), IsRelPrime (f.form 0) (f.form 1)

def dedekind_height_condition_26 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousBinaryMap F δ) (P₀ P₁ : MvPolynomial (Fin 2) F), P₀.IsHomogeneous δ →
    P₁.IsHomogeneous δ → P₀ * f.form 1 = P₁ * f.form 0 → ∃ a : F, P₀ = C a * f.form 0 ∧ P₁ = C a * f.form 1

def dedekind_field_condition_108 : Prop := binary_map_forms_rel_prime → dedekind_height_condition_26

def exists_subfield_scaling_of_kernel_generator : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (m n : ℕ) (A : Matrix (Fin m) (Fin n) E) (v : Fin n → F), v ≠ 0 →
    (A.map (E.subtype : E →+* F)).mulVec v = 0 → (∀ w, (A.map (E.subtype : E →+* F)).mulVec w = 0 → ∃ a : F, w = a • v) →
      ∃ c : F, c ≠ 0 ∧ ∀ i, c * v i ∈ E

def dedekind_specialization_condition : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (δ : ℕ) (f : HomogeneousBinaryMap F δ), (∀ t : F, f.projective_iterates_proportional ![t, 1] → t ∈ E) →
    ¬ f.binary_map_bound_condition (2 * δ + 2) → ∃ c : F, c ≠ 0 ∧ ∀ e m, c * (f.form e).coeff m ∈ E

def dedekind_specialization_of_binary_form_vanishing : Prop :=
  polynomial_specialization_condition_5 → polynomial_relation_condition_12 → binary_form_eq_zero_of_eval → dedekind_height_condition_26 → exists_subfield_scaling_of_kernel_generator → dedekind_specialization_condition

end w_arith.uniform_boundedness_of_preperiodic_points
