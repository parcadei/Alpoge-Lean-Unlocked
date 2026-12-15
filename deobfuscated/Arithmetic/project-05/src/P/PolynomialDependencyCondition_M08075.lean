module
public import P.HomogeneousBinaryMap_M53531

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open MvPolynomial

def polynomial_atlas_condition_11 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousBinaryMap F δ) (a : F) (x : Fin 2 → F), f.lift (a • x) = a ^ δ • f.lift x

def polynomial_specialization_condition_5 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousBinaryMap F δ) (x : Fin 2 → F), x ≠ 0 → f.lift x ≠ 0

def polynomial_dependency_condition : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousBinaryMap F δ) (a : F) (x : Fin 2 → F), a ≠ 0 →
    (f.projective_iterates_proportional (a • x) ↔ f.projective_iterates_proportional x)

def polynomial_relation_condition_12 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousBinaryMap F δ) (x : Fin 2 → F), f.projective_iterates_proportional x → f.projective_iterates_proportional (f.lift x)

def coefficient_polynomial_condition : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousBinaryMap F δ) (S : Set F) (B : ℕ),
    {t : F | f.projective_iterates_proportional ![t, 1]} ⊆ S → S.encard ≤ B → f.binary_map_bound_condition (B + 1)

end w_arith.uniform_boundedness_of_preperiodic_points
