import P.SystemLabelCondition_M05691
import P.DistLeOfRareResidueError_M44587

namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open Finset Matrix ComplexArithmetic.K ArithmeticAnalysis

variable {R : Type} [CommRing R] [DecidableEq R] {g : ℕ}

def matrix_complexity_1 {α β : Type} [Fintype α] [Fintype β] (A : α → β → R) : ℕ := (range (Fintype.card β + 1)).sup fun r =>
  if ∃ (i : Fin r → α) (j : Fin r → β), (of fun a b => A (i a) (j b)).det ≠ 0 then r else 0

def SubmodulePreorder (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Prop := ∀ i, (q : ℤ) ∣ x.1 i - y.1 i ∧ (q : ℤ) ∣ x.2 i - y.2 i

instance (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Decidable (SubmodulePreorder q x y) := by
  unfold SubmodulePreorder
  infer_instance

variable {M : ℕ} (ζ : R) (y : FiniteRelationWitnesses (Fin g) M → R)

def eval2_pderiv_sum_smul_map (l u : (Fin g → ℤ) × (Fin g → ℤ)) : R := ∑ r with SubmodulePreorder M (l + u) (AdjointGeneratingTriple.up r),
  let q := fun i => (l + u).1 i / M
  let q' := fun i => (l + u).2 i / M
  ζ ^ ((u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q ⬝ᵥ q') + M * ((AdjointGeneratingTriple.up r).1 ⬝ᵥ q' - (AdjointGeneratingTriple.up r).2 ⬝ᵥ q)) % (2 * M ^ 2)).toNat * y r

def augmented_coordinate_array {D t : ℕ} (d : Fin g → Fin g → Fin (t + 1)) (μ : Fin D → FiniteRelationWitnesses (Fin g) M) : R :=
  ∑ v ∈ Fintype.piFinset fun _ : Fin D => Fintype.piFinset fun _ : Fin g => Icc (-t : ℤ) t with
    (∀ j i, (M : ℤ) ∣ v j i - (AdjointGeneratingTriple.up (μ j)).1 i) ∧ ∀ i i', ∑ j, (v j i + v j i').natAbs ^ 2 = (d i i').1,
      ζ ^ (2 * ((∑ j, v j ⬝ᵥ (AdjointGeneratingTriple.up (μ j)).2) % M ^ 2).toNat)

def finite_matrix_family_condition_2 : Prop :=
  let D := polynomial_size_majorant (polynomial_size_bound_of_two_parameters g M)
  let exists_complementary_rank_minor := augmented_coordinate_array (g := g) (M := M) (D := D) (t := polynomial_size_bound_of_two_parameters g M ^ 3 * D) ζ
  (ζ ^ (2 * M ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * M ^ 2), ζ ^ j ≠ 1) ∧
    (∀ a : FiniteRelationWitnesses (Fin g) 4, ∃ b, SubmodulePreorder (M / 2) (AdjointGeneratingTriple.up b) ((M / 4) • AdjointGeneratingTriple.up a) ∧ y b ≠ 0) ∧
      matrix_complexity_1 (fun o : Option _ => o.elim (fun μ => ∏ j, ζ ^ (∑ i, ((μ j).1 i : ℕ) * (μ j).2 i) * y (μ j)) exists_complementary_rank_minor) =
        matrix_complexity_1 exists_complementary_rank_minor

instance : Decidable (finite_matrix_family_condition_2 ζ y) := by
  unfold finite_matrix_family_condition_2
  infer_instance

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
