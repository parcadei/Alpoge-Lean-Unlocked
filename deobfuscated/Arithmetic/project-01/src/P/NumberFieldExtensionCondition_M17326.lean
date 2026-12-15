import P.EtaleSolution_M34931

set_option autoImplicit false

noncomputable section
namespace AlgebraicCoordinates_1
open IntermediateField ValuedFieldExtensions_6 E291425

def number_field_extension_condition_16 : Prop := ∀ (Ω B : Type) [Field Ω] [Algebra base_field Ω] [Fintype B] (n : ℕ) (D : Fin n → Derivation base_field Ω Ω)
  (y : Fin n → Ω) (u : B → Fin n → Ω), (∀ a b, D a (y b) = if a = b then 1 else 0) → (∀ β, eval_coordinate_pair D (u β) ≠ 0) →
  (∀ β i, IsAlgebraic (adjoin base_field (Set.range y)) (u β i)) → ∀ ε : ℝ, 0 < ε →
    (∀ β, eval_coordinate_pair D (u β) ∈ Subfield.closure (Set.range (augmented_coordinates_3 y u))) ∧
    ∃ G : Finset Ω, (∀ g ∈ G, g ∈ Subfield.closure (Set.range (augmented_coordinates_3 y u))) ∧ ∃ C : ℕ, ∀ (F : Type) [Field F]
      [NumberField F] (z : w_arith.V.FieldValuedPoint Ω F), (∀ g ∈ G, g ∈ z.A) → ∀ a b,
        pointwise_sum_mem (fun w => Real.log (isi_100 w)) (fun β => z.val (eval_coordinate_pair D (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * Height.logHeight (fun o => z.val (augmented_coordinates_3 y u o)) +
            C * (Module.finrank ℚ F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr F : ℝ)|)

end AlgebraicCoordinates_1
