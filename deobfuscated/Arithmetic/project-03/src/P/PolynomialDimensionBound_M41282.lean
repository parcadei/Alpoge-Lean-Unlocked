import P.Core_M83141
import P.ProjectiveTorusEmbedding_M12102
import P.ExistsComplementaryRankMinor_M34914

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix w_arith.AbelianHeights_1 MvPolynomial

def bombieri_lang_height_condition (g M : ℕ) : Prop := ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
    embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      Ideal.map (map i) (period_relation_ideal L i τ M) = period_relation_ideal ℂ (RingHom.id ℂ) τ M ∧
      ∀ s : L →+* ℂ, ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
        (ε : Der_100 g M → ℂ) (κ : ℂ), Siegel_1 τ' ∧ (∀ c, ‖ε c‖ = 1) ∧
          period_relation_ideal L i τ M = twisted_theta_relation_ideal L s τ' M σ ε ∧
          (fun c => ε c * theta_value_at_level M τ' (σ c)) = κ • (s ∘ y)

def polynomial_dimension_bound (g : ℕ) : ℕ := matrix_dimension_bound_1 g * differential_dimension_bound g

def dimension_bound_polynomial_height_condition : Prop := ∀ g M : ℕ, ∀ hM : 0 < M, polynomial_dimension_bound g ∣ M → bombieri_lang_height_condition g M ∧ uniform_degree_condition_1 g M hM

variable {g : ℕ}

noncomputable def theta_lattice_term (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ℂ := ex (complex_of_rooted_direction_system (torsion_card_le_degree_pow M l).1 ⬝ᵥ complex_of_rooted_direction_system (torsion_card_le_degree_pow M l).2) * theta_summand_1 true Ω z (torsion_card_le_degree_pow M l) (.inl (.inl true))

noncomputable def twisted_theta_family (M n : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : Der_100 g M) : ℂ :=
  theta_lattice_term M Ω z (fun j => (c.1 j : ℕ), fun j => (n * c.2 j : ℕ))

end NumberFieldEmbeddings_1
