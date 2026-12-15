module
public import P.DerivationRankConditions_M93282

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix MvPolynomial

variable {g : ℕ}

def siegel_action_denominator (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def siegel_action (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) *
    (siegel_action_denominator γ τ)⁻¹

def matrix_congruence_condition_2 {ι : Type} [DecidableEq ι] (n : ℕ) (γ : Matrix ι ι ℤ) : Prop :=
  ∀ i j, (n : ℤ) ∣ (γ - 1) i j

def period_matrix_relation_2 (M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ theta_value_at_level M τ' = κ • theta_value_at_level M τ

def matrix_congruence_condition_1 (M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  γ ∈ symplecticGroup (Fin g) ℤ ∧ ∀ σ, Siegel_1 σ → period_matrix_relation_2 M σ (siegel_action γ σ)

variable (g) in
def siegel_evaluation_hom (M : ℕ) :
    MvPolynomial (Der_100 g M) ℂ →ₐ[ℂ]
      (ℂ × {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} → ℂ) :=
  aeval fun c p => p.1 * theta_value_at_level M p.2.1 c

variable (g) in
def box_bound_ideal (M : ℕ) : Ideal (MvPolynomial (Der_100 g M) ℂ) :=
  RingHom.ker (siegel_evaluation_hom g M)

variable (g) in
abbrev level_space (M : ℕ) := MvPolynomial (Der_100 g M) ℂ ⧸ box_bound_ideal g M

def rank_index_of_pair (M : ℕ) [NeZero M] (u : (Fin g → Fin 4) × (Fin g → Fin 4)) :
    Der_100 g M :=
  (fun j => Fin.ofNat M (M / 4 * (u.1 j : ℕ)), fun j => Fin.ofNat M (M / 4 * (u.2 j : ℕ)))

def characteristic_lift_condition
    (s : (Fin g → Fin 2) × (Fin g → Fin 2) → (Fin g → Fin 4) × (Fin g → Fin 4)) : Prop :=
  ∀ v j, ((s v).1 j : ℕ) % 2 = v.1 j ∧ ((s v).2 j : ℕ) % 2 = v.2 j

def characteristic_lift_polynomial (M : ℕ) [NeZero M]
    (s : (Fin g → Fin 2) × (Fin g → Fin 2) → (Fin g → Fin 4) × (Fin g → Fin 4)) :
    MvPolynomial (Der_100 g M) ℂ :=
  ∏ v, X (rank_index_of_pair M (s v))

end w_arith.AbelianHeights_1

