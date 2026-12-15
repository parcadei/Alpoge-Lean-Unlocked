module

public import P.AlgebraicIndependentOfAdjoinEqTop_M74047

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
noncomputable section

class Val where
  a : ℕ
  WeightedColumnData : Type
  [fin : Fintype WeightedColumnData]
  var : WeightedColumnData → ℕ
  φ : WeightedColumnData → (Fin a → F) → SignType × ℤ
attribute [instance] Val.fin

@[reducible] def Val.aeval_zero_of_universal_vanishing : Val := ⟨0, Empty, nofun, nofun⟩
def Val.AffineRelationSystem (V : Val) (D lo hi : ℕ) : Prop := ∀ t : V.WeightedColumnData, lo ≤ V.var t ∧ V.var t < hi ∧ ∀ v, |(V.φ t v).2| ≤ D
def Val.BaseChangeCompatibility (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∃ (t : V.WeightedColumnData) (e : κ ↪ Fin V.a), V.var t = i ∧ ∀ v, V.φ t v = ψ fun k => v (e k)
def Val.Le (V V' : Val) : Prop := ∀ t : V.WeightedColumnData, V'.BaseChangeCompatibility (V.var t) (V.φ t)

section
variable [V : Val]
abbrev ConjugateIntegralOrder := Fin 3 ⊕ Fin V.a
abbrev padic_presentation_condition := ((Fin 3 → F) → SignType) ⊕ V.WeightedColumnData × (F → F) × (Fin V.a → F → F)
def padic_presentation_condition.ev (f : padic_presentation_condition) (v : ConjugateIntegralOrder → F) : DifferentialHeightData :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (V.φ c.1 fun k => c.2.2 k (v (.inr k))) else 1

def joint_weight_filtration {ι : Type} (s : ℕ) (Φ : (ι → F) → DifferentialHeightData) : Prop :=
  ∃ (A PeriodGrowthBounds : Type) (_ : Fintype A) (_ : Fintype PeriodGrowthBounds) (arg : PeriodGrowthBounds → ConjugateIntegralOrder → ι ⊕ A) (rel : PeriodGrowthBounds → padic_presentation_condition),
    card A ≤ s ∧ card PeriodGrowthBounds ≤ s ∧ ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)

def has_prescribed_valuation_exponents {T : ℕ} {ι : Type} (s : ℕ) (Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData) : Prop :=
  ∃ (A PeriodGrowthBounds : Type) (_ : Fintype A) (_ : Fintype PeriodGrowthBounds) (arg : PeriodGrowthBounds → ConjugateIntegralOrder → modular_matrix_space T × (ι ⊕ A)) (rel : PeriodGrowthBounds → padic_presentation_condition),
    card A ≤ s ∧ card PeriodGrowthBounds ≤ s ∧ ∀ x, Θ x = ∑ u : modular_matrix_space T → A → F, ∏ g, ∏ c, (rel c).ev fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2

def differential_height_family_condition {T : ℕ} {ι I : Type} (s α : ℕ) (Φ : I → (modular_matrix_space T → ι → F) → DifferentialHeightData) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (Θ : (modular_matrix_space T → D ⊕ ι → F) → DifferentialHeightData) (d : I → modular_matrix_space T → D → F), card D ≤ α ∧ has_prescribed_valuation_exponents s Θ ∧
    ∀ i x, Θ (fun g => Sum.elim (d i g) (x g)) = Φ i x
abbrev differential_height_functional_condition {T : ℕ} {ι : Type} (s α : ℕ) (Φ : (modular_matrix_space T → ι → F) → DifferentialHeightData) : Prop := differential_height_family_condition s α fun _ : Unit => Φ

abbrev BoundedLatticePairs (l : ℕ) := modular_matrix_space l → F
def auxiliary_coefficient_polynomial {ι : Type} {l : ℕ} (s : ℕ) (f : (ι → BoundedLatticePairs l) → DifferentialHeightData) : Prop :=
  joint_weight_filtration s fun x : ι × modular_matrix_space l → F => f fun i p => x (i, p)
end

abbrev differential_data_joint_weight_filtration {ι : Type} (s : ℕ) (Φ : (ι → F) → DifferentialHeightData) : Prop := @joint_weight_filtration Val.aeval_zero_of_universal_vanishing ι s Φ
def Mie_100 {ι κ : Type} (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  differential_data_joint_weight_filtration s fun x : ι ⊕ κ → F => algebraic_independent_of_adjoin_eq_top ((fun k => x (.inr k)) = g fun i => x (.inl i))

end
end Ari_102.PolynomialEliminationData
