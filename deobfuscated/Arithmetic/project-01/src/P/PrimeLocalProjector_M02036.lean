module
public import P.IndependentTriple_M45195
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.SemilinearNormComparison
open Dual IsLocalRing
open scoped NNReal

variable {Φ : Type} [Field Φ]

def prime_local_projector (w : Valuation Φ ℝ≥0) (x : Φ) : ResidueField w.valuationSubring :=
  if h : w x ≤ 1 then residue w.valuationSubring ⟨x, (Valuation.mem_valuationSubring_iff w x).2 h⟩ else 0

def residue_subfield (w : Valuation Φ ℝ≥0) (S : Set Φ) : Subfield (ResidueField w.valuationSubring) :=
  Subfield.closure (prime_local_projector w '' {x ∈ S | w x ≤ 1})

def transcendence_basis_condition : Prop := ∀ (κ Λ : Type) [Field κ] [Field Λ] [IsAlgClosed Λ] (κ' : Subfield κ) (t : κ)
  (θ : κ →+* Λ) (s : Λ), Transcendental κ' t → Transcendental θ.fieldRange s →
    ∃ ι : κ →+* Λ, (∀ x ∈ κ', ι x = θ x) ∧ ι t = s

def valuation_norm_condition_4 : Prop := ∀ (E Φ : Type) [Field E] [Field Φ] (b : E →+* Φ) (w : Valuation Φ ℝ≥0) (g : ℕ)
  (t : Fin g → Φ), (∀ j, w (t j) ≤ 1) → ((letI := b.toAlgebra; IntegralValuationPresentation (w.comap b) w t) ↔
    AlgebraicIndependent (residue_subfield w (Set.range b)) (prime_local_projector w ∘ t))

def has_valued_transcendence_basis : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra base_field F] [Algebra base_field Φ]
  (c : F →ₐ[base_field] Φ) (s : AbsoluteValueExtensionPoint) (w : Valuation Φ ℝ≥0) (g : ℕ) (T : Fin g → F), IntegralValuationFrame s (map_of_equiv_add_smul w c) T →
    ∀ f, w (c f) ≤ 1 → IsAlgebraic (Subfield.closure (Set.range (prime_local_projector w ∘ c ∘ T))) (prime_local_projector w (c f))

def valuation_comparison_condition_4 : Prop := is_valuation_extension → local_section_derivative_bound → ∀ (Φ : Type) [Field Φ] [Algebra base_field Φ] (s : AbsoluteValueExtensionPoint)
  (w : Valuation Φ ℝ≥0), valuation_compatible s w → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra base_field Ω) (_ : IsAlgClosed Ω)
    (w₀ : Valuation Ω ℝ≥0) (l : Φ →ₐ[base_field] Ω) (S : Ω), valuation_compatible s w₀ ∧ map_of_equiv_add_smul w₀ l = w ∧
      IsAlgClosed (ResidueField w₀.valuationSubring) ∧ valued_embedding_condition l w₀ ![S]

def valuation_radius_condition : Prop := ∀ (κ : Type) [Field κ] (K : Subfield κ) (g : ℕ) (T U : Fin g → κ),
  AlgebraicIndependent K T → ¬AlgebraicIndependent K U → ∃ (κ' : Subfield κ) (i : Fin g), K ≤ κ' ∧
    Set.range U ⊆ κ' ∧ (∀ x, IsAlgebraic κ' x → x ∈ κ') ∧ Transcendental κ' (T i)

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.SemilinearNormComparison
