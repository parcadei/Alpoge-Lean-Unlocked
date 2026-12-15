module
public import P.ExistsValuationAdaptedCoordinates_M25699
public import P.Bounded_M62184

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.four_term_bounds MvPolynomial

def specialise_1 {γ ι : Type} (c : γ → ℤ) : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial (Empty ⊕ ι) ℤ :=
  eval₂Hom C (Sum.elim (fun g => C (c g)) fun i => X (.inr i))
structure Specialises_1 {γ Φ B : Type} {s : ℕ} (𝓖 : ProjectiveImageCriterion γ s Φ B) (c : γ → ℤ) (𝓜 : ProjectiveImageCriterion Empty s Φ B) : Prop where
  tree : 𝓖.inv = 𝓜.inv ∧ 𝓖.fr = 𝓜.fr ∧ 𝓖.root = 𝓜.root ∧ 𝓖.par = 𝓜.par ∧ 𝓖.pos = 𝓜.pos ∧ 𝓖.u = 𝓜.u ∧ 𝓖.u' = 𝓜.u' ∧ 𝓖.normalized_coordinate_ratio = 𝓜.normalized_coordinate_ratio
  poly : specialise_1 c 𝓖.dl = 𝓜.dl ∧ 𝓖.W.map (specialise_1 c) = 𝓜.W ∧ (∀ f, (𝓖.el f).map (specialise_1 c) = 𝓜.el f ∧
    (𝓖.mp f).map (specialise_1 c) = 𝓜.mp f) ∧ ∀ β, specialise_1 c (𝓖.P β) = 𝓜.P β
def projective_specialization_trace_and_eval : Prop := ∀ {γ Φ B : Type} {s : ℕ} (𝓖 : ProjectiveImageCriterion γ s Φ B) (c : γ → ℤ) (𝓜 : ProjectiveImageCriterion Empty s Φ B), Specialises_1 𝓖 c 𝓜 →
  (𝓜.PolynomialTraceRealization Empty.elim → 𝓖.PolynomialTraceRealization c) ∧ (∀ (S : Type) [CommRing S] (t : Fin s → S), normalized_residue_map c t 𝓖.dl = normalized_residue_map Empty.elim t 𝓜.dl ∧
    𝓖.W.map (normalized_residue_map c t) = 𝓜.W.map (normalized_residue_map Empty.elim t) ∧ ∀ f, (𝓖.mp f).map (normalized_residue_map c t) = (𝓜.mp f).map (normalized_residue_map Empty.elim t)) ∧
  ∀ (L : Type) [Field L] [NumberField L] (t : Fin s → ℚ) (ϑ : L), 𝓖.val c t ϑ = 𝓜.val Empty.elim t ϑ
abbrev polynomial_family_space (Φ B : Type) (s b : ℕ) := ((Bool ⊕ Φ × Bool) × Fin (b + 1) × (Fin s → Fin (b + 1))) ⊕ B × (Option (Fin s) → Fin (b + 1))
def number_field_multivariate_condition_4 : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s b : ℕ), ∃ 𝒢 : Set (ProjectiveImageCriterion (polynomial_family_space Φ B s b) s Φ B), 𝒢.Finite ∧
  (∀ 𝓖 ∈ 𝒢, projective_coset_condition ((s + 1) * b + 1) 𝓖) ∧ ∀ (X : ℕ) (𝓜 : ProjectiveImageCriterion Empty s Φ B), projective_model_bound X b 𝓜 →
    ∃ 𝓖 ∈ 𝒢, ∃ c, Specialises_1 𝓖 c 𝓜 ∧ ∀ g, (c g).natAbs ≤ X ^ b

def number_field_polynomial_condition_61 : Prop := projective_specialization_trace_and_eval → number_field_multivariate_condition_4 → dedekind_number_field_condition_50

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
