import P.Closed_M45727

set_option autoImplicit false
namespace DynamicalSetting_1
open MvPolynomial
variable {k : Type} [Field k] {N d : ℕ}

def ProjectiveEndomorphismData.valuation_ring_coordinates (f : ProjectiveEndomorphismData k N d) : Prop := ∀ (j M : ℕ) (θ : ProjectiveEndomorphismData k M (d ^ j)) (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → k)), 1 ≤ j → irreducible_bicone_condition Γ →
  (∀ p ∈ Γ, Sum.elim (f.cont_diff_at_complex_linear_apply^[j] (p ∘ Sum.inl)) (θ.cont_diff_at_complex_linear_apply (p ∘ Sum.inr)) ∈ Γ) → (· ∘ Sum.inl) '' Γ = {x | x ≠ 0} → dim Γ = N + 2 →
    dim ((· ∘ Sum.inr) '' Γ) = 1 ∨ dim ((· ∘ Sum.inr) '' Γ) = N + 1
def ProjectiveEndomorphismData.projective_endomorphism_condition (f : ProjectiveEndomorphismData k N d) : Prop := ∀ h : MvPolynomial (Fin (N + 1)) k, h ≠ 0 → ∃ (n e : ℕ) (Q P P' : MvPolynomial (Fin (N + 1)) k),
  Q.IsHomogeneous e ∧ Irreducible Q ∧ Irreducible P ∧ Irreducible P' ∧ ¬ P ∣ h ∧ ¬ P' ∣ h ∧ P' ∣ (bind₁ f.F)^[n] Q ∧
    multiplicity P' ((bind₁ f.F)^[n] Q) < multiplicity P ((bind₁ f.F)^[n] Q)
def ProjectiveEndomorphismData.projective_subset_condition (f : ProjectiveEndomorphismData k N d) (Y : Set (Fin (N + 1) → k)) : Prop :=
  ∃ (a b : ℕ) (X : Set (Fin (N + 1) → k)), 1 ≤ b ∧ ProperIntegralVariety X ∧ dim X ≤ N ∧ f.cont_diff_at_complex_linear_apply^[b] '' X = X ∧ f.cont_diff_at_complex_linear_apply^[a] '' Y ⊆ X

def polynomial_relation_condition_49 : Prop := ∀ (N d : ℕ) (f : ProjectiveEndomorphismData ℂ N d), 2 ≤ d → f.valuation_ring_coordinates → f.projective_endomorphism_condition → ∀ Y, ProperIntegralVariety Y → dim Y ≤ N → point_set_relation f.card_le_degree_pow Y → f.projective_subset_condition Y

end DynamicalSetting_1
