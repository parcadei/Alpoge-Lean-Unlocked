import P.Closed_M45727

set_option autoImplicit false
noncomputable section
namespace DynamicalSetting_1
open MvPolynomial
variable {N d : ℕ}

def ProjectiveEndomorphismData.FermionicVacuumRelations (f : ProjectiveEndomorphismData ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop := ∃ a b : ℕ, a < b ∧ f.cont_diff_at_complex_linear_apply^[b] '' Y = f.cont_diff_at_complex_linear_apply^[a] '' Y
def tangent_1 (Y : Set (Fin (N + 1) → ℂ)) (x : Fin (N + 1) → ℂ) : Set (Fin (N + 1) → ℂ) :=
  {v | ∀ P : MvPolynomial (Fin (N + 1)) ℂ, (∀ y ∈ Y, eval y P = 0) → ∑ i, eval x (pderiv i P) * v i = 0}
def ProjectiveEndomorphismData.projective_transform_set (f : ProjectiveEndomorphismData ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Set (Fin (N + 1) → ℂ) :=
  {x | ∃ a b : ℕ, a < b ∧ (∃ c : ℂ, f.cont_diff_at_complex_linear_apply^[b] x = c • f.cont_diff_at_complex_linear_apply^[a] x) ∧ Function.Bijective (fderiv ℂ f.cont_diff_at_complex_linear_apply^[b] x) ∧
    fderiv ℂ f.cont_diff_at_complex_linear_apply^[b] x '' tangent_1 Y x = fderiv ℂ f.cont_diff_at_complex_linear_apply^[a] x '' tangent_1 Y x}
def polynomial_relation_condition_107 : Prop := ∀ (N d : ℕ) (f : ProjectiveEndomorphismData ℂ N d), 2 ≤ d → ∀ Y, ProperIntegralVariety Y →
  (point_set_relation (f.projective_transform_set Y) Y ↔ f.FermionicVacuumRelations Y ∧ ∀ n, ∃ x ∈ Y, Function.Bijective (fderiv ℂ f.cont_diff_at_complex_linear_apply^[n] x))
def ProjectiveEndomorphismData.period_function_condition (f : ProjectiveEndomorphismData ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop :=
  ∃ (n j M : ℕ) (θ : ProjectiveEndomorphismData ℂ M (d ^ j)) (B : Set (Fin (M + 1) → ℂ)) (H : Homogeneous_1 θ B) (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)),
    1 ≤ j ∧ irreducible_bicone_condition Γ ∧ (∀ p ∈ Γ, Sum.elim (f.cont_diff_at_complex_linear_apply^[j] (p ∘ Sum.inl)) (θ.cont_diff_at_complex_linear_apply (p ∘ Sum.inr)) ∈ Γ) ∧ (· ∘ Sum.inr) '' Γ = B ∧
    dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1 ∧ f.cont_diff_at_complex_linear_apply^[n] '' Y ⊆ (· ∘ Sum.inl) '' Γ ∧ ∀ m > 0, ∀ c : ℂ, H.φ ^ m ≠ c • 1
def polynomial_system_elimination_condition : Prop := ∀ (N d : ℕ) (f : ProjectiveEndomorphismData ℂ N d), 2 ≤ d → ∀ Y, ProperIntegralVariety Y → point_set_relation f.card_le_degree_pow Y → f.FermionicVacuumRelations Y ∨ f.period_function_condition Y

end DynamicalSetting_1
