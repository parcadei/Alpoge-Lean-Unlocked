import Mathlib
import P.CompatibleValuationFamily_M23467

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial E291425

noncomputable section

def natural_index_set_1 (a b : ℕ) : Set ℕ := {n | ∃ j : ℕ, n = a + b * j}

def vanishing_ideal_on_indices {ι : Type} (p : ℕ → ι → base_field) (s : Set ℕ) : Ideal (MvPolynomial ι base_field) :=
  ⨅ n ∈ s, ⨅ c : base_field, RingHom.ker (eval (c • p n))

def coordinate_sequence_relation {ι : Type} (p : ℕ → ι → base_field) (a b : ℕ) : Prop :=
  0 < b ∧ ∀ a' b' : ℕ, 0 < b' → vanishing_ideal_on_indices p (natural_index_set_1 (a + b * a') (b * b')) = vanishing_ideal_on_indices p (natural_index_set_1 a b)

def eval_projective_endomorphism {N d : ℕ} (f : ProjectiveEndomorphismData N d) (v : Fin (N + 1) → base_field) : Fin (N + 1) → base_field := fun i => eval v (f.F i)

structure ThetaRelationLift {N : ℕ} (𝔭 : Ideal (MvPolynomial (Fin (N + 1)) base_field))
    (g : (Fin (N + 1) → base_field) → Fin (N + 1) → base_field) where
  S : DerivationEmbeddingInvariance base_field
  pr : (S.ι → base_field) → Fin (N + 1) → base_field
  lift : ∀ v : Fin (N + 1) → base_field, (∀ A ∈ 𝔭, eval v A = 0) → ∃ z, S.power_series_evaluation_condition z ∧ ∃ c : base_field, c ≠ 0 ∧ pr z = c • v
  comm : ∀ z, S.power_series_evaluation_condition z → ∃ c : base_field, c ≠ 0 ∧ pr (S.cont_diff_at_complex_linear_apply z) = c • g (pr z)
  pull : ∀ (m : ℕ) (A : MvPolynomial (Fin (N + 1)) base_field), A.IsHomogeneous m → A ∉ 𝔭 → ∃ (m' : ℕ) (P : S.R),
    P.IsHomogeneous m' ∧ P ∉ S.I ∧ ∀ z, S.power_series_evaluation_condition z → eval (pr z) A = 0 → eval z P = 0
  push : ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → P ∉ S.I → ∃ (m' : ℕ) (A : MvPolynomial (Fin (N + 1)) base_field),
    A.IsHomogeneous m' ∧ A ∉ 𝔭 ∧ ∀ z, S.power_series_evaluation_condition z → eval z P = 0 → eval (pr z) A = 0

end
end ValuedFieldExtensions_6
