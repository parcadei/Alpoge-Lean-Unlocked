import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace LinearApproximation

open Filter Topology

noncomputable section

def exists_ring_maps_with_nilpotent_images : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ exists_ring_maps_with_nilpotent_images k x

abbrev Mie_100 (ι : Type) : Type := (ι → ℝ) → ℝ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def W (L : List (Mie_100 ι)) : Submodule ℝ (Mie_100 ι) :=
  Submodule.span ℝ ({1} ∪ Set.range (fun (i : ι) (x : ι → ℝ) => x i) ∪ {f | f ∈ L})

def deriv_eval_eq_sum_linear_coeff_mul_deriv (j : ι) (f : Mie_100 ι) : Mie_100 ι := fun x => fderiv ℝ f x (Pi.single j 1)

def ProjectiveKobayashiChain (α : ℕ) : List (Mie_100 ι) → Prop
  | [] => True
  | φ :: L => ProjectiveKobayashiChain α L ∧ (∀ k : ℕ, ContDiff ℝ k φ) ∧ ∀ j, deriv_eval_eq_sum_linear_coeff_mul_deriv j φ ∈ W (φ :: L) ^ α

def lie_word_list_condition_1 (S : ℕ) (L : List (Mie_100 ι)) : Prop := 16 ≤ S ∧ Fintype.card ι + L.length ≤ S ∧ ProjectiveKobayashiChain S L

def EquivariantDomainMap (H : ι → Mie_100 ι) (p : ι → ℝ) : Prop := ∀ ξ : ι → ℝ, (∀ i, fderiv ℝ (H i) p ξ = 0) → ξ = 0

def OrderedFamilyIso (g : Mie_100 ι) (Λ : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ H : ι → ι → MvPolynomial (Fin 2) ℝ, (∀ l l', H l l' ≠ 0) → ∀ᶠ x in 𝓝 p, g x = 0 →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, MvPolynomial.eval ![x l, x l'] (H l l') = 0) → x = p

def differential_valuation_family_bound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (Mie_100 ι)) (H : ι → Mie_100 ι) (P : Finset (ι → ℝ)), lie_word_list_condition_1 S L →
    (∀ i, H i ∈ W L ^ S) → (∀ p ∈ P, (∀ i, H i p = 0) ∧ EquivariantDomainMap H p) → P.card ≤ exists_ring_maps_with_nilpotent_images 3 S

def intermediate_field_valuation_extension_property : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (Mie_100 ι)) (g : Mie_100 ι) (Λ : Finset ι) (T : ℝ)
    (P : Finset (ι → ℝ)), lie_word_list_condition_1 S L → g ∈ W L ^ S → 1 ≤ T →
    (∀ p ∈ P, g p = 0 ∧ OrderedFamilyIso g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) →
      (P.card : ℝ) ≤ exists_ring_maps_with_nilpotent_images (Λ.card + 12) S * T ^ (1 / (S : ℝ))

end

end LinearApproximation
