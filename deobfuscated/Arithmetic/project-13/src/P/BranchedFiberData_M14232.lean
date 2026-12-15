module

public import P.FilteredNilpotentGenerators_M85748
public import P.ProjectiveGeneratorsTrdegBound_M88508

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev BranchedFiberData (x w : ℕ) := Fin x × Fin w
def boolean_index_action (v : Fin 4) (b : Bool) : Fin 4 := cond b (![2, 3, 3, 2] v) (![0, 0, 1, 1] v)

def branched_differential_height {x w : ℕ} (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ BranchedFiberData x w ⊕ Bool × BranchedFiberData (x + 1) w → F) → DifferentialHeightData)
    (G : Bool → (Fin 4 × BranchedFiberData x w → F) → DifferentialHeightData) (X : Fin 4 × BranchedFiberData x w → F) (s : finite_support_data) : DifferentialHeightData :=
  s.elim (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → BranchedFiberData (x + 1) w → F,
    ∏ v, A c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (boolean_index_action v p.1) p.2))) fun b => G b X

def admissible_support_index [Val] (D i : ℕ) (p : MonomialParameters) (x w s : ℕ) : Prop :=
  ∃ (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ BranchedFiberData x w ⊕ Bool × BranchedFiberData (x + 1) w → F) → DifferentialHeightData)
    (G : Bool → (Fin 4 × BranchedFiberData x w → F) → DifferentialHeightData), (∀ c v, joint_weight_filtration s (A c v)) ∧ (∀ b, joint_weight_filtration s (G b)) ∧
    (∀ c v y, LieSupportProjector i (i + 1) (A c v y) ∧ isi_100 D (A c v y) ≤ 2 ^ (2 * s)) ∧
    (∀ b y, isi_100 D (G b y) ≤ 2 ^ (2 * s)) ∧
    (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → (∀ k, y (.inl k) = y' (.inl k)) → c = c') ∧
    (∀ c v y, A c v y ≠ 0 → ∀ b j, (j.1.1 < c.1 ↔ b = true) → y (.inr (.inr (b, j))) = 0) ∧
    ∀ X, IndicatorDecomposition D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j)) (branched_differential_height A G X)

def monomial_parameters (K x C C' β w : ℕ) : MonomialParameters := ⟨C * w / 32, (C + β) * x * w, C' * w / 32, K * w * eta_100 w⟩

def sign_labeling_condition (x K C C' β n : ℕ) (φ : (Fin (8 * n + 8) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + β) * n : ℕ)) ∧ ∀ (V : Val) (D i w x' : ℕ), V.BaseChangeCompatibility i φ → (C + C' + β) * n ≤ D →
    n ∣ w → 48 * n ≤ w → x' ≤ x → admissible_support_index D i (monomial_parameters K x C C' β w) x' w (K * w * eta_100 w)

end
end Ari_102.PolynomialEliminationData
