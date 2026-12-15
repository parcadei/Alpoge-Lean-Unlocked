module

public import P.ExistsSignLabeling_M17604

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
variable [Val]

def assignment_compatible {R : Type} (a : Bool ⊕ R → F) (s : finite_support_data) : Prop := ∀ c, a (.inl c) = algebraic_independent_of_adjoin_eq_top (s = some c)
def wed_100 {R : Type} (a : Bool ⊕ R → F) : ℕ := wt fun c => a (.inl c)

def monomial_parameter_condition (D i : ℕ) (p : MonomialParameters) (x x' w s : ℕ) : Prop :=
  ∃ A : Bool → (((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × BranchedFiberData x' w → F) → DifferentialHeightData,
  (∀ b, joint_weight_filtration s (A b)) ∧ (∀ b y, LieSupportProjector i (i + 1) (A b y) ∧ isi_100 D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → (∀ j k, a j = 0 → θ (j, k) = 0) ∧ wed_100 a ≤ 1) ∧
  (∀ y : Bool × Bool × BranchedFiberData x' w → F, IndicatorDecomposition D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, algebraic_independent_of_adjoin_eq_top (assignment_compatible a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))) ∧
  ∀ a, CutOutInWeight_1 (fun q : Bool × Bool × BranchedFiberData x' w => q.2.1) (2 * (x' * w) + 4 * w - wt a * w + (2 * x + 2) * w * wed_100 a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

abbrev HomogeneousMonomialCircuit (x w : ℕ) := Bool × Σ c : Fin (x + 2), BranchedFiberData c w
def monomial_parameter_condition_2 (D i : ℕ) (p : MonomialParameters) (x w s : ℕ) : Prop :=
  ∃ A : Bool → ((((Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2)) ⊕ (Bool ⊕ Fin (x + 1)) × Fin w) ⊕
    (BranchedFiberData x w ⊕ HomogeneousMonomialCircuit x w) ⊕ Bool × BranchedFiberData x w → F) → DifferentialHeightData,
  (∀ b, joint_weight_filtration s (A b)) ∧ (∀ b y, LieSupportProjector i (i + 1) (A b y) ∧ isi_100 D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))) ∧
  (∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
    (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
    (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ wed_100 a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * wed_100 a) ∧
  (∀ (y : Bool → BranchedFiberData x w → F) t, IndicatorDecomposition D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st =>
    ∑ a, algebraic_independent_of_adjoin_eq_top (assignment_compatible a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))) ∧
  ∀ h a m, CutOutInWeight_1 (Sum.elim (fun q : Bool × (BranchedFiberData x w ⊕ HomogeneousMonomialCircuit x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h)
      fun q : Bool × BranchedFiberData x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))

end
end Ari_102.PolynomialEliminationData
