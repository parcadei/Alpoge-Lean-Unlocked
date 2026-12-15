import P.ConstantH_M44363
import P.EncodingSizeBounds_M89925

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 MvPolynomial ConstantTuple_1

section derivation_bound_of_polynomial_system
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k : ℕ}
open Classical in
def level_operator_entry (n : ℕ) (y : ι → ℤ) (w : ℕ → φ → ℤ) (ρ : κ → MvPolynomial ι ℤ) (pl : ℕ → φ → ι) :
    analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => integer_constraint_entry (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l

open Classical in
def level_operator_exponent (n : ℕ) (e : ι → ℕ) (pl : ℕ → φ → ι) : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end derivation_bound_of_polynomial_system

def paired_variable_tau_le_one : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : PairedCoordinateIndices ι φ s k), 1 ≤ k →
  ∀ l, (paired_variable_data ι κ φ n s k x).τ l ≤ 1

def admissible_exponents_for_level_operator : Prop := evaluation_bound_of_negligible_height → encoding_polynomial_degree_hypothesis → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : PairedCoordinateIndices ι φ s k),
    (((Q + 1) * constantSizeC_1 k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ derivation_finset_prod (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * constantSizeC_1 k : ℕ) : ℝ) * (derivation_finset_prod (y l) - e l * Real.log q) ≤ J) →
    (∀ i, has_negligible_height k ((Q + 1) * constantSizeC_1 k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → paired_weight_condition x g τ γ →
    AdmissibleExponentData (paired_variable_data ι κ φ n s k x) Q J q (level_operator_entry (s := s) (k := k) n y w ρ pl) (level_operator_exponent (s := s) (k := k) n e pl)

def polynomial_degree_condition_131 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (pl : ℕ → φ → ι)
  (w : ℕ → φ → ℤ) (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (q p : ℕ) (z : ι → ℤ), p.Prime → ¬ (p : ℤ) ∣ q →
  (∀ i, aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) → (∀ j < s, ∀ f, y (pl j f) = w j f) →
  weighted_congruence_relation q ((p : ℤ) ^ n) y e z →
  (∀ v, weighted_congruence_relation q ((p : ℤ) ^ n) (level_operator_entry (s := s) (k := k) n y w ρ pl v) (level_operator_exponent (s := s) (k := k) n e pl v)
      (integer_constraint_entry (s := s) (k := k) n z ρ (fun j f => X (pl j f)) v)) ∧
    ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)

end w_arith.E.finsupp_integer_weight_compatibility
