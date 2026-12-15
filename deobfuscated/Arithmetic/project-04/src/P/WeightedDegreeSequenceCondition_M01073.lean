import P.Core_M92971
import P.NormalizedWeightCoordinates_M48547
set_option autoImplicit false
open IntermediateField E291425 PolynomialExtensions_1 WeierstrassCoordinates_1 IntegralPolynomials.EffectiveForm_1
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace FieldCoordinates_2

def intermediate_field_condition_50 : Prop := (∀ j j' x x', j ≤ j' → x ≤ x' → A j x ≤ A j' x') ∧ (∀ j x, ArithmeticPolynomials_5.T 99 x ≤ A j x) ∧
  (∀ j n x y, n ≤ y + 99 → x ≤ y → (A j)^[n] x ≤ A (j + 1) y) ∧ ∀ j x, 2 ≤ x → A j x ≤ ack (j + 5) x
def finite_fiber_closure : Prop := ∀ g, {a | NormalizedWeightCoordinates g a}.encard ≤ (ArithmeticPolynomials_5.T 10 g : ℕ) ∧ (∀ a, NormalizedWeightCoordinates g a → ad_action_eq_commutator a ≤ g + 1) ∧
  (∀ a ∈ LevelFieldConditions g, ad_action_eq_commutator a ≤ g → NormalizedWeightCoordinates (ArithmeticPolynomials_5.T 20 g) a) ∧ (∀ a, Pol_100 g a → NormalizedWeightCoordinates (g + 2) a) ∧ (∀ q : ℤ, q.natAbs ≤ g → NormalizedWeightCoordinates (g + 1) q) ∧
  (∀ a, (∀ s : Alg_100 ≃ₐ[ℚ] Alg_100, (∀ c, NormalizedWeightCoordinates g c → s c = c) → s a = a) → a ∈ LevelFieldConditions g) ∧
  ∃ _ : NumberField (LevelFieldConditions g), Module.finrank ℚ (LevelFieldConditions g) ≤ ArithmeticPolynomials_5.T 15 g ∧ (NumberField.discr (LevelFieldConditions g)).natAbs ≤ ArithmeticPolynomials_5.T 20 g
def weighted_degree_sequence_condition : Prop := (∀ a b : Alg_100, 0 ≤ ad_action_eq_commutator a ∧ ad_action_eq_commutator (a + b) ≤ ad_action_eq_commutator a + ad_action_eq_commutator b + 1 ∧ ad_action_eq_commutator (a * b) ≤ ad_action_eq_commutator a + ad_action_eq_commutator b ∧ ∀ n : ℤ, ad_action_eq_commutator (a ^ n) = n.natAbs * ad_action_eq_commutator a) ∧
  ∀ (κ : Type) [Fintype κ] (g : ℕ) (w : κ → Alg_100), (∀ P, Bounded_1 g P → ad_action_eq_commutator (aeval w P) ≤ g * (∑ l, ad_action_eq_commutator (w l) + 1)) ∧
    ∀ (P : Polynomial (MvPolynomial κ ℤ)) (a : Alg_100), height_polynomial_bound g P → P.map (aeval w).toRingHom ≠ 0 →
      P.eval₂ (aeval w).toRingHom a = 0 → ad_action_eq_commutator a ≤ (2 * g + 2) * (∑ l, ad_action_eq_commutator (w l) + 1)
def alg_of_size_of_invariant_siegel_quot : Prop := ∀ (L τ κ : Type) [Field L] [Algebra Alg_100 L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L),
  AlgebraicIndependent Alg_100 y → card τ ≤ g → card κ ≤ g → (∀ l, PolynomialExpressionBound y g (w l)) →
  (∀ (P : Polynomial (MvPolynomial κ ℤ)) (a : L), height_polynomial_bound g P → P.map (aeval w).toRingHom ≠ 0 →
    P.eval₂ (aeval w).toRingHom a = 0 → PolynomialExpressionBound y (ArithmeticPolynomials_5.T 20 g) a) ∧ (∀ a, Quo_100 g w a → PolynomialExpressionBound y (ArithmeticPolynomials_5.T 20 g) a) ∧
  (∀ a, AlgebraicIndependent Alg_100 w → PolynomialExpressionBound w g a → PolynomialExpressionBound y (ArithmeticPolynomials_5.T 20 g) a) ∧
  (¬ AlgebraicIndependent Alg_100 w → Exceptional_1 (ArithmeticPolynomials_5.T 20 g) w) ∧ (1 ≤ g → ∀ t, PolynomialExpressionBound y g (y t)) ∧ ∀ c, NormalizedWeightCoordinates g c → PolynomialExpressionBound y g (algebraMap Alg_100 L c)
def prime_field_principle : Prop := power_series_evaluation_condition fun Ω _ _ _ _ G M => (∀ g u, g ≤ G → PolynomialExpressionBound M.y g u → M.BaseChangeCompatibility u ∧ (M.val u = 0 → u = 0)) ∧
  (∀ (κ : Type) (w : κ → Ω), (∀ l, M.BaseChangeCompatibility (w l)) → (∀ P : MvPolynomial κ Alg_100, M.BaseChangeCompatibility (aeval w P) ∧
    M.val (aeval w P) = aeval (fun l => M.val (w l)) P) ∧ ∀ P : MvPolynomial κ ℤ, M.BaseChangeCompatibility (aeval w P) ∧
    M.val (aeval w P) = aeval (fun l => M.val (w l)) P) ∧
  (∀ u, M.BaseChangeCompatibility u → M.val u ≠ 0 → M.BaseChangeCompatibility u⁻¹ ∧ M.val u⁻¹ = (M.val u)⁻¹) ∧
  ∀ (p : Polynomial Ω) (p' : Polynomial Alg_100) (c : Alg_100), (∀ i, M.BaseChangeCompatibility (p.coeff i) ∧ M.val (p.coeff i) = p'.coeff i) → p' ≠ 0 →
    p'.eval c = 0 → ∃ z, p.eval z = 0 ∧ M.BaseChangeCompatibility z ∧ M.val z = c
end FieldCoordinates_2
