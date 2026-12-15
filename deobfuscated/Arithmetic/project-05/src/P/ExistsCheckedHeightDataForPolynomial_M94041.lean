module
public import P.EtaleCoordinateChart_M09024

@[expose] public section

noncomputable section
namespace w_arith.V.SchemeSetting_1
open MvPolynomial

def exists_checked_height_data_for_polynomial : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n : ℕ) (ξ : ℕ → K) (W : MvPolynomial ℕ ℤ),
  W ∈ supported ℤ (Set.Iio (a + n + 1)) → aeval ξ W = 0 →
    (∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ξ f = 0 → W ∣ f) →
    (∀ κ : K, ∃ D p : MvPolynomial ℕ ℤ, D ∈ supported ℤ (Set.Iio (a + n)) ∧ p ∈ supported ℤ (Set.Iio (a + n + 1)) ∧
      aeval ξ D ≠ 0 ∧ aeval ξ D * κ = aeval ξ p) →
    ∀ (J : ℕ) (A : Fin J → EtaleCoordinateChart (fun i : Fin a => ξ i) n), etale_chart_family_condition A →
      ∃ P : height_data, P.1.val X = W ∧ P.check a (a + n) = true

def polynomial_chart_condition_4 : Prop := bombieri_lang_height_bound_2 → exists_checked_height_data_for_polynomial

def polynomial_search_condition : Prop := exists_checked_height_data_for_polynomial → bombieri_lang_uniform_bound

end w_arith.V.SchemeSetting_1
