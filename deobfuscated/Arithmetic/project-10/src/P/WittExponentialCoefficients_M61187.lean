module
public import P.WittCoordinateLift_M36453
import P.WittGhostTruncationIdentity_M17840

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

def witt_coordinate_eval_1 (c : ℕ → ℕ) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff k * ν ^ p ^ k) ^ i

variable (p) in
structure WittExponentialCoefficients (c : ℕ → ℕ) : Prop where
  zero : c 0 = 1
  one : c 1 = 1
  add : ∀ (S : Type) [CommRing S], (p : S) = 0 → ∀ (n : ℕ) (ν : S), ν ^ p ^ n = 0 → ∀ ξ η : WittVector p S,
    witt_coordinate_eval_1 c n (ξ + η) ν = witt_coordinate_eval_1 c n ξ ν * witt_coordinate_eval_1 c n η ν

theorem map_witt_coordinate_eval_1 (c : ℕ → ℕ) (n : ℕ) {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (ξ : WittVector p S) (ν : S) : f (witt_coordinate_eval_1 c n ξ ν) = witt_coordinate_eval_1 c n (WittVector.map f ξ) (f ν) := by
  simp [witt_coordinate_eval_1, WittVector.map_coeff]

theorem exists_witt_exponential_coefficients : ∃ c, WittExponentialCoefficients p c := by
  obtain ⟨b, analytic_polynomial_condition_of_special_linear, hb1, hb⟩ := PolynomialIdeals.exists_integral_truncation_sequence p
  refine ⟨fun i => (PadicInt.toZMod (b i)).val, by simp [analytic_polynomial_condition_of_special_linear, ZMod.val_one], by simp [hb1, ZMod.val_one], ?_⟩
  intro S _ hS n ν hν ξ η
  let f : ℤ_[p] →+* S := (ZMod.castHom (ringChar.dvd hS) S).comp PadicInt.toZMod
  have hf (i : ℕ) : ((PadicInt.toZMod (b i)).val : S) = f (b i) := ZMod.natCast_val _
  simpa only [witt_coordinate_eval_1, PolynomialIdeals.witt_coordinate_expression, hf] using PolynomialIdeals.witt_expression_addition_law analytic_polynomial_condition_of_special_linear (hb n) f hν ξ η

end Ari_102.Pri_101.PolynomialElimination_2
