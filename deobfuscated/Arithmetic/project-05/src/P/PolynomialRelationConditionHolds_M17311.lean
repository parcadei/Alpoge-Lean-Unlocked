import P.TrivialPolynomialReduction_M00775
import P.WeightSingle_M29515

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (Pol_101 K (exponent_vector r n))}

private theorem weighted_ideal_add {θ : ℝ} {A B : Pol_101 K (exponent_vector r n)} (hA : weighted_ideal_condition p q θ A) (hB : weighted_ideal_condition p q θ B) :
    weighted_ideal_condition p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)

private theorem weighted_ideal_mul_2 {s t : ℝ} {A B : Pol_101 K (exponent_vector r n)} (hA : weighted_ideal_condition p q s A) (hB : weighted_ideal_condition p q t B) :
    weighted_ideal_condition p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [derivative_mul_antidiagonal]
  refine Ideal.sum_mem _ fun x hx => ?_
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 x.1 + finrank_adjoin_le_card_of_galois_labels p 1 x.2 = finrank_adjoin_le_card_of_galois_labels p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, support_partial_degree_add]
  by_cases h₁ : finrank_adjoin_le_card_of_galois_labels p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))

theorem polynomial_relation_condition_holds_14 : weighted_ideal_of_threshold_power := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ polynomial_threshold_ideal p c Q, weighted_ideal_condition p q δ A := fun A hA I hI =>
    hq (MultivariatePolynomialCoefficients.polynomial_threshold_ideal_mono (by linarith) Q (MultivariatePolynomialCoefficients.mem_threshold_ideal_add_weight hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : weighted_ideal_condition p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb => weighted_ideal_mul_2 (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => weighted_ideal_add hx hy
    convert h using 2
    push_cast
    ring

end w_arith.MultivariatePolynomialCoefficients
