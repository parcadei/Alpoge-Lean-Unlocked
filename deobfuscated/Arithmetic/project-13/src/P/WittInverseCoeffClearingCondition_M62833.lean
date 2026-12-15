import P.ValuationPowDegreeLeOfTotalDegreeLe_M23488
import P.VanishingOfOppositeLinearForms_M23309

section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.cartier_image_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def witt_inverse_coeff_clearing_condition : Prop := ∀ {ι : Type} (c : ℕ) (Isr_100 : WittVector p (AnalyticCoordinateData K n ι)), 0 < n →
    Isr_100.coeff 0 ≠ 0 →
  (∀ j < n, Isr_100.coeff j ∈ weight_filtration_1 p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (AnalyticCoordinateData K n ι)), WittVector.map (algebraMap _ _) Isr_100 * E = 1 →
      ∀ j < n,
    ∃ B ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (Isr_100.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
end

end w_arith.exists_symplectic_action_with_shift.cartier_image_condition

end

end

section

noncomputable section
namespace w_arith
open translated_modular_norm

theorem FiniteVariableData.PolynomialTraceRealization.mono {T : FiniteVariableData} {J₀ Q J₁ Q₁ : ℕ} (h : T.PolynomialTraceRealization J₀ Q) (blo_104 : J₀ ≤ J₁)
    (hQ : Q ≤ Q₁) :
    T.PolynomialTraceRealization J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 blo_104) hJ') y
      ⟨hy.zero, hy.adm, fun v wed_100 l => le_trans ?_ (hy.small v wed_100 l), hy.wt, hy.height_data_reindex⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))

end w_arith

end

end
