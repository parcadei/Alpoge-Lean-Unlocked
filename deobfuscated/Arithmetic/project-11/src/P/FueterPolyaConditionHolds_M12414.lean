import P.Kappa31_M73054
import P.PolynomialTowerBound_M81623
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial _root_.NumberField w_arith

theorem fueter_polya_condition_holds_2 : fueter_polya_parameters_of_uniform_bounds := by
  intro d ι κ _ _ n s k J₀ Q hk h F _ _ hd J z ρ u g τ γ M blo_104 hD hz hρ hu hM h_loc_9014
  have shifted_commutator_sandwich_eq_zero : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have matrix_comparison_of_local_data : (k : ℝ) ≠ 0 := by positivity
  have hc : (0 : ℝ) < 5 * k := by positivity
  have complex_block_matrix : 0 ≤ J := (Nat.cast_nonneg J₀).trans blo_104
  have h_le_515 : k ≤ 5 * k ^ 2 := by nlinarith
  have h_le_2654 : J ≤ 5 * k * J := by nlinarith
  obtain ⟨p, hp, σ, h_loc_18412, hkp, hσ, hG⟩ := h F hd (5 * k * J) z ρ u g (fun l => τ l / (5 * k))
    (fun j => γ j / (5 * k)) M (blo_104.trans h_le_2654) (hD.trans h_le_2654)
    (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
    (fun i => ⟨(hρ i).1.trans h_le_515, fun a => ((hρ i).2.1 a).trans h_le_2654, (hρ i).2.2⟩)
    (fun j hj => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
      refine ⟨h₁.trans h_le_515, by linarith, div_nonneg h₃ hc.le, ?_⟩
      have e₁ : γ j / (5 * k) + 1 / ((5 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (5 * k) := by
        push_cast
        field_simp
      have e₂ : (g j : ℝ) * (w_arith.derivation_finset_prod (Algebra.norm ℤ (z (u j))) / (5 * k * J)) =
          (g j : ℝ) * (w_arith.derivation_finset_prod (Algebra.norm ℤ (z (u j))) / J) / (5 * k) := by
        rw [mul_comm (5 * (k : ℝ)) J, ← div_div, mul_div_assoc]
      rw [e₁, e₂]
      exact div_le_div_of_nonneg_right h₄ hc.le)
    hM (h_loc_9014.trans (mul_le_mul (Nat.cast_le.2 h_le_515) h_le_2654 complex_block_matrix (Nat.cast_nonneg _)))
  exact ⟨p, hp, σ, h_loc_18412, h_le_515.trans_lt hkp, hσ, fun G hG' =>
    hG G (IntegralPolynomialModel.polynomial_tower_bound p _ n h_le_515 hc _ (fun q : ι × Fin d => τ q.1) γ _ s hG')⟩

end ExplicitBounds_1.EffectiveSubspace_1
