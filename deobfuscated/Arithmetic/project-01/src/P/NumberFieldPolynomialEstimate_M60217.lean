module
public import P.IndependentTriple_M16869
public import P.PolynomialAtlasEstimate_M34892

@[expose] public section

noncomputable section
namespace w_arith.V.is_adapted_family
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

theorem number_field_polynomial_estimate_28 : fueter_polya_parameters_of_place_bound := by
  intro h_arg_4725 h_loc_14243 d ι κ _ _ n s k hn hk
  obtain ⟨c, h_arg_3144⟩ : ∃ c : ℕ, c = 5 * k * (d + 1) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [h_arg_3144]; positivity
  have h_le_515 : k ≤ c * k := Nat.le_mul_of_pos_left k hc
  obtain ⟨J₀, Q, hC⟩ := h_loc_14243 d ι κ n s (c * k) hn (Nat.mul_pos hc hk)
  have hQ : (0 : ℝ) < (Q : ℝ) + J₀ + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + J₀ + 1), by positivity, ?_⟩
  intro F _ _ hd J z r u g τ γ M h_le_8600 hz hr hg hM h_loc_9014
  obtain ⟨hD1, h_loc_11455⟩ := h_arg_4725 F
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + J₀ + 1) * J → ((Q : ℝ) + J₀ + 1) * x ≤ J := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx hQ.le
    rwa [← mul_assoc, mul_one_div_cancel hQ.ne', one_mul] at this
  have h_loc_5792 := scale _ h_le_8600
  have hJ1 : (Q : ℝ) + J₀ + 1 ≤ J := by nlinarith
  have h_loc_16021 : 0 < J := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q), (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
  have val_151 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 5 * k * (d + 1) := by rw [h_arg_3144]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_le_2654 : J ≤ c * J := by nlinarith
  have h_loc_15818 : ((c * k : ℕ) : ℝ) = c * k := by push_cast; ring
  obtain ⟨p, hp, σ, h_loc_18412, hkp, hnorm, hG⟩ := hC F hd (c * J) z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (by nlinarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)])
    (by
      have : (Q : ℝ) * number_field_log_bound F ≤ ((Q : ℝ) + J₀ + 1) * number_field_log_bound F := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith [(Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
      have e : number_field_log_bound F = 1 + Real.log |(discr F : ℝ)| := rfl
      rw [← e]
      linarith)
    (fun l => by
      refine ⟨?_, ?_⟩
      · have h1 : lie_hom_of_commutator (z l) ≤ τ l * J := (hz l).1
        have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact h1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨((hr i).1).trans h_le_515, fun a => ?_, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ lie_hom_of_commutator ((r i).coeff a) := (h_loc_11455 ((r i).coeff a) 1).2.2.2.1
      have h2 : (Q : ℝ) * lie_hom_of_commutator ((r i).coeff a) ≤ J := by
        nlinarith [(Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
      exact h2.trans h_le_2654)
    (fun j hj => by
      obtain ⟨hg1, h_ne_zero_669, hγ⟩ := hg j hj
      have hn1 : derivation_finset_prod (Algebra.norm ℤ (z (u j))) ≤ d * lie_hom_of_commutator (z (u j)) := by
        have := (h_loc_11455 (z (u j)) 1).2.2.2.2.2.2.1
        rwa [hd] at this
      have coordinate_height_bound_one : lie_hom_of_commutator (z (u j)) ≤ k * J := by
        nlinarith [(hz (u j)).1, (hz (u j)).2]
      refine ⟨hg1.trans h_le_515, ?_, div_nonneg h_ne_zero_669 hcpos.le, ?_⟩
      · rw [hcR]
        nlinarith [mul_le_mul_of_nonneg_left coordinate_height_bound_one has_matrix_derivative_at_ratio]
      · have e₁ : γ j / c + 1 / ((c * k : ℕ) : ℝ) = (γ j + 1 / k) / c := by
          rw [h_loc_15818]
          field_simp
        have e₂ : (g j : ℝ) * (derivation_finset_prod (Algebra.norm ℤ (z (u j))) / (c * J)) =
            (g j * (derivation_finset_prod (Algebra.norm ℤ (z (u j))) / J)) / c := by
          field_simp
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [h_loc_15818]
      have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := by linarith
      have : (k : ℝ) * J ≤ (c * k) * (c * J) := mul_le_mul (by nlinarith) h_le_2654 h_loc_16021.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_loc_18412, lt_of_le_of_lt h_le_515 hkp, hnorm, fun G hG' =>
    hG G (w_arith.exists_symplectic_action_with_shift.Core.polynomial_atlas_estimate p _ n h_le_515 hcpos _ _ γ _ s hG')⟩

end w_arith.V.is_adapted_family
