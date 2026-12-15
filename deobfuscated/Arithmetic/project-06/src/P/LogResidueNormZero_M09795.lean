import P.PlaceSelectionHeightInequality_M39165
import P.Jump_M35996
import P.PolynomialAtlasEstimate_M34892
import P.FgAdjoinAndIsTranscendenceBasis_M11848

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open Fintype (card)

private theorem growth_mul_le_sixfold_iterate {G : ℕ → ℕ} (h : w_arith.V.EffectiveForm_1.Num_100 G) {b k : ℕ} (hk : k ≤ b) :
    G (4 * b * k) + 1 ≤ G^[6] b := by
  have h4 : 4 ≤ G^[2] b := le_trans (by norm_num) (h.thousand_le_majorant b)
  have hb2 : b ≤ G^[2] b := h.le_iterate_of_growth 2 b
  have h_loc_2432 : 4 * b ≤ G^[3] b := h.mat_101 h4 hb2
  have prime_measure_eq_4 : k ≤ G^[3] b := hk.trans (h.le_iterate_of_growth 3 b)
  have hK : 4 * b * k ≤ G^[4] b := h.mat_101 h_loc_2432 prime_measure_eq_4
  have hG : G (4 * b * k) ≤ G^[5] b := h.apply_le_iterate_succ hK
  have h1 : 1 ≤ G^[5] b := h.up (le_trans (by norm_num) (h.thousand_le_majorant b)) (by norm_num)
  exact h.lev_100 hG h1

private theorem log_residue_norm_zero (F : Type) [Field F] [NumberField F] : log_residue_norm (0 : 𝓞 F) = 0 := by
  simp [log_residue_norm, w_arith.derivation_finset_prod]

theorem number_field_polynomial_property_31 : number_field_polynomial_degree_condition := by
  intro hS G G' hL h_loc_14243 ι κ _ _ n s k hn hk
  set b := card ι + card κ + n + s + k
  obtain ⟨c, h_arg_3144⟩ : ∃ c : ℕ, c = 4 * b := ⟨_, rfl⟩
  have residue_matrix_finset_property : k ≤ b := by omega
  have hc : 0 < c := by omega
  have h_le_515 : k ≤ c * k := Nat.le_mul_of_pos_left k hc
  have h_le_7069 : b ≤ c * k := by rw [h_arg_3144]; nlinarith
  have hbound : G (c * k) + 1 ≤ G' b := by
    rw [h_arg_3144]
    exact hL.le (growth_mul_le_sixfold_iterate hL.1 residue_matrix_finset_property) (by norm_num)
  set Q := G (c * k)
  have hQ : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hbound
  intro F _ _ J z r u g τ γ M exists_bounded_automorphy_factor_1 hz hr hg hM h_loc_9014
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx hQ.le
    rwa [← mul_assoc, mul_one_div_cancel hQ.ne', one_mul] at this
  obtain ⟨-, h_loc_23921⟩ := hS F
  have h_loc_11438 := scale _ exists_bounded_automorphy_factor_1
  have coefficient_norm_4 : 1 ≤ number_field_bound (G' b) F := (h_loc_23921 _).1
  have h_ne_zero_368 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have h_loc_16021 : 0 < J := by linarith
  have hcR : (c : ℝ) = 4 * b := by rw [h_arg_3144]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have h_le_2654 : J ≤ c * J := by nlinarith
  have h_loc_13244 : (k : ℝ) ≤ b := Nat.cast_le.2 residue_matrix_finset_property
  have val_151 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h_loc_15818 : ((c * k : ℕ) : ℝ) = c * k := by push_cast; ring
  have h_le_2507 : recursive_complexity_bound Q F ≤ c * J := by
    obtain ⟨-, h_loc_3150, hmono⟩ := h_loc_23921 Q
    have h_monic_17 := hmono (G' b) (by omega)
    rw [h_loc_3150]
    nlinarith
  obtain ⟨p, hp, σ, h_loc_18412, hkp, h_loc_13536⟩ := h_loc_14243 F ι κ n s (c * k) (c * J) (by omega) (by omega) hn (by omega)
    (by omega) h_le_2507 z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans h_le_515, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ lie_hom_of_commutator ((r i).coeff a) := w_arith.translated_modular_norm.integer_invariant_nonneg _
      have h2 : (Q : ℝ) * lie_hom_of_commutator ((r i).coeff a) ≤ J := by nlinarith
      exact h2.trans h_le_2654)
    (fun j hj => by
      obtain ⟨hg1, h_ne_zero_669, hγ⟩ := hg j hj
      refine ⟨hg1.trans h_le_515, fun h0 => ?_, div_nonneg h_ne_zero_669 hcpos.le, ?_⟩
      · rw [h0, log_residue_norm_zero, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : γ j / c + 1 / ((c * k : ℕ) : ℝ) = (γ j + 1 / k) / c := by
          rw [h_loc_15818]
          field_simp
        have e₂ : (g j : ℝ) * (log_residue_norm (z (u j)) / (c * J)) = (g j * (log_residue_norm (z (u j)) / J)) / c := by
          field_simp
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [h_loc_15818]
      have : (k : ℝ) * J ≤ (c * k) * (c * J) := mul_le_mul (by nlinarith) h_le_2654 h_loc_16021.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_loc_18412, lt_of_le_of_lt h_le_515 hkp, fun P hP =>
    h_loc_13536 P (w_arith.exists_symplectic_action_with_shift.Core.polynomial_atlas_estimate p _ n h_le_515 hcpos _ _ γ _ s hP)⟩

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
