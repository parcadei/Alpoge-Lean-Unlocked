module
public import P.ExistsAlgClosedValuationExtension_M83298

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime
open Module AbcStatement_1 Filter w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion

theorem cyclotomic_valuation_at_index (𝒮 : SmoothHomogeneousPresentation) : 0 ≤ 𝒮.η := by
  obtain ⟨i, blo_104, hm⟩ := ((𝒮.tendsto.eventually_gt_atTop 0).and 𝒮.mass).exists
  have hS : 0 ≤ ∑ q ∈ 𝒮.E i, Real.log (q : ℕ) :=
    Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  by_contra h
  nlinarith [mul_neg_of_neg_of_pos (not_le.mp h) blo_104]

theorem derivation_condition_of_fiber_scaling (dichotomy : polynomial_system_elimination_condition) (mono : field_tower_condition_4) (step : derivation_family_rank_reduction)
    (complex_matrix_reduction_consequences : number_field_extension_condition_15) (space : chart_gluing_field_extension_condition) (𝒮 : SmoothHomogeneousPresentation) :
    ∀ (r : ℕ) (X : MonicPolynomialSystem 𝒮) (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K),
      X.PrimePowerFiberScaling Φ → X.rational_derivation_family_condition v → X.exists_large_parameter_threshold Φ v ≤ 𝒮.η := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro X Φ v hΦ wed_100
  by_contra hle
  have hlt := not_le.mp hle
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  obtain ⟨lam, h_arg_14554⟩ : ∃ lam : ℝ, lam = (X.exists_large_parameter_threshold Φ v - 𝒮.η) / (4 * ((r : ℝ) + 1)) := ⟨_, rfl⟩
  have homogeneous_pred : 0 < lam := by rw [h_arg_14554]; exact div_pos (by linarith) (by positivity)
  have hint : X.genus_indexed_derivation_family_condition v := by
    refine complex_matrix_reduction_consequences 𝒮 X Φ r v lam homogeneous_pred hΦ wed_100 ?_
    intro Φ' h_analytic_55 hsub
    rcases dichotomy 𝒮 X Φ' r v (-2 * lam) h_analytic_55 wed_100.1 lam homogeneous_pred with complex_function_pairing | hbasis
    · exfalso
      obtain ⟨X'', h_arg_899, r'', v'', h_le_2091, h_arg_13067, hv'', hex⟩ := step 𝒮 X Φ' r v (-2 * lam) h_analytic_55 wed_100 complex_function_pairing
      have h1 := ih r'' h_le_2091 X'' h_arg_899 v'' h_arg_13067 hv''
      have h2 := mono 𝒮 X Φ Φ' r v hΦ h_analytic_55 hsub wed_100.1
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have h3 : ((r : ℝ) + 1) * (-2 * lam) ≤ min (-2 * lam) ((r : ℝ) * (-2 * lam)) :=
        le_min (by nlinarith [mul_nonneg hr0 homogeneous_pred.le]) (by nlinarith)
      have h4 : ((r : ℝ) + 1) * (-2 * lam) = -((X.exists_large_parameter_threshold Φ v - 𝒮.η) / 2) := by
        rw [h_arg_14554]; field_simp; ring
      linarith
    · have h : -2 * lam + lam = -lam := by ring
      rwa [h] at hbasis
  exact hle (space 𝒮 X Φ r v hΦ wed_100.1 hint)

theorem absolute_value_independence_condition_3 : absolute_value_linear_bound := by
  intro analytic_family_specialization_1 dichotomy mono step complex_matrix_reduction_consequences space 𝒮 X Φ hΦ ε hε
  have hη := cyclotomic_valuation_at_index 𝒮
  have hD : X.rational_derivation_family_condition X.D := (analytic_family_specialization_1 𝒮).2 X
  rcases dichotomy 𝒮 X Φ X.s X.D (𝒮.η + ε / 2) hΦ hD.1 (ε / 2) (by positivity) with complex_function_pairing | hbasis
  · exfalso
    obtain ⟨X', Φ', r', v', hr', h_analytic_55, hv', hex⟩ := step 𝒮 X Φ X.s X.D _ hΦ hD complex_function_pairing
    have h1 := derivation_condition_of_fiber_scaling dichotomy mono step complex_matrix_reduction_consequences space 𝒮 r' X' Φ' v' h_analytic_55 hv'
    have h0 : X.exists_large_parameter_threshold Φ X.D = 0 := by simp [MonicPolynomialSystem.exists_large_parameter_threshold]
    have hs : (1 : ℝ) ≤ X.s := by exact_mod_cast Nat.one_le_of_lt hr'
    have stable_subspace_of_commuting_span : min (𝒮.η + ε / 2) ((X.s : ℝ) * (𝒮.η + ε / 2)) = 𝒮.η + ε / 2 :=
      min_eq_left (by nlinarith)
    rw [h0, stable_subspace_of_commuting_span] at hex
    linarith
  · have h : 𝒮.η + ε / 2 + ε / 2 = 𝒮.η + ε := by ring
    rwa [h] at hbasis

end w_arith.V.weighted_order_bound.is_surjective_mod_prime
