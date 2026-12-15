import P.AnalyticLocalSection_M21610
import P.PolynomialDegreeConditionHolds_M83496

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.SchemeSetting_1
open w_arith.AbelianHeights_1 MvPolynomial

theorem continuous_polynomial_eval_1 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => chart_pair_evaluation F p.1 p.2 := by
  simp only [chart_pair_evaluation, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finset_sum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

theorem differential_regularity_holds : height_bound_of_continuous_action := by
  intro integral_of_derivation_valuation_bounds κ _ P h n A hP hA trace_bound_of_entry_bounds nonvanishing_on_closed_ball_of_frequently h_loc_14159 x hx hxh
  obtain ⟨d, 𝒢, hG⟩ := polynomial_normalization_property κ P hP h fun hh => hxh (hx h hh)
  obtain ⟨g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, -, determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction, matrix_bound_of_auxiliary_estimates, local_valuation_bound_holds_2⟩ := id hG
  have h_le_1240 : A ⊆ zeroLocus ℂ P := fun a ha p hp => by rw [← hA] at hp; exact hp a ha
  have hd : d ≤ n := by
    by_contra hc
    have hle : n + 1 ≤ d := by omega
    obtain ⟨R, hR, hm⟩ := trace_bound_of_entry_bounds fun i => 𝒢.coord (Fin.castLE hle i)
    refine level_subgroup_of_matrix_and_polynomial (rename (Fin.castLE hle) R) (fun h0 => hR ?_) (by rw [aeval_rename]; exact hm)
    exact rename_injective _ (Fin.castLE_injective hle) (by rw [h0, map_zero])
  have hconn : IsPreconnected (zeroLocus ℂ P ∩ {x | eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0}) := by
    have h1 := (differential_continuity_criterion_holds polynomial_estimate differentiability_property
      d 𝒢.eqn 𝒢.scaled_ball_mean_le_integral g1 g2 lift_compatibility_of_intertwining local_valuation_bound_holds_2).isPreconnected.image
      (fun p i => chart_pair_evaluation (𝒢.auxiliary_variable_polynomial_transform i) p.1 p.2 / eval p.1 𝒢.scaled_ball_mean_le_integral)
      (continuousOn_pi.2 fun i => (continuous_polynomial_eval_1 _).continuousOn.div
        ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1)
    have hinv : ∀ y ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction y) 𝒢.scaled_ball_mean_le_integral ≠ 0 →
        (fun i => chart_pair_evaluation (𝒢.auxiliary_variable_polynomial_transform i) (𝒢.exists_embedding_tensor_retraction y) (eval y 𝒢.sep) / eval (𝒢.exists_embedding_tensor_retraction y) 𝒢.scaled_ball_mean_le_integral) = y :=
      fun y hy h0 => funext fun i => by rw [← (continuous_polynomial_of_lie_reduction y hy h0).2 i, mul_div_cancel_left₀ _ h0]
    convert h1 using 1
    ext y
    constructor
    · rintro ⟨hy, h0⟩
      exact ⟨(𝒢.exists_embedding_tensor_retraction y, eval y 𝒢.sep), ⟨h0, determinant_bounds_of_local_subgroups y hy⟩, hinv y hy h0⟩
    · rintro ⟨⟨s, u⟩, ⟨h0, hu⟩, rfl⟩
      obtain ⟨y, hy, rfl, rfl⟩ := matrix_bound_of_auxiliary_estimates s u h0 hu
      simp only [hinv y hy h0]
      exact ⟨hy, h0⟩
  have hopen : ∀ y ∈ A, eval (𝒢.exists_embedding_tensor_retraction y) 𝒢.scaled_ball_mean_le_integral ≠ 0 → y ∈ interior (A ∪ (zeroLocus ℂ P)ᶜ) := by
    intro y hy h0
    obtain ⟨Φ, r, hr, rfl, hΦ, hinj, hm⟩ := h_loc_14159 y hy (continuous_polynomial_of_lie_reduction y (h_le_1240 hy) h0).1
    obtain ⟨O, hO, hsub⟩ := continuous_differential_condition_holds κ P h d 𝒢 hG (Fin n → ℂ) (by simpa using hd) Φ _ 0
      Metric.isOpen_ball (Metric.mem_ball_self hr) (integral_of_derivation_valuation_bounds n κ Φ _ Metric.isOpen_ball hΦ) hinj
      (fun w hw => h_le_1240 (hm w hw)) h0
    refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hO fun z hz => ?_)
    by_cases hz' : z ∈ zeroLocus ℂ P
    · obtain ⟨w, hw, rfl⟩ := hsub ⟨hz', hz⟩
      exact Or.inl (hm w hw)
    · exact Or.inr hz'
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ A, eval (𝒢.exists_embedding_tensor_retraction a) 𝒢.scaled_ball_mean_le_integral ≠ 0 := by
    by_contra hc
    push Not at hc
    refine level_subgroup_of_matrix_and_polynomial 𝒢.scaled_ball_mean_le_integral lift_compatibility_of_intertwining ?_
    rw [← hA]
    intro a ha
    rw [← hc a ha, ← AlgHom.comp_apply, comp_aeval]
    rfl
  have hsub : zeroLocus ℂ P ∩ {x | eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0} ⊆ closure A := by
    intro y hy
    by_contra hc
    obtain ⟨z, hz, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := hconn _ (closure A)ᶜ isOpen_interior isClosed_closure.isOpen_compl
      (fun z hz => by
        by_cases hz' : z ∈ closure A
        · exact Or.inl (hopen z (nonvanishing_on_closed_ball_of_frequently z hz' (continuous_polynomial_of_lie_reduction z hz.1 hz.2).1) hz.2)
        · exact Or.inr hz')
      ⟨a, ⟨h_le_1240 ha, ha0⟩, hopen a ha ha0⟩ ⟨y, hy, hc⟩
    exact determinant_product_equations_of_fintype (subset_closure ((interior_subset map_zeta_ratio_inv_action).resolve_right fun hn => hn hz.1))
  exact nonvanishing_on_closed_ball_of_frequently x (closure_minimal hsub isClosed_closure (continuous_integral_polynomial_condition κ P h d 𝒢 hP hG hx)) hxh

end SiegelGeometry.SchemeSetting_1
