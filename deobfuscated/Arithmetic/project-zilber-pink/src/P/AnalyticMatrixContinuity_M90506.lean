import Mathlib
import P.RootPairingTrichotomy_M88794

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

private lemma integral_lift_bounds_of_one_le_im {u : ℂ} (twisted_real_part_cosine_bound : |u.re| ≤ 1) (has_fderiv_at_im_of_has_deriv_at : 1 ≤ u.im) :
    0 ≤ exists_integral_lift_of_integer u ∧ exists_integral_lift_of_integer u ≤ 5 * u.im := by
  have hpos : 0 < u.im := by linarith
  have hn : ‖u + I‖ ^ 2 = u.re ^ 2 + (u.im + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.I_re, Complex.add_im, Complex.I_im, add_zero]
    ring
  have h_loc_14828 : u.re ^ 2 ≤ 1 := by
    have := abs_le.mp twisted_real_part_cosine_bound
    nlinarith
  refine ⟨div_nonneg (sq_nonneg _) hpos.le, ?_⟩
  rw [exists_integral_lift_of_integer, div_le_iff₀ hpos, hn]
  nlinarith [mul_nonneg (sub_nonneg.2 has_fderiv_at_im_of_has_deriv_at) (by linarith : (0 : ℝ) ≤ 4 * u.im + 2)]

private lemma inv_act_on_analytic_coordinates_cancel (analytic_criterion : analytic_coordinate_action_laws) {g : ℕ} {γ : GermExpressionBound g} {v : invariant_forms_submodule g}
    (hden : (den γ.1 (sym v)).det ≠ 0) : act_on_analytic_coordinates γ⁻¹ (act_on_analytic_coordinates γ v) = v := by
  have h := (((analytic_criterion g v).2 γ hden).2.2.2 γ⁻¹).2
  rw [inv_mul_cancel, (analytic_criterion g v).1] at h
  exact h.symm

private lemma analytic_action_inv_cancel (analytic_criterion : analytic_coordinate_action_laws) {g : ℕ} {γ : GermExpressionBound g} {v : invariant_forms_submodule g}
    (hden : (den (γ⁻¹).1 (sym v)).det ≠ 0) : act_on_analytic_coordinates γ (act_on_analytic_coordinates γ⁻¹ v) = v := by
  have h := inv_act_on_analytic_coordinates_cancel analytic_criterion (γ := γ⁻¹) hden
  rwa [inv_inv] at h

theorem analytic_matrix_continuity : analytic_local_continuity := by
  intro analytic_criterion analytic_condition_after_extension ad_mul_vec_eq_inclusion_mul_ad_mul_projection g d e _ _ h S Γ hS g' X φ hφ hinv f hf hfh
  obtain ⟨h_loc_20448, h_arg_14773, h_loc_22825⟩ := hφ.scaled_span_pow_mul_mem
  have hI : I ∈ matrix_point_compatibility := by simp [matrix_point_compatibility]
  obtain ⟨r, hr, 𝓑, h_arg_5952, h_arg_9960, hcov⟩ := hS.loc (f I) (hfh I hI)
  choose! fin_succ_index h_le_7483 using ad_mul_vec_eq_inclusion_mul_ad_mul_projection g'
  set A : ℝ := 125 * (2 + ∑ σ ∈ h_arg_5952.toFinset, |fin_succ_index (X.pr (σ (f I)).1)|) with hA
  have hsum : 0 ≤ ∑ σ ∈ h_arg_5952.toFinset, |fin_succ_index (X.pr (σ (f I)).1)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA2 : 2 ≤ A := by rw [hA]; linarith
  have h_le_7367 : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  refine ⟨h_loc_20448 * Real.log A + 3 * h_loc_20448, fun u twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at q hq => ?_⟩
  have hu : u ∈ matrix_point_compatibility := show 0 < u.im by linarith
  obtain ⟨β, h_arg_9356, h_mem_1330, h_loc_5999⟩ := analytic_condition_after_extension g d e h S Γ hS f hf hfh u hu q hq
  subst h_mem_1330
  have center_eq_comap_1 : f I ∈ ball (f I) r := mem_ball_self hr
  obtain ⟨γ, hγ, σ, hσ, h_loc_2414⟩ := hcov _ (h_loc_5999 I hI) center_eq_comap_1
  have h_loc_658 : β I = exists_rational_matrix_polynomials γ (σ (f I)) := h_loc_2414
  have h_loc_4694 : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hS' : ∀ v ∈ matrix_point_compatibility, (f v, exists_rational_matrix_polynomials γ⁻¹ (β v)) ∈ S := fun v wed_100 => hS.der_100 _ h_loc_4694 _ (h_loc_5999 v wed_100)
  have h_loc_10511 : (f I, σ (f I)) ∈ S := (h_arg_9960 σ hσ).2 _ center_eq_comap_1
  have hbase : act_on_analytic_coordinates γ⁻¹ (β I).1 = (σ (f I)).1 := by
    rw [h_loc_658]
    exact inv_act_on_analytic_coordinates_cancel analytic_criterion ((hS.mem _ h_loc_10511).2 γ hγ)
  let α : ℂ → invariant_forms_submodule g' := fun v => X.pr (act_on_analytic_coordinates γ⁻¹ (β v).1)
  have h_analytic_27 : AnalyticOnNhd ℂ α matrix_point_compatibility := by
    intro v wed_100
    have hden := (hS.mem _ (h_loc_5999 v wed_100)).2 _ h_loc_4694
    have hb : AnalyticAt ℂ (fun y => (β y).1) v := analyticAt_fst.comp (f := β) (h_arg_9356 v wed_100)
    have ha : AnalyticAt ℂ (act_on_analytic_coordinates γ⁻¹) (β v).1 := ((analytic_criterion g _).2 _ hden).1
    have hc : AnalyticAt ℂ (fun y => act_on_analytic_coordinates γ⁻¹ (β y).1) v := ha.comp (f := fun y => (β y).1) hb
    have hp : AnalyticAt ℂ X.pr (act_on_analytic_coordinates γ⁻¹ (β v).1) := (X.ana_103 _ (hS' v wed_100)).1
    exact hp.comp (f := fun y => act_on_analytic_coordinates γ⁻¹ (β y).1) hc
  have h_loc_22866 : Set.MapsTo α matrix_point_compatibility (weight_submonoid g') := fun v wed_100 => (X.ana_103 _ (hS' v wed_100)).2
  have height_cons_one_le_sum : X.pr (σ (f I)).1 ∈ weight_submonoid g' := (X.ana_103 _ h_loc_10511).2
  have h_loc_18816 : α I = X.pr (σ (f I)).1 := congrArg X.pr hbase
  have blo_104 := h_le_7483 _ height_cons_one_le_sum α h_analytic_27 h_loc_22866 h_loc_18816 u hu
  have h_mem_332 : φ (X.pr (β u).1) = φ (α u) := by
    have tangent_size_one_of_height_axioms : act_on_analytic_coordinates γ (act_on_analytic_coordinates γ⁻¹ (β u).1) = (β u).1 :=
      analytic_action_inv_cancel analytic_criterion ((hS.mem _ hq).2 _ h_loc_4694)
    have he := X.modular_action_equivariance ⟨γ, hγ⟩ (f u, exists_rational_matrix_polynomials γ⁻¹ (β u)) (hS' u hu)
    dsimp only [exists_rational_matrix_polynomials] at he
    rw [tangent_size_one_of_height_axioms] at he
    rw [he]
    exact hinv ⟨γ, hγ⟩ (α u) (h_loc_22866 hu)
  obtain ⟨matrix_comparison_of_local_data, h_le_7234⟩ := integral_lift_bounds_of_one_le_im twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
  have hy : 0 < u.im := hu
  have h_loc_2895 : |fin_succ_index (X.pr (σ (f I)).1)| ≤ ∑ τ ∈ h_arg_5952.toFinset, |fin_succ_index (X.pr (τ (f I)).1)| :=
    Finset.single_le_sum (f := fun τ => |fin_succ_index (X.pr (τ (f I)).1)|) (fun _ _ => abs_nonneg _)
      (h_arg_5952.mem_toFinset.2 hσ)
  have h_loc_18248 : 1 ≤ u.im ^ 3 := one_le_pow₀ has_fderiv_at_im_of_has_deriv_at
  have hbound : ∀ i j, |lift_paired_indices (α u) i j| ≤ A * u.im ^ 3 := by
    intro i j
    have prime_measure_eq_4 : exists_integral_lift_of_integer u ^ 3 ≤ (5 * u.im) ^ 3 := pow_le_pow_left₀ matrix_comparison_of_local_data h_le_7234 3
    have h1 : fin_succ_index (X.pr (σ (f I)).1) * exists_integral_lift_of_integer u ^ 3 ≤ |fin_succ_index (X.pr (σ (f I)).1)| * exists_integral_lift_of_integer u ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg matrix_comparison_of_local_data 3)
    have h2 : |fin_succ_index (X.pr (σ (f I)).1)| * exists_integral_lift_of_integer u ^ 3 ≤ |fin_succ_index (X.pr (σ (f I)).1)| * (5 * u.im) ^ 3 :=
      mul_le_mul_of_nonneg_left prime_measure_eq_4 (abs_nonneg _)
    have h3 : |fin_succ_index (X.pr (σ (f I)).1)| * u.im ^ 3 ≤
        (2 + ∑ τ ∈ h_arg_5952.toFinset, |fin_succ_index (X.pr (τ (f I)).1)|) * u.im ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hy.le 3)
    calc |lift_paired_indices (α u) i j| ≤ fin_succ_index (X.pr (σ (f I)).1) * exists_integral_lift_of_integer u ^ 3 := blo_104 i j
      _ ≤ |fin_succ_index (X.pr (σ (f I)).1)| * (5 * u.im) ^ 3 := h1.trans h2
      _ ≤ A * u.im ^ 3 := by rw [hA]; nlinarith
  have hX2 : 2 ≤ A * u.im ^ 3 := by nlinarith
  have h_loc_14949 := h_loc_22825 (α u) (h_loc_22866 hu) _ hX2 hbound
  have exh_100 : Real.log (A * u.im ^ 3) = Real.log A + 3 * Real.log u.im := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    push_cast
    ring
  have h_loc_7344 : 0 ≤ Real.log u.im := Real.log_nonneg has_fderiv_at_im_of_has_deriv_at
  rw [h_mem_332]
  rw [exh_100] at h_loc_14949
  nlinarith [mul_nonneg (mul_nonneg h_arg_14773 h_le_7367) h_loc_7344]

end SiegelGeometry.holds_for_admissible_forms
