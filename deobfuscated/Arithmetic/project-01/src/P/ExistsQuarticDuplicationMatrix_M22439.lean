import P.ExistsMultipleOfEigenvalueMem_M99354
import P.TrdegOfIndependentCoordinatePolynomial_M23399
import P.ProportionalOfTorsion_M98879
set_option autoImplicit false

noncomputable section
open Filter Topology
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace AnalyticContinuity_4
variable {m n N : ℕ} {p : E n → E N} {τ : E m → E n} {q : E m → E N} {y : E m}

theorem exists_quartic_duplication_matrix (h : parametrized_analytic_family_condition p (τ y)) (hq : AnalyticAt ℂ q y) (q0 : q y ≠ 0) (scaled_matrix_product_expansion : ContinuousAt τ y)
    (e : ∀ᶠ z in 𝓝 y, ∃ t : ℂ, q z = t • p (τ z)) :
    AnalyticAt ℂ τ y ∧ ∃ s : E m → ℂ, AnalyticAt ℂ s y ∧ ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p (τ z) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (exists_minor_with_bounded_coordinates_1.nz h)
  have c' : ContinuousAt (fun z => p (τ z) i) y := (continuous_apply i).continuousAt.comp (h.1.continuousAt.comp scaled_matrix_product_expansion)
  obtain ⟨r, hr⟩ : ∃ r : E m → ℂ, r = fun z => q z i / p (τ z) i := ⟨_, rfl⟩
  have rc : ContinuousAt r y := hr ▸ ((continuous_apply i).continuousAt.comp hq.continuousAt).div c' hi
  have eval_append_rename_right : ∀ᶠ z in 𝓝 y, r z • p (τ z) = q z := by
    filter_upwards [e, c'.eventually_ne hi] with z ⟨t, ht⟩ n0
    have : r z = t := by
      rw [hr]
      show q z i / _ = t
      rw [ht, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ n0]
    rw [this]
    exact ht.symm
  have tendsto_inv_pow_at_top_zero : r y ≠ 0 := fun z => q0 (by rw [← eval_append_rename_right.self_of_nhds, z, zero_smul])
  have a := exists_minor_with_bounded_coordinates_1.lift (F := fun u : ℂ × E n => u.1 • p u.2) (g := fun z => (r z, τ z))
    (analyticAt_fst.smul (h.1.comp_of_eq analyticAt_snd rfl)) ?_ (rc.prodMk scaled_matrix_product_expansion) hq eval_append_rename_right
  · exact ⟨analyticAt_snd.comp a, r, analyticAt_fst.comp a, (rc.eventually_ne tendsto_inv_pow_at_top_zero).and (eval_append_rename_right.mono fun _ => Eq.symm)⟩
  intro v wed_100
  have d := (hasFDerivAt_fst (𝕜 := ℂ) (p := (r y, τ y))).smul
    (HasFDerivAt.comp (r y, τ y) (f := Prod.snd) h.1.differentiableAt.hasFDerivAt hasFDerivAt_snd)
  have := h.2 v.1 (r y • v.2) (by
    rw [map_smul, add_comm]
    exact (congrArg (· v) d.fderiv).symm.trans wed_100)
  exact Prod.ext this.1 ((smul_eq_zero.1 this.2).resolve_left tendsto_inv_pow_at_top_zero)

open first_variable_not_mem_ideal in
theorem sum_eval_partial_derivatives (h : parametrized_analytic_family_condition p (τ y)) (hq : AnalyticAt ℂ q y) (hτ : AnalyticAt ℂ τ y)
    (t : ∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), q z = a • p (τ z) + fderiv ℂ p (τ z) u) :
    AnalyticAt ℂ (fun z => eval_and_directional_vanish_of_mem_span p (fun _ => q z) (τ z)) y := by
  have hp : AnalyticAt ℂ (fun z => p (τ z)) y := h.1.comp hτ
  let M : E m → transform_compatible n := fun z => Matrix.of fun j l => OrthogonalTripotentDecomposition (p (τ y)) (p (τ z)) (exists_polynomial_eval_sum_det p (τ y) l) (exists_polynomial_eval_sum_det p (τ z) j)
  have hM : ∀ i j, ContDiffAt ℂ ω (M · i j) y := fun i j =>
    cont_diff_at_tripotent_component hp (nz h) (f := fun z => exists_polynomial_eval_sum_det p (τ z) i) ((analytic_at_coordinate_derivative h.1 i).comp hτ) _
  have d : (M y).det ≠ 0 := det_eq_vandermonde_sum h
  have a : ContDiffAt ℂ ω (fun z => (fun l => OrthogonalTripotentDecomposition (p (τ y)) (p (τ z)) (exists_polynomial_eval_sum_det p (τ y) l) (q z)) ᵥ* (M z)⁻¹) y :=
    contDiffAt_pi.2 (cont_diff_at_vec_mul_inv hM d (b := fun z l => OrthogonalTripotentDecomposition (p (τ y)) (p (τ z)) (exists_polynomial_eval_sum_det p (τ y) l) (q z)) fun l => cont_diff_at_tripotent_component hp (nz h) hq _)
  refine a.analyticAt.congr ?_
  filter_upwards [t, hτ.continuousAt.eventually (first_variable_not_mem_ideal.ev h), (cont_diff_at_det hM).continuousAt.eventually_ne d,
    (cont_diff_at_bilinear_form (p (τ y)) hp).continuousAt.eventually_ne (bilinear_self_pos (nz h)).ne'] with z ⟨c, u, e⟩ i d r
  refine ((homogeneous_eval_ne_zero_and_place d _ u).2 (funext fun l => ?_)).trans ((homogeneous_eval_ne_zero_and_place (det_eq_vandermonde_sum i) _ u).2 (funext fun l => ?_)).symm
  · rw [e]
    exact tripotent_decomposition_sum_1 r _ _ c u
  · show analytic_pairing_at (p (τ z)) (q z) _ = _
    rw [e]
    exact tripotent_decomposition_sum_1 (bilinear_self_pos (nz i)).ne' _ _ c u

end AnalyticContinuity_4

theorem analytic_continuity_of_regularity : elimination_analytic_regularity → analytic_section_differentiability_condition → analytic_at_of_tangent_span := fun _ _ _ _ _ _ _ _ _ h hq =>
  ⟨fun scaled_matrix_product_expansion q0 e => AnalyticContinuity_4.exists_quartic_duplication_matrix h hq q0 scaled_matrix_product_expansion (((hq.continuousAt.eventually_ne q0).and e).mono fun _ a => exists_minor_with_bounded_coordinates_1.proportional_of_torsion a.1 a.2),
    AnalyticContinuity_4.sum_eval_partial_derivatives h hq⟩

end ProjectiveVarieties_1.centralizes_rational_vector
