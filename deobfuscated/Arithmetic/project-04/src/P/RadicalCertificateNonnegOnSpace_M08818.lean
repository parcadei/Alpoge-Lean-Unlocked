import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

section
open Hyperbolic_1
open scoped ContDiff

theorem cont_diff_radial_function (m : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (exists_bounded_radical_certificate : Space_1 m → ℝ) := by
  have h : (exists_bounded_radical_certificate : Space_1 m → ℝ) = fun z => ∑ i, ‖z i‖ ^ 2 := rfl
  rw [h]
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem radical_certificate_nonneg_on_space {m : ℕ} (w : Space_1 m) : 0 ≤ exists_bounded_radical_certificate w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem deriv_log_add (δ : ℝ) :
    deriv (fun t : ℝ => Real.log (δ + t)) = fun t => (δ + t)⁻¹ := by
  funext t
  rw [deriv_comp_const_add Real.log δ t, Real.deriv_log]

theorem second_derivative_log_shift (δ t : ℝ) (h : δ + t ≠ 0) :
    deriv (deriv (fun t : ℝ => Real.log (δ + t))) t = -((δ + t) ^ 2)⁻¹ := by
  rw [deriv_log_add]
  have h2 : HasDerivAt (fun s : ℝ => (δ + s)⁻¹) (-1 / (δ + t) ^ 2) t :=
    ((hasDerivAt_id' t).const_add δ).inv h
  rw [h2.deriv]
  ring

theorem norm_dot_product_sq_le_1 {m : ℕ} (w u : Space_1 m) :
    ‖star w ⬝ᵥ u‖ ^ 2 ≤ exists_bounded_radical_certificate w * exists_bounded_radical_certificate u := by
  have h1 : ‖star w ⬝ᵥ u‖ ≤ ∑ i, ‖w i‖ * ‖u i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  calc ‖star w ⬝ᵥ u‖ ^ 2 ≤ (∑ i, ‖w i‖ * ‖u i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i, ‖w i‖ ^ 2) * ∑ i, ‖u i‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem regularized_log_estimate (hL : matrix_analyticity_hypothesis) {n m : ℕ} (δ : ℝ) (hδ : 0 < δ) (g : Space_1 n → Space_1 m)
    (y : Space_1 n) (hg : AnalyticAt ℂ g y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + exists_bounded_radical_certificate (g z))) y ∧ ∀ v,
      mem_weight_subgroup_of_block_diagonal (fun z => Real.log (δ + exists_bounded_radical_certificate (g z))) y v =
        exists_bounded_radical_certificate (fderiv ℂ g y v) / (δ + exists_bounded_radical_certificate (g y)) -
          ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 / (δ + exists_bounded_radical_certificate (g y)) ^ 2 := by
  have hpos : ∀ w : Space_1 m, δ + exists_bounded_radical_certificate w ≠ 0 := fun w => by
    have := radical_certificate_nonneg_on_space w
    exact ne_of_gt (by linarith)
  have h_loc_15538 : ∀ (k : WithTop ℕ∞) (s : ℝ), δ + s ≠ 0 →
      ContDiffAt ℝ k (fun t : ℝ => Real.log (δ + t)) s := fun k s hs =>
    (contDiffAt_const.add contDiffAt_id).log hs
  have hF : ∀ (k : WithTop ℕ∞) (w : Space_1 m),
      ContDiffAt ℝ k (fun w : Space_1 m => Real.log (δ + exists_bounded_radical_certificate w)) w := fun k w =>
    (contDiffAt_const.add (cont_diff_radial_function m).contDiffAt).log (hpos w)
  have hcomp : (fun z => Real.log (δ + exists_bounded_radical_certificate (g z))) =
      (fun w : Space_1 m => Real.log (δ + exists_bounded_radical_certificate w)) ∘ g := rfl
  constructor
  · have h_loc_23712 : ContDiffAt ℝ ∞ g y := hg.contDiffAt.restrict_scalars ℝ
    exact (hF ∞ (g y)).comp y h_loc_23712
  · intro v
    rw [hcomp, hL.2.1 (Space_1 n) (Space_1 m) _ g y v (hF 2 (g y)) hg]
    have h3 := hL.2.2.1 (Space_1 m) (fun t : ℝ => Real.log (δ + t)) exists_bounded_radical_certificate (g y) (fderiv ℂ g y v)
      ((cont_diff_radial_function m).contDiffAt) (h_loc_15538 2 _ (hpos (g y)))
    have h4 := hL.2.2.2 m (g y) (fderiv ℂ g y v)
    have h5 : (fun w : Space_1 m => Real.log (δ + exists_bounded_radical_certificate w)) =
        (fun t : ℝ => Real.log (δ + t)) ∘ exists_bounded_radical_certificate := rfl
    rw [h5, h3, second_derivative_log_shift δ _ (hpos (g y)), deriv_log_add, h4.1, h4.2]
    ring

theorem smooth_log_energy_nonnegative_form (hL : matrix_analyticity_hypothesis) {n : ℕ} (δ : ℝ) (hδ : 0 < δ) {ι : Type} [Fintype ι]
    (G : Space_1 n → ι → ℂ) (y : Space_1 n) (hG : ∀ i, AnalyticAt ℂ (fun z => G z i) y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + exists_bounded_radical_certificate (G z))) y ∧
      ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal (fun z => Real.log (δ + exists_bounded_radical_certificate (G z))) y v := by
  set e := Fintype.equivFin ι
  set g : Space_1 n → Space_1 (Fintype.card ι) := fun z k => G z (e.symm k) with h_arg_11927
  have hg : AnalyticAt ℂ g y := AnalyticAt.pi fun k => hG (e.symm k)
  have hsum : (fun z => Real.log (δ + exists_bounded_radical_certificate (G z))) = fun z => Real.log (δ + exists_bounded_radical_certificate (g z)) := by
    funext z
    congr 2
    exact Fintype.sum_equiv e _ _ fun i => by simp [h_arg_11927]
  rw [hsum]
  obtain ⟨h1, h2⟩ := regularized_log_estimate hL δ hδ g y hg
  refine ⟨h1, fun v => ?_⟩
  rw [h2 v]
  have hN := radical_certificate_nonneg_on_space (g y)
  have hU := radical_certificate_nonneg_on_space (fderiv ℂ g y v)
  have hcs := norm_dot_product_sq_le_1 (g y) (fderiv ℂ g y v)
  have hD : 0 < δ + exists_bounded_radical_certificate (g y) := by linarith
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hD]
  have hs : ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 ≤ (δ + exists_bounded_radical_certificate (g y)) * exists_bounded_radical_certificate (fderiv ℂ g y v) := by
    nlinarith
  calc ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 * (δ + exists_bounded_radical_certificate (g y))
      ≤ (δ + exists_bounded_radical_certificate (g y)) * exists_bounded_radical_certificate (fderiv ℂ g y v) * (δ + exists_bounded_radical_certificate (g y)) :=
        mul_le_mul_of_nonneg_right hs hD.le
    _ = exists_bounded_radical_certificate (fderiv ℂ g y v) * (δ + exists_bounded_radical_certificate (g y)) ^ 2 := by ring

theorem log_norm_linear_form_formula (hL : matrix_analyticity_hypothesis) {n : ℕ} (δ : ℝ) (hδ : 0 < δ) (l : Space_1 n → ℂ)
    (y : Space_1 n) (hl : AnalyticAt ℂ l y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + ‖l z‖ ^ 2)) y ∧ ∀ v,
      mem_weight_subgroup_of_block_diagonal (fun z => Real.log (δ + ‖l z‖ ^ 2)) y v =
        δ * ‖fderiv ℂ l y v‖ ^ 2 / (δ + ‖l y‖ ^ 2) ^ 2 := by
  set g : Space_1 n → Space_1 1 := fun z _ => l z with h_arg_11927
  have hg : AnalyticAt ℂ g y := AnalyticAt.pi fun _ => hl
  have hn : ∀ z, exists_bounded_radical_certificate (g z) = ‖l z‖ ^ 2 := fun z => by simp [exists_bounded_radical_certificate, h_arg_11927]
  have hsum : (fun z => Real.log (δ + ‖l z‖ ^ 2)) = fun z => Real.log (δ + exists_bounded_radical_certificate (g z)) := by
    funext z
    rw [hn]
  have hd : fderiv ℂ g y = ContinuousLinearMap.pi fun _ => fderiv ℂ l y :=
    fderiv_pi fun _ => hl.differentiableAt
  rw [hsum]
  obtain ⟨h1, h2⟩ := regularized_log_estimate hL δ hδ g y hg
  refine ⟨h1, fun v => ?_⟩
  rw [h2 v, hn, hd]
  have hD : 0 < δ + ‖l y‖ ^ 2 := by positivity
  simp only [exists_bounded_radical_certificate, dotProduct, Fin.sum_univ_one, ContinuousLinearMap.pi_apply, Pi.star_apply,
    h_arg_11927, norm_mul, norm_star, mul_pow]
  field_simp
  ring

end

theorem analytic_estimate : core_reduction_condition_2 := by
  intro K n y δ hδ
  exact ⟨fun ι _ G hG => smooth_log_energy_nonnegative_form K.mem_weight_subgroup_of_block_diagonal δ hδ G y hG,
    fun l hl => log_norm_linear_form_formula K.mem_weight_subgroup_of_block_diagonal δ hδ l y hl⟩

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
