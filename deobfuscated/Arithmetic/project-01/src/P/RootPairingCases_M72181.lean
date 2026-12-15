import Mathlib
import P.AnalyticLocalSection_M21610
import P.PolynomialContinuity_M27385
import P.PadicLieComparison_M34245
import P.ContinuousPolynomialBoundHolds_M54198
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix

private lemma differentiable_at_finset_prod_1 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) (x : E) (h : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma differentiable_at_det_of_entries_2 {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) :
    DifferentiableAt ℂ (fun w => (F w).det) x := by
  simp only [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact (differentiableAt_const _).mul
    (differentiable_at_finset_prod_1 _ (fun i w => F w (σ i) i) x fun i _ => hF _ _)

private lemma differentiable_at_adjugate_entry {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) (i j : n) :
    DifferentiableAt ℂ (fun w => (F w).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  refine differentiable_at_det_of_entries_2 (fun w => (F w).updateRow j (Pi.single i 1)) x fun a b => ?_
  by_cases h : a = j
  · subst h
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne h]
    exact hF a b

private lemma differentiable_at_inverse_entry {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) (dif_105 : (F x).det ≠ 0) (i j : n) :
    DifferentiableAt ℂ (fun w => (F w)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((differentiable_at_det_of_entries_2 F x hF).inv dif_105).mul (differentiable_at_adjugate_entry F x hF i j)

theorem root_pairing_cases : root_pairing_trichotomy_2 := by
  intro g 𝔩 τ₀ hN
  have h₀ : τ₀ ∈ exi_130 g := hN.1
  obtain ⟨co_mul_vec_eq_map_of_real_mul_vec, h_arg_539, h_arg_6675, hconv, ⟨O, hO, hdisc⟩, h_loc_20504, -⟩ := polynomial_continuity g τ₀ h₀
  obtain ⟨-, -, -, h7⟩ := padic_lie_comparison g τ₀ h₀
  obtain ⟨exists_bounded_automorphy_factor_1, -, hrank, -⟩ := h7 𝔩 hN
  let b : Module.Basis (Fin (dyadic_quadratic_valuation_bound 𝔩 τ₀)) ℂ (slice 𝔩 τ₀) := Module.finBasisOfFinrankEq ℂ _ hrank
  let E : (Fin (dyadic_quadratic_valuation_bound 𝔩 τ₀) → ℂ) →ₗ[ℂ] WittCoordinateLift g := (slice 𝔩 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  let E' : (Fin (dyadic_quadratic_valuation_bound 𝔩 τ₀) → ℂ) →L[ℂ] (Fin g → Fin g → ℂ) :=
    LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ E)
  have hle_121 : ∀ w, E' w = E w := fun w => rfl
  have h_mem_1426 : ∀ w, E w ∈ slice 𝔩 τ₀ := fun w => (b.equivFun.symm w).2
  have h_inj_151 : Function.Injective E := Subtype.val_injective.comp b.equivFun.symm.injective
  have h_cont_134 : Continuous E := E'.continuous
  have h_loc_23622 : ∀ w, (E w).IsSymm := fun w => ((exists_bounded_automorphy_factor_1 _).1 (h_mem_1426 w)).1
  have h_le_3797 : ∀ w (i j : Fin g), DifferentiableAt ℂ (fun w => E w i j) w := fun w i j =>
    differentiableAt_pi.1 (differentiableAt_pi.1 E'.differentiableAt i) j
  have hD : E ⁻¹' scaled_ball_mean_le_integral τ₀ = E ⁻¹' O := by
    ext w
    simp [hdisc, h_loc_23622 w]
  have h_loc_19411 : IsOpen (E ⁻¹' scaled_ball_mean_le_integral τ₀) := hD ▸ h_cont_134.isOpen_preimage _ hO
  have hD0 : (0 : Fin (dyadic_quadratic_valuation_bound 𝔩 τ₀) → ℂ) ∈ E ⁻¹' scaled_ball_mean_le_integral τ₀ := by
    show E 0 ∈ scaled_ball_mean_le_integral τ₀
    rw [map_zero, ← h_arg_6675]
    exact (co_mul_vec_eq_map_of_real_mul_vec τ₀ h₀).1
  have hdiff : ∀ w ∈ E ⁻¹' scaled_ball_mean_le_integral τ₀,
      DifferentiableAt ℂ (fun w (i j : Fin g) => translate_witt_lift τ₀ (E w) i j) w := by
    intro w hw
    rw [differentiableAt_pi]
    intro i
    rw [differentiableAt_pi]
    intro j
    simp only [translate_witt_lift, Matrix.add_apply]
    exact (differentiableAt_const _).add (differentiable_at_inverse_entry
      (fun w => (τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + E w) w (fun a c => (differentiableAt_const _).add (h_le_3797 w a c))
      (h_arg_539 (E w) hw).2.2 i j)
  have h_ne_zero_1236 : (τ₀ - disjoint_average_norm_dist_bounds τ₀).det ≠ 0 := by
    intro h
    have := (h_arg_539 (E 0) hD0).2.2
    rw [map_zero, add_zero, Matrix.det_nonsing_inv, h, Ring.inverse_zero] at this
    exact this rfl
  refine ⟨E ⁻¹' scaled_ball_mean_le_integral τ₀, fun w => translate_witt_lift τ₀ (E w),
    ⟨h_loc_19411, hconv.linear_preimage (E.restrictScalars ℝ), hD0, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show translate_witt_lift τ₀ (E 0) = τ₀
    rw [map_zero, ← h_arg_6675]
    exact (co_mul_vec_eq_map_of_real_mul_vec τ₀ h₀).2
  · exact fun w hw => (hdiff w hw).differentiableWithinAt
  · ext τ
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hu := h_arg_539 (E w) hw
      exact (continuous_polynomial_bound_holds g 𝔩 τ₀ hN _ hu.1).2 (by rw [hu.2.1]; exact h_mem_1426 w)
    · intro hτ
      have h_mem_2368 : τ ∈ exi_130 g := hτ.1
      have h_loc_12128 := (continuous_polynomial_bound_holds g 𝔩 τ₀ hN τ h_mem_2368).1 hτ
      have hE : E (b.equivFun ⟨co τ₀ τ, h_loc_12128⟩) = co τ₀ τ := by simp [E]
      refine ⟨b.equivFun ⟨co τ₀ τ, h_loc_12128⟩, ?_, ?_⟩
      · show E _ ∈ scaled_ball_mean_le_integral τ₀
        rw [hE]
        exact (co_mul_vec_eq_map_of_real_mul_vec τ h_mem_2368).1
      · show translate_witt_lift τ₀ (E _) = τ
        rw [hE]
        exact (co_mul_vec_eq_map_of_real_mul_vec τ h_mem_2368).2
  · obtain ⟨F, hF⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h_inj_151)
    refine ⟨fun τ => F (co τ₀ τ), (LinearMap.continuous_of_finiteDimensional F).comp_continuousOn h_loc_20504,
      fun w hw => ?_⟩
    show F (co τ₀ (translate_witt_lift τ₀ (E w))) = w
    rw [(h_arg_539 (E w) hw).2.1]
    exact LinearMap.congr_fun hF w
  · let ψ : (Fin g → Fin g → ℂ) → (Fin g → Fin g → ℂ) := fun X i j =>
      ((Matrix.of X - disjoint_average_norm_dist_bounds τ₀)⁻¹ - (τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹) i j
    have h_loc_3015 : (fun (i j : Fin g) => translate_witt_lift τ₀ (E 0) i j) = τ₀ := by
      rw [map_zero, ← h_arg_6675, (co_mul_vec_eq_map_of_real_mul_vec τ₀ h₀).2]
    have h_diff_43 : DifferentiableAt ℂ ψ (fun (i j : Fin g) => translate_witt_lift τ₀ (E 0) i j) := by
      rw [differentiableAt_pi]
      intro i
      rw [differentiableAt_pi]
      intro j
      simp only [ψ, Matrix.sub_apply]
      refine DifferentiableAt.sub ?_ (differentiableAt_const _)
      refine differentiable_at_inverse_entry (fun X => Matrix.of X - disjoint_average_norm_dist_bounds τ₀) _ (fun a c => ?_) ?_ i j
      · simp only [Matrix.sub_apply, Matrix.of_apply]
        exact DifferentiableAt.sub (by fun_prop) (differentiableAt_const _)
      · rw [h_loc_3015]
        exact h_ne_zero_1236
    have hcomp : ψ ∘ (fun w (i j : Fin g) => translate_witt_lift τ₀ (E w) i j) =ᶠ[nhds 0] E' := by
      filter_upwards [h_loc_19411.mem_nhds hD0] with w hw
      show (co τ₀ (translate_witt_lift τ₀ (E w)) : Fin g → Fin g → ℂ) = E w
      rw [(h_arg_539 (E w) hw).2.1]
    have key : (fderiv ℂ ψ (fun (i j : Fin g) => translate_witt_lift τ₀ (E 0) i j)).comp
        (fderiv ℂ (fun w (i j : Fin g) => translate_witt_lift τ₀ (E w) i j) 0) = E' := by
      rw [← fderiv_comp 0 h_diff_43 (hdiff 0 hD0), hcomp.fderiv_eq, E'.fderiv]
    intro v v' h
    have := congrArg (fderiv ℂ ψ (fun (i j : Fin g) => translate_witt_lift τ₀ (E 0) i j)) h
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, key] at this
    exact h_inj_151 this

end SiegelGeometry
