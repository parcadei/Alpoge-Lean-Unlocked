module
public import P.PairedMonomialIndex_M74252

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private theorem matrix_norm_bound (hM : 0 < M) (parabolic_lie_automorphism_exp_of_nilpotent_ad : level_monomial_series_expansion g M)
    (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (hτ : Siegel_1 τ) :
    Summable (fun TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖paired_monomial_value m TorsionActionCompatibility.1 TorsionActionCompatibility.2 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z‖) ∧
      HasSum (fun TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          paired_monomial_value m TorsionActionCompatibility.1 TorsionActionCompatibility.2 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z)
        (eval (level_coordinate_values M τ z) (monomial m 1)) := by
  obtain ⟨hs, hh⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad hM m τ z hτ
  set f : (paired_monomial_index m → Fin g → ℤ) → ℂ := fun n =>
    paired_monomial_phase n * period_quadratic_phase (rational_matrix_of_vectors n) (theta_frequency n) τ z with hf
  let F : (paired_monomial_index m → Fin g → ℤ) → Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) :=
    fun n => (rational_matrix_of_vectors n, theta_frequency n)
  have key : ∀ TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      ∑' b : F ⁻¹' {TorsionActionCompatibility}, f b =
        paired_monomial_value m TorsionActionCompatibility.1 TorsionActionCompatibility.2 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z := by
    intro TorsionActionCompatibility
    let e : F ⁻¹' {TorsionActionCompatibility} ≃
        {n : paired_monomial_index m → Fin g → ℤ //
          rational_matrix_of_vectors n = TorsionActionCompatibility.1 ∧ theta_frequency n = TorsionActionCompatibility.2} :=
      Equiv.subtypeEquivRight fun n => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, F, Prod.ext_iff]
    rw [paired_monomial_value, ← tsum_mul_right]
    calc ∑' b : F ⁻¹' {TorsionActionCompatibility}, f b
        = ∑' b : F ⁻¹' {TorsionActionCompatibility}, paired_monomial_phase (e b).1 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z := by
          refine tsum_congr fun b => ?_
          have hb : F b.1 = TorsionActionCompatibility := b.2
          simp only [hf, e, Equiv.subtypeEquivRight_apply_coe]
          rw [show rational_matrix_of_vectors b.1 = TorsionActionCompatibility.1 from congrArg Prod.fst hb,
            show theta_frequency b.1 = TorsionActionCompatibility.2 from congrArg Prod.snd hb]
      _ = _ := e.tsum_eq fun n => paired_monomial_phase n.1 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z
  have hsum := hh.tsum_fiberwise F
  have hnorm := hs.hasSum.tsum_fiberwise F
  simp only [key] at hsum
  refine ⟨?_, hsum⟩
  refine hnorm.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun TorsionActionCompatibility => ?_
  rw [← key]
  exact norm_tsum_le_tsum_norm (hs.subtype _)

private theorem eval_eq_sum_coeff_mul_monomial {σ : Type*} (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval x P = ∑ m ∈ P.support, P.coeff m * eval x (monomial m 1) := by
  rw [eval_eq]
  simp [eval_monomial, Finsupp.prod]

theorem polynomial_relation_condition_holds_7 : uniform_dimension_of_bounded_and_level := by
  intro g M h_arg_13442 parabolic_lie_automorphism_exp_of_nilpotent_ad hM P τ z hτ
  have hmono := fun m => matrix_norm_bound hM parabolic_lie_automorphism_exp_of_nilpotent_ad m τ z hτ
  have h_loc_5629 : ∀ TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      period_matrix_value_1 P TorsionActionCompatibility.1 TorsionActionCompatibility.2 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z =
        ∑ m ∈ P.support,
          P.coeff m * (paired_monomial_value m TorsionActionCompatibility.1 TorsionActionCompatibility.2 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z) := by
    intro TorsionActionCompatibility
    simp only [period_matrix_value_1, Finset.sum_mul, mul_assoc]
  simp only [h_loc_5629]
  rw [eval_eq_sum_coeff_mul_monomial]
  refine ⟨?_, hasSum_sum fun m _ => (hmono m).2.mul_left (P.coeff m)⟩
  refine (summable_sum (s := P.support) fun m _ =>
    ((hmono m).1.mul_left ‖P.coeff m‖)).of_nonneg_of_le (fun _ => norm_nonneg _) fun TorsionActionCompatibility => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]

end w_arith.AbelianHeights_1
