module
public import P.UltrafilterScaleOfBounds_M44372
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.GaloisProfileBaseChangeBound_M70160
public import P.ProfileBoundOfMeasurableBounded_M18728
public import P.GaloisMeasureCondition_M45469
public import P.ModulusGrowthEstimate_M40170
public import P.BaseChangeBoundMono_M14498
public import P.EvalWeightedHomogeneousScale_M55214
public import P.ConjugateProjectorIntertwining_M38376
public import P.LeFourthRootOfPowLe_M35224
public import P.WindowWeightMemUnitInterval_M09885

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.ValuativeRankOneBounds

private theorem base_change_compatibility_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition)
    {S : ℝ} (hS : 0 ≤ S) (h : ℕ) (β : L ≃ₐ[ℚ] L) {q : ℕ} [NeZero q] (ℓ h₀ l : ℝ) (j : ℤ) {B e : ℝ}
    (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => profile_sequence fun μ =>
      (conjugate_projector_intertwining (2 ^ h) α (log_interval_term (fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ)) (1 / 20)
        h₀ l j j μ)).toNNReal) β (fun _ => q) B e := by
  have h_loc_24996 : (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => profile_sequence fun μ =>
      (conjugate_projector_intertwining (2 ^ h) α (log_interval_term (fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ)) (1 / 20)
        h₀ l j j μ)).toNNReal) = 0 := by
    funext P α n μ
    simp only [LogIntegrability_1.log_interval_term_diag, conjugate_projector_intertwining, profile_sequence, mul_zero, zero_sub]
    split_ifs <;> simp
  rw [h_loc_24996]
  intro X _
  exact (w.prime_weight_estimate_zero ω hS 1 _).mono hB he

set_option maxHeartbeats 800000 in
theorem polynomial_scale_comparison_1 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : galois_profile_base_change_bound L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (g : FiniteSetWithZeroAndFinset) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd : ℝ)
      (j₁ j₂ : ℤ),
      w.local_ball_estimate κ ω g Lp m h k Y ℓ S G wd → polynomial_scale_bound κ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.ball_scale_bound Lp / 2 * Real.exp (((j₂ : ℝ) + log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => profile_sequence fun μ =>
          (conjugate_projector_intertwining (2 ^ h) α (log_interval_term ((fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ))) (1 / 20)
            ((m : ℝ) ^ 40)⁻¹ (g.ball_scale_bound Lp / 2) j₁ j₂ μ)).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * (Real.log q * (∫ μ, log_interval_term ((fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ)))
            (1 / 20) ((m : ℝ) ^ 40)⁻¹ (g.ball_scale_bound Lp / 2) j₁ j₂ μ) +
          g.ball_scale_bound Lp / 2 * Real.exp (((j₂ : ℝ) + log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ))
        ((m : ℝ) ^ 30)⁻¹ := by
  obtain ⟨c, hc⟩ := exists_ultrafilter_interval_constants L hP
  refine ⟨c + 50, by omega, ?_⟩
  intro w ω β g Lp m h k Y q _ ℓ S G wd j₁ j₂ h_loc_8440 contains_special_linear_2 hj₁ hj₁₂ htop
  have hR := h_loc_8440.1
  have hreg : w.UltrafilterScale ω S G := h_loc_8440.ultrafilter_scale_of_bounds
  rcases hj₁₂.lt_or_eq with hlt | heq
  swap
  · subst heq
    have hj0 : 0 ≤ g.ball_scale_bound Lp := by
      unfold FiniteSetWithZeroAndFinset.ball_scale_bound FiniteSetWithZeroAndFinset.finite_ball_bound
      have := g.beta_condition
      positivity
    have h_ne_zero_134 : (0 : ℝ) ≤ 200 * ℓ := by linarith [hR.log_bound_3]
    have tan_101 : (0 : ℝ) ≤ Real.log q := Real.log_natCast_nonneg q
    refine base_change_compatibility_bound w ω (by linarith [hR.ultrafilter_scale_of_bounds.1]) h β _ _ _ j₁ ?_ (by positivity)
    simp only [LogIntegrability_1.log_interval_term_diag, integral_zero, mul_zero, zero_add]
    positivity
  set h₀ : ℝ := ((m : ℝ) ^ 40)⁻¹ with hh₀
  set ρ : ℕ := log_scale_index (1 / 20) h₀ with hρ
  set j₀ : ℝ := g.ball_scale_bound Lp with degree_budget
  set T : ℝ := 4 * ((m : ℝ) ^ 2 * wd) with hT
  set t : ℝ := j₀ / 2 * Real.exp (((j₂ : ℝ) + ρ) * h₀) with ht
  set φ : ℝ → ℝ := log_interval_term (fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ)) (1 / 20) h₀
    (j₀ / 2) j₁ j₂ with hφ
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h_loc_16733 : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have h_loc_11644 : (m : ℝ) ^ 400 ≤ S := (pow_le_pow_right₀ hm1 (by omega)).trans hR.bound_refl
  have hS : (100 : ℝ) ≤ S := hR.ultrafilter_scale_of_bounds.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_loc_8925 : (m : ℝ) ≤ S := (le_self_pow₀ hm1 (by norm_num)).trans h_loc_11644
  have hℓ : (200 : ℝ) ≤ ℓ := hR.log_bound_3
  have coefficient_norm_4 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have h_loc_4295 : (200 * ℓ) ^ c ≤ (m : ℝ) := (pow_le_pow_right₀ coefficient_norm_4 (by omega)).trans hR.log_sum_identity
  have h_le_3233 : ℓ ≤ (m : ℝ) := by
    have := (le_self_pow₀ coefficient_norm_4 (by omega : c + 50 ≠ 0)).trans hR.log_sum_identity
    linarith
  have h_le_6265 := hR.log_estimate_5
  have h_le_4430 : Real.log m ≤ ℓ := (Real.log_le_log hm0 h_loc_8925).trans h_le_6265
  have h_loc_20490 : (h : ℝ) ≤ 10 * ℓ := LogIntegrability_1.dyadic_height_le_log hm0 (by linarith) hR.generated_subring_le h_le_4430
  have hpr : 1 ≤ g.finite_ball_bound Lp := by
    unfold FiniteSetWithZeroAndFinset.finite_ball_bound
    exact Real.one_le_exp (by have := g.inv_sq_pos; positivity)
  have h_loc_17689 : (1 : ℝ) ≤ S ^ (c + 50) := one_le_pow₀ hS1
  have h_le_7395 : S ^ (c + 50) ≤ j₀ := by
    have h1 : S ^ (c + 50) ≤ (S * g.finite_ball_bound Lp) ^ (c + 50) :=
      pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hpr) _
    have h2 := hR.finite_sum_log_bound
    have h3 : g.β ≤ j₀ := by
      rw [degree_budget]; unfold FiniteSetWithZeroAndFinset.ball_scale_bound; exact le_mul_of_one_le_right g.beta_condition.le hpr
    linarith
  have h_lt_867 : S ^ 50 ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
  have h_loc_20361 : (100 : ℝ) ^ 50 ≤ S ^ 50 := pow_le_pow_left₀ (by norm_num) hS 50
  have h_le_6056 : 1 ≤ j₀ / 2 := by norm_num at h_loc_20361; linarith
  have h_lt_281 : 0 < j₀ / 2 := by linarith
  have h_loc_20569 : (0 : ℝ) ≤ j₂ := by exact_mod_cast hj₁.trans hj₁₂
  have h_le_5400 : 1 ≤ Real.exp (((j₂ : ℝ) + ρ) * h₀) :=
    Real.one_le_exp (by positivity)
  have integral_polynomial_relation_holds : j₀ / 2 ≤ t := le_mul_of_one_le_right h_lt_281.le h_le_5400
  have exc_101 : 0 ≤ t := by linarith
  have htS : S ^ 50 / 2 ≤ t := by linarith
  have htT : t ≤ T := htop
  have polynomial_relation_iff : 2 ≤ T := by norm_num at h_loc_20361; linarith
  have hle_120 : T ^ 4 ≤ G := hR.fourth_pow_le_power
  have h_loc_3903 : Real.log T ≤ ℓ := by
    have h1 : Real.log (T ^ 4) ≤ Real.log G := Real.log_le_log (by positivity) hle_120
    rw [Real.log_pow] at h1
    have h2 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have := hR.logarithmic_upper_bound
    push_cast at h1
    linarith
  have h_loc_9003 : ((j₂ : ℝ) + ρ) * h₀ ≤ ℓ := by
    have h1 : Real.exp (((j₂ : ℝ) + ρ) * h₀) ≤ T :=
      calc Real.exp (((j₂ : ℝ) + ρ) * h₀) ≤ j₀ / 2 * Real.exp (((j₂ : ℝ) + ρ) * h₀) :=
            le_mul_of_one_le_left (Real.exp_pos _).le h_le_6056
        _ ≤ T := htT
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    linarith
  have hD0 : (0 : ℝ) ≤ (((j₂ - j₁ : ℤ) : ℝ)) := by exact_mod_cast sub_nonneg.mpr hj₁₂
  have h_le_3096 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ ℓ * (m : ℝ) ^ 40 := by
    have h1 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ (j₂ : ℝ) + ρ := by
      push_cast
      have : (0 : ℝ) ≤ j₁ := by exact_mod_cast hj₁
      have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
      linarith
    calc (((j₂ - j₁ : ℤ) : ℝ)) ≤ (j₂ : ℝ) + ρ := h1
      _ = ((j₂ : ℝ) + ρ) * h₀ * (m : ℝ) ^ 40 := by rw [hh₀, inv_mul_cancel_right₀ h_loc_16733.ne']
      _ ≤ ℓ * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right h_loc_9003 h_loc_16733.le
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra eva_108
    rw [Finset.not_nonempty_iff_eq_empty] at eva_108
    have := ω.sum_fiber_eq_sum_sigma
    rw [eva_108, Finset.sum_empty] at this
    norm_num at this
  have h_loc_5707 := hR.thin
  have hTS : 1 ≤ T * S := one_le_mul_of_one_le_of_one_le (by linarith) hS1
  have h_le_1102 : S ^ (c + 50) ≤ (T * S) ^ (c + 50) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith)) _
  have h_le_3713 : (T * S) ^ (c + 50) ≤ (Y : ℝ) := hR.scale_le
  have h_le_6454 : (1 : ℝ) ≤ Y := by linarith
  have h_loc_19448 : ∀ P ∈ ω.S, (Y : ℝ) < P ∧ (P : ℝ) ≤ 2 * Y := by
    intro P hP
    obtain ⟨h1, h2⟩ := h_loc_5707 P hP
    refine ⟨by exact_mod_cast h1, h2.trans ?_⟩
    have : (S ^ (c + 50))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_loc_17689
    calc (Y : ℝ) * (1 + (S ^ (c + 50))⁻¹) ≤ Y * (1 + 1) := by gcongr
      _ = 2 * Y := by ring
  have h_loc_3706 : Real.log Y ≤ ℓ :=
    (Real.log_le_log (by linarith) (h_loc_19448 P₀ hP₀).1.le).trans (hR.log_prime_pow_le_sq P₀ hP₀)
  obtain ⟨h_loc_10351, h_loc_3603⟩ := contains_special_linear_2
  have h_le_6392 : (Y : ℝ) * (T * S) ^ (c + 50) ≤ q := by
    have := h_loc_10351 P₀ hP₀
    rw [pow_one] at this
    exact (mul_le_mul_of_nonneg_right (h_loc_19448 P₀ hP₀).1.le (by positivity)).trans this
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := (one_le_mul_of_one_le_of_one_le h_le_6454 (one_le_pow₀ hTS)).trans h_le_6392
  have h_le_5005 : 0 ≤ Real.log q := Real.log_nonneg tangent_size_one_of_height_axioms
  have integral_polynomial_data_1 : 4 * S ^ 20 ≤ (T * S) ^ (c + 50) :=
    calc 4 * S ^ 20 ≤ S * S ^ 20 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = S ^ 21 := by ring
      _ ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
      _ ≤ (T * S) ^ (c + 50) := h_le_1102
  have h_loc_3991 : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ 1 * S ^ 20 ≤ q := by
    intro P hP
    have h1 := h_loc_10351 P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    rw [pow_one] at h1 ⊢
    calc 4 * (P : ℝ) * S ^ 20 = P * (4 * S ^ 20) := by ring
      _ ≤ P * (T * S) ^ (c + 50) := mul_le_mul_of_nonneg_left integral_polynomial_data_1 hP0
      _ ≤ q := h1
  obtain ⟨h_loc_3045, D₁, h_le_7410, h_le_6526, h_loc_22856⟩ := LogIntegrability_1.exists_log_modulus_increment (q := q) (h := h) tangent_size_one_of_height_axioms hS1 (by linarith) h_le_6265 h_loc_20490
  set q₁ : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * h) with hq₁
  have : NeZero q₁ := ⟨by
    intro h0
    have : (q₁ : ℝ) = 0 := by exact_mod_cast h0
    linarith⟩
  set z : ℝ := Real.log q₁ with hz
  have h_loc_8439 : 0 ≤ z := by rw [h_loc_22856]; linarith
  have h_le_5656 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h_le_3233 2
    calc (m : ℝ) * ℓ ^ 2 ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left this hm0.le
      _ = (m : ℝ) ^ 3 := by ring
  have hz2 : z ≤ 2 * (m : ℝ) ^ 3 := by
    rw [h_loc_22856]
    have : 420 * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h_le_3233 2
      calc 420 * ℓ ^ 2 ≤ 420 * (m : ℝ) ^ 2 := by linarith
        _ ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (m : ℝ) ^ 3 := by ring
    linarith
  have h_loc_15729 : 2 * (m : ℝ) ^ 3 ≤ S := by
    calc 2 * (m : ℝ) ^ 3 ≤ m * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (m : ℝ) ^ 4 := by ring
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := h_loc_11644
  have hd : (Fintype.card w.D : ℝ) ≤ m := (w.card_domain_le_bound).trans (h_loc_8440.2.2.trans h_le_3233)
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_lt_573 : (Fintype.card w.D : ℝ) * z ≤ S := by
    have h1 : (Fintype.card w.D : ℝ) * z ≤ m * (2 * (m : ℝ) ^ 3) :=
      mul_le_mul hd hz2 h_loc_8439 hm0.le
    have h2 : (m : ℝ) * (2 * (m : ℝ) ^ 3) ≤ (m : ℝ) ^ 400 := by
      have h5 : (m : ℝ) * (2 * (m : ℝ) ^ 3) ≤ (m : ℝ) ^ 5 := by
        have : (2 : ℝ) * (m : ℝ) ^ 4 ≤ m * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        nlinarith [this]
      exact h5.trans (pow_le_pow_right₀ hm1 (by norm_num))
    linarith
  have hdi_100 : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    (mul_le_mul_of_nonneg_left h_loc_3603 has_matrix_derivative_at_ratio).trans h_loc_8440.ultrascale_bounds
  have h_loc_18101 : w.EncodingSizeBounds ω S 1 (fun _ : Unit => q₁) := fun _ =>
    ⟨h_lt_573, fun P hP => (h_loc_3991 P hP).trans h_loc_3045⟩
  have h_loc_15316 : w.EncodingSizeBounds ω S 1 (fun _ : Fin (2 ^ h) => q) := fun _ =>
    ⟨hdi_100, h_loc_3991⟩
  obtain ⟨b, h_lt_1018, h_arg_14558, h_loc_11041, h_loc_16624⟩ := LogIntegrability_1.exists_nat_scale_bounds h_le_6454 hS hℓ h_loc_3706 h_le_6265
  have : NeZero b := ⟨h_lt_1018.ne'⟩
  have h_loc_1308 : ∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b := by
    intro P hP
    have h1 := (h_loc_19448 P hP).2
    calc 8 * (P : ℝ) * S ^ 21 ≤ 8 * (2 * Y) * S ^ 21 := by gcongr
      _ = 16 * Y * S ^ 21 := by ring
      _ ≤ b := h_arg_14558
  have h_le_972 : b ≤ q₁ := by
    have h1 : (2 : ℝ) ^ 25 * S ^ 21 ≤ (T * S) ^ (c + 50) := by
      have h4 : (100 : ℝ) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS 4
      calc (2 : ℝ) ^ 25 * S ^ 21 ≤ S ^ 4 * S ^ 21 :=
            mul_le_mul_of_nonneg_right (by norm_num at h4 ⊢; linarith) (by positivity)
        _ = S ^ 25 := by ring
        _ ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
        _ ≤ (T * S) ^ (c + 50) := h_le_1102
    have h2 : (b : ℝ) ≤ q₁ :=
      calc (b : ℝ) ≤ 2 ^ 25 * Y * S ^ 21 := h_loc_11041
        _ = Y * (2 ^ 25 * S ^ 21) := by ring
        _ ≤ Y * (T * S) ^ (c + 50) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ q := h_le_6392
        _ ≤ q₁ := h_loc_3045
    exact_mod_cast h2
  have h_lt_445 : 0 < h₀ := by positivity
  have h_le_4267 : h₀ ≤ (1 / 20) ^ 2 / 100 := by
    calc h₀ ≤ ((10 : ℝ) ^ 6)⁻¹ := inv_anti₀ (by norm_num) (hm.trans (le_self_pow₀ hm1 (by norm_num)))
      _ ≤ (1 / 20) ^ 2 / 100 := by norm_num
  have h_loc_3728 : (200 * ℓ) ^ c ≤ S ^ ((1 : ℝ) / 4) := by
    apply LogIntegrability_1.le_fourth_root_of_pow_le_1 (by positivity)
    calc ((200 * ℓ) ^ c) ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h_loc_4295 4
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := h_loc_11644
  have h_mem_2232 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ √S := by
    rw [Real.le_sqrt hD0 (by linarith)]
    have : ℓ * (m : ℝ) ^ 40 ≤ (m : ℝ) ^ 41 :=
      calc ℓ * (m : ℝ) ^ 40 ≤ m * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right h_le_3233 h_loc_16733.le
        _ = (m : ℝ) ^ 41 := by ring
    calc (((j₂ - j₁ : ℤ) : ℝ)) ^ 2 ≤ ((m : ℝ) ^ 41) ^ 2 := pow_le_pow_left₀ hD0 (h_le_3096.trans this) 2
      _ = (m : ℝ) ^ 82 := by ring
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := h_loc_11644
  have hSc : S ^ c ≤ j₀ / 2 * Real.exp (j₁ * h₀) := by
    have h1 : 1 ≤ Real.exp (j₁ * h₀) := Real.one_le_exp (by
      have : (0 : ℝ) ≤ j₁ := by exact_mod_cast hj₁
      positivity)
    have h2 : S ^ c * 2 ≤ S ^ (c + 50) := by
      rw [pow_add]
      have : (2 : ℝ) ≤ S ^ 50 := by norm_num at h_loc_20361; linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    calc S ^ c ≤ j₀ / 2 := by linarith
      _ ≤ j₀ / 2 * Real.exp (j₁ * h₀) := le_mul_of_one_le_right h_lt_281.le h1
  have htY : t ^ c ≤ (Y : ℝ) :=
    (pow_le_pow_left₀ exc_101 (htT.trans (le_mul_of_one_le_right (by linarith) hS1)) c).trans
      ((pow_le_pow_right₀ hTS (by omega)).trans h_le_3713)
  have h_le_4013 : t ^ 4 ≤ G := (pow_le_pow_left₀ exc_101 htT 4).trans hle_120
  have h_loc_12752 : ω.BoundedFiltration (t ^ c) (Real.exp (200 * ℓ)) := by
    intro P hP
    refine ⟨htY.trans (h_loc_19448 P hP).1.le, ?_⟩
    have h_lt_117 : (0 : ℝ) < P := by have := (h_loc_19448 P hP).1; linarith
    rw [← Real.log_le_iff_le_exp h_lt_117]
    have := hR.log_prime_pow_le_sq P hP
    linarith
  have h_loc_9547 : w.parameter_size_condition ω Y (S ^ c)⁻¹ :=
    FlatUltrafilterModel.parameter_size_condition.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) h_loc_8440.2.1
  have h_mem_158 : z ≤ S ^ ((1 : ℝ) / 4) := by
    apply LogIntegrability_1.le_fourth_root_of_pow_le_1 h_loc_8439
    calc z ^ 4 ≤ (2 * (m : ℝ) ^ 3) ^ 4 := pow_le_pow_left₀ h_loc_8439 hz2 4
      _ = 16 * (m : ℝ) ^ 12 := by ring
      _ ≤ (m : ℝ) ^ 400 := by
          have : (m : ℝ) ^ 16 ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
          have h_lt_382 : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (by norm_num) hm 4
            norm_num at this ⊢; linarith
          have : (16 : ℝ) * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 16 :=
            calc (16 : ℝ) * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 4 * (m : ℝ) ^ 12 :=
                  mul_le_mul_of_nonneg_right h_lt_382 (by positivity)
              _ = (m : ℝ) ^ 16 := by ring
          linarith
      _ ≤ S := h_loc_11644
  have h_le_8119 : w.extension_set_of_finset ≤ 200 * ℓ := by linarith [h_loc_8440.2.2]
  have h_loc_5633 := hc w ω β S G (200 * ℓ) (1 / 20) h₀ (j₀ / 2) z Y b q₁ j₁ j₂ hreg h_le_8119 (by linarith)
    (h_le_6265.trans (by linarith)) (hR.logarithmic_upper_bound.trans (by linarith)) h_loc_3728 (by norm_num) (by norm_num)
    (by rw [one_div_one_div]; linarith) h_lt_445 h_le_4267 hlt h_mem_2232 h_lt_281 hSc htY h_le_4013 h_loc_12752 h_loc_9547 h_loc_1308 h_loc_16624 h_loc_18101 h_le_972 le_rfl h_mem_158
  have hmem := LogIntegrability_1.window_weight_mem_unit_interval (β := j₀ / 2) coefficient_norm_4 h_lt_445 h_le_4267 j₁ j₂
  have hIS := LogIntegrability_1.log_interval_term_integral_bound coefficient_norm_4 h_lt_445 h_le_4267 h_lt_281 j₁ j₂
  obtain ⟨hst, h_loc_12910⟩ := LogIntegrability_1.log_interval_term_coe_bound (β := j₀ / 2) coefficient_norm_4 h_lt_445 h_le_4267 j₁ j₂
  have h_loc_13532 : ∀ P ∈ ω.S, nonnegative_function_family_bound 1 ((fun (_ : Nat.Primes) => profile_sequence fun μ => (φ μ).toNNReal) P) :=
    fun _ _ => hst
  have hΘ : ∀ P ∈ ω.S, ∀ n μ, (((fun (_ : Nat.Primes) => profile_sequence fun μ => (φ μ).toNNReal) P n μ : ℝ≥0) : ℝ) ≤ 1 :=
    fun _ _ => h_loc_12910
  have hA : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4) := by
    apply LogIntegrability_1.le_fourth_root_of_pow_le_1 (by positivity)
    calc ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hR.generated_subring_le 4
      _ = 16 * (m : ℝ) ^ 24 := by ring
      _ ≤ (m : ℝ) ^ 400 := by
          have : (m : ℝ) ^ 28 ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
          have h_lt_382 : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (by norm_num) hm 4
            norm_num at this ⊢; linarith
          have : (16 : ℝ) * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 28 :=
            calc (16 : ℝ) * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 4 * (m : ℝ) ^ 24 :=
                  mul_le_mul_of_nonneg_right h_lt_382 (by positivity)
              _ = (m : ℝ) ^ 28 := by ring
          linarith
      _ ≤ S := h_loc_11644
  have h_le_3902 : (0 : ℝ) ≤ (200 * ℓ) ^ c := by positivity
  have hlo_101 := LogIntegrability_1.dyadic_modulus_bound (h := h) hm h_loc_11644 h_le_3233 h_le_3902 h_loc_4295 hD0 h_le_3096 hR.generated_subring_le h_loc_20490
  have h_le_2852 : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm1)
  have h_mem_1862 : 0 ≤ 1 / S := by positivity
  have hlo_167 := LogIntegrability_1.log_error_estimate (h := h) (Λ := (200 * ℓ) ^ c) hm h_loc_8925 hS hR.ultrafilter_scale_of_bounds.2.1 polynomial_relation_iff hle_120 hIS.1 hIS.2 htT h_loc_8439 hz2 h_le_3902 h_loc_4295
    h_le_3233 h_loc_20490
  have h_loc_5235 := modulus_growth_estimate w hreg hA le_rfl hS1 rfl h_loc_15316 h_loc_18101 h_loc_13532 hΘ hlo_167
    (by rw [div_one] at hlo_101; linarith) h_loc_5633
  rw [← LogIntegrability_1.profile_sequence_cutoff_eq (φ := φ) (fun μ => (hmem μ).1)]
  refine h_loc_5235.base_change_bound_mono ?_ ?_
  · rw [div_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_add]
    exact LogIntegrability_1.log_error_of_increment hm h_loc_8925 hS hℓ h_le_3233 htS hIS.1 hIS.2 h_loc_22856 h_le_6526 hz2
      (one_le_pow₀ coefficient_norm_4) (pow_le_pow_right₀ coefficient_norm_4 (by norm_num)) h_loc_20490
  · exact hlo_101

end com_125.Field.Quantitative_1
