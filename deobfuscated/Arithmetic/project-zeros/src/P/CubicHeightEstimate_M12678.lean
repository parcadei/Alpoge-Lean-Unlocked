module

public import P.CubicSplittingHeightData_M17872
public import P.SeparatedScaleBounds_M23067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

namespace FiniteDistributions

variable {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}

theorem root_certificate_eq_ite (α : σ) (j : ℕ) (c : ℤ) :
    root_certificate_family A f α j c = if j < f α c then A else 0 := by
  simp only [root_certificate_family, scale_root_certificates_2, RootEnumerationCertificate.exists_refined_invariant_approximation]
  split_ifs <;> simp

theorem upper_comparison_map_apply (π : Pl) (j : ℕ) (c : ℤ) :
    endpoint_root_certificate e h η lam A f (e.up π) j c =
      if j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c then A - endpoint_order_condition.exists_scaled_comparison_maps h η lam c
      else if j < f (e.up π) c then A else 0 := by
  simp only [endpoint_root_certificate, endpoint_order_condition.weighted_root_certificates]
  rw [show e.symm (e.up π) = Sum.inl (π, 0) from e.symm_apply_apply _]
  simp only [root_certificate_eq_ite]
  split_ifs <;> simp_all

theorem lower_comparison_map_apply (π : Pl) (j : ℕ) (c : ℤ) :
    endpoint_root_certificate e h η lam A f (e.lo π) j c =
      if j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c then endpoint_order_condition.exists_scaled_comparison_maps h η lam c
      else if j < f (e.lo π) c then A else 0 := by
  simp only [endpoint_root_certificate, endpoint_order_condition.weighted_root_certificates]
  rw [show e.symm (e.lo π) = Sum.inl (π, 1) from e.symm_apply_apply _]
  simp only [root_certificate_eq_ite]
  split_ifs <;> simp_all

theorem endpoint_certificate_right (ι : h_arg_11590) (j : ℕ) (c : ℤ) :
    endpoint_root_certificate e h η lam A f (e (Sum.inr ι)) j c = if j < f (e (Sum.inr ι)) c then A else 0 := by
  simp only [endpoint_root_certificate, endpoint_order_condition.weighted_root_certificates, Equiv.symm_apply_apply]
  exact root_certificate_eq_ite _ _ _

theorem mem_interval_of_strict_gap (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {π : Pl} {c : ℤ}
    (hc : f (e.lo π) c < f (e.up π) c) : k₀ ≤ c ∧ c < k₁ := by
  have hA : A ≠ 0 := by
    intro h0
    have := hH.le_auxiliary_bound
    rw [h0] at this
    norm_num at this
  refine (hH.ok (e.up π)).2.2.2 (f (e.lo π) c) c ?_
  rw [root_certificate_eq_ite, if_pos hc]
  exact hA

theorem scaled_comparison_le_one (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    (endpoint_order_condition.exists_scaled_comparison_maps h η lam c : ℝ) ≤ 1.9 * h / lam := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.prime_measure_estimate_pos
  have hh : 0 < h := lt_of_lt_of_le ht hH.le_of_maximal_lie_bound
  have homogeneous_pred : 0 < lam := by linarith [hH.scale_product_le_lambda]
  have hc1 : (c : ℝ) + 1 ≤ k₁ := by
    have := Int.add_one_le_iff.mpr hc
    exact_mod_cast this
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp ((c + 1) * η) ≤ 1.9 :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc1 hH.inv_sq_pos.le)) hH.ratio
  unfold endpoint_order_condition.exists_scaled_comparison_maps
  rw [Real.coe_toNNReal _ (by positivity)]
  rw [div_le_div_iff_of_pos_right homogeneous_pred]
  nlinarith

theorem scaled_comparison_le_eighth (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    (endpoint_order_condition.exists_scaled_comparison_maps h η lam c : ℝ) ≤ 1 / 8 := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.prime_measure_estimate_pos
  have hh : 0 < h := lt_of_lt_of_le ht hH.le_of_maximal_lie_bound
  have homogeneous_pred : 0 < lam := by linarith [hH.scale_product_le_lambda]
  have h1 := scaled_comparison_le_one hH hc
  have h2 : 1.9 * h / lam ≤ 1 / 8 := by
    rw [div_le_iff₀ homogeneous_pred]
    linarith [hH.scale_product_le_lambda]
  linarith

theorem comparison_scale_bounds (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    endpoint_order_condition.exists_scaled_comparison_maps h η lam c ≤ A ∧ endpoint_order_condition.exists_scaled_comparison_maps h η lam c ≤ 1 := by
  have h1 := scaled_comparison_le_eighth hH hc
  have h2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.le_auxiliary_bound
  constructor
  · rw [← NNReal.coe_le_coe]
    linarith
  · rw [← NNReal.coe_le_coe]
    push_cast
    linarith

theorem comparison_scale_le (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) {θ : ℝ≥0}
    (hθ : 2 * h / lam ≤ θ) : endpoint_order_condition.exists_scaled_comparison_maps h η lam c ≤ θ := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.prime_measure_estimate_pos
  have hh : 0 < h := lt_of_lt_of_le ht hH.le_of_maximal_lie_bound
  have homogeneous_pred : 0 < lam := by linarith [hH.scale_product_le_lambda]
  have h1 := scaled_comparison_le_one hH hc
  have h2 : 1.9 * h / lam ≤ 2 * h / lam := by
    rw [div_le_div_iff_of_pos_right homogeneous_pred]
    linarith
  rw [← NNReal.coe_le_coe]
  linarith

end FiniteDistributions

theorem cubic_height_estimate {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (α : σ) :
    (endpoint_root_certificate e h η lam A f α).AffineRelationSystem m k₀ k₁ := by
  obtain ⟨x, rfl⟩ := e.surjective α
  have hA1 : A ≤ 1 := hH.generated_subring_le
  have h_ne_zero_421 : A ≠ 0 := by
    intro h0
    have := hH.le_auxiliary_bound
    rw [h0] at this
    norm_num at this
  rcases x with ⟨π, i⟩ | ι
  · fin_cases i
    · show (endpoint_root_certificate e h η lam A f (e.up π)).AffineRelationSystem m k₀ k₁
      refine ⟨fun c => antitone_nat_of_succ_le fun j => ?_, fun j c => ?_, fun j c hj => ?_, fun j c eva_108 => ?_⟩
      · rw [FiniteDistributions.upper_comparison_map_apply, FiniteDistributions.upper_comparison_map_apply]
        have := hH.energy_gap_le_perturbed_norm_sq π c
        split_ifs <;> first | exact le_rfl | exact (by positivity) | exact tsub_le_self | (exfalso; omega)
      · rw [FiniteDistributions.upper_comparison_map_apply]
        split_ifs
        · exact tsub_le_self.trans hA1
        · exact hA1
        · exact zero_le_one
      · rw [FiniteDistributions.upper_comparison_map_apply]
        have h1 := hH.valuation_eval_le_one (e.up π) c
        split_ifs <;> first | rfl | (exfalso; omega)
      · rw [FiniteDistributions.upper_comparison_map_apply] at eva_108
        split_ifs at eva_108 with h1 h2
        · exact FiniteDistributions.mem_interval_of_strict_gap hH h1.2
        · exact (hH.ok (e.up π)).2.2.2 j c (by rw [FiniteDistributions.root_certificate_eq_ite, if_pos h2]; exact h_ne_zero_421)
        · exact absurd rfl eva_108
    · show (endpoint_root_certificate e h η lam A f (e.lo π)).AffineRelationSystem m k₀ k₁
      refine ⟨fun c => antitone_nat_of_succ_le fun j => ?_, fun j c => ?_, fun j c hj => ?_, fun j c eva_108 => ?_⟩
      · rw [FiniteDistributions.lower_comparison_map_apply, FiniteDistributions.lower_comparison_map_apply]
        have := hH.energy_gap_le_perturbed_norm_sq π c
        have hφA : f (e.lo π) c < f (e.up π) c → endpoint_order_condition.exists_scaled_comparison_maps h η lam c ≤ A :=
          fun hc => (FiniteDistributions.comparison_scale_bounds hH (FiniteDistributions.mem_interval_of_strict_gap hH hc).2).1
        split_ifs <;> first | exact le_rfl | exact (by positivity) | exact hφA (by omega) | (exfalso; omega)
      · rw [FiniteDistributions.lower_comparison_map_apply]
        split_ifs with h1
        · exact (FiniteDistributions.comparison_scale_bounds hH (FiniteDistributions.mem_interval_of_strict_gap hH h1.2).2).2
        · exact hA1
        · exact zero_le_one
      · rw [FiniteDistributions.lower_comparison_map_apply]
        have h1 := hH.valuation_eval_le_one (e.up π) c
        have h2 := (hH.energy_gap_le_perturbed_norm_sq π c).1
        split_ifs <;> first | rfl | (exfalso; omega)
      · rw [FiniteDistributions.lower_comparison_map_apply] at eva_108
        split_ifs at eva_108 with h1 h2
        · exact FiniteDistributions.mem_interval_of_strict_gap hH h1.2
        · exact (hH.ok (e.lo π)).2.2.2 j c (by rw [FiniteDistributions.root_certificate_eq_ite, if_pos h2]; exact h_ne_zero_421)
        · exact absurd rfl eva_108
  · have local_valuation_transfer_of_variable_family : endpoint_root_certificate e h η lam A f (e (Sum.inr ι)) = root_certificate_family A f (e (Sum.inr ι)) := by
      funext j c
      rw [FiniteDistributions.endpoint_certificate_right, FiniteDistributions.root_certificate_eq_ite]
    rw [local_valuation_transfer_of_variable_family]
    exact hH.ok _

theorem cubic_splitting_height_estimate_1 {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : endpoint_order_condition Pl h_arg_11590 σ}
    {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {θ : ℝ≥0} (hθ : 2 * h / lam ≤ θ) (hA : 2 * θ ≤ A) :
    scale_root_certificates_1 (A - 2 * θ) (scale_root_certificates θ (endpoint_root_certificate e h η lam A f)) = root_certificate_family (A - 2 * θ) f := by
  have h_loc_6551 : θ ≤ 2 * θ := le_mul_of_one_le_left (by positivity) one_le_two
  have hmid : A - 2 * θ ≤ A - θ := tsub_le_tsub_left h_loc_6551 A
  funext α j c
  obtain ⟨x, rfl⟩ := e.surjective α
  simp only [scale_root_certificates_1, scale_root_certificates]
  rw [FiniteDistributions.root_certificate_eq_ite]
  rcases x with ⟨π, i⟩ | ι
  · fin_cases i
    · show min (endpoint_root_certificate e h η lam A f (e.up π) j c - θ) (A - 2 * θ) =
        if j < f (e.up π) c then A - 2 * θ else 0
      rw [FiniteDistributions.upper_comparison_map_apply]
      by_cases hs : j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c
      · rw [if_pos hs, if_pos (by omega)]
        have hφ := FiniteDistributions.comparison_scale_le hH (FiniteDistributions.mem_interval_of_strict_gap hH hs.2).2 hθ
        refine min_eq_right ?_
        rw [tsub_tsub, two_mul]
        exact tsub_le_tsub_left (by gcongr : endpoint_order_condition.exists_scaled_comparison_maps h η lam c + θ ≤ θ + θ) A
      · rw [if_neg hs]
        by_cases hj : j < f (e.up π) c
        · rw [if_pos hj, if_pos hj]
          exact min_eq_right hmid
        · rw [if_neg hj, if_neg hj, zero_tsub]
          exact min_eq_left (by positivity)
    · show min (endpoint_root_certificate e h η lam A f (e.lo π) j c - θ) (A - 2 * θ) =
        if j < f (e.lo π) c then A - 2 * θ else 0
      rw [FiniteDistributions.lower_comparison_map_apply]
      by_cases hs : j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c
      · rw [if_pos hs, if_neg (by omega)]
        have hφ := FiniteDistributions.comparison_scale_le hH (FiniteDistributions.mem_interval_of_strict_gap hH hs.2).2 hθ
        rw [tsub_eq_zero_of_le hφ]
        exact min_eq_left (by positivity)
      · rw [if_neg hs]
        by_cases hj : j < f (e.lo π) c
        · rw [if_pos hj, if_pos hj]
          exact min_eq_right hmid
        · rw [if_neg hj, if_neg hj, zero_tsub]
          exact min_eq_left (by positivity)
  · rw [FiniteDistributions.endpoint_certificate_right]
    by_cases hj : j < f (e (Sum.inr ι)) c
    · rw [if_pos hj, if_pos hj]
      exact min_eq_right hmid
    · rw [if_neg hj, if_neg hj, zero_tsub]
      exact min_eq_left (by positivity)

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

