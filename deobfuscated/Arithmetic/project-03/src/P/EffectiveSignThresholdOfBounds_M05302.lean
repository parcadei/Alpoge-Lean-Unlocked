import P.DominantPartEqFilteredSum_M75059
import P.InvBoundPowLeEmbedding_M05402
import P.CoreDegreeBoundSpec_M21545
import P.RationalAbcInequality_M96370

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

theorem computable_bound_with_parameters {A : ℕ → ℕ → ℕ → ℕ → ℕ} {h_arg_13213 : ℕ → ℕ → ℕ}
    {B : ℕ → ℕ → ℕ} (hA : quaternary_bound_condition A) (hC : uniform_polynomial_bound_condition_3 h_arg_13213)
    (h_loc_13888 : skolem_positivity_criterion_3) (h_arg_10461 : skolem_positivity_bound_condition B) :
    SignThresholdWith_1 fun k H => composite_count_bound A h_arg_13213 k (B k H) := by
  intro k H a u hu r hr s β Q complex_function_pairing hs m hm
  obtain ⟨K, h_loc_19442, iN, σ, τ, h_loc_1026, hστ, h_mem_1036⟩ := h_arg_10461 k H a u hu
  obtain ⟨s', α, P, D, hD0, -, h_loc_24293, h_loc_24806, h_loc_6303⟩ := h_mem_1036 r hr
  obtain ⟨h_loc_18314, hnr, hconj⟩ := h_loc_13888 k H a u hu r hr s' _ _ h_loc_6303
  rw [dominant_part_congr complex_function_pairing h_loc_6303]
  have h_loc_10266 : σ D ≠ 0 := (map_ne_zero σ).mpr hD0
  have hs' : 0 < s' := by
    obtain ⟨j, -⟩ := class_form_terms_unique skolem_positivity_property_holds complex_function_pairing h_loc_6303 ⟨0, hs⟩
    exact Fin.pos j
  have h_loc_10053 : ∀ i, (C (σ D)⁻¹ * (P i).map σ).natDegree = (P i).natDegree := fun i => by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero h_loc_10266), Polynomial.natDegree_map]
  have h_le_7424 : ∑ i, ((P i).natDegree + 1) ≤ k := by simpa only [h_loc_10053] using h_loc_18314
  have exists_weighted_homogeneous_monic_relation : ∀ i, (P i).natDegree ≤ k := fun i => by
    have := Finset.single_le_sum (f := fun i => (P i).natDegree + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have hnk : s' ≤ k := by
    have h1 : ∑ _i : Fin s', (1 : ℕ) ≤ ∑ i, ((P i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have hP0 : ∀ i, P i ≠ 0 := fun i h => h_loc_6303.2.2.1 i (by simp [h])
  have hα : abc_tuple_condition α := by
    refine ⟨fun i h => h_loc_6303.2.1 i (by simp [h]), fun i j hij p hp h1 => hnr.2 i j hij p hp ?_⟩
    have := congrArg σ h1
    rw [map_pow, map_div₀, map_one] at this
    exact this
  have h_loc_4706 : ∀ i, positivity_bound ((B k H : ℝ) + 1) (α i) := fun i =>
    ⟨(h_loc_24293 i).1, fun φ => ((h_loc_24293 i).2 φ).trans (by linarith)⟩
  have h_loc_13053 : ∀ i j, positivity_bound ((B k H : ℝ) + 1) ((P i).coeff j) := fun i j =>
    ⟨(h_loc_24806 i j).1, fun φ => ((h_loc_24806 i j).2 φ).trans (by linarith)⟩
  have h_loc_14013 : ∀ i, ‖σ (α i)‖ ≤ dominantModulus_1 fun i => σ (α i) := fun i => by
    unfold dominantModulus_1
    have := Finset.le_sup (f := fun i => ‖σ (α i)‖₊) (Finset.mem_univ i)
    exact_mod_cast this
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hs'⟩, Finset.mem_univ _⟩
    fun i => ‖σ (α i)‖₊
  have hR : ∃ i, ‖σ (α i)‖ = dominantModulus_1 fun i => σ (α i) :=
    ⟨i₀, by unfold dominantModulus_1; rw [hi₀]; rfl⟩
  set T := ∑ i ∈ Finset.univ.filter (fun i => ‖σ (α i)‖ = dominantModulus_1 fun i => σ (α i)),
    σ ((P i).eval (m : K)) * σ (α i) ^ m with hT
  set T' := ∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = dominantModulus_1 fun i => σ (α i)),
    σ ((P i).eval (m : K)) * σ (α i) ^ m with hT'
  have hlt : ‖T'‖ < ‖T‖ :=
    dominant_part_bound_of_conjugation hA hC σ τ hστ α P hnk h_loc_1026 hα hP0 exists_weighted_homogeneous_monic_relation h_loc_4706 h_loc_13053 hR h_loc_14013 m hm
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (u (skolemPeriod_1 k * m + r) : ℂ) =
      (σ D)⁻¹ * ∑ i, σ ((P i).eval (m : K)) * σ (α i) ^ m := by
    rw [h_loc_6303.2.2.2 m, expPolySum_1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      Polynomial.eval₂_at_natCast]
    ring
  have hsplit : ∑ i, σ ((P i).eval (m : K)) * σ (α i) ^ m = T + T' :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hS : ∑ i ∈ dominantIndices_1 (fun i => σ (α i)),
      (C (σ D)⁻¹ * (P i).map σ).eval ((m : ℝ) : ℂ) * σ (α i) ^ m = (σ D)⁻¹ * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_natCast, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, Polynomial.eval₂_at_natCast]
    ring
  have h_loc_17422 : (∑ i ∈ dominantIndices_1 (fun i => σ (α i)),
      (C (σ D)⁻¹ * (P i).map σ).eval ((m : ℝ) : ℂ) * σ (α i) ^ m).im = 0 :=
    dominant_sum_im_eq_zero h_loc_6303.1 hconj (m : ℝ) m
  rw [hS] at h_loc_17422
  have hV : dominantPart_1 (fun i => σ (α i)) (fun i => C (σ D)⁻¹ * (P i).map σ) m m =
      ((σ D)⁻¹ * T).re := by
    unfold dominantPart_1
    rw [hS]
  have hu' : (u (skolemPeriod_1 k * m + r) : ℝ) = ((σ D)⁻¹ * T).re + ((σ D)⁻¹ * T').re := by
    have h := congrArg Complex.re parabolic_lie_automorphism_exp_of_nilpotent_ad
    rw [hsplit, mul_add, Complex.add_re, Complex.intCast_re] at h
    exact h
  rw [hV, hu']
  have hc : 0 < ‖(σ D)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero h_loc_10266)
  have hw : |((σ D)⁻¹ * T').re| < |((σ D)⁻¹ * T).re| := by
    have h1 : |((σ D)⁻¹ * T').re| ≤ ‖(σ D)⁻¹ * T'‖ := Complex.abs_re_le_norm _
    have h2 : ‖(σ D)⁻¹ * T‖ = |((σ D)⁻¹ * T).re| := by
      conv_lhs => rw [show (σ D)⁻¹ * T = ((((σ D)⁻¹ * T).re : ℝ) : ℂ) from
        Complex.ext (by simp) (by simp [h_loc_17422])]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul] at h1 h2
    calc _ ≤ ‖(σ D)⁻¹‖ * ‖T'‖ := h1
      _ < ‖(σ D)⁻¹‖ * ‖T‖ := mul_lt_mul_of_pos_left hlt hc
      _ = _ := h2
  rcases lt_trichotomy ((σ D)⁻¹ * T).re 0 with h | h | h
  · rw [abs_of_neg h] at hw
    have := (abs_lt.mp hw).2
    exact mul_pos_of_neg_of_neg (by linarith) h
  · rw [h, abs_zero] at hw
    exact absurd hw (not_lt.mpr (abs_nonneg _))
  · rw [abs_of_pos h] at hw
    have := (abs_lt.mp hw).1
    exact mul_pos (by linarith) h

theorem effective_sign_threshold_of_bounds (h_loc_13888 : skolem_positivity_criterion_3)
    (h_arg_10461 : exists_computable_skolem_positivity_bound) : SignThresholdEffective_1 := by
  obtain ⟨A, h_loc_13737, hA⟩ := rational_abc_inequality_3
  obtain ⟨h_arg_13213, h_loc_4856, hC⟩ := computable_exponential_bound
  obtain ⟨B, hBc, hB⟩ := h_arg_10461
  exact ⟨fun k H =>
      composite_count_bound (fun n e d t => A (n, e, d, t)) (fun N d => h_arg_13213 (N, d)) k (B k H),
    computable_combined_bound_2 h_loc_13737 h_loc_4856 hBc, computable_bound_with_parameters hA hC h_loc_13888 hB⟩

end w_arith.Roth_1.Positivity_1
