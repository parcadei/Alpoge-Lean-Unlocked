module
public import P.UltrascaleParameterBounds_M71440
public import P.NumberFieldApproximationData_M04769
public import P.ProfileSelfLe_M68962

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

variable {w : com_125.FlatUltrafilterModel}

namespace ResidueMeasure_14

theorem exists_refined_affine_relation {η : ℝ} {m : ℕ} {f : ℤ → ℕ} (hη : 0 < η) (hm : ∀ k, f k ≤ m)
    (hs : ∀ k, f k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    (RootEnumerationCertificate.exists_refined_invariant_approximation f).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k a b hab
    show RootEnumerationCertificate.exists_refined_invariant_approximation f b k ≤ RootEnumerationCertificate.exists_refined_invariant_approximation f a k
    unfold RootEnumerationCertificate.exists_refined_invariant_approximation
    split_ifs <;> first | exact le_rfl | (exfalso; omega) | norm_num
  · intro j k
    unfold RootEnumerationCertificate.exists_refined_invariant_approximation
    split_ifs <;> simp
  · intro j k hj
    have := hm k
    unfold RootEnumerationCertificate.exists_refined_invariant_approximation
    rw [if_neg (by omega)]
  · intro j k eva_108
    have hf : f k ≠ 0 := by
      intro h0
      apply eva_108
      simp [RootEnumerationCertificate.exists_refined_invariant_approximation, h0]
    obtain ⟨h1, h2⟩ := hs k hf
    have hk : (0 : ℝ) < k := by
      by_contra hc
      push_neg at hc
      have h_loc_9441 : (k : ℝ) * η ≤ 0 := by nlinarith
      have := Real.exp_le_one_iff.2 h_loc_9441
      linarith
    constructor
    · exact_mod_cast hk.le
    · unfold matrix_sequence_bound_1.integer_scale
      rw [Int.lt_ceil, lt_div_iff₀ hη]
      have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        rw [← Real.log_exp (((k : ℝ) + 1) * η)]
        exact Real.log_le_log (Real.exp_pos _) h2
      have h4 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      nlinarith

theorem concatenate_intervals_zero {P : RootEnumerationCertificate} {m : ℕ} {k₁ : ℤ} (hP : P.AffineRelationSystem m 0 k₁) (η : ℝ) :
    P.concatenate_intervals 0 η = fun _ _ => 0 := by
  funext j μ
  unfold RootEnumerationCertificate.concatenate_intervals
  split_ifs
  · simp only [div_zero, Real.log_zero, zero_div, Int.ceil_zero, zero_sub]
    by_contra eva_108
    have := (hP.2.2.2 j (-1) eva_108).1
    omega
  · rfl

theorem concatenate_intervals_neg (P : RootEnumerationCertificate) (h η : ℝ) : P.concatenate_intervals h η = P.concatenate_intervals (-h) η := by
  funext j μ
  unfold RootEnumerationCertificate.concatenate_intervals
  split_ifs
  · rw [div_neg, Real.log_neg_eq_log]
  · rfl

theorem profile_comparison_self_le {P : RootEnumerationCertificate} {m n : ℕ} {h η : ℝ} (hη : 0 < η) (h_le_3447 : η ≤ 1 / 50)
    (hP : P.AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) : profile_comparison n (P.concatenate_intervals h η) (P.concatenate_intervals h η) ≤ m := by
  have pos : ∀ h' : ℝ, 0 < h' → profile_comparison n (P.concatenate_intervals h' η) (P.concatenate_intervals h' η) ≤ m := by
    intro h' hh'
    have hmono : profile_comparison n (P.concatenate_intervals h' η) (P.concatenate_intervals h' η) ≤
        profile_comparison (max n m) (P.concatenate_intervals h' η) (P.concatenate_intervals h' η) := by
      unfold profile_comparison
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left n m)) fun j _ _ => ?_
      refine setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
      exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (Set.mem_Ioi.1 hμ).le
    exact hmono.trans (ResidueDistribution_4.profile_self_le hh' hη h_le_3447 (le_max_right n m) hP)
  rcases lt_trichotomy h 0 with hn | h0 | hp
  · rw [concatenate_intervals_neg P h η]
    exact pos (-h) (neg_pos.2 hn)
  · subst h0
    rw [concatenate_intervals_zero hP η]
    simp [profile_comparison]
  · exact pos h hp

theorem affine_relation_family_estimate {sc : RationalUltrascale} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {a : σ → RootEnumerationCertificate} {m : ℕ} (hT : 1 ≤ sc.T) (hη : 0 < η) (h_le_3447 : η ≤ 1 / 50)
    (ha : ∀ α, (a α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) (ζ : ∀ α, ResidueCellEstimate w sc q ((a α).concatenate_intervals h η))
    (hζ : ∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) (X : characteristic_locus → ∀ _ : σ, ZMod q) (hX : siegel_uniformization_1 X) :
    isi_100 ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X) ^ 2 ≤ (m + 1) * Fintype.card σ := by
  have hBc := (joint_iff_marginals_and_independence (E := fun α ω => X ω α)).1 hX
  have h_mem_952 : ∀ α, (ζ α).Y (fun o => X o α) ∈ parameter_fiber_set w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (hBc.1 α), (ζ α).mean _ (hBc.1 α)⟩
  have P : isi_100 ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X) ^ 2 = ∑ α, isi_100 ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← pairing_self_eq_norm_sq]
    simp only [← pairing_self_eq_norm_sq]
    exact prime_power_residue_family_condition.FiniteMeasureSum_3.joint_fiber_pairing hBc.2 h_mem_952 h_mem_952
  have pol_110 : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hT
  have theta_addition_condition_of_plane_curve : ∀ α, isi_100 ((ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
    intro α
    have e1 := (abs_le.1 ((hζ α).norm_sq_eq_step_sum _ (hBc.1 α))).2
    have e2 := profile_comparison_self_le (n := sc.n) (h := h) hη h_le_3447 (ha α)
    linarith
  rw [P]
  calc ∑ α, isi_100 ((ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => theta_addition_condition_of_plane_curve α
    _ = (m + 1) * Fintype.card σ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ResidueMeasure_14

theorem residue_family_error_estimate {sc : RationalUltrascale} {h η : ℝ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀] {g : σ₀ → ℤ → ℕ} {q : ℕ}
    [NeZero q] {D R o ε lo U δ : ℝ} {m : ℕ} (hη : 0 < η) (h_le_3447 : η ≤ 1 / 100) (hT : 1 ≤ sc.T)
    (hg : residue_family_bound η m g) (hε : 0 ≤ ε) (S : UniformModulusBoxApproximation w sc h η σ₀ g q D R o ε lo U δ) :
    specialized_height_data S.st.y ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt (Fintype.card σ₀) := by
  have h_le_900 : η ≤ 1 / 50 := by linarith
  have ha : ∀ α, (RootEnumerationCertificate.exists_refined_invariant_approximation (g α)).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η) := fun α =>
    ResidueMeasure_14.exists_refined_affine_relation hη (fun k => hg.1 α k) (fun k => hg.2 α k)
  have hc : 0 ≤ Real.sqrt (Fintype.card σ₀) := Real.sqrt_nonneg _
  by_cases hX : ∃ X : characteristic_locus → Box (fun _ : σ₀ => q), siegel_uniformization_1 X
  · obtain ⟨X, hX⟩ := hX
    rw [siegel_value_eq_of_uniformization _ X hX]
    have hn := S.st.mab_100 X hX
    have hp := ResidueMeasure_14.affine_relation_family_estimate hT hη h_le_900 ha S.st.ζ S.st.good X hX
    have hp' : isi_100 ((Inv_100.wei_100 fun α => (S.st.ζ α).toInv_100).Y X) ≤
        Real.sqrt (m + 1) * Real.sqrt (Fintype.card σ₀) := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hp)
    have exi_200 : isi_100 (S.st.y.Y X) ≤ dist (S.st.y.Y X) ((Inv_100.wei_100 fun α => (S.st.ζ α).toInv_100).Y X) +
        isi_100 ((Inv_100.wei_100 fun α => (S.st.ζ α).toInv_100).Y X) := by
      unfold isi_100
      exact dist_triangle _ _ _
    nlinarith
  · have h0 : specialized_height_data S.st.y = 0 := by
      unfold specialized_height_data
      rw [dif_neg hX]
    rw [h0]
    exact mul_nonneg (by positivity) hc

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights
