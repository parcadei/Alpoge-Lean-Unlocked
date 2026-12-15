module
public import Mathlib

@[expose] public section

noncomputable section

namespace w_arith.AnalyticHypotheses

private theorem exists_polynomial_of_entire_growth {E : ℂ → ℂ} (hE : Differentiable ℂ E) {C : ℝ}
    {K : ℕ} (hb : ∀ s, ‖E s‖ ≤ C * (1 + ‖s‖) ^ K) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ K ∧ ∀ s, E s = q.eval s := by
  have hC : 0 ≤ C := by
    have h1 : 0 < (1 + ‖(0 : ℂ)‖) ^ K := by positivity
    exact (mul_nonneg_iff_of_pos_right h1).1 ((norm_nonneg _).trans (hb 0))
  have h_mem_816 : ∀ n, K < n → iteratedDeriv n E 0 = 0 := by
    intro n hn
    apply norm_le_zero_iff.1
    have hM : ∀ R : ℝ, 1 ≤ R → ‖iteratedDeriv n E 0‖ ≤ (n.factorial * C * 2 ^ K) / R := by
      intro R hR
      have hlo_118 : 0 < R := by linarith
      have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (C := C * (1 + R) ^ K)
        n hlo_118 hE.diffContOnCl (fun z hz => by
          have hz' : ‖z‖ = R := by simpa using hz
          rw [← hz']
          exact hb z)
      refine h1.trans ?_
      rw [div_le_div_iff₀ (by positivity) hlo_118]
      have h2 : (1 + R) ^ K ≤ 2 ^ K * R ^ K := by
        rw [← mul_pow]
        gcongr
        linarith
      have h3 : R ^ K * R ≤ R ^ n := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ hR (by omega)
      calc (n.factorial : ℝ) * (C * (1 + R) ^ K) * R
          ≤ n.factorial * (C * (2 ^ K * R ^ K)) * R := by gcongr
        _ = n.factorial * C * 2 ^ K * (R ^ K * R) := by ring
        _ ≤ n.factorial * C * 2 ^ K * R ^ n := by gcongr
    have ht : Filter.Tendsto (fun R : ℝ => (n.factorial * C * 2 ^ K) / R) Filter.atTop
        (nhds 0) := tendsto_const_nhds.div_atTop Filter.tendsto_id
    exact ge_of_tendsto ht ((Filter.eventually_ge_atTop 1).mono hM)
  refine ⟨∑ i ∈ Finset.range (K + 1),
    Polynomial.C ((i.factorial : ℂ)⁻¹ * iteratedDeriv i E 0) * Polynomial.X ^ i, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  · intro s
    rw [← Complex.taylorSeries_eq_of_entire' 0 s hE, tsum_eq_sum (s := Finset.range (K + 1))]
    · rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    · intro b hb'
      rw [h_mem_816 b (by simpa using hb')]
      simp

private theorem exists_entire_extension_with_bound {Z : Finset ℂ} {e : ℂ → ℂ}
    (he : DifferentiableOn ℂ e (↑Z)ᶜ) {C : ℝ} {K : ℕ}
    (hb : ∀ s ∉ Z, ‖e s‖ ≤ C * (1 + ‖s‖) ^ K) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s ∉ Z, E s = e s) ∧
      ∀ s, ‖E s‖ ≤ C * (1 + ‖s‖) ^ K := by
  have hopen : IsOpen ((↑Z : Set ℂ)ᶜ) := Z.finite_toSet.isClosed.isOpen_compl
  set E : ℂ → ℂ := fun s => (nhdsWithin s {s}ᶜ).limUnder e with h_loc_18443
  have h_loc_18923 : ∀ s ∉ Z, E s = e s := by
    intro s hs
    have hc : ContinuousAt e s :=
      (he.differentiableAt (hopen.mem_nhds (by simpa using hs))).continuousAt
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hdiff : Differentiable ℂ E := by
    intro c
    set U : Set ℂ := (↑(Z.erase c) : Set ℂ)ᶜ
    have hU : IsOpen U := (Z.erase c).finite_toSet.isClosed.isOpen_compl
    have hcU : c ∈ U := by simp [U]
    set S : Set ℂ := U ∩ Metric.ball c 1
    have hSo : IsOpen S := hU.inter Metric.isOpen_ball
    have h_mem_621 : c ∈ S := ⟨hcU, Metric.mem_ball_self one_pos⟩
    have h_loc_6305 : ∀ z ∈ S \ {c}, z ∉ Z := by
      rintro z ⟨⟨h_loc_11508, -⟩, bounded_integral_weighted_coeff⟩ h_loc_568
      exact h_loc_11508 (by simpa [Finset.mem_erase] using And.intro h_loc_568 bounded_integral_weighted_coeff)
    have hd : DifferentiableOn ℂ e (S \ {c}) := he.mono fun z hz => by simpa using h_loc_6305 z hz
    have hbdd : BddAbove (norm ∘ e '' (S \ {c})) := by
      refine ⟨C * (2 + ‖c‖) ^ K, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have coordinate_height_bound_one : ‖z‖ ≤ ‖c‖ + 1 := by
        have := hz.1.2
        rw [Metric.mem_ball, dist_eq_norm] at this
        have := norm_le_norm_add_norm_sub' z c
        linarith [norm_sub_rev z c]
      have hC : 0 ≤ C := by
        have h1 : 0 < (1 + ‖z‖) ^ K := by positivity
        exact (mul_nonneg_iff_of_pos_right h1).1 ((norm_nonneg _).trans (hb z (h_loc_6305 z hz)))
      calc ‖e z‖ ≤ C * (1 + ‖z‖) ^ K := hb z (h_loc_6305 z hz)
        _ ≤ C * (2 + ‖c‖) ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) K) hC
    have hF := Complex.differentiableOn_update_limUnder_of_bddAbove (hSo.mem_nhds h_mem_621) hd hbdd
    refine (hF.differentiableAt (hSo.mem_nhds h_mem_621)).congr_of_eventuallyEq ?_
    filter_upwards [hSo.mem_nhds h_mem_621] with z hz
    by_cases bounded_integral_weighted_coeff : z = c
    · subst bounded_integral_weighted_coeff
      rw [Function.update_self]
    · rw [Function.update_of_ne bounded_integral_weighted_coeff]
      exact h_loc_18923 z (h_loc_6305 z ⟨hz, bounded_integral_weighted_coeff⟩)
  refine ⟨E, hdiff, h_loc_18923, ?_⟩
  have hclosed : IsClosed {t : ℂ | ‖E t‖ ≤ C * (1 + ‖t‖) ^ K} :=
    isClosed_le hdiff.continuous.norm (by fun_prop)
  have hsub : (↑Z : Set ℂ)ᶜ ⊆ {t : ℂ | ‖E t‖ ≤ C * (1 + ‖t‖) ^ K} := by
    intro t ht
    have ht' : t ∉ Z := by simpa using ht
    simp only [Set.mem_ofPred_eq]
    rw [h_loc_18923 t ht']
    exact hb t ht'
  have h_loc_17519 : Dense ((↑Z : Set ℂ)ᶜ) := Z.countable_toSet.dense_compl ℂ
  intro s
  have := closure_minimal hsub hclosed
  rw [h_loc_17519.closure_eq] at this
  exact this (Set.mem_univ s)

theorem exists_polynomial_of_growth_off_finite {Z : Finset ℂ} {e : ℂ → ℂ} (he : DifferentiableOn ℂ e (↑Z)ᶜ) {C : ℝ} {K : ℕ}
    (hb : ∀ s ∉ Z, ‖e s‖ ≤ C * (1 + ‖s‖) ^ K) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ K ∧ ∀ s ∉ Z, e s = q.eval s := by
  obtain ⟨E, hE, h_loc_18923, h_loc_3752⟩ := exists_entire_extension_with_bound he hb
  obtain ⟨q, hq, h_loc_22238⟩ := exists_polynomial_of_entire_growth hE h_loc_3752
  exact ⟨q, hq, fun s hs => by rw [← h_loc_18923 s hs, h_loc_22238 s]⟩

end w_arith.AnalyticHypotheses
