import P.ModelLiftingPrinciples_M96740
import P.ExistsSplittingGenerator_M90888
import P.DifferentiableAtSimpleRoots_M48445

noncomputable section

open Set Filter Topology Metric Polynomial Complex
open scoped Real

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace

private lemma norm_root_le_of_eval_coeff_bounds {d : ℕ} {c y : Fin d → ℂ} (h : monic_of_monic_specializations c = ∏ i, (X - C (y i)))
    (i : Fin d) : ‖y i‖ ≤ 1 + ∑ j, ‖c j‖ := by
  have scaled_root_bound : (y i) ^ d + ∑ j : Fin d, c j * (y i) ^ (j : ℕ) = 0 := by
    have := congrArg (eval (y i)) h
    simp only [monic_of_monic_specializations, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
      eval_prod, eval_sub] at this
    rw [this]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hsum : 0 ≤ ∑ j, ‖c j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hy : ‖y i‖ ≤ 1
  · linarith
  push Not at hy
  have hd : 0 < d := Fin.pos i
  have ten_101 : ‖y i‖ ^ d ≤ (∑ j, ‖c j‖) * ‖y i‖ ^ (d - 1) := by
    have e : (y i) ^ d = -∑ j : Fin d, c j * (y i) ^ (j : ℕ) := eq_neg_of_add_eq_zero_left scaled_root_bound
    rw [← norm_pow, e, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow]
    gcongr
    · exact hy.le
    · omega
  have hpos : 0 < ‖y i‖ ^ (d - 1) := by positivity
  have : ‖y i‖ * ‖y i‖ ^ (d - 1) ≤ (∑ j, ‖c j‖) * ‖y i‖ ^ (d - 1) := by
    rwa [← pow_succ', Nat.sub_add_cancel hd]
  linarith [le_of_mul_le_mul_right this hpos]

theorem analytic_derivative_estimate_2 : effective_growth_condition_1 := by
  intro h_mem_710 d b hb hsep
  obtain ⟨-, -, ⟨v, wed_100, h_loc_11360⟩, -, -⟩ := h_mem_710 d 0
  have h_loc_24005 : ∀ b₁ b₂ : Fin d → ℂ, monic_of_monic_specializations b₁ = monic_of_monic_specializations b₂ → b₁ = b₂ :=
    fun b₁ b₂ h => (h_mem_710 d b₂).2.2.2.1 b₁ h
  have exi_115 : ∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableAt ℂ b s ∧ ‖b s‖ < ‖b 0‖ + 1 ∧
      (s ∈ ({0}ᶜ : Set ℂ) → (monic_of_monic_specializations (b s)).Separable) :=
    (hb.eventually_analyticAt.mono fun s hs => hs.differentiableAt).and
      ((hb.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).and
        (eventually_nhdsWithin_iff.1 hsep))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 exi_115
  set Ω : Set ℂ := {w : ℂ | w.re < Real.log r} with h_arg_14319
  have h_loc_11373 : IsOpen Ω := isOpen_lt continuous_re continuous_const
  have h_loc_5481 : Convex ℝ Ω := convex_halfSpace_re_lt _
  have h_mem_1860 : ∀ w ∈ Ω, exp w ∈ ball (0 : ℂ) r ∧ exp w ≠ 0 := by
    intro w hw
    refine ⟨?_, exp_ne_zero w⟩
    rw [mem_ball_zero_iff, norm_exp]
    calc Real.exp w.re < Real.exp (Real.log r) := Real.exp_lt_exp.2 hw
      _ = r := Real.exp_log hr
  set c : ℂ → Fin d → ℂ := fun w => b (exp w) with h_arg_12545
  have hcd : ∀ w ∈ Ω, DifferentiableAt ℂ c w :=
    fun w hw => (hball _ (h_mem_1860 w hw).1).1.comp w differentiableAt_exp
  have h_mem_1750 : ∀ w ∈ Ω, (monic_of_monic_specializations (c w)).Separable :=
    fun w hw => (hball _ (h_mem_1860 w hw).1).2.2 (h_mem_1860 w hw).2
  obtain ⟨F, hFc, hF⟩ := RootPermutation.exists_continuous_root_enumeration h_mem_710 h_loc_5481 h_loc_11373
    (fun w hw => (hcd w hw).continuousAt.continuousWithinAt) h_mem_1750
  have hinj : ∀ w ∈ Ω, Function.Injective (F w) := by
    intro w hw i j hij
    have hnd := nodup_roots (h_mem_1750 w hw)
    have e : Multiset.map (fun i => X - C (F w i)) Finset.univ.val =
        (Multiset.map (F w) Finset.univ.val).map (fun a => X - C a) := by
      rw [Multiset.map_map]
      rfl
    rw [hF w hw, Finset.prod_eq_multiset_prod, e, roots_multiset_prod_X_sub_C] at hnd
    exact (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).1 hnd i (by simp) j (by simp) hij
  have h_diff_80 : ∀ w ∈ Ω, DifferentiableAt ℂ F w := fun w hw =>
    DifferentiableMap_3.differentiable_at_simple_roots (hcd w hw) (hFc.continuousAt (h_loc_11373.mem_nhds hw))
      (Filter.eventually_of_mem (h_loc_11373.mem_nhds hw) fun w' hw' => hF w' hw') (hinj w hw)
  have hshift : ∀ (w : ℂ) (z : ℂ), z.re = 0 → w ∈ Ω → w + z ∈ Ω := by
    intro w z hz hw
    simpa [h_arg_14319, hz] using hw
  obtain ⟨σ, hσ⟩ := RootPermutation.continuous_root_enumeration_unique h_loc_5481.isPreconnected hFc
    (G := fun w => F (w + 2 * π * I))
    (hFc.comp (continuousOn_id.add continuousOn_const)
      fun w hw => hshift w _ (by simp) hw) h_mem_1750 hF
    (fun w hw => by
      have e : c w = c (w + 2 * π * I) := by simp only [h_arg_12545, exp_periodic w]
      rw [e]
      exact hF _ (hshift w _ (by simp) hw))
  set N := Fintype.card (Equiv.Perm (Fin d)) with h_loc_22791
  have hN : 0 < N := Fintype.card_pos
  have h_mem_331 : σ ^ N = 1 := pow_card_eq_one
  have h_loc_11490 : ∀ n : ℕ, ∀ w ∈ Ω, F (w + n * (2 * π * I)) = F w ∘ ⇑(σ ^ n) := by
    intro n
    induction n with
    | zero => intro w hw; simp
    | succ n ih =>
      intro w hw
      have hmem : w + n * (2 * π * I) ∈ Ω := hshift w _ (by simp) hw
      have e : w + ((n + 1 : ℕ) : ℂ) * (2 * π * I) = w + n * (2 * π * I) + 2 * π * I := by
        push_cast; ring
      rw [e, hσ _ hmem, ih w hw, pow_succ, Equiv.Perm.coe_mul, Function.comp_assoc]
  have hpos : ∀ n : ℕ, ∀ w ∈ Ω, F (w + n * (N * (2 * π * I))) = F w := by
    intro n w hw
    have := h_loc_11490 (n * N) w hw
    rw [pow_mul', h_mem_331, one_pow, Equiv.Perm.coe_one, Function.comp_id] at this
    rw [← this]
    congr 1
    push_cast
    ring
  have hper : ∀ w ∈ Ω, ∀ k : ℤ, w + k * (N * (2 * π * I)) ∈ Ω →
      F (w + k * (N * (2 * π * I))) = F w := by
    intro w hw k hk
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact_mod_cast hpos n w hw
    · have := hpos n _ hk
      rw [show w + ((-(n : ℤ) : ℤ) : ℂ) * (N * (2 * π * I)) + n * (N * (2 * π * I)) = w by
        push_cast; ring] at this
      exact this.symm
  set ρ := Real.exp (Real.log r / N) with h_loc_19799
  have hρ : 0 < ρ := Real.exp_pos _
  have log_size_le : (0 : ℝ) < N := by exact_mod_cast hN
  have h_loc_24634 : ∀ ℓ : ℂ, ‖exp ℓ‖ < ρ → (N : ℂ) * ℓ ∈ Ω := by
    intro ℓ h
    rw [norm_exp, h_loc_19799, Real.exp_lt_exp, lt_div_iff₀ log_size_le] at h
    simp only [h_arg_14319, mem_ofPred_eq, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    linarith
  set Y : ℂ → Fin d → ℂ := fun s => F (N * log s) with h_loc_21456
  have hY : ∀ (s ℓ : ℂ), exp ℓ = s → ‖s‖ < ρ → Y s = F (N * ℓ) := by
    intro s ℓ hℓ hs
    have hs0 : s ≠ 0 := hℓ ▸ exp_ne_zero ℓ
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (hℓ.trans (exp_log hs0).symm)
    have hmem : (N : ℂ) * log s ∈ Ω := h_loc_24634 _ (by rwa [exp_log hs0])
    have h_loc_11548 : (N : ℂ) * ℓ ∈ Ω := h_loc_24634 _ (by rwa [hℓ])
    rw [hk, show (N : ℂ) * (log s + k * (2 * π * I)) = N * log s + k * (N * (2 * π * I)) by
      ring] at h_loc_11548 ⊢
    exact (hper _ hmem k h_loc_11548).symm
  have h_le_8416 : DifferentiableOn ℂ Y (ball 0 ρ \ {0}) := by
    rintro s ⟨hs, hs0⟩
    have h_ne_zero_1215 : s ≠ 0 := hs0
    apply DifferentiableAt.differentiableWithinAt
    by_cases h_mem_787 : s ∈ slitPlane
    · exact (h_diff_80 _ (h_loc_24634 (log s) (by rwa [exp_log h_ne_zero_1215, ← mem_ball_zero_iff]))).comp s
        ((differentiableAt_log h_mem_787).const_mul _)
    · have hneg : -s ∈ slitPlane := by
        rw [mem_slitPlane_iff] at h_mem_787 ⊢
        push Not at h_mem_787
        left
        have twisted_real_part_cosine_bound : s.re ≠ 0 := fun h => h_ne_zero_1215 (Complex.ext h h_mem_787.2)
        simp only [neg_re]
        exact neg_pos.2 (lt_of_le_of_ne h_mem_787.1 twisted_real_part_cosine_bound)
      set ℓ : ℂ → ℂ := fun t => log (-t) + π * I with h_arg_12439
      have h_loc_3927 : ∀ t : ℂ, t ≠ 0 → exp (ℓ t) = t := by
        intro t ht
        simp [h_arg_12439, exp_add, exp_log (neg_ne_zero.2 ht), exp_pi_mul_I]
      have heq : (F ∘ fun t => (N : ℂ) * ℓ t) =ᶠ[𝓝 s] Y := by
        filter_upwards [isOpen_ball.mem_nhds hs, isOpen_compl_singleton.mem_nhds hs0]
          with t ht exc_101
        exact (hY t (ℓ t) (h_loc_3927 t exc_101) (mem_ball_zero_iff.1 ht)).symm
      have hd : DifferentiableAt ℂ (F ∘ fun t => (N : ℂ) * ℓ t) s := by
        refine (h_diff_80 _ (h_loc_24634 (ℓ s) ?_)).comp s ?_
        · rw [h_loc_3927 s h_ne_zero_1215]
          exact mem_ball_zero_iff.1 hs
        · exact (((differentiableAt_log hneg).comp s differentiableAt_id.neg).add_const _).const_mul _
      exact heq.differentiableAt_iff.1 hd
  set M : ℝ := 1 + ∑ _j : Fin d, (‖b 0‖ + 1) with h_arg_5284
  have h_le_854 : ∀ s ∈ ball (0 : ℂ) ρ \ {0}, ‖Y s‖ ≤ M := by
    rintro s ⟨hs, hs0⟩
    have h_ne_zero_1215 : s ≠ 0 := hs0
    have hw := h_loc_24634 (log s) (by rwa [exp_log h_ne_zero_1215, ← mem_ball_zero_iff])
    have h_cont_24 := (hball _ (h_mem_1860 _ hw).1).2.1
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine (norm_root_le_of_eval_coeff_bounds (hF _ hw) i).trans ?_
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    exact (norm_le_pi_norm (c _) j).trans h_cont_24.le
  set Y' := Function.update Y 0 (limUnder (𝓝[≠] (0 : ℂ)) Y) with h_arg_11979
  have h_diff_68 : DifferentiableOn ℂ Y' (ball 0 ρ) :=
    differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 hρ) h_le_8416
      ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact h_le_854 s hs⟩
  have h_analytic_62 : AnalyticAt ℂ Y' 0 := h_diff_68.analyticAt (ball_mem_nhds 0 hρ)
  have local_valuation_transfer_of_variable_family : ∀ s ∈ ball (0 : ℂ) ρ, s ≠ 0 → b (s ^ N) = v (Y' s) := by
    intro s hs hs0
    have hw := h_loc_24634 (log s) (by rwa [exp_log hs0, ← mem_ball_zero_iff])
    have e1 : Y' s = Y s := Function.update_of_ne hs0 _ _
    have e2 : exp (N * log s) = s ^ N := by rw [exp_nat_mul, exp_log hs0]
    apply h_loc_24005
    rw [h_loc_11360, e1, h_loc_21456, ← e2]
    exact hF _ hw
  have h_loc_1567 : ContinuousAt (fun s : ℂ => b (s ^ N)) 0 := by
    exact hb.continuousAt.comp_of_eq (continuous_pow N).continuousAt (zero_pow hN.ne')
  have h_loc_1663 : ContinuousAt (fun s => v (Y' s)) 0 :=
    (wed_100 (Y' 0) (mem_univ _)).continuousAt.comp h_analytic_62.continuousAt
  have h0 : b (0 ^ N) = v (Y' 0) := by
    have h_loc_15145 : (fun s : ℂ => b (s ^ N)) =ᶠ[𝓝[≠] 0] fun s => v (Y' s) := by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hρ), self_mem_nhdsWithin]
        with s hs hs0
      exact local_valuation_transfer_of_variable_family s hs hs0
    exact tendsto_nhds_unique ((h_loc_1567.tendsto.mono_left nhdsWithin_le_nhds).congr' h_loc_15145)
      (h_loc_1663.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨N, Y', hN, h_analytic_62, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with s hs
  by_cases hs0 : s = 0
  · subst hs0
    rw [h0, h_loc_11360]
  · rw [local_valuation_transfer_of_variable_family s hs hs0, h_loc_11360]

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
