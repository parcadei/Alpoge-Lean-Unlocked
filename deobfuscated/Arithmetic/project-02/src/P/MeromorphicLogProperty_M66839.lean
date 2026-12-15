import P.ModelLiftingPrinciples_M40020

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Order
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

private lemma exists_leading_vector_expansion {m : ℕ} {Y : ℂ → Space_1 (m + 2)} (h_loc_23375 : ∀ i, MeromorphicAt (fun s => Y s i) 0)
    (hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ Y s 0 = 0) :
    ∃ (n : ℤ) (V : ℂ → Space_1 (m + 2)) (w : Space_1 (m + 2)), (∀ s ≠ 0, ∀ i, Y s i = s ^ n * V s i) ∧
      Tendsto V (𝓝[≠] 0) (𝓝 w) ∧ ∃ i j, w i ≠ w j := by
  have hfin : ∀ i, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 ≠ ⊤ := by
    intro i hi htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    obtain ⟨s, hs, hs0⟩ := (htop.and hinj).exists
    exact hi (hs0.1 (hs.trans hs0.2.symm))
  obtain ⟨ord, h_loc_757⟩ : ∃ ord : Fin (m + 2) → ℤ,
      ∀ i, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 = ord i := by
    have hex : ∀ i, ∃ k : ℤ, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 = k := by
      intro i
      by_cases hi : i = 0
      · exact ⟨0, fun h => (h hi).elim⟩
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (hfin i hi)
        exact ⟨k, fun _ => hk.symm⟩
    choose ord h_loc_11950 using hex
    exact ⟨ord, h_loc_11950⟩
  have eva_108 : (Finset.univ.erase (0 : Fin (m + 2))).Nonempty := ⟨1, by simp⟩
  obtain ⟨j₀, degree_budget, h_arg_3118⟩ := Finset.exists_mem_eq_inf' eva_108 ord
  have stable_subspace_of_commuting_span : ∀ i, i ≠ 0 → ord j₀ ≤ ord i := fun i hi =>
    h_arg_3118 ▸ Finset.inf'_le _ (by simp [hi])
  have h_ne_zero_957 : j₀ ≠ 0 := (Finset.mem_erase.mp degree_budget).1
  have hlim : ∀ i, ∃ wi : ℂ, Tendsto (fun s => s ^ (-ord j₀) * Y s i) (𝓝[≠] 0) (𝓝 wi) ∧
      (i = 0 → wi = 0) ∧ (i = j₀ → wi ≠ 0) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      refine ⟨0, ?_, fun _ => rfl, fun h => (h_ne_zero_957 h.symm).elim⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [hinj] with s hs
      simp [hs.2]
    · obtain ⟨g, hg, hg0, h_loc_14390⟩ := (meromorphicOrderAt_eq_int_iff (h_loc_23375 i)).mp (h_loc_757 i hi)
      have hk : 0 ≤ ord i - ord j₀ := sub_nonneg.mpr (stable_subspace_of_commuting_span i hi)
      refine ⟨(0 : ℂ) ^ (ord i - ord j₀).toNat * g 0, ?_, fun h => (hi h).elim, fun h => ?_⟩
      · have hcont : ContinuousAt (fun s : ℂ => s ^ (ord i - ord j₀).toNat * g s) 0 :=
          (continuousAt_id.pow _).mul hg.continuousAt
        refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [h_loc_14390, self_mem_nhdsWithin] with s hs hs0
        have h_ne_zero_1215 : s ≠ 0 := by simpa using hs0
        rw [hs, sub_zero, smul_eq_mul, ← mul_assoc, ← zpow_add₀ h_ne_zero_1215, ← zpow_natCast,
          Int.toNat_of_nonneg hk, show -ord j₀ + ord i = ord i - ord j₀ by ring]
      · subst h
        simp [hg0]
  choose w hw using hlim
  refine ⟨ord j₀, fun s i => s ^ (-ord j₀) * Y s i, w, fun s hs i => ?_,
    tendsto_pi_nhds.mpr fun i => (hw i).1, j₀, 0, ?_⟩
  · show Y s i = s ^ ord j₀ * (s ^ (-ord j₀) * Y s i)
    rw [← mul_assoc, ← zpow_add₀ hs, add_neg_cancel, zpow_zero, one_mul]
  · rw [(hw 0).2.1 rfl]
    exact (hw j₀).2.2 rfl

private lemma log_growth_exponent_unique {m : ℕ} {Y V : ℂ → Space_1 m} {w : Space_1 m} {n : ℤ} {a : ℝ}
    (h_loc_6219 : ∀ s ≠ 0, ∀ i, Y s i = s ^ n * V s i) (hV : Tendsto V (𝓝[≠] 0) (𝓝 w)) (hw : w ≠ 0)
    (h : complex_pullback_growth_condition Y (fun y => Real.log (exists_bounded_radical_certificate y)) a) : a = n := by
  obtain ⟨c, hc⟩ := h
  have hcont : Continuous (fun v : Space_1 m => exists_bounded_radical_certificate v) := by
    unfold exists_bounded_radical_certificate
    fun_prop
  have hpos : 0 < exists_bounded_radical_certificate w := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    have hi' : w i ≠ 0 := hi
    unfold exists_bounded_radical_certificate
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩
  have hN : Tendsto (fun s => exists_bounded_radical_certificate (V s)) (𝓝[≠] 0) (𝓝 (exists_bounded_radical_certificate w)) := (hcont.tendsto w).comp hV
  have exh_100 : Tendsto (fun s => Real.log (exists_bounded_radical_certificate (V s))) (𝓝[≠] 0) (𝓝 (Real.log (exists_bounded_radical_certificate w))) :=
    (Real.continuousAt_log hpos.ne').tendsto.comp hN
  have hK : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < exists_bounded_radical_certificate (V s) ∧
      |Real.log (exists_bounded_radical_certificate (V s))| ≤ |Real.log (exists_bounded_radical_certificate w)| + 1 := by
    refine (hN.eventually (lt_mem_nhds hpos)).and ?_
    filter_upwards [exh_100.eventually (Metric.closedBall_mem_nhds _ one_pos)] with s hs
    rw [Real.dist_eq] at hs
    linarith [abs_sub_abs_le_abs_sub (Real.log (exists_bounded_radical_certificate (V s))) (Real.log (exists_bounded_radical_certificate w))]
  have local_valuation_transfer_of_variable_family : ∀ s ≠ (0 : ℂ), 0 < exists_bounded_radical_certificate (V s) → Real.log (exists_bounded_radical_certificate (Y s)) - a * Real.log (‖s‖ ^ 2) =
      2 * (n - a) * Real.log ‖s‖ + Real.log (exists_bounded_radical_certificate (V s)) := by
    intro s hs hVs
    have h_loc_16538 : exists_bounded_radical_certificate (Y s) = (‖s‖ ^ n) ^ 2 * exists_bounded_radical_certificate (V s) := by
      unfold exists_bounded_radical_certificate
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h_loc_6219 s hs i, norm_mul, norm_zpow, mul_pow]
    have hs' : 0 < ‖s‖ := norm_pos_iff.mpr hs
    rw [h_loc_16538, Real.log_mul (by positivity) hVs.ne']
    simp only [Real.log_pow, Real.log_zpow]
    push_cast
    ring
  have hbot : Tendsto (fun s : ℂ => Real.log ‖s‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  by_contra eva_108
  have hna : 0 < |(n : ℝ) - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm eva_108))
  have hlt : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      Real.log ‖s‖ < -((c + |Real.log (exists_bounded_radical_certificate w)| + 1) / (2 * |(n : ℝ) - a|)) - 1 :=
    hbot.eventually (eventually_lt_atBot _)
  obtain ⟨s, hs0, ⟨h_lt_887, hVK⟩, hcs, hls⟩ := (eventually_mem_nhdsWithin.and (hK.and (hc.and hlt))).exists
  have h_ne_zero_1215 : s ≠ 0 := hs0
  have hcs' : |Real.log (exists_bounded_radical_certificate (Y s)) - a * Real.log (‖s‖ ^ 2)| ≤ c := hcs
  rw [local_valuation_transfer_of_variable_family s h_ne_zero_1215 h_lt_887] at hcs'
  have h1 : |2 * ((n : ℝ) - a) * Real.log ‖s‖| ≤ c + |Real.log (exists_bounded_radical_certificate w)| + 1 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hcs'
    obtain ⟨h3, h4⟩ := abs_le.mp hVK
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_mul, abs_two] at h1
  have h2 : |Real.log ‖s‖| ≤ (c + |Real.log (exists_bounded_radical_certificate w)| + 1) / (2 * |(n : ℝ) - a|) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith [neg_abs_le (Real.log ‖s‖)]

private lemma exists_eventually_filtered_subset {m : ℕ} {w : Space_1 m} (hw : ∃ i j, w i ≠ w j) :
    ∃ (S : Finset (Fin m)) (φ : ℝ), S.Nonempty ∧ S ≠ Finset.univ ∧ ∀ᶠ v in 𝓝 w, FilteredValuationUnit S v φ := by
  obtain ⟨i, j, hij⟩ := hw
  set φ := Complex.arg (w j - w i)
  set h : Fin m → ℝ := fun k => (Complex.exp (-φ * Complex.I) * w k).re
  have eva_108 : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ _⟩
  set μ := Finset.univ.inf' eva_108 h
  have hμ : ∀ k, μ ≤ h k := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  have hji : h i < h j := by
    have hz : Complex.exp (-φ * Complex.I) * (w j - w i) = (‖w j - w i‖ : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (w j - w i)]
      rw [mul_left_comm, ← Complex.exp_add]
      simp [φ]
    have twisted_real_part_cosine_bound := congrArg Complex.re hz
    simp only [mul_sub, Complex.sub_re, Complex.ofReal_re] at twisted_real_part_cosine_bound
    have : 0 < ‖w j - w i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hij))
    simp only [h]
    linarith
  refine ⟨Finset.univ.filter fun k => h k = μ, φ, ?_, ?_, ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' eva_108 h
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm⟩⟩
  · intro hS
    have hj : j ∈ Finset.univ.filter fun k => h k = μ := by
      rw [hS]
      exact Finset.mem_univ j
    have h_le_4253 : h j = μ := (Finset.mem_filter.mp hj).2
    linarith [hμ i]
  · have szp_100 : ∀ k l, ∀ᶠ v in 𝓝 w, k ∈ Finset.univ.filter (fun k => h k = μ) →
        l ∉ Finset.univ.filter (fun k => h k = μ) → 0 < (Complex.exp (-φ * Complex.I) * (v l - v k)).re := by
      intro k l
      by_cases hk : k ∈ Finset.univ.filter (fun k => h k = μ)
      · by_cases hl : l ∈ Finset.univ.filter (fun k => h k = μ)
        · exact Eventually.of_forall fun _ _ hl' => absurd hl hl'
        · have h_loc_1559 : h k = μ := (Finset.mem_filter.mp hk).2
          have h_loc_14564 : h l ≠ μ := fun e => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
          have hpos : 0 < (Complex.exp (-φ * Complex.I) * (w l - w k)).re := by
            have := lt_of_le_of_ne (hμ l) (Ne.symm h_loc_14564)
            simp only [h] at h_loc_1559 this
            rw [mul_sub, Complex.sub_re]
            linarith
          have hcont : Continuous fun v : Space_1 m => (Complex.exp (-φ * Complex.I) * (v l - v k)).re := by
            fun_prop
          exact (hcont.tendsto w |>.eventually_const_lt hpos).mono fun v wed_100 _ _ => wed_100
      · exact Eventually.of_forall fun _ hk' => absurd hk' hk
    filter_upwards [eventually_all.mpr fun k => eventually_all.mpr (szp_100 k)] with v wed_100
    exact fun k hk l hl => wed_100 k l hk hl

private lemma filtered_unit_circle_mul {m : ℕ} {S : Finset (Fin m)} {v : Space_1 m} {φ r θ : ℝ} (n : ℤ) (hr : 0 < r)
    (h : FilteredValuationUnit S v φ) : FilteredValuationUnit S (fun i => circleMap 0 r θ ^ n * v i) (φ + n * θ) := by
  intro i hi j hj
  have he : Complex.exp (-((φ + n * θ : ℝ) : ℂ) * Complex.I) * Complex.exp (θ * Complex.I) ^ n =
      Complex.exp (-φ * Complex.I) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have key : Complex.exp (-((φ + n * θ : ℝ) : ℂ) * Complex.I) *
      (circleMap 0 r θ ^ n * v j - circleMap 0 r θ ^ n * v i) =
      ((r ^ n : ℝ) : ℂ) * (Complex.exp (-φ * Complex.I) * (v j - v i)) := by
    rw [← he, circleMap, zero_add, mul_zpow, Complex.ofReal_zpow]
    ring
  rw [key, Complex.re_ofReal_mul]
  exact mul_pos (zpow_pos hr n) (h i hi j hj)

private lemma angle_shift_add_int {E T : Type} (c : T → T → ℝ) (b : E × ℝ → T)
    (h : ∀ e φ t, c t (b (e, φ + 2 * Real.pi)) = c t (b (e, φ)) + 1) (e : E) (φ : ℝ) (t : T) (n : ℤ) :
    c t (b (e, φ + 2 * Real.pi * n)) = c t (b (e, φ)) + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 := h e (φ + 2 * Real.pi * k) t
    push_cast at ih ⊢
    rw [show φ + 2 * Real.pi * ((k : ℝ) + 1) = φ + 2 * Real.pi * k + 2 * Real.pi by ring, h1, ih]
    ring
  | pred k ih =>
    have h1 := h e (φ + 2 * Real.pi * (-(k : ℝ) - 1)) t
    push_cast at ih ⊢
    rw [show φ + 2 * Real.pi * (-(k : ℝ) - 1) + 2 * Real.pi = φ + 2 * Real.pi * -(k : ℝ) by ring, ih] at h1
    linarith

private lemma locally_constant_path_endpoints {X T : Type} [TopologicalSpace X] (b : X → T) (p : ℝ → X) {l : ℝ} (hl : 0 ≤ l)
    (hp : ContinuousOn p (Icc 0 l)) (h : ∀ θ ∈ Icc 0 l, ∀ᶠ x in 𝓝 (p θ), b x = b (p θ)) : b (p l) = b (p 0) := by
  let _ : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  have hc : ContinuousOn (b ∘ p) (Icc 0 l) := fun θ hθ => by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    exact (hp θ hθ).tendsto.eventually (h θ hθ)
  exact isPreconnected_Icc.constant hc ⟨hl, le_rfl⟩ ⟨le_rfl, hl⟩

theorem meromorphic_log_property : meromorphic_extension_condition_4 := by
  intro d A Y a h_loc_23375 hinj h_loc_11950
  obtain ⟨n, V, w, h_loc_6219, hV, i₀, j₀, hij⟩ := exists_leading_vector_expansion h_loc_23375 hinj
  have hw0 : w ≠ 0 := fun h => hij (by simp [h])
  have ha : a = n := log_growth_exponent_unique h_loc_6219 hV hw0 h_loc_11950
  obtain ⟨S, φ, hS, h_ne_zero_275, h_loc_3615⟩ := exists_eventually_filtered_subset ⟨i₀, j₀, hij⟩
  obtain ⟨b, h_arg_5807, h_arg_12591, h_arg_555⟩ := A.fix S hS h_ne_zero_275
  have exi_115 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ FilteredValuationUnit S (V s) φ :=
    (hinj.mono fun s h => h.1).and (hV.eventually h_loc_3615)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp exi_115)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr γ hγ h_arg_1526 g hg
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ θ ∈ Icc 0 (2 * Real.pi), Function.Injective (A.q (γ θ)) ∧
      FilteredValuationUnit S (A.q (γ θ)) (φ + n * θ) := by
    intro θ hθ
    have hs0 : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.1.ne'
    have h_lt_263 : dist (circleMap 0 r θ) 0 < ε := by
      rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
      exact hr.2
    obtain ⟨h1, h2⟩ := hball h_lt_263 hs0
    have hY : Y (circleMap 0 r θ) = fun i => circleMap 0 r θ ^ n * V (circleMap 0 r θ) i :=
      funext (h_loc_6219 _ hs0)
    rw [h_arg_1526 θ hθ]
    refine ⟨h1, ?_⟩
    rw [hY]
    exact filtered_unit_circle_mul n hr.1 h2
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have product_index_transfer := locally_constant_path_endpoints b (fun θ => (γ θ, φ + n * θ)) h2π
    (hγ.prodMk (by fun_prop : Continuous fun θ : ℝ => φ + n * θ).continuousOn)
    (fun θ hθ => h_arg_5807 _ (exists_ad_nilpotent_eigenvector_of_row_pairings θ hθ).1 (exists_ad_nilpotent_eigenvector_of_row_pairings θ hθ).2)
  simp only [mul_zero, add_zero, hg, h_arg_12591] at product_index_transfer
  refine ⟨b (γ 0, φ + 2 * Real.pi * n), fun t => ?_⟩
  have h_loc_12630 := angle_shift_add_int A.c b h_arg_555 (γ 0) φ t n
  rw [show φ + n * (2 * Real.pi) = φ + 2 * Real.pi * n by ring] at product_index_transfer
  rw [product_index_transfer, h_loc_12630, ha]
  ring

end w_arith.PolynomialLinearAlgebra_1.Order
