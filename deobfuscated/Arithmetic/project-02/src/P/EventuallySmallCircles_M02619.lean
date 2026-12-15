import P.Curves_M28213

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
open FiniteGroupBounds BoxMeasureSpace Complex
open FiniteGroupActions (FiniteFilterLaws)

private theorem eventually_small_circles {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, P (circleMap 0 r θ) := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr θ
  apply hP
  rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem mem_clopen_of_continuous {X : Type} [TopologicalSpace X] {Ω : Set X} (h_mem_2487 : IsClopen Ω)
    {f : ℝ → X} (hf : Continuous f) {a : ℝ} (ha : f a ∈ Ω) (b : ℝ) : f b ∈ Ω := by
  have h : f ⁻¹' Ω = univ := (h_mem_2487.preimage hf).eq_univ ⟨a, ha⟩
  have hb : b ∈ f ⁻¹' Ω := h ▸ mem_univ b
  exact hb

private theorem interval_index_unique {a : ℕ → ℝ} (ha : StrictMono a) {z : ℝ} {s t : ℕ}
    (hs : z ∈ Ioo (a s) (a (s + 1))) (ht : z ∈ Ioo (a t) (a (t + 1))) : s = t := by
  by_contra eva_108
  rcases Nat.lt_or_gt_of_ne eva_108 with h | h
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.2, ht.1]
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.1, ht.2]

private theorem exists_eq_of_prod_linear_eq {n : ℕ} {y z : Fin n → ℂ}
    (h : ∏ i, (X - C (y i)) = ∏ i, (X - C (z i))) (p : Fin n) : ∃ i, y p = z i := by
  have scaled_root_bound : (∏ i, (X - C (z i))).eval (y p) = 0 := by
    rw [← h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
  rw [eval_prod, Finset.prod_eq_zero_iff] at scaled_root_bound
  obtain ⟨i, -, hi⟩ := scaled_root_bound
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

variable {k d n : ℕ}

private theorem continuous_circle_lift {u : ℂ → analytic_family_type k d n} {r : ℝ} {x : ℝ → InvariantPairApproximation k d n}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) (hu : ∀ θ, ContinuousAt u (circleMap 0 r θ)) : Continuous x := by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ x) = fun θ => u (circleMap 0 r θ) := funext hx
  rw [h]
  exact continuous_iff_continuousAt.2 fun θ => (hu θ).comp (continuous_circleMap 0 r).continuousAt

private theorem periodic_circle_lift {u : ℂ → analytic_family_type k d n} {r : ℝ} {x : ℝ → InvariantPairApproximation k d n}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) : Function.Periodic x (2 * Real.pi) := fun θ =>
  Subtype.ext (by rw [hx, hx, periodic_circleMap 0 r θ])

private theorem invariant_pair_curve_condition (exists_bounded_integral_vectors : Curves_1) (finite_filter_laws : FiniteFilterLaws) (analytic_result_eq : weighted_scale_root_factorization)
    (finite_sum_eq : square_corner_extension_condition) (integer_filter_condition_1 : analytic_continuity_condition_2) (finite_set_result_eq : related_matrix_images_and_balanced_closedness) (Q : ExtendedRootCoordinates k d n)
    (A : Tow_100 (InvariantPairApproximation k (d + 2) n)) (Ω : Set (InvariantPairApproximation k (d + 2) n)) (v : Fin k) (hQ : Q.SignExponentEncoding A Ω v)
    (u : ℂ → analytic_family_type k (d + 2) n) (hu : AnalyticAt ℂ u 0) (hgen : (u 0).projective_valuation_matrix_condition) (hn : ¬(u 0).RelatedMatrixImages)
    (hg : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).Num_100) {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (h_loc_11894 : analytic_sequence_condition (u 0) L a β) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : ℝ → InvariantPairApproximation k (d + 2) n, x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
      ¬path_group_condition A x 1 := by
  classical
  have blo_104 := analytic_result_eq k (d + 2) n (d + n + 2) Q.pos (by omega)
  have hb : AnalyticAt ℂ (fun s => mem_and_valuation_lt_one_of_specialization (d + n + 2) (u s)) 0 := (blo_104.1 (u 0) (mem_univ _)).comp hu
  obtain ⟨N, y, hN, hy, height_bound_prod⟩ := exists_bounded_integral_vectors.analytic_fin_spec (d + n + 2) (fun s => mem_and_valuation_lt_one_of_specialization (d + n + 2) (u s)) hb
    (hg.mono fun s hs => (blo_104.2 (u s)).2.1 hs)
  have h_ne_zero_42 : monic_of_monic_specializations (mem_and_valuation_lt_one_of_specialization (d + n + 2) (u 0)) = ∏ i, (X - C (y 0 i)) := by
    simpa [zero_pow hN.ne'] using height_bound_prod.self_of_nhds
  have hτ : ∀ i, ∃ t < L, y 0 i = β t := fun i => by
    have scaled_root_bound : (monic_of_monic_specializations (mem_and_valuation_lt_one_of_specialization (d + n + 2) (u 0))).eval (y 0 i) = 0 := by
      rw [h_ne_zero_42, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [(blo_104.2 (u 0)).1, eval_mul, mul_eq_zero] at scaled_root_bound
    rcases scaled_root_bound with h | h
    · exact h_loc_11894.1.2.2 (y 0 i) (Or.inr h)
    · rw [eval_prod, Finset.prod_eq_zero_iff] at h
      obtain ⟨p, -, hp⟩ := h
      obtain ⟨t, ht, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := h_loc_11894.2 p
      refine ⟨t, ht, ?_⟩
      rw [← exists_ad_nilpotent_eigenvector_of_row_pairings]
      simpa [sub_eq_zero] using hp
  choose τ h_mem_1985 hτ using hτ
  have hβ : ∀ t < L, ∀ t' < L, (β t).re = (β t').re → t = t' := fun t ht t' ht' h =>
    interval_index_unique h_loc_11894.1.1 (h_loc_11894.1.2.1 t ht) (h ▸ h_loc_11894.1.2.1 t' ht')
  have ten_101 : Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((continuous_pow N).tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [zero_pow hN.ne'] using h
    · filter_upwards [self_mem_nhdsWithin] with s hs using pow_ne_zero N hs
  have hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s) := by
    filter_upwards [ten_101.eventually hg, nhdsWithin_le_nhds height_bound_prod] with s hs hps
    have h := (blo_104.2 (u (s ^ N))).2.1 hs
    rw [hps] at h
    exact separable_prod_X_sub_C_iff.1 h
  have twisted_real_part_cosine_bound : ∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j := fun i j h => by
    rw [hτ i, hτ j] at h ⊢
    rw [hβ _ (h_mem_1985 i) _ (h_mem_1985 j) h]
  obtain ⟨ω, hω⟩ := exists_bounded_integral_vectors.nested (d + n + 2) Q.R' y hy hinj twisted_real_part_cosine_bound
  have hcol : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i, (y s i).re ∈ Ioo (a (τ i)) (a (τ i + 1)) := by
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun s => (y s i).re) 0 :=
      Complex.continuous_re.continuousAt.comp ((continuous_apply i).continuousAt.comp hy.continuousAt)
    exact hc.eventually_mem (isOpen_Ioo.mem_nhds (by rw [hτ i]; exact h_loc_11894.1.2.1 _ (h_mem_1985 i)))
  obtain ⟨O, hO, h_loc_10562⟩ := integer_filter_condition_1 k d n Q (u 0) L a β h_loc_11894
  obtain ⟨O', h_loc_12522, hNN⟩ := finite_set_result_eq k d n Q (u 0) L a β h_loc_11894
  have h_loc_19040 : ∀ᶠ s in 𝓝 (0 : ℂ), (u s ∈ O ∧ u s ∈ O') ∧ ContinuousAt u s :=
    ((hu.continuousAt.eventually_mem hO).and (hu.continuousAt.eventually_mem h_loc_12522)).and
      (hu.eventually_analyticAt.mono fun s hs => hs.continuousAt)
  have scaled_root_bound : Tendsto (fun r : ℝ => r ^ (N : ℝ)⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((Real.continuous_rpow_const (inv_nonneg.2 (Nat.cast_nonneg N))).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hN.ne'))] at h
    · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _
  filter_upwards [scaled_root_bound.eventually (hω.and (eventually_small_circles (height_bound_prod.and hcol))),
    eventually_small_circles h_loc_19040, self_mem_nhdsWithin] with r hρ hr hr0 x hx0 hx h_loc_3526
  obtain ⟨h_arg_13440, h_loc_16330⟩ := hρ
  have h_le_7320 : (r ^ (N : ℝ)⁻¹) ^ N = r := Real.rpow_inv_natCast_pow (le_of_lt hr0) hN.ne'
  have hxc := continuous_circle_lift hx fun θ => (hr θ).2
  have hxp := periodic_circle_lift hx
  have h_loc_4426 : path_group_condition A (fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)) 1 := by
    simpa using ((exists_bounded_integral_vectors.real_continuity _ A 1).1 x hxc).2 hxp h_loc_3526 (N * ω) (N * k.factorial)
  have h_cont_97 : Continuous fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ) := hxc.comp (by fun_prop)
  have h_loc_14280 := mem_clopen_of_continuous hQ.1 hxc hx0 (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)
  have h_cont_30 : Continuous fun θ => Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)) :=
    (finite_sum_eq k d n Q).1.comp h_cont_97
  obtain ⟨φ, hφ, -⟩ := ((exists_bounded_integral_vectors.real_spec _ _ Q.R'.K Q.R'.cocycle).1 _ h_cont_30).1
  have hfix := ((hQ.2 _ φ 1 h_cont_97 h_loc_14280 hφ h_loc_4426).1).1 rfl
  have h_loc_14372 : ∀ θ : ℝ, monic_of_monic_specializations (Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ))).1 =
      ∏ i, (X - C (y (circleMap 0 (r ^ (N : ℝ)⁻¹) (ω + (k.factorial : ℕ) * θ)) i)) := fun θ => by
    have h := (h_loc_16330 (ω + (k.factorial : ℕ) * θ)).1
    rw [circleMap_zero_pow, h_le_7320] at h
    rw [Q.all_eq, hx, ← h]
    congr 4
    push_cast
    ring
  obtain ⟨col, ψ, l, hφψ, hmono, hlo_166, hl, h_loc_4019⟩ := h_arg_13440 k.factorial _ φ h_loc_14372 hφ
  have hclosed := finite_filter_laws.finite_group_condition_3 (d + n) (Fin k) _ k.factorial col ψ l (Nat.factorial_pos k) (by simp) hmono hlo_166
    hl (hφψ ▸ hfix)
  have h_loc_16906 : (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)).1 ∈ O ∧
      (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)).1 ∈ O' := by
    rw [hx]
    exact (hr _).1
  obtain ⟨rectangular_block_matrix, h_arg_8029⟩ := (h_loc_10562 _ h_loc_16906.1).1
  have hlo_102 : ∀ p, ∃ i, Q.R'.y (Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0))) p =
      y (circleMap 0 (r ^ (N : ℝ)⁻¹) ω) i ∧ rectangular_block_matrix p = τ i := fun p => by
    obtain ⟨i, hi⟩ := exists_eq_of_prod_linear_eq ((Q.R'.prod _).symm.trans (h_loc_14372 0)) p
    rw [show ((k.factorial : ℕ) : ℝ) * 0 = 0 from mul_zero _, add_zero] at hi
    refine ⟨i, hi, interval_index_unique h_loc_11894.1.1 ((h_arg_8029.2 p).2) ?_⟩
    rw [hi]
    exact (h_loc_16330 ω).2 i
  have h_loc_19963 : ∀ p q, col p = col q ↔ rectangular_block_matrix p = rectangular_block_matrix q := fun p q => by
    obtain ⟨i, hi, hpi⟩ := hlo_102 p
    obtain ⟨j, hj, h_ne_zero_254⟩ := hlo_102 q
    rw [h_loc_4019 p q i j hi hj, hpi, h_ne_zero_254, hτ i, hτ j]
    exact ⟨fun h => hβ _ (h_mem_1985 i) _ (h_mem_1985 j) (congrArg Complex.re h), fun h => by rw [h]⟩
  have h_loc_3813 : ∀ p, bal_100 rectangular_block_matrix p = bal_100 col p := fun p => by
    ext j
    simp [bal_100, h_loc_19963]
  exact hn ((hNN _ h_loc_16906.2 rectangular_block_matrix h_arg_8029).2 hgen fun p w => h_loc_3813 p ▸ hclosed p w)

theorem analytic_continuity_criterion_5 : curve_auxiliary_hypothesis := by
  intro exists_bounded_integral_vectors finite_filter_laws analytic_result_eq analytic_witness_eq finite_sum_eq finite_polynomial_condition integer_filter_condition_1 finite_set_result_eq k d n Q A Ω v hQ u hu hgen hn hg
  obtain ⟨η, L, a, β, h_loc_11894⟩ := finite_polynomial_condition k (d + 2) n (u 0) Q.pos
  have hS := analytic_witness_eq k (d + 2) n
  have hκ : Complex.exp (η * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hlo_168 : ∀ (κ : ℂ) (w : analytic_family_type k (d + 2) n), κ ≠ 0 → ((w.eval_weighted_homogeneous_scale κ).Num_100 ↔ w.Num_100) := fun κ w hκ =>
    ((hS.2 w κ).2.2.1 hκ).2.1
  have h_loc_7251 : AnalyticAt ℂ (fun s : ℂ => (Complex.exp (η * Complex.I), u s)) 0 :=
    AnalyticAt.prod analyticAt_const hu
  have hu' : AnalyticAt ℂ (fun s => (u s).eval_weighted_homogeneous_scale (Complex.exp (η * Complex.I))) 0 :=
    AnalyticAt.comp (g := fun w : ℂ × analytic_family_type k (d + 2) n => w.2.eval_weighted_homogeneous_scale w.1)
      (f := fun s : ℂ => (Complex.exp (η * Complex.I), u s)) (hS.1 _ trivial) h_loc_7251
  have h_loc_18392 : ((u 0).eval_weighted_homogeneous_scale (Complex.exp (η * Complex.I))).projective_valuation_matrix_condition := ((hS.2 (u 0) _).2.2.1 hκ).2.2.2 hgen
  have hn' : ¬((u 0).eval_weighted_homogeneous_scale (Complex.exp (η * Complex.I))).RelatedMatrixImages := fun h =>
    hn (((hS.2 (u 0) _).2.2.1 hκ).1.1 h)
  have hg' : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ((u s).eval_weighted_homogeneous_scale (Complex.exp (η * Complex.I))).Num_100 :=
    hg.mono fun s hs => (hlo_168 _ _ hκ).2 hs
  have hA := invariant_pair_curve_condition exists_bounded_integral_vectors finite_filter_laws analytic_result_eq finite_sum_eq integer_filter_condition_1 finite_set_result_eq Q A Ω v hQ _ hu' h_loc_18392 hn'
    hg' h_loc_11894
  have hE : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt u s := hu.eventually_analyticAt.mono fun s hs => hs.continuousAt
  filter_upwards [hA, eventually_small_circles hE] with r hr hc x g hx0 hx h_loc_3526 hg1
  subst hg1
  have hxc := continuous_circle_lift hx hc
  let H : ℝ × ℝ → InvariantPairApproximation k (d + 2) n := fun p =>
    ⟨(x p.1).1.eval_weighted_homogeneous_scale (Complex.exp ((p.2 * η : ℝ) * Complex.I)), (hlo_168 _ _ (Complex.exp_ne_zero _)).2 (x p.1).2⟩
  have h_loc_1738 : Continuous H := by
    refine continuous_induced_rng.2 ?_
    change Continuous ((fun w : ℂ × analytic_family_type k (d + 2) n => w.2.eval_weighted_homogeneous_scale w.1) ∘
      fun p : ℝ × ℝ => (Complex.exp ((p.2 * η : ℝ) * Complex.I), (x p.1).1))
    exact hS.1.continuous.comp (by fun_prop)
  have h_loc_1217 : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t => by
    have h := periodic_circle_lift hx 0
    rw [zero_add] at h
    simp only [H, h]
  have h_ne_zero_173 : (fun θ => H (θ, 0)) = x := funext fun θ => Subtype.ext (by simp [H, (hS.2 _ 1).1])
  have h_loc_18055 := (exists_bounded_integral_vectors.real_continuity _ A 1).2 H h_loc_1738 h_loc_1217 (h_ne_zero_173 ▸ h_loc_3526)
  have h_le_2045 : H (0, 1) ∈ Ω := mem_clopen_of_continuous hQ.1 (f := fun t => H (0, t))
    (h_loc_1738.comp (by fun_prop)) (a := 0) (by simpa only [h_ne_zero_173] using congrFun h_ne_zero_173 0 ▸ hx0) 1
  exact hr (fun θ => H (θ, 1)) h_le_2045 (fun θ => by simp [H, hx]) h_loc_18055

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
