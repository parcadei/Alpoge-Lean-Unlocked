import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
open FiniteGroupBounds

variable {k d : ℕ}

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

private theorem continuous_circle_lift {u : ℂ → GaloisEquivariantPlaneData k d} {r : ℝ} {x : ℝ → Num_100 k d}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) (hu : ∀ θ, ContinuousAt u (circleMap 0 r θ)) : Continuous x := by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ x) = fun θ => u (circleMap 0 r θ) := funext hx
  rw [h]
  exact continuous_iff_continuousAt.2 fun θ => (hu θ).comp (continuous_circleMap 0 r).continuousAt

private theorem periodic_circle_lift {u : ℂ → GaloisEquivariantPlaneData k d} {r : ℝ} {x : ℝ → Num_100 k d}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) : Function.Periodic x (2 * Real.pi) := fun θ =>
  Subtype.ext (by rw [hx, hx, periodic_circleMap 0 r θ])

private theorem carry_lift_estimate (group_bound_data : CarryLiftHypotheses) (real_spec : commute_and_diagonal_germ) (analytic_fin_spec : analytic_splitting_after_power_substitution)
    (nested : differentiability_condition_4) (real_continuity : prime_power_window_differential_condition) (polynomial_finset_spec : analytic_growth_estimate_2) (Q : NormalLevelSubgroup k (d + 2))
    (A : Tow_100 (Num_100 k (d + 2))) (Ω : Set (Num_100 k (d + 2))) (v : Fin k) (hQ : Q.SignExponentEncoding A Ω v)
    (u : ℂ → GaloisEquivariantPlaneData k (d + 2)) (hu : AnalyticAt ℂ u 0) (hn : ¬(u 0).RelatedMatrixImages)
    (hg : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).Num_100) {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (h_loc_11894 : ValuedChartConditions (u 0) L a β) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : ℝ → Num_100 k (d + 2), x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
      ¬path_group_condition A x 1 := by
  classical
  obtain ⟨N, y, hN, hy, height_bound_prod⟩ := analytic_fin_spec (d + 2) (fun s => (u s).2) (analyticAt_snd.comp hu)
    (hg.mono fun s hs => hs.2)
  have h_ne_zero_42 : monic_of_monic_specializations (u 0).2 = ∏ i, (X - C (y 0 i)) := by
    simpa [zero_pow hN.ne'] using height_bound_prod.self_of_nhds
  have hτ : ∀ i, ∃ t < L, y 0 i = β t := fun i => h_loc_11894.2.2 (y 0 i) (Or.inr (by
    rw [h_ne_zero_42, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)))
  choose τ h_mem_1985 hτ using hτ
  have hβ : ∀ t < L, ∀ t' < L, (β t).re = (β t').re → t = t' := fun t ht t' ht' h =>
    interval_index_unique h_loc_11894.1 (h_loc_11894.2.1 t ht) (h ▸ h_loc_11894.2.1 t' ht')
  have ten_101 : Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((continuous_pow N).tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [zero_pow hN.ne'] using h
    · filter_upwards [self_mem_nhdsWithin] with s hs using pow_ne_zero N hs
  have hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s) := by
    filter_upwards [ten_101.eventually hg, nhdsWithin_le_nhds height_bound_prod] with s hs hps
    have h := hs.2
    rw [hps] at h
    exact separable_prod_X_sub_C_iff.1 h
  have twisted_real_part_cosine_bound : ∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j := fun i j h => by
    rw [hτ i, hτ j] at h ⊢
    rw [hβ _ (h_mem_1985 i) _ (h_mem_1985 j) h]
  obtain ⟨ω, hω⟩ := nested (d + 2) Q.R y hy hinj twisted_real_part_cosine_bound
  have hcol : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i, (y s i).re ∈ Ioo (a (τ i)) (a (τ i + 1)) := by
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun s => (y s i).re) 0 :=
      Complex.continuous_re.continuousAt.comp ((continuous_apply i).continuousAt.comp hy.continuousAt)
    exact hc.eventually_mem (isOpen_Ioo.mem_nhds (by rw [hτ i]; exact h_loc_11894.2.1 _ (h_mem_1985 i)))
  obtain ⟨h_loc_6968, O, hO, h_loc_9486⟩ := polynomial_finset_spec k d Q (u 0) L a β h_loc_11894
  have h_loc_19040 : ∀ᶠ s in 𝓝 (0 : ℂ), u s ∈ O ∧ ContinuousAt u s :=
    (hu.continuousAt.eventually_mem hO).and (hu.eventually_analyticAt.mono fun s hs => hs.continuousAt)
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
    simpa using ((real_continuity _ A 1).1 x hxc).2 hxp h_loc_3526 (N * ω) (N * k.factorial)
  have h_cont_97 : Continuous fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ) := hxc.comp (by fun_prop)
  have h_loc_14280 := mem_clopen_of_continuous hQ.1 hxc hx0 (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)
  have h_cont_30 : Continuous fun θ => (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)).exists_integral_polynomial_simple_root :=
    continuous_induced_rng.2 ((continuous_snd.comp continuous_subtype_val).comp h_cont_97)
  obtain ⟨φ, hφ, -⟩ := ((real_spec _ _ Q.R.K Q.R.cocycle).1 _ h_cont_30).1
  have hfix := ((hQ.2 _ φ 1 h_cont_97 h_loc_14280 hφ h_loc_4426).1).1 rfl
  have h_loc_14372 : ∀ θ : ℝ, monic_of_monic_specializations (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)).exists_integral_polynomial_simple_root.1 =
      ∏ i, (X - C (y (circleMap 0 (r ^ (N : ℝ)⁻¹) (ω + (k.factorial : ℕ) * θ)) i)) := fun θ => by
    have h := (h_loc_16330 (ω + (k.factorial : ℕ) * θ)).1
    rw [circleMap_zero_pow, h_le_7320] at h
    change monic_of_monic_specializations (x _).1.2 = _
    rw [hx, ← h]
    congr 4
    push_cast
    ring
  obtain ⟨col, ψ, l, hφψ, hmono, hlo_166, hl, h_loc_4019⟩ := h_arg_13440 k.factorial _ φ h_loc_14372 hφ
  have hclosed := group_bound_data.twist d (Fin k) _ k.factorial col ψ l (Q.edges _).1.1 (Nat.factorial_pos k)
    (by simp) hmono hlo_166 hl (hφψ ▸ hfix)
  obtain ⟨rectangular_block_matrix, h_arg_8029, h_loc_18314⟩ := h_loc_9486 (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)) (by rw [hx]; exact (hr _).1)
  have hlo_102 : ∀ p, ∃ i, Q.R.y (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)).exists_integral_polynomial_simple_root p =
      y (circleMap 0 (r ^ (N : ℝ)⁻¹) ω) i ∧ rectangular_block_matrix p = τ i := fun p => by
    obtain ⟨i, hi⟩ := exists_eq_of_prod_linear_eq ((Q.R.prod _).symm.trans (h_loc_14372 0)) p
    rw [show ((k.factorial : ℕ) : ℝ) * 0 = 0 from mul_zero _, add_zero] at hi
    refine ⟨i, hi, interval_index_unique h_loc_11894.1 ((h_arg_8029.2 p).2) ?_⟩
    rw [hi]
    exact (h_loc_16330 ω).2 i
  have h_loc_19963 : ∀ p q, col p = col q ↔ rectangular_block_matrix p = rectangular_block_matrix q := fun p q => by
    obtain ⟨i, hi, hpi⟩ := hlo_102 p
    obtain ⟨j, hj, h_ne_zero_254⟩ := hlo_102 q
    rw [h_loc_4019 p q i j hi hj, hpi, h_ne_zero_254, hτ i, hτ j]
    exact ⟨fun h => hβ _ (h_mem_1985 i) _ (h_mem_1985 j) (congrArg Complex.re h), fun h => by rw [h]⟩
  have hnormal : ∀ t < L, (u 0).leading_coordinate_condition_1 (β t) := fun t ht => by
    refine (h_loc_18314 t ht).2.2.2 fun w => ?_
    by_cases hp : ∃ p, rectangular_block_matrix p = t
    · obtain ⟨p, rfl⟩ := hp
      have h_loc_3813 : (Finset.univ.filter fun i => rectangular_block_matrix i = rectangular_block_matrix p) = bal_100 col p := by
        ext j
        simp [bal_100, h_loc_19963]
      rw [h_loc_3813]
      exact hclosed p w
    · push Not at hp
      have hempty : (Finset.univ.filter fun i => rectangular_block_matrix i = t) = ∅ := by
        ext j
        simp [hp j]
      rw [hempty]
      refine ⟨1, one_pos, ?_⟩
      have h1 : w_arith.PolynomialLinearAlgebra_1.Order.card_le_of_derivative_lower_bound (∅ : Finset (Fin (d + 2))) = 1 := by
        simp [w_arith.PolynomialLinearAlgebra_1.Order.card_le_of_derivative_lower_bound, w_arith.PolynomialLinearAlgebra_1.Order.exists_eventual_affine_exponent]
      rw [h1, one_pow]
      exact (group_bound_data.translation_bound_of_steps d (Fin k) _ w).2.2.1
  apply hn
  intro T
  by_cases hT : ∃ t < L, T = β t
  · obtain ⟨t, ht, rfl⟩ := hT
    exact hnormal t ht
  · push Not at hT
    exact h_loc_6968 T hT

theorem analytic_continuation_condition_33 : arithmetic_hypothesis_4 := by
  intro group_bound_data real_spec analytic_fin_spec nested valued_polynomial_data real_continuity residue_fiber_index polynomial_finset_spec k d Q A Ω v hQ u hu hn hg
  obtain ⟨η, L, a, β, h_loc_11894⟩ := residue_fiber_index k (d + 2) (u 0) Q.pos
  have hS := valued_polynomial_data k (d + 2)
  have hlo_168 : ∀ (κ : ℂ) (w : GaloisEquivariantPlaneData k (d + 2)), κ ≠ 0 → ((GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ w).Num_100 ↔ w.Num_100) := fun κ w hκ =>
    ((hS.2 w κ).2.2.2.1 hκ).2.2
  have hκ : Complex.exp (η * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have h_loc_7251 : AnalyticAt ℂ (fun s : ℂ => (Complex.exp (η * Complex.I), u s)) 0 :=
    AnalyticAt.prod analyticAt_const hu
  have hu' : AnalyticAt ℂ (fun s => GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale (Complex.exp (η * Complex.I)) (u s)) 0 :=
    AnalyticAt.comp (g := fun w : ℂ × GaloisEquivariantPlaneData k (d + 2) => GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale w.1 w.2)
      (f := fun s : ℂ => (Complex.exp (η * Complex.I), u s)) (hS.1 _ trivial) h_loc_7251
  have hn' : ¬(GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale (Complex.exp (η * Complex.I)) (u 0)).RelatedMatrixImages := fun h =>
    hn ((((hS.2 (u 0) _).2.2.2.1 hκ).2.1).1 h)
  have hg' : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale (Complex.exp (η * Complex.I)) (u s)).Num_100 :=
    hg.mono fun s hs => (hlo_168 _ _ hκ).2 hs
  have hA := carry_lift_estimate group_bound_data real_spec analytic_fin_spec nested real_continuity polynomial_finset_spec Q A Ω v hQ _ hu' hn' hg'
    h_loc_11894
  have hE : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt u s := hu.eventually_analyticAt.mono fun s hs => hs.continuousAt
  filter_upwards [hA, eventually_small_circles hE] with r hr hc x g hx0 hx h_loc_3526 hg1
  subst hg1
  have hxc := continuous_circle_lift hx hc
  let H : ℝ × ℝ → Num_100 k (d + 2) := fun p =>
    ⟨GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale (Complex.exp ((p.2 * η : ℝ) * Complex.I)) (x p.1).1,
      (hlo_168 _ _ (Complex.exp_ne_zero _)).2 (x p.1).2⟩
  have h_loc_1738 : Continuous H := by
    refine continuous_induced_rng.2 ?_
    change Continuous ((fun w : ℂ × GaloisEquivariantPlaneData k (d + 2) => GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale w.1 w.2) ∘
      fun p : ℝ × ℝ => (Complex.exp ((p.2 * η : ℝ) * Complex.I), (x p.1).1))
    exact hS.1.continuous.comp (by fun_prop)
  have h_loc_1217 : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t => by
    have h := periodic_circle_lift hx 0
    rw [zero_add] at h
    simp only [H, h]
  have h_ne_zero_173 : (fun θ => H (θ, 0)) = x := funext fun θ => Subtype.ext (by simp [H, (hS.2 _ 1).1])
  have h_loc_18055 := (real_continuity _ A 1).2 H h_loc_1738 h_loc_1217 (h_ne_zero_173 ▸ h_loc_3526)
  have h_le_2045 : H (0, 1) ∈ Ω := mem_clopen_of_continuous hQ.1 (f := fun t => H (0, t))
    (h_loc_1738.comp (by fun_prop)) (a := 0) (by simpa only [h_ne_zero_173] using congrFun h_ne_zero_173 0 ▸ hx0) 1
  exact hr (fun θ => H (θ, 1)) h_le_2045 (fun θ => by simp [H, hx]) h_loc_18055

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
