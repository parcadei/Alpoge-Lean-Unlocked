import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
open _root_.w_arith.PolynomialLinearAlgebra_1.Order FiniteGroupBounds Complex

private theorem eventually_small_circles {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, P (circleMap 0 r θ) := by
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr θ
  apply hP
  rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem circle_map_zpow {r : ℝ} (hr : 0 < r) (θ : ℝ) (e : ℤ) :
    circleMap 0 r θ ^ e = exp (((e * Real.log r : ℝ) : ℂ) + ((e * θ : ℝ) : ℂ) * I) := by
  have h : circleMap 0 r θ = exp ((Real.log r : ℂ) + (θ : ℂ) * I) := by
    rw [circleMap, zero_add, exp_add, ← ofReal_exp, Real.exp_log hr]
  rw [h, ← exp_int_mul]
  push_cast
  ring_nf

private theorem exp_add_int_mul_two_pi_i (z : ℂ) (n : ℤ) :
    exp (z + n * (2 * Real.pi * I)) = exp z := by
  rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private theorem eq_conj_of_preserves_zero_coloring {d m : ℕ} {φ : MulAut (Order.DirectionalValuationData d)}
    (h : preserves_valuation_coloring (fun _ => 0) m φ) : φ = MulAut.conj ((card_le_of_derivative_lower_bound Finset.univ ^ m)⁻¹) := by
  have hb : ∀ i, bal_100 (fun _ : Fin d => 0) i = Finset.univ := fun i => by ext; simp [bal_100]
  have hφ : φ.toMonoidHom = (MulAut.conj ((card_le_of_derivative_lower_bound Finset.univ ^ m)⁻¹)).toMonoidHom := by
    apply PresentedGroup.ext
    intro i
    have hi := h i
    simp only [hb, gen] at hi
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    exact hi
  exact MulEquiv.ext fun w => DFunLike.congr_fun hφ w

private theorem continuous_window_root {X : Type*} [TopologicalSpace X] {k d : ℕ} {f : X → Num_100 k d}
    (hf : Continuous f) : Continuous fun x => (f x).exists_integral_polynomial_simple_root := by
  unfold Num_100.exists_integral_polynomial_simple_root
  exact ((continuous_snd.comp continuous_subtype_val).comp hf).subtype_mk _

theorem continuous_polynomial_family_1 : chart_condition := by
  intro real_spec _ _ finite_index_eq_3 valued_polynomial_data real_continuity residue_fiber_index polynomial_finset_spec finite_continuity_eq finite_index_law k d Q A Ω v
    hR u e hu hcusp
  have aev_102 := valued_polynomial_data k (d + 2)
  have eval_weighted_homogeneous_smul_1 : Continuous fun w : ℂ × GaloisEquivariantPlaneData k (d + 2) => GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale w.1 w.2 :=
    continuousOn_univ.1 aev_102.1.continuousOn
  obtain ⟨η, L, a, β, h_loc_11894⟩ := residue_fiber_index k (d + 2) (u 0) Q.pos
  obtain ⟨u', hu'⟩ : ∃ u' : ℂ → GaloisEquivariantPlaneData k (d + 2), u' = fun s => GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale (exp (η * I)) (u s) :=
    ⟨_, rfl⟩
  have h_ne_zero_415 : ContinuousAt u' 0 := by
    rw [hu']
    exact ContinuousAt.comp (g := fun w : ℂ × GaloisEquivariantPlaneData k (d + 2) => GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale w.1 w.2)
      (f := fun s => (exp (η * I), u s)) eval_weighted_homogeneous_smul_1.continuousAt (continuousAt_const.prodMk hu.continuousAt)
  have h_loc_4579 : ¬GaloisEquivariantPlaneData.analytic_curve_condition_1 u' := fun h =>
    hcusp ((aev_102.2 (u 0) (exp (η * I))).2.2.2.2 (norm_exp_ofReal_mul_I η) u (hu' ▸ h))
  have h_loc_22479 : ValuedChartConditions (u' 0) L a β := by rw [hu']; exact h_loc_11894
  obtain ⟨-, O, hO, hcols⟩ := polynomial_finset_spec k d Q (u' 0) L a β h_loc_22479
  have hoff := finite_index_law k d Q u' L a β v h_ne_zero_415 h_loc_22479 h_loc_4579
  filter_upwards [eventually_small_circles hu.eventually_analyticAt,
    eventually_small_circles (h_ne_zero_415.eventually_mem hO), eventually_small_circles hoff,
    self_mem_nhdsWithin] with r han combine_arithmetic_bounds h_arg_5438 (hr : 0 < r)
  intro x g hx0 hx h_loc_3526
  have hlo_168 : ∀ θ, (u (circleMap 0 r θ)).Num_100 := fun θ => by
    have h := (x θ).2
    rw [hx θ] at h
    exact ((aev_102.2 _ _).2.2.2.1 (zpow_ne_zero e (circleMap_ne_center hr.ne'))).2.2.1 h
  have h_loc_16330 : Continuous fun θ => u (circleMap 0 r θ) :=
    continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (g := u) (f := circleMap 0 r) (han θ).continuousAt
        (continuous_circleMap 0 r).continuousAt
  obtain ⟨V, hV, hVc⟩ : ∃ V : ℂ → ℝ → Num_100 k (d + 2),
      (∀ z θ, (V z θ).1 = GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale (exp z) (u (circleMap 0 r θ))) ∧
        Continuous fun p : ℂ × ℝ => V p.1 p.2 :=
    ⟨fun z θ => ⟨_, ((aev_102.2 _ _).2.2.2.1 (exp_ne_zero z)).2.2.2 (hlo_168 θ)⟩, fun _ _ => rfl,
      (Continuous.comp (g := fun w : ℂ × GaloisEquivariantPlaneData k (d + 2) => GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale w.1 w.2)
        (f := fun p : ℂ × ℝ => (exp p.1, u (circleMap 0 r p.2))) eval_weighted_homogeneous_smul_1
        ((continuous_exp.comp continuous_fst).prodMk (h_loc_16330.comp continuous_snd))).subtype_mk _⟩
  have h_loc_21031 : ∀ z z' θ θ', exp z = exp z' → circleMap 0 r θ = circleMap 0 r θ' →
      V z θ = V z' θ' :=
    fun z z' θ θ' h h' => Subtype.ext (by rw [hV, hV, h, h'])
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ (z z' : ℂ) (n : ℤ), z = z' + n * (2 * Real.pi * I) → exp z = exp z' := by
    rintro z z' n rfl
    exact exp_add_int_mul_two_pi_i z' n
  have h_loc_18853 : ∀ θ, circleMap 0 r (θ + 2 * Real.pi) = circleMap 0 r θ := periodic_circleMap 0 r
  let H : ℝ × ℝ → Num_100 k (d + 2) := fun p =>
    V ((((1 - p.2) * ((e : ℝ) * Real.log r) : ℝ) : ℂ) + (((e : ℝ) * p.1 + p.2 * η : ℝ) : ℂ) * I) p.1
  let h_loc_4108 : ℝ × ℝ → Num_100 k (d + 2) := fun p => V ((((e : ℝ) * p.1 + η : ℝ) : ℂ) * I) p.2
  have h_loc_1738 : Continuous H := hVc.comp (f := fun p : ℝ × ℝ =>
    ((((1 - p.2) * ((e : ℝ) * Real.log r) : ℝ) : ℂ) + (((e : ℝ) * p.1 + p.2 * η : ℝ) : ℂ) * I, p.1))
    (by fun_prop)
  have h_loc_8274 : Continuous h_loc_4108 :=
    hVc.comp (f := fun p : ℝ × ℝ => ((((e : ℝ) * p.1 + η : ℝ) : ℂ) * I, p.2)) (by fun_prop)
  have h_ne_zero_173 : ∀ θ, H (θ, 0) = x θ := fun θ => Subtype.ext (by
    show (V _ θ).1 = (x θ).1
    rw [hV, hx θ, circle_map_zpow hr θ e]
    congr 2
    push_cast
    ring)
  have h_loc_1217 : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t =>
    h_loc_21031 _ _ _ _ (parabolic_lie_automorphism_exp_of_nilpotent_ad _ _ e (by push_cast; ring)) (by rw [← zero_add (2 * Real.pi)]; exact h_loc_18853 0)
  have hle_101 : ∀ θ, H (θ, 1) = h_loc_4108 (θ, θ) := fun θ =>
    h_loc_21031 _ _ _ _ (by congr 1; push_cast; ring) rfl
  have h_loc_18055 : path_group_condition A (fun θ => h_loc_4108 (θ, θ)) g := by
    have h := (real_continuity _ A g).2 H h_loc_1738 h_loc_1217
      (by rw [show (fun θ => H (θ, 0)) = x from funext h_ne_zero_173]; exact h_loc_3526)
    rwa [show (fun θ => H (θ, 1)) = fun θ => h_loc_4108 (θ, θ) from funext hle_101] at h
  have h_le_2045 : h_loc_4108 (0, 0) ∈ Ω := by
    have h_mem_1760 : Continuous fun t : ℝ => H (0, t) :=
      h_loc_1738.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop)
    have hsub := (isPreconnected_range h_mem_1760).subset_isClopen hR.1 ⟨x 0, ⟨0, h_ne_zero_173 0⟩, hx0⟩
    rw [← hle_101 0]
    exact hsub ⟨1, rfl⟩
  have integral_of_derivation_valuation_bounds := real_spec (Isn_100 (d + 2)) (MulAut (Order.DirectionalValuationData (d + 2))) Q.R.K Q.R.cocycle
  let mixed_anticommutator_eq_scaled_delta : ℝ → Isn_100 (d + 2) := fun θ => (V (((θ + η : ℝ) : ℂ) * I) 0).exists_integral_polynomial_simple_root
  have h_cont_54 : Continuous mixed_anticommutator_eq_scaled_delta := continuous_window_root
    (hVc.comp (f := fun θ : ℝ => (((θ + η : ℝ) : ℂ) * I, (0 : ℝ))) (by fun_prop))
  have h_lt_595 : Function.Periodic mixed_anticommutator_eq_scaled_delta (2 * Real.pi) := fun θ =>
    congrArg Num_100.exists_integral_polynomial_simple_root (h_loc_21031 _ _ _ _ (parabolic_lie_automorphism_exp_of_nilpotent_ad _ _ 1 (by push_cast; ring)) rfl)
  obtain ⟨g1, hg1⟩ := (integral_of_derivation_valuation_bounds.1 mixed_anticommutator_eq_scaled_delta h_cont_54).1.exists
  have hy1 : ∀ θ : ℝ,
      (mixed_anticommutator_eq_scaled_delta θ).1 = (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale (exp (θ * I)) (V (((0 + η : ℝ) : ℂ) * I) 0).1).2 := fun θ => by
    show (V _ 0).1.2 = _
    rw [hV, hV, ← (aev_102.2 _ _).2.1, ← exp_add]
    congr 3
    push_cast
    ring
  have h_loc_4801 : preserves_valuation_coloring (fun _ => 0) k g1 := by
    refine finite_index_eq_3 (d + 2) Q.R mixed_anticommutator_eq_scaled_delta (fun _ => 0) (fun _ => 0) k g1 h_cont_54 monotone_const
      (fun _ _ _ => rfl) (fun _ _ h => absurd h (lt_irrefl 0)) (fun θ => ?_) hg1
    have h0 : monic_of_monic_specializations (V (((0 + η : ℝ) : ℂ) * I) 0).1.2 = ∏ i, (X - C (Q.R.y (mixed_anticommutator_eq_scaled_delta 0) i)) :=
      Q.R.prod (mixed_anticommutator_eq_scaled_delta 0)
    rw [hy1 θ, (aev_102.2 _ (exp (θ * I))).2.2.1 _ h0]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← exp_nat_mul]
    simp only [zero_add, sub_zero, mul_assoc]
  have h_loc_13755 := eq_conj_of_preserves_zero_coloring h_loc_4801
  have h_loc_21134 : DifferentiablePointGerm Q.R.K (fun θ => (h_loc_4108 (θ, 0)).exists_integral_polynomial_simple_root) (g1 ^ e) := (integral_of_derivation_valuation_bounds.1 mixed_anticommutator_eq_scaled_delta h_cont_54).2 g1 h_lt_595 hg1 e
  have h_cont_62 : Continuous fun θ : ℝ => h_loc_4108 (0, θ) :=
    h_loc_8274.comp (f := fun θ : ℝ => ((0 : ℝ), θ)) (by fun_prop)
  obtain ⟨g', hg'⟩ := (integral_of_derivation_valuation_bounds.1 (fun θ => (h_loc_4108 (0, θ)).exists_integral_polynomial_simple_root) (continuous_window_root h_cont_62)).1.exists
  have h_loc_6498 : ∀ θ, (h_loc_4108 (0, θ)).1 = u' (circleMap 0 r θ) := fun θ => by
    show (V _ θ).1 = _
    rw [hV, hu']
    dsimp only
    congr 2
    push_cast
    ring
  obtain ⟨col, hcol, -⟩ := hcols (h_loc_4108 (0, 0)) (by rw [h_loc_6498]; exact combine_arithmetic_bounds 0)
  have hfix := finite_continuity_eq k (d + 2) Q.R (fun θ => h_loc_4108 (0, θ)) L a col g' h_loc_11894.1 h_cont_62
    (fun θ => (hcols (h_loc_4108 (0, θ)) (by rw [h_loc_6498]; exact combine_arithmetic_bounds θ)).imp fun _ h => h.1) hcol hg'
  have huniv : g' (card_le_of_derivative_lower_bound Finset.univ) = card_le_of_derivative_lower_bound Finset.univ := by
    have h := (hfix L).1
    rwa [show (Finset.univ.filter fun i => col i ≤ L) = Finset.univ from
      Finset.filter_true_of_mem fun i _ => (hcol.2 i).1.le] at h
  have h_loc_20120 := integral_of_derivation_valuation_bounds.2 (fun p => (h_loc_4108 p).exists_integral_polynomial_simple_root) (g1 ^ e) g' (continuous_window_root h_loc_8274)
    (fun p => congrArg Num_100.exists_integral_polynomial_simple_root (h_loc_21031 _ _ _ _
      (parabolic_lie_automorphism_exp_of_nilpotent_ad _ _ e (by simp only [Prod.fst_add]; push_cast; ring)) (by simp)))
    (fun p => congrArg Num_100.exists_integral_polynomial_simple_root (h_loc_21031 _ _ _ _ (by simp)
      (by simp only [Prod.snd_add]; exact h_loc_18853 p.2))) h_loc_21134 hg'
  obtain ⟨n, t, hw⟩ := h_arg_5438 0 (h_loc_4108 (0, 0)) col (h_loc_6498 0) hcol
  refine (hR.2 (fun θ => h_loc_4108 (θ, θ)) (g' * g1 ^ e) g
    (h_loc_8274.comp (f := fun θ : ℝ => (θ, θ)) (by fun_prop)) h_le_2045 h_loc_20120.2 h_loc_18055).2 _ e hw ?_
  have hY : g' ((card_le_of_derivative_lower_bound Finset.univ ^ k)⁻¹ ^ e) = (card_le_of_derivative_lower_bound Finset.univ ^ k)⁻¹ ^ e := by
    rw [map_zpow, map_inv, map_pow, huniv]
  have hW : g' (card_le_of_derivative_lower_bound Finset.univ ^ n * card_le_of_derivative_lower_bound {j | col j ≤ t}) =
      card_le_of_derivative_lower_bound Finset.univ ^ n * card_le_of_derivative_lower_bound {j | col j ≤ t} := by
    rw [map_mul, map_pow, huniv, (hfix t).1]
  have ten_101 : (card_le_of_derivative_lower_bound (Finset.univ : Finset (Fin (d + 2))) ^ k)⁻¹ ^ e =
      (card_le_of_derivative_lower_bound Finset.univ ^ ((k : ℤ) * e))⁻¹ := by
    rw [inv_zpow, zpow_mul, zpow_natCast]
  rw [MulAut.mul_apply, h_loc_13755, ← map_zpow, MulAut.conj_apply, map_mul, map_mul, map_inv, hY, hW,
    ten_101, inv_inv]

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
