import P.DirectionalValuationData_M17190

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

private theorem sublevel_mono {X : Type} [TopologicalSpace X] {n : ℕ} (U : BoundaryClosedFlags X n) {φ ψ : X → ℝ}
    (h : ∀ x, φ x ≤ ψ x) : U.exists_spanning_families_of_power_bound φ ⊆ U.exists_spanning_families_of_power_bound ψ := by
  rintro f ⟨hf, hz, hm⟩
  refine ⟨hf, hz, lt_of_le_of_lt ?_ hm⟩
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  dsimp only
  gcongr
  exact h _

private theorem affine_le_of_discrete_convex (D : ℤ → ℝ) (h : ∀ i, 2 * D i ≤ D (i + 1) + D (i - 1)) (i : ℤ) :
    D 0 + i * (D 1 - D 0) ≤ D i := by
  have hΔ : Monotone fun j : ℤ => D (j + 1) - D j := by
    refine monotone_int_of_le_succ fun j => ?_
    have := h (j + 1)
    rw [add_sub_cancel_right] at this
    linarith
  have hpos : ∀ m : ℕ, D 0 + m * (D 1 - D 0) ≤ D m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have := hΔ (show (0 : ℤ) ≤ k by positivity)
      simp only [zero_add] at this
      push_cast
      linarith
  have hneg : ∀ m : ℕ, D 0 - m * (D 1 - D 0) ≤ D (-m) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have := hΔ (show -((k : ℤ) + 1) ≤ 0 by omega)
      have e : -((k : ℤ) + 1) + 1 = -(k : ℤ) := by ring
      simp only [e, zero_add] at this
      push_cast
      linarith
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · exact hpos m
  · push_cast
    linarith [hneg m]

private theorem tendsto_floor_mul_div (t : ℝ) : Tendsto (fun x : ℝ => (⌊x * t⌋ : ℝ) / x) atTop (𝓝 t) := by
  have hei_109 : Tendsto (fun x : ℝ => t - 1 / x) atTop (𝓝 t) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_id (α := ℝ))
    simpa using (tendsto_const_nhds (x := t)).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hei_109 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [le_div_iff₀ hx, sub_mul, one_div, inv_mul_cancel₀ hx.ne']
    have := Int.sub_one_lt_floor (x * t)
    linarith
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [div_le_iff₀ hx]
    have := Int.floor_le (x * t)
    linarith

private theorem flag_rank_pos (l : EquivariantRadialContraction) {X : Type} [TopologicalSpace X] {n : ℕ} (U : BoundaryClosedFlags X n) (hU : U.radial_contraction_and_connected) :
    0 < U.finrank_adjoin_le_card_of_galois_labels := by
  obtain ⟨x, hx⟩ := hU.2.nonempty
  have hcard := (l.analytic_family_specialization_1 n X U hU.1).2.1 (U.p x) (hU.1.2.1 x hx)
  rw [← hcard]
  exact (Set.ncard_pos (hU.1.2.2.2 (U.p x))).2 ⟨x, hx, rfl⟩

private theorem chart_density_le_degree (l : EquivariantRadialContraction) (submodule_condition_of_data : finrank_span_pow_bound_by_trdeg) {X : Type} [TopologicalSpace X] {n : ℕ}
    (U : BoundaryClosedFlags X (n + 1)) (hU : U.radial_contraction_condition) : U.compact_chart_density_gluing U.α ≤ U.finrank_adjoin_le_card_of_galois_labels := by
  have orbit_height := l.germ_control_of_bounded_norm _ X U hU
  have h_loc_6282 : U.SeparatedBasisData U.α := orbit_height.2.2.2.2.2.2.1
  have h_loc_479 : U.SeparatedBasisData 0 := orbit_height.2.2.2.2.2.1
  have hα0 : ∀ x, 0 ≤ U.α x := fun x => Real.log_nonneg (by
    have : 0 ≤ exists_bounded_radical_certificate (U.p x) := Finset.sum_nonneg fun i _ => by positivity
    linarith)
  have hlim : Tendsto (fun m : ℕ => (((n + 1).factorial * dim (U.exists_spanning_families_of_power_bound (0 + (m : ℝ) • U.α)) : ℕ) : ℝ) / m ^ (n + 1))
      atTop (𝓝 U.finrank_adjoin_le_card_of_galois_labels) := by
    have := ((submodule_condition_of_data n X U hU).2 0 h_loc_479).2.1
    simpa using this
  have key : ∀ ε : ℝ, 0 < ε → limsup (fun s : ℝ => ((n + 1).factorial * dim (U.exists_spanning_families_of_power_bound (s • (U.α + ε • U.α))) : ℝ) /
      s ^ (n + 1)) atTop ≤ U.finrank_adjoin_le_card_of_galois_labels * (1 + ε) ^ (n + 1) := by
    intro ε hε
    have congruent_one_pow : (0 : ℝ) < 1 + ε := by linarith
    let m : ℝ → ℕ := fun s => ⌈s * (1 + ε)⌉₊
    have hm : Tendsto m atTop atTop := tendsto_nat_ceil_atTop.comp (tendsto_id.atTop_mul_const congruent_one_pow)
    have h_loc_12721 : Tendsto (fun s => (m s : ℝ) / s) atTop (𝓝 (1 + ε)) := by
      have h1 := ((tendsto_nat_ceil_div_atTop (R := ℝ)).comp (tendsto_id.atTop_mul_const congruent_one_pow)).mul_const (1 + ε)
      rw [one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with s hs
      simp only [Function.comp_apply, id, m]
      field_simp
    have hg : Tendsto (fun s : ℝ => ((((n + 1).factorial * dim (U.exists_spanning_families_of_power_bound (0 + (m s : ℝ) • U.α)) : ℕ) : ℝ) /
        (m s : ℝ) ^ (n + 1)) * ((m s : ℝ) / s) ^ (n + 1)) atTop (𝓝 (U.finrank_adjoin_le_card_of_galois_labels * (1 + ε) ^ (n + 1))) :=
      (hlim.comp hm).mul (h_loc_12721.pow _)
    have h_lt_203 : ∀ᶠ s : ℝ in atTop, 0 < s ∧ 0 < (m s : ℝ) := by
      filter_upwards [eventually_gt_atTop 0] with s hs
      refine ⟨hs, ?_⟩
      have : 0 < s * (1 + ε) := by positivity
      exact_mod_cast Nat.ceil_pos.2 this
    have hg' : Tendsto (fun s : ℝ => (((n + 1).factorial * dim (U.exists_spanning_families_of_power_bound (0 + (m s : ℝ) • U.α)) : ℕ) : ℝ) /
        s ^ (n + 1)) atTop (𝓝 (U.finrank_adjoin_le_card_of_galois_labels * (1 + ε) ^ (n + 1))) := by
      refine hg.congr' ?_
      filter_upwards [h_lt_203] with s hs
      obtain ⟨hs0, hm0⟩ := hs
      show _ = _
      rw [div_pow, div_mul_div_comm, mul_comm ((m s : ℝ) ^ (n + 1)), mul_div_mul_right _ _ (by positivity)]
    have hle : ∀ᶠ s : ℝ in atTop, ((n + 1).factorial * dim (U.exists_spanning_families_of_power_bound (s • (U.α + ε • U.α))) : ℝ) / s ^ (n + 1) ≤
        (((n + 1).factorial * dim (U.exists_spanning_families_of_power_bound (0 + (m s : ℝ) • U.α)) : ℕ) : ℝ) / s ^ (n + 1) := by
      filter_upwards [h_lt_203] with s hs
      have h_loc_3113 : U.IsMeromorphicUnitAtCusp (0 + (m s : ℝ) • U.α) :=
        Submodule.add_mem _ (Submodule.zero_mem _) (Submodule.smul_mem _ _ (Submodule.subset_span h_loc_6282))
      have := ((l.module_condition _ X U hU).2 _ h_loc_3113).1
      have hsub : U.exists_spanning_families_of_power_bound (s • (U.α + ε • U.α)) ⊆ U.exists_spanning_families_of_power_bound (0 + (m s : ℝ) • U.α) := sublevel_mono U fun x => by
        have hc : s * (1 + ε) ≤ (m s : ℝ) := Nat.le_ceil _
        have := hα0 x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add]
        nlinarith
      have hd : dim (U.exists_spanning_families_of_power_bound (s • (U.α + ε • U.α))) ≤ dim (U.exists_spanning_families_of_power_bound (0 + (m s : ℝ) • U.α)) :=
        Submodule.finrank_mono (Submodule.span_mono hsub)
      obtain ⟨hs0, -⟩ := hs
      rw [Nat.cast_mul]
      gcongr
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    refine Filter.limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop (x := 0) ?_) ?_
    · filter_upwards [eventually_gt_atTop 0] with s hs
      positivity
    · filter_upwards [hle, hg'.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))] with s h1 h2
      exact h1.trans h2.le
  unfold BoundaryClosedFlags.compact_chart_density_gluing
  by_cases hb : BddBelow (range fun ε : Ioi (0 : ℝ) => limsup (fun s : ℝ =>
      ((n + 1).factorial * dim (U.exists_spanning_families_of_power_bound (s • (U.α + (ε : ℝ) • U.α))) : ℝ) / s ^ (n + 1)) atTop)
  · have ht : Tendsto (fun ε : ℝ => (U.finrank_adjoin_le_card_of_galois_labels : ℝ) * (1 + ε) ^ (n + 1)) (𝓝[>] 0) (𝓝 (U.finrank_adjoin_le_card_of_galois_labels : ℝ)) := by
      have : Tendsto (fun ε : ℝ => (U.finrank_adjoin_le_card_of_galois_labels : ℝ) * (1 + ε) ^ (n + 1)) (𝓝 0) (𝓝 ((U.finrank_adjoin_le_card_of_galois_labels : ℝ) * (1 + 0) ^ (n + 1))) :=
        ((continuous_const.add continuous_id).pow _ |>.const_smul (U.finrank_adjoin_le_card_of_galois_labels : ℝ)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => ?_)
    exact (ciInf_le hb ⟨ε, hε⟩).trans (key ε hε)
  · rw [Real.iInf_of_not_bddBelow hb]
    positivity

private theorem radial_contraction_estimate (l : EquivariantRadialContraction) (lie_102 : IntegralityAndDegreeGrowthBounds) (height_parameter_estimate_1 : uniform_dimension_bound_under_perturbation) (differential_continuity_16 : frequently_dimension_lower_bound_1) (submodule_condition_of_data : finrank_span_pow_bound_by_trdeg)
    {X : Type} [TopologicalSpace X] {n : ℕ} (U : BoundaryClosedFlags X (n + 1)) (hU : U.radial_contraction_and_connected) (B : X → ℝ)
    (hB : U.SeparatedBasisData B) (t : ℝ) : U.finrank_adjoin_le_card_of_galois_labels + t * ((n + 1) * U.flag_functional B) ≤ U.compact_chart_density_gluing (U.α + t • B) := by
  classical
  have hS := hU.1
  have orbit_height := l.germ_control_of_bounded_norm _ X U hS
  have hα : U.SeparatedBasisData U.α := orbit_height.2.2.2.2.2.2.1
  have h0 : U.SeparatedBasisData 0 := orbit_height.2.2.2.2.2.1
  have inertia_action_of_finite_order : ∀ a b : ℝ, U.IsMeromorphicUnitAtCusp (a • U.α + b • B) := fun a b =>
    Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span hα))
      (Submodule.smul_mem _ b (Submodule.subset_span hB))
  obtain ⟨c, hc⟩ := height_parameter_estimate_1 (n + 1) X U B hS (Submodule.subset_span hB)
  set D : ℕ → ℤ → ℝ := fun j i => (dim (U.exists_spanning_families_of_power_bound ((j : ℝ) • U.α + (i : ℝ) • B)) : ℝ) with h_arg_1973
  have hconv : ∀ j : ℕ, ∀ i : ℤ, D j 0 + i * (D j 1 - D j 0) ≤ D j i := by
    intro j
    apply affine_le_of_discrete_convex
    intro i
    have h := lie_102.continuous_differential_condition_13 (n + 1) X U ((j : ℝ) • U.α + (i : ℝ) • B) B hU (inertia_action_of_finite_order _ _) hB
    have e1 : (j : ℝ) • U.α + (i : ℝ) • B + B = (j : ℝ) • U.α + ((i + 1 : ℤ) : ℝ) • B := by
      ext x; simp; ring
    have e2 : (j : ℝ) • U.α + (i : ℝ) • B - B = (j : ℝ) • U.α + ((i - 1 : ℤ) : ℝ) • B := by
      ext x; simp; ring
    rw [e1, e2] at h
    simp only [h_arg_1973]
    exact_mod_cast h
  have habs : ∀ j : ℕ, D j ⌊((j + c : ℕ) : ℝ) * t⌋ ≤
      dim (U.exists_spanning_families_of_power_bound (((j + c : ℕ) : ℝ) • (U.α + t • B) + 0)) := by
    intro j
    have hθ : -(((j + c : ℕ) : ℝ) * t - ⌊((j + c : ℕ) : ℝ) * t⌋) ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [Int.lt_floor_add_one (((j + c : ℕ) : ℝ) * t)],
        by linarith [Int.floor_le (((j + c : ℕ) : ℝ) * t)]⟩
    have h := (hc ((j : ℝ) • U.α + (((j + c : ℕ) : ℝ) * t) • B) (inertia_action_of_finite_order _ _) _ hθ).1
    have e1 : (j : ℝ) • U.α + (((j + c : ℕ) : ℝ) * t) • B +
        (-(((j + c : ℕ) : ℝ) * t - ⌊((j + c : ℕ) : ℝ) * t⌋)) • B =
        (j : ℝ) • U.α + ((⌊((j + c : ℕ) : ℝ) * t⌋ : ℤ) : ℝ) • B := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : (j : ℝ) • U.α + (((j + c : ℕ) : ℝ) * t) • B + (c : ℝ) • U.α =
        ((j + c : ℕ) : ℝ) • (U.α + t • B) + 0 := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; push_cast; ring
    rw [e1, e2] at h
    simp only [h_arg_1973]
    exact_mod_cast h
  have h_loc_4786 := ((submodule_condition_of_data n X U hS).2 0 h0).2.1
  have h_loc_21898 := ((submodule_condition_of_data n X U hS).2 B hB).2.2
  have hD0 : ∀ j : ℕ, D j 0 = dim (U.exists_spanning_families_of_power_bound (0 + (j : ℝ) • U.α)) := by
    intro j
    have e : (j : ℝ) • U.α + ((0 : ℤ) : ℝ) • B = 0 + (j : ℝ) • U.α := by ext x; simp
    simp only [h_arg_1973, e]
  have hD1 : ∀ j : ℕ, D j 1 = dim (U.exists_spanning_families_of_power_bound (B + (j : ℝ) • U.α)) := by
    intro j
    have e : (j : ℝ) • U.α + ((1 : ℤ) : ℝ) • B = B + (j : ℝ) • U.α := by ext x; simp; ring
    simp only [h_arg_1973, e]
  set G : ℕ → ℝ := fun j => ((n + 1).factorial : ℝ) *
    (D j 0 + ⌊((j + c : ℕ) : ℝ) * t⌋ * (D j 1 - D j 0)) / ((j + c : ℕ) : ℝ) ^ (n + 1) with h_loc_7129
  have hr : Tendsto (fun j : ℕ => (j : ℝ) / ((j + c : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_natCast_div_add_atTop (c : ℝ)
  have hk : Tendsto (fun j : ℕ => ((j + c : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat c)
  have hi := (tendsto_floor_mul_div t).comp hk
  have hlim := (h_loc_4786.mul (hr.pow (n + 1))).add
    (((tendsto_const_nhds (x := ((n : ℝ) + 1))).mul hi).mul h_loc_21898 |>.mul (hr.pow n))
  have hG : Tendsto G atTop (𝓝 (U.finrank_adjoin_le_card_of_galois_labels + t * ((n + 1) * U.flag_functional B))) := by
    have e : (U.finrank_adjoin_le_card_of_galois_labels : ℝ) * 1 ^ (n + 1) + (n + 1) * t * U.flag_functional B * 1 ^ n = U.finrank_adjoin_le_card_of_galois_labels + t * ((n + 1) * U.flag_functional B) := by
      ring
    rw [← e]
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hjc : (0 : ℝ) < ((j + c : ℕ) : ℝ) := by positivity
    simp only [Function.comp_apply, h_loc_7129, hD0, hD1, zero_add]
    generalize (dim (U.exists_spanning_families_of_power_bound ((j : ℝ) • U.α)) : ℝ) = d0
    generalize (dim (U.exists_spanning_families_of_power_bound (B + (j : ℝ) • U.α)) : ℝ) = d1
    generalize ((⌊((j + c : ℕ) : ℝ) * t⌋ : ℤ) : ℝ) = i
    generalize hk' : ((j + c : ℕ) : ℝ) = k at hjc ⊢
    have matrix_comparison_of_local_data : k ≠ 0 := hjc.ne'
    have hj0 : (j : ℝ) ≠ 0 := hj'.ne'
    rw [Nat.factorial_succ]
    push_cast
    simp only [div_pow]
    field_simp
    ring
  apply le_of_forall_sub_le
  intro η hη
  refine (differential_continuity_16 n X U (U.α + t • B) _ hS (by simpa using inertia_action_of_finite_order 1 t)).1 0 (Submodule.zero_mem _) ?_
  rw [frequently_atTop]
  intro a
  obtain ⟨J, blo_104⟩ := eventually_atTop.1 (hG.eventually (lt_mem_nhds (sub_lt_self _ hη)))
  refine ⟨((max J (⌈a⌉₊ + 1) + c : ℕ) : ℝ), ?_, ?_⟩
  · have := Nat.le_ceil a
    have h2 : (⌈a⌉₊ : ℝ) + 1 ≤ ((max J (⌈a⌉₊ + 1) + c : ℕ) : ℝ) := by
      exact_mod_cast (le_max_right J (⌈a⌉₊ + 1)).trans (Nat.le_add_right _ c)
    linarith
  · set j := max J (⌈a⌉₊ + 1)
    have hs : (0 : ℝ) < ((j + c : ℕ) : ℝ) := by
      have : 1 ≤ j := (Nat.le_add_left 1 _).trans (le_max_right _ _)
      exact_mod_cast (show 0 < j + c by omega)
    have h_le_4151 := blo_104 j (le_max_left _ _)
    have hmul : G j * ((j + c : ℕ) : ℝ) ^ (n + 1) =
        ((n + 1).factorial : ℝ) * (D j 0 + ⌊((j + c : ℕ) : ℝ) * t⌋ * (D j 1 - D j 0)) := by
      simp only [h_loc_7129]
      field_simp
    have hf : (0 : ℝ) ≤ ((n + 1).factorial : ℝ) := by positivity
    calc (U.finrank_adjoin_le_card_of_galois_labels + t * ((n + 1) * U.flag_functional B) - η) * ((j + c : ℕ) : ℝ) ^ (n + 1)
        ≤ G j * ((j + c : ℕ) : ℝ) ^ (n + 1) := by
          apply mul_le_mul_of_nonneg_right h_le_4151.le; positivity
      _ = ((n + 1).factorial : ℝ) * (D j 0 + ⌊((j + c : ℕ) : ℝ) * t⌋ * (D j 1 - D j 0)) := hmul
      _ ≤ ((n + 1).factorial : ℝ) * D j ⌊((j + c : ℕ) : ℝ) * t⌋ :=
          mul_le_mul_of_nonneg_left (hconv j _) hf
      _ ≤ ((n + 1).factorial : ℝ) * dim (U.exists_spanning_families_of_power_bound (((j + c : ℕ) : ℝ) • (U.α + t • B) + 0)) :=
          mul_le_mul_of_nonneg_left (habs j) hf

theorem differential_measure_estimate_2 : continuous_coordinate_condition_2 := by
  intro l lie_102 height_parameter_estimate_1 differential_continuity_16 submodule_condition_of_data n X _ U hU
  refine ⟨flag_rank_pos l U hU, le_antisymm (chart_density_le_degree l submodule_condition_of_data U hU.1) ?_,
    fun B hB t => radial_contraction_estimate l lie_102 height_parameter_estimate_1 differential_continuity_16 submodule_condition_of_data U hU B hB t⟩
  have h0 : U.SeparatedBasisData 0 := (l.germ_control_of_bounded_norm _ X U hU.1).2.2.2.2.2.1
  simpa using radial_contraction_estimate l lie_102 height_parameter_estimate_1 differential_continuity_16 submodule_condition_of_data U hU 0 h0 0

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
