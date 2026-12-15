import P.ExistsValuationAdaptedCoordinates_M66415

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.Core

private lemma meromorphic_factor_at_zero (β : Option ℂ) (e : ℕ) : MeromorphicAt (meromorphic_factor β e) 0 := by
  cases β with
  | none =>
    have h := ((MeromorphicAt.id (0 : ℂ)).pow e).inv
    exact h.congr (Eventually.of_forall fun s => by simp [meromorphic_factor])
  | some b =>
    have h : AnalyticAt ℂ (fun s : ℂ => b + s ^ e) 0 := analyticAt_const.add (analyticAt_id.pow e)
    exact h.meromorphicAt.congr (Eventually.of_forall fun s => by simp [meromorphic_factor])

private lemma eventually_meromorphic_factor_ne (β : Option ℂ) {e : ℕ} (he : 0 < e) (c : ℂ) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), meromorphic_factor β e s ≠ c := by
  have ten_101 : Tendsto (fun s : ℂ => s ^ e) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h := (continuous_pow e).tendsto (0 : ℂ)
    rw [zero_pow he.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have eva_108 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  cases β with
  | none =>
    have h_loc_18716 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s ^ e‖ < 1 / (‖c‖ + 1) :=
      (tendsto_norm_zero.comp ten_101).eventually (gt_mem_nhds (by positivity))
    filter_upwards [eva_108, h_loc_18716] with s hs eval2_smul_of_is_homogeneous h
    simp only [meromorphic_factor, Option.elim] at h
    have lie_weight_generator : s ^ e ≠ 0 := pow_ne_zero _ hs
    have hc : c ≠ 0 := by rintro rfl; exact inv_ne_zero lie_weight_generator h
    have h' : s ^ e = c⁻¹ := by rw [← h, inv_inv]
    rw [h', norm_inv] at eval2_smul_of_is_homogeneous
    have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [inv_eq_one_div, div_lt_div_iff₀ hcpos (by positivity)] at eval2_smul_of_is_homogeneous
    linarith
  | some b =>
    by_cases hcb : c = b
    · filter_upwards [eva_108] with s hs h
      simp only [meromorphic_factor, Option.elim, hcb, add_eq_left] at h
      exact pow_ne_zero _ hs h
    · have hpos : 0 < ‖c - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hcb)
      have h_loc_18716 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s ^ e‖ < ‖c - b‖ :=
        (tendsto_norm_zero.comp ten_101).eventually (gt_mem_nhds hpos)
      filter_upwards [h_loc_18716] with s eval2_smul_of_is_homogeneous h
      simp only [meromorphic_factor, Option.elim] at h
      rw [← h, add_sub_cancel_left] at eval2_smul_of_is_homogeneous
      exact lt_irrefl _ eval2_smul_of_is_homogeneous

private lemma eventually_mem_meromorphic_domain_2 {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ meromorphic_domain e r := by
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  have hc : Continuous fun s : ℂ => ‖s‖ ^ e := continuous_norm.pow _
  have h0 : ‖(0 : ℂ)‖ ^ e < r := by rw [norm_zero, zero_pow he.ne']; exact hr
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r := (hc.tendsto 0).eventually (gt_mem_nhds h0)
  filter_upwards [h1, nhdsWithin_le_nhds h2] with s hs1 det_eq_weight_two_minor
  exact ⟨hs1, det_eq_weight_two_minor⟩

private lemma growth_condition_sub_div {X : Type} (σ : ℂ → X) {κ θ : X → ℝ} {a t : ℝ} (m : ℝ) (hκ : complex_pullback_growth_condition σ κ a)
    (hθ : complex_pullback_growth_condition σ θ t) : complex_pullback_growth_condition σ (fun x => κ x - θ x / m) (a - t / m) := by
  obtain ⟨c₁, h₁⟩ := hκ
  obtain ⟨c₂, h₂⟩ := hθ
  refine ⟨c₁ + |m⁻¹| * c₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  have e : κ (σ s) - θ (σ s) / m - (a - t / m) * Real.log (‖s‖ ^ 2) =
      (κ (σ s) - a * Real.log (‖s‖ ^ 2)) - m⁻¹ * (θ (σ s) - t * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  calc _ ≤ |κ (σ s) - a * Real.log (‖s‖ ^ 2)| + |m⁻¹ * (θ (σ s) - t * Real.log (‖s‖ ^ 2))| := abs_sub _ _
    _ ≤ c₁ + |m⁻¹| * c₂ := by rw [abs_mul]; gcongr

private lemma twice_div_le_of_gap (a o : ℤ) {t m : ℝ} (hm : 0 < m) (ht : t = 0 ∨ t ≤ -m)
    (h : -1 < (a : ℝ) - t / m + o) : 2 * t / m ≤ (a : ℝ) + o := by
  rcases ht with rfl | ht
  · have h1 : (-1 : ℝ) < ((a + o : ℤ) : ℝ) := by push_cast; simpa using h
    have h2 : (-1 : ℤ) < a + o := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ ((a + o : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ a + o by omega)
    push_cast at h3
    simpa using h3
  · have hq : t / m ≤ -1 := by rw [div_le_iff₀ hm]; linarith
    have e : 2 * t / m = 2 * (t / m) := by ring
    rw [e]
    linarith

theorem meromorphic_field_continuity : continuous_subfield_condition := by
  intro l complex_linear_part_basis X _ C κ θ m hC hκ hθ hm h_loc_11950 h_loc_18941
  obtain ⟨k, β, e, σ, r, hE⟩ := l.level_seven_fiber_relations X C hC
  obtain ⟨hr, -, h_loc_24041, -⟩ := id hE
  obtain ⟨-, -, hInt, h_loc_14658, h_loc_12608, -, -⟩ := l.meromorphic_differential_condition_2 X C k β e σ r hC hE
  obtain ⟨-, -, -, -, -, h_arg_926, -, -, h_arg_6852⟩ := l.germ_control_of_bounded_norm 1 X C hC
  obtain ⟨h_loc_2315, -, -, -, h_arg_11460⟩ := l.degree X C hC
  have h_loc_10680 : C.IsMeromorphicUnitAtCusp κ := by
    obtain ⟨B, B', hB, hB', rfl⟩ := hκ
    exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have h_loc_9676 := (h_arg_6852 κ h_loc_10680).1
  have h_loc_23885 := (h_arg_6852 θ hθ).1
  choose h_arg_516 h_loc_17806 using fun i => hInt κ i hκ
  choose h_loc_12206 h_arg_4851 using fun i => h_loc_14658 θ i hθ
  have combine_arithmetic_bounds : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ meromorphic_domain (e i) r := fun i =>
    eventually_mem_meromorphic_domain_2 (h_loc_24041 i).1 hr
  have h_exists_154 : ∀ i, C.matrix_orbit_condition (σ i) := by
    intro i
    have hopen : IsOpen (meromorphic_domain (e i) r) :=
      isOpen_ne.inter (isOpen_lt (continuous_norm.pow _) continuous_const)
    refine ⟨?_, fun j => ?_⟩
    · filter_upwards [combine_arithmetic_bounds i] with s hs
      exact ⟨(h_loc_24041 i).2.2.1.continuousAt (hopen.mem_nhds hs), ((h_loc_24041 i).2.2.2 s hs).1⟩
    · rw [Subsingleton.elim j 0]
      refine (meromorphic_factor_at_zero (β i) (e i)).congr ?_
      filter_upwards [combine_arithmetic_bounds i] with s hs
      exact ((h_loc_24041 i).2.2.2 s hs).2.symm
  have h_ne_165 : ∀ i ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ i s) ≠ ξ := by
    intro i ξ
    filter_upwards [combine_arithmetic_bounds i, eventually_meromorphic_factor_ne (β i) (h_loc_24041 i).1 (ξ 0)] with s hs eva_108 h
    exact eva_108 (by rw [← ((h_loc_24041 i).2.2.2 s hs).2, h])
  have h_loc_18953 : ∀ i, h_loc_12206 i = 0 ∨ h_loc_12206 i ≤ -m := fun i => h_loc_11950 (σ i) (h_loc_12206 i) (h_exists_154 i) (h_ne_165 i) (h_arg_4851 i)
  have hφc : ContinuousOn (fun x => κ x - θ x / m) C.Ω := h_loc_9676.sub (h_loc_23885.div_const m)
  have hmo := (complex_linear_part_basis.count_continuity X C k β e σ r (fun x => κ x - θ x / m) hC hE hφc).1
    (fun i => (h_arg_516 i : ℝ) - h_loc_12206 i / m) (fun i => growth_condition_sub_div (σ i) m (h_loc_17806 i) (h_arg_4851 i))
  have hlt := hmo.mp h_loc_18941
  have exists_square_parameter_configuration : ∀ i, 2 * h_loc_12206 i / m ≤ (h_arg_516 i : ℝ) + Count_1.complex_order (β i) (e i) := fun i =>
    twice_div_le_of_gap _ _ hm (h_loc_18953 i) (hlt i)
  have h_loc_9719 : C.residue_degree_eq_finrank_of_surjective κ = -∑ i, (h_arg_516 i : ℝ) := h_loc_2315 _ _ (h_loc_12608 κ (fun i => (h_arg_516 i : ℝ)) h_loc_9676 h_loc_17806)
  have h_loc_23986 : C.residue_degree_eq_finrank_of_surjective θ = -∑ i, h_loc_12206 i := h_loc_2315 _ _ (h_loc_12608 θ h_loc_12206 h_loc_23885 h_arg_4851)
  have hg := complex_linear_part_basis.finite_count_property X C k β e σ r 0 1 hC hE h_arg_926 le_rfl
  have d0 : C.residue_degree_eq_finrank_of_surjective 0 = 0 := by
    have := (h_arg_11460 0 (Submodule.zero_mem _)).2.1 0
    simpa using this
  simp only [Nat.cast_one, one_smul, zero_add, d0] at hg
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => exists_square_parameter_configuration i)
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  unfold BoundaryClosedFlags.prime_matrix_condition_of_siegel_geometry
  rw [h_loc_9719, h_loc_23986]
  push_cast
  have e2 : (2 * -∑ i, h_loc_12206 i) / m = -((2 * ∑ i, h_loc_12206 i) / m) := by ring
  rw [e2]
  linarith

end w_arith.PolynomialLinearAlgebra_1.Core
