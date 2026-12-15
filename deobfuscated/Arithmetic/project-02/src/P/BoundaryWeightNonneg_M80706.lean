import P.DirectionalValuationData_M17190

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def comparison_value (U : BoundaryClosedFlags X (n + 1)) (φ : X → ℝ) (ε : ℝ) : ℝ :=
  limsup (fun s : ℝ => ((n + 1).factorial * dim (U.exists_spanning_families_of_power_bound (s • (φ + ε • U.α))) : ℝ) / s ^ (n + 1)) atTop

private lemma special_linear_product_bound (U : BoundaryClosedFlags X (n + 1)) (φ : X → ℝ) : U.compact_chart_density_gluing φ = ⨅ ε : Ioi (0 : ℝ), comparison_value U φ ε := rfl

omit [TopologicalSpace X] in
private lemma boundary_weight_nonneg {m : ℕ} (U : BoundaryClosedFlags X m) (x : X) : 0 ≤ U.α x :=
  Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))

private lemma sublevel_mono {m : ℕ} (U : BoundaryClosedFlags X m) {φ ψ : X → ℝ} (h : ∀ x, φ x ≤ ψ x) : U.exists_spanning_families_of_power_bound φ ⊆ U.exists_spanning_families_of_power_bound ψ := by
  rintro f ⟨hf, hz, hm⟩
  refine ⟨hf, hz, lt_of_le_of_lt (lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_) hm⟩
  dsimp only
  gcongr
  exact h _

private lemma meromorphic_unit_add_smul (l : EquivariantRadialContraction) {m : ℕ} (U : BoundaryClosedFlags X m) (hU : U.radial_contraction_condition) {φ : X → ℝ}
    (hφ : U.IsMeromorphicUnitAtCusp φ) (c : ℝ) : U.IsMeromorphicUnitAtCusp (φ + c • U.α) :=
  Submodule.add_mem _ hφ (Submodule.smul_mem _ _ (Submodule.subset_span (l.germ_control_of_bounded_norm m X U hU).2.2.2.2.2.2.1))

private lemma spanning_dimension_mono (l : EquivariantRadialContraction) {m : ℕ} (U : BoundaryClosedFlags X m) (hU : U.radial_contraction_condition) {φ ψ : X → ℝ} (hψ : U.IsMeromorphicUnitAtCusp ψ)
    (h : ∀ x, φ x ≤ ψ x) : dim (U.exists_spanning_families_of_power_bound φ) ≤ dim (U.exists_spanning_families_of_power_bound ψ) := by
  have := ((l.module_condition m X U hU).2 ψ hψ).1
  exact Submodule.finrank_mono (Submodule.span_mono (sublevel_mono U h))

private lemma comparison_value_nonneg (U : BoundaryClosedFlags X (n + 1)) (φ : X → ℝ) (ε : ℝ) : 0 ≤ comparison_value U φ ε := by
  by_cases hb : IsBoundedUnder (· ≤ ·) atTop
      (fun s : ℝ => ((n + 1).factorial * dim (U.exists_spanning_families_of_power_bound (s • (φ + ε • U.α))) : ℝ) / s ^ (n + 1))
  · refine le_limsup_of_frequently_le ?_ hb
    exact ((eventually_gt_atTop 0).mono fun s hs => by positivity).frequently
  · exact (Real.limsup_of_not_isBoundedUnder hb).ge

private lemma comparison_value_le (l : EquivariantRadialContraction) (U : BoundaryClosedFlags X (n + 1)) (hU : U.radial_contraction_condition) {φ ψ : X → ℝ} (hψ : U.IsMeromorphicUnitAtCusp ψ)
    (ε ε' : ℝ) (h : ∀ᶠ s : ℝ in atTop, dim (U.exists_spanning_families_of_power_bound (s • (φ + ε • U.α))) ≤ dim (U.exists_spanning_families_of_power_bound (s • (ψ + ε' • U.α)))) :
    comparison_value U φ ε ≤ comparison_value U ψ ε' := by
  obtain ⟨C, hC⟩ := ((l.module_condition _ X U hU).2 _ (meromorphic_unit_add_smul l U hU hψ ε')).2.2.2.2
  refine limsup_le_limsup ?_ ?_ ⟨(n + 1).factorial * C, ?_⟩
  · filter_upwards [h, eventually_gt_atTop 0] with s hs hs0
    gcongr
  · exact isCoboundedUnder_le_of_eventually_le atTop (x := 0)
      ((eventually_gt_atTop 0).mono fun s hs => by positivity)
  · rw [eventually_map]
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hs0 : (0 : ℝ) < s ^ (n + 1) := by positivity
    rw [div_le_iff₀ hs0, mul_assoc]
    gcongr
    exact hC s hs

private lemma comparison_value_bdd_below (U : BoundaryClosedFlags X (n + 1)) (φ : X → ℝ) :
    BddBelow (range fun ε : Ioi (0 : ℝ) => comparison_value U φ ε) :=
  ⟨0, by rintro _ ⟨ε, rfl⟩; exact comparison_value_nonneg U φ ε⟩

private lemma density_le_comparison (U : BoundaryClosedFlags X (n + 1)) (φ : X → ℝ) {ε : ℝ} (hε : 0 < ε) : U.compact_chart_density_gluing φ ≤ comparison_value U φ ε :=
  ciInf_le (comparison_value_bdd_below U φ) ⟨ε, hε⟩

private lemma le_density_of_le_comparison (U : BoundaryClosedFlags X (n + 1)) (φ : X → ℝ) {a : ℝ} (h : ∀ ε > (0 : ℝ), a ≤ comparison_value U φ ε) :
    a ≤ U.compact_chart_density_gluing φ :=
  le_ciInf fun ε => h ε ε.2

private lemma normalized_dimension_bounds (l : EquivariantRadialContraction) (U : BoundaryClosedFlags X (n + 1)) (hU : U.radial_contraction_condition) {ψ : X → ℝ}
    (hψ : U.IsMeromorphicUnitAtCusp ψ) : ∃ B : ℝ, ∀ᶠ s : ℝ in atTop,
      0 ≤ ((n + 1).factorial * dim (U.exists_spanning_families_of_power_bound (s • ψ)) : ℝ) / s ^ (n + 1) ∧
      ((n + 1).factorial * dim (U.exists_spanning_families_of_power_bound (s • ψ)) : ℝ) / s ^ (n + 1) ≤ B := by
  obtain ⟨C, hC⟩ := ((l.module_condition _ X U hU).2 ψ hψ).2.2.2.2
  refine ⟨(n + 1).factorial * C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs0 : 0 < s ^ (n + 1) := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hs0, mul_assoc]
  gcongr
  exact hC s hs

private lemma comparison_value_smul (l : EquivariantRadialContraction) (U : BoundaryClosedFlags X (n + 1)) (hU : U.radial_contraction_condition) {φ : X → ℝ} (hφ : U.IsMeromorphicUnitAtCusp φ) {c : ℝ}
    (hc : 0 < c) (ε : ℝ) : comparison_value U (c • φ) ε = c ^ (n + 1) * comparison_value U φ (ε / c) := by
  set f : ℝ → ℝ := fun s => ((n + 1).factorial * dim (U.exists_spanning_families_of_power_bound (s • (φ + (ε / c) • U.α))) : ℝ) / s ^ (n + 1) with hf
  obtain ⟨B, hB⟩ := normalized_dimension_bounds l U hU (meromorphic_unit_add_smul l U hU hφ (ε / c))
  have hB' : ∀ᶠ s : ℝ in atTop, 0 ≤ f (c * s) ∧ f (c * s) ≤ B :=
    (tendsto_id.const_mul_atTop hc).eventually hB
  have hle_103 : (0 : ℝ) < c ^ (n + 1) := by positivity
  have hcomp : comparison_value U φ (ε / c) = limsup (fun s => f (c * s)) atTop := by
    change limsup f atTop = limsup (f ∘ (OrderIso.mulLeft₀ c hc)) atTop
    rw [Filter.limsup_comp, OrderIso.map_atTop]
  have hg : c ^ (n + 1) * limsup (fun s => f (c * s)) atTop =
      OrderIso.mulLeft₀ (c ^ (n + 1)) hle_103 (limsup (fun s => f (c * s)) atTop) := rfl
  rw [hcomp, hg, OrderIso.limsup_apply _ (isBoundedUnder_of_eventually_le (hB'.mono fun s hs => hs.2))
    (isCoboundedUnder_le_of_eventually_le atTop (hB'.mono fun s hs => hs.1))
    (isBoundedUnder_of_eventually_le (a := c ^ (n + 1) * B) (hB'.mono fun s hs => by
      change c ^ (n + 1) * f (c * s) ≤ _
      exact mul_le_mul_of_nonneg_left hs.2 hle_103.le))
    (isCoboundedUnder_le_of_eventually_le atTop (x := 0) (hB'.mono fun s hs => by
      change 0 ≤ c ^ (n + 1) * f (c * s)
      exact mul_nonneg hle_103.le hs.1))]
  unfold comparison_value
  refine limsup_congr ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  change _ = c ^ (n + 1) * f (c * s)
  have h_loc_24996 : s • (c • φ + ε • U.α) = (c * s) • (φ + (ε / c) • U.α) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [hf, h_loc_24996]
  dsimp only
  rw [mul_pow]
  field_simp

private lemma density_smul (l : EquivariantRadialContraction) (U : BoundaryClosedFlags X (n + 1)) (hU : U.radial_contraction_condition) {φ : X → ℝ} (hφ : U.IsMeromorphicUnitAtCusp φ) {c : ℝ}
    (hc : 0 < c) : U.compact_chart_density_gluing (c • φ) = c ^ (n + 1) * U.compact_chart_density_gluing φ := by
  let e : Ioi (0 : ℝ) ≃ Ioi (0 : ℝ) :=
    { toFun := fun ε => ⟨ε / c, div_pos ε.2 hc⟩
      invFun := fun ε => ⟨ε * c, mul_pos ε.2 hc⟩
      left_inv := fun ε => Subtype.ext (by simp [hc.ne'])
      right_inv := fun ε => Subtype.ext (by simp [hc.ne']) }
  rw [special_linear_product_bound, special_linear_product_bound, Real.mul_iInf_of_nonneg (by positivity),
    ← e.iInf_comp (g := fun ε : Ioi (0 : ℝ) => c ^ (n + 1) * comparison_value U φ ε)]
  refine iInf_congr fun ε => ?_
  rw [comparison_value_smul l U hU hφ hc ε]
  rfl

private lemma tendsto_density_right (U : BoundaryClosedFlags X (n + 1)) (φ : X → ℝ) :
    Tendsto (fun ε : ℝ => U.compact_chart_density_gluing (φ + ε • U.α)) (𝓝[>] 0) (𝓝 (U.compact_chart_density_gluing φ)) := by
  have hshift : ∀ ε δ : ℝ, comparison_value U (φ + ε • U.α) δ = comparison_value U φ (ε + δ) := fun ε δ => by
    simp only [comparison_value, add_assoc, ← add_smul]
  have hle : ∀ ε > (0 : ℝ), U.compact_chart_density_gluing φ ≤ U.compact_chart_density_gluing (φ + ε • U.α) := fun ε hε =>
    le_density_of_le_comparison U _ fun δ hδ => (density_le_comparison U φ (add_pos hε hδ)).trans_eq (hshift ε δ).symm
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  refine tendsto_order.2 ⟨fun a ha => eventually_nhdsWithin_of_forall fun ε hε => ha.trans_le (hle ε hε),
    fun b hb => ?_⟩
  rw [special_linear_product_bound] at hb
  obtain ⟨⟨η, hη⟩, h_loc_9397⟩ := exists_lt_of_ciInf_lt hb
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η from hη)] with ε hε
  calc U.compact_chart_density_gluing (φ + ε • U.α) ≤ comparison_value U (φ + ε • U.α) (η - ε) := density_le_comparison U _ (sub_pos.2 hε.2)
    _ = comparison_value U φ η := by rw [hshift, add_sub_cancel]
    _ < b := h_loc_9397

private lemma boundary_flags_id {m : ℕ} (U : BoundaryClosedFlags X m) : U.Isc_100 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit) ⟨inferInstance, univ, mem_univ x, isOpen_univ,
    isOpen_univ, (Homeomorph.prodUnique _ Unit).symm, fun _ => rfl⟩

private lemma comparison_value_add_effective (l : EquivariantRadialContraction) (height_parameter_estimate_1 : uniform_dimension_bound_under_perturbation) (differential_continuity_9 : pullback_dimension_mono_under_shift) (U : BoundaryClosedFlags X (n + 1))
    (hU : U.radial_contraction_and_connected) {φ β : X → ℝ} (hφ : U.IsMeromorphicUnitAtCusp φ) (hβ : U.IsMeromorphicUnitAtCusp β) (h_le_2881 : U.EffectiveForm_1 β) {t : ℝ} (ht : 0 ≤ t)
    {ε ε' : ℝ} (h_arg_6800 : ε < ε') : ∀ᶠ s : ℝ in atTop,
      dim (U.exists_spanning_families_of_power_bound (s • (φ + ε • U.α))) ≤ dim (U.exists_spanning_families_of_power_bound (s • ((φ + t • β) + ε' • U.α))) := by
  obtain ⟨k, hk, h, hh, eva_108⟩ := h_le_2881
  have hS := hU.1
  have h_loc_24817 : U.IsMeromorphicUnitAtCusp ((k : ℝ) • β) := Submodule.smul_mem _ _ hβ
  obtain ⟨c₀, hc₀⟩ := height_parameter_estimate_1 (n + 1) X U ((k : ℝ) • β) hS h_loc_24817
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast hk
  filter_upwards [eventually_ge_atTop (c₀ / (ε' - ε)), eventually_ge_atTop 0] with s hs hs0
  have h_lt_263 : (c₀ : ℝ) ≤ s * (ε' - ε) := (div_le_iff₀ (sub_pos.2 h_arg_6800)).1 hs
  set ψ : X → ℝ := s • (φ + ε • U.α)
  have hψ : U.IsMeromorphicUnitAtCusp ψ := Submodule.smul_mem _ _ (meromorphic_unit_add_smul l U hS hφ ε)
  set j : ℕ := ⌊s * t / k⌋₊
  have hst : 0 ≤ s * t / k := div_nonneg (mul_nonneg hs0 ht) h_lt_380.le
  have hj1 : (j : ℝ) ≤ s * t / k := Nat.floor_le hst
  have hj2 : s * t / k < j + 1 := Nat.lt_floor_add_one _
  have h1 := (differential_continuity_9 (n + 1) X X U id 1 ψ ((k : ℝ) • β) h j hU (boundary_flags_id U) hψ h_loc_24817 hh eva_108).1
  set b : X → ℝ := ψ + (s * t) • β
  have hb : U.IsMeromorphicUnitAtCusp b := Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hβ)
  have ht' : (j * k - s * t) / k ∈ Icc (-1 : ℝ) 1 := by
    rw [le_div_iff₀ h_lt_380] at hj1
    rw [div_lt_iff₀ h_lt_380] at hj2
    constructor
    · rw [le_div_iff₀ h_lt_380]; nlinarith
    · rw [div_le_iff₀ h_lt_380]; nlinarith
  have h2 := (hc₀ b hb _ ht').1
  have heq : b + ((j * k - s * t) / k) • ((k : ℝ) • β) = ψ + (j : ℝ) • ((k : ℝ) • β) := by
    ext x
    simp only [b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [heq] at h2
  have h_loc_3113 : U.IsMeromorphicUnitAtCusp (s • ((φ + t • β) + ε' • U.α)) :=
    Submodule.smul_mem _ _ (meromorphic_unit_add_smul l U hS (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)) ε')
  refine h1.trans (h2.trans (spanning_dimension_mono l U hS h_loc_3113 fun x => ?_))
  have hα := boundary_weight_nonneg U x
  simp only [b, ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith

private lemma density_le_add_effective (l : EquivariantRadialContraction) (height_parameter_estimate_1 : uniform_dimension_bound_under_perturbation) (differential_continuity_9 : pullback_dimension_mono_under_shift) (U : BoundaryClosedFlags X (n + 1))
    (hU : U.radial_contraction_and_connected) {φ β : X → ℝ} (hφ : U.IsMeromorphicUnitAtCusp φ) (hβ : U.IsMeromorphicUnitAtCusp β) (h_le_2881 : U.EffectiveForm_1 β) {t : ℝ} (ht : 0 ≤ t) :
    U.compact_chart_density_gluing φ ≤ U.compact_chart_density_gluing (φ + t • β) := by
  refine le_density_of_le_comparison U _ fun η hη => (density_le_comparison U φ (half_pos hη)).trans ?_
  exact comparison_value_le l U hU.1 (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)) _ _
    (comparison_value_add_effective l height_parameter_estimate_1 differential_continuity_9 U hU hφ hβ h_le_2881 ht (half_lt_self hη))

private lemma differentiable_germ_indicator {m : ℕ} (U : BoundaryClosedFlags X m) {f : X → ℂ} (hf : U.DifferentiablePointGerm f) : U.DifferentiablePointGerm (U.Ω.indicator f) := by
  intro O σ hσ
  refine (hf O σ hσ).congr fun ξ hξ => ?_
  simp only [Function.comp_apply, Set.indicator_of_mem (hσ.2.2 ξ hξ).1]

private lemma effective_of_separated_basis {m : ℕ} (U : BoundaryClosedFlags X m) (hU : U.radial_contraction_and_connected) {B : X → ℝ} (hB : U.SeparatedBasisData B) : U.EffectiveForm_1 B := by
  obtain ⟨r, W, hW, hpos⟩ := hB
  obtain ⟨x, hx⟩ := hU.2.nonempty
  obtain ⟨i, hi⟩ : ∃ i, W i x ≠ 0 := by
    by_contra! h
    have := (hpos x hx).1
    simp [sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate, h] at this
  refine ⟨1, one_pos, U.Ω.indicator (W i), ⟨differentiable_germ_indicator U (hW i).1, fun y hy => Set.indicator_of_notMem hy _,
    1, fun y hy => ?_⟩, fun h0 => hi ?_⟩
  · rw [Set.indicator_of_mem hy, Nat.cast_one, one_smul, one_mul, (hpos y hy).2, Real.exp_log (hpos y hy).1]
    exact Finset.single_le_sum (f := fun j => ‖W j y‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  · simpa [Set.indicator_of_mem hx] using congrFun h0 x

private lemma effective_form_mono {m : ℕ} (U : BoundaryClosedFlags X m) (hU : U.radial_contraction_and_connected) {φ : X → ℝ} (h : U.Le 0 φ) : U.EffectiveForm_1 φ := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨x, hx⟩ := hU.2.nonempty
  refine ⟨1, one_pos, U.Ω.indicator 1, ⟨differentiable_germ_indicator U fun O σ _ => differentiableOn_const 1,
    fun y hy => Set.indicator_of_notMem hy _, Real.exp C, fun y hy => ?_⟩, fun h0 => ?_⟩
  · rw [Set.indicator_of_mem hy, Nat.cast_one, one_smul, Pi.one_apply, norm_one, one_pow, ← Real.exp_add]
    exact Real.one_le_exp (by have := hC y hy; simp only [Pi.zero_apply] at this; linarith)
  · simpa [Set.indicator_of_mem hx] using congrFun h0 x

omit [TopologicalSpace X] in
private lemma exists_ne_zero_of_dim_ne_zero {A : Set (X → ℂ)} (h : dim A ≠ 0) : ∃ f ∈ A, f ≠ 0 := by
  by_contra! h'
  exact h (by rw [dim, Submodule.span_eq_bot.2 h', finrank_bot])

private lemma effective_perturbation_of_density_pos (differential_continuity_16 : frequently_dimension_lower_bound_1) (U : BoundaryClosedFlags X (n + 1)) (hU : U.radial_contraction_condition) {φ : X → ℝ}
    (hφ : U.IsMeromorphicUnitAtCusp φ) (wed_100 : 0 < U.compact_chart_density_gluing φ) {ε : ℝ} (hε : 0 < ε) : U.EffectiveForm_1 (φ + ε • U.α) := by
  obtain ⟨k, hk, val_151⟩ := (((differential_continuity_16 n X U φ (U.compact_chart_density_gluing φ / 2) hU hφ).2 (half_lt_self wed_100) ε hε).and_eventually
    (eventually_ge_atTop 1)).exists
  obtain ⟨f, hf, eq_zero_of_rat_mul_integral⟩ := exists_ne_zero_of_dim_ne_zero fun h0 => by
    rw [h0] at hk
    have : 0 < U.compact_chart_density_gluing φ / 2 * (k : ℝ) ^ (n + 1) := mul_pos (half_pos wed_100) (pow_pos (by exact_mod_cast val_151) _)
    simp at hk
    linarith
  exact ⟨k, val_151, f, hf, eq_zero_of_rat_mul_integral⟩

private lemma effective_smul_perturbation (l : EquivariantRadialContraction) (height_parameter_estimate_1 : uniform_dimension_bound_under_perturbation) {m : ℕ} (U : BoundaryClosedFlags X m) (hU : U.radial_contraction_condition) {φ : X → ℝ}
    (hφ : U.IsMeromorphicUnitAtCusp φ) {c : ℝ} (hc : 0 < c) (he : U.EffectiveForm_1 φ) {ε : ℝ} (hε : 0 < ε) : U.EffectiveForm_1 (c • φ + ε • U.α) := by
  obtain ⟨k, hk, h, ⟨h_loc_23680, hz, C, hC⟩, h0⟩ := he
  have hα : U.IsMeromorphicUnitAtCusp U.α := Submodule.subset_span (l.germ_control_of_bounded_norm m X U hU).2.2.2.2.2.2.1
  have hχ : U.IsMeromorphicUnitAtCusp ((k : ℝ) • φ) := Submodule.smul_mem _ _ hφ
  obtain ⟨c₀, hc₀⟩ := height_parameter_estimate_1 m X U ((k : ℝ) • φ) hU hχ
  set k' : ℕ := ⌈(c₀ : ℝ) / ε⌉₊ + 1 with hk'
  set j : ℕ := ⌊(k' : ℝ) * c / k⌋₊
  have h_loc_23798 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_loc_22770 : (c₀ : ℝ) ≤ k' * ε := by
    rw [← div_le_iff₀ hε, hk']
    push_cast
    linarith [Nat.le_ceil ((c₀ : ℝ) / ε)]
  have hj₁ : (j : ℝ) ≤ k' * c / k := Nat.floor_le (by positivity)
  have hj₂ : (k' : ℝ) * c / k < j + 1 := Nat.lt_floor_add_one _
  set t : ℝ := (j + 1) - k' * c / k
  have ht : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set ψ : X → ℝ := (k' : ℝ) • (c • φ + ε • U.α) - (c₀ : ℝ) • U.α
  have hψ : U.IsMeromorphicUnitAtCusp ψ := Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hα))) (Submodule.smul_mem _ _ hα)
  have h_loc_792 : U.IsMeromorphicUnitAtCusp (ψ + t • (k : ℝ) • φ) := Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hχ)
  have com_102 : ∀ y, (ψ + t • (k : ℝ) • φ) y = ((j + 1) * k) * φ y + (k' * ε - c₀) * U.α y := fun y => by
    simp only [ψ, t, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hg : (fun y => h y ^ (j + 1)) ∈ U.derivation_coordinate_valuation (ψ + t • (k : ℝ) • φ) := by
    refine ⟨fun O σ hσ => (h_loc_23680 O σ hσ).pow (j + 1), fun y hy => by simp [hz y hy], max C 0 ^ (j + 1),
      fun y hy => ?_⟩
    have h1 : ‖h y‖ ^ 2 ≤ max C 0 * Real.exp (k * φ y) :=
      (hC y hy).trans (by simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact le_max_left _ _)
    rw [com_102, norm_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]
    calc (‖h y‖ ^ 2) ^ (j + 1) ≤ (max C 0 * Real.exp (k * φ y)) ^ (j + 1) := by gcongr
      _ = max C 0 ^ (j + 1) * Real.exp ((j + 1) * k * φ y) := by
        rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := by
        gcongr
        have := boundary_weight_nonneg U y
        nlinarith
  have hfin := ((l.module_condition m X U hU).2 _ h_loc_792).2.1
  have hpos : 0 < dim (U.derivation_coordinate_valuation (ψ + t • (k : ℝ) • φ)) := Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨_, Submodule.subset_span hg⟩, fun h' => h0 (funext fun y => by
      have := congrFun (congrArg Subtype.val h') y
      simpa using this)⟩
  obtain ⟨f, hf, eq_zero_of_rat_mul_integral⟩ := exists_ne_zero_of_dim_ne_zero
    (((hc₀ ψ hψ t ht).2.trans_lt' hpos).ne' : dim (U.derivation_coordinate_valuation (ψ + (c₀ : ℝ) • U.α)) ≠ 0)
  refine ⟨k', Nat.succ_pos _, f, ?_, eq_zero_of_rat_mul_integral⟩
  simpa [ψ] using hf

private lemma exists_general_position_trace_data (l : EquivariantRadialContraction) {m : ℕ} (U : BoundaryClosedFlags X m) (hU : U.radial_contraction_and_connected) {φ : X → ℝ} (hφ : U.IsMeromorphicUnitAtCusp φ) :
    ∃ c : ℕ, U.EffectiveForm_1 ((c : ℝ) • U.α - φ) := by
  have orbit_height := l.germ_control_of_bounded_norm m X U hU.1
  obtain ⟨a, C, hC⟩ := (orbit_height.2.2.2.2.2.2.2.2 φ hφ).2
  obtain ⟨x, hx⟩ := hU.2.nonempty
  have hΔ : ∀ y ∈ U.Ω, 0 < ‖MvPolynomial.eval (U.p y) U.Δ‖ := fun y hy => norm_pos_iff.2 (hU.1.2.1 y hy)
  have h_loc_23680 : U.DifferentiablePointGerm fun y => MvPolynomial.eval (U.p y) U.Δ ^ a := fun O σ hσ => ((orbit_height.1 U.Δ).1 O σ hσ).pow a
  refine ⟨a * (U.Δ.totalDegree + 1), 2, two_pos, U.Ω.indicator fun y => MvPolynomial.eval (U.p y) U.Δ ^ a,
    ⟨differentiable_germ_indicator U h_loc_23680, fun y hy => Set.indicator_of_notMem hy _, Real.exp (2 * C), fun y hy => ?_⟩, fun h0 => ?_⟩
  · have hle := hC y hy
    rw [Set.indicator_of_mem hy, norm_pow, ← pow_mul, ← Real.exp_add,
      ← Real.exp_log (pow_pos (hΔ y hy) (a * 2)), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hle ⊢
    push_cast at hle ⊢
    nlinarith
  · have := congrFun h0 x
    simp only [Set.indicator_of_mem hx, Pi.zero_apply] at this
    exact hU.1.2.1 x hx (pow_eq_zero_iff'.1 this).1

theorem polynomial_measure_condition_17 : directional_continuous_extension_condition := by
  intro l height_parameter_estimate_1 differential_continuity_9 differential_continuity_16 n X _ U φ hU hφ
  exact ⟨le_density_of_le_comparison U φ fun ε hε => comparison_value_nonneg U φ ε, fun c hc => density_smul l U hU.1 hφ hc,
    tendsto_density_right U φ, fun β hβ h_le_2881 t ht => density_le_add_effective l height_parameter_estimate_1 differential_continuity_9 U hU hφ hβ h_le_2881 ht,
    fun B hB => effective_of_separated_basis U hU hB, effective_form_mono U hU, fun wed_100 ε hε => effective_perturbation_of_density_pos differential_continuity_16 U hU.1 hφ wed_100 hε,
    fun c hc he ε hε => effective_smul_perturbation l height_parameter_estimate_1 U hU.1 hφ hc he hε, exists_general_position_trace_data l U hU hφ⟩

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
