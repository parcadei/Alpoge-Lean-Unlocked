module
public import P.ExistsFiniteFiberOffExceptionalSet_M96835
public import P.FiltrationDegreeEqIntegral_M45105

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

namespace SaturatedSiegelFamilyData
theorem model_le_const_top (𝔟 : SaturatedSiegelFamilyData M) : 𝔟 ≤ const ⊤ := le_iff_pointwise.2 fun e => by rw [const_top_apply]; exact le_top
theorem const_bot_le (𝔟 : SaturatedSiegelFamilyData M) : const ⊥ ≤ 𝔟 := le_iff_pointwise.2 fun e => by rw [const_bot_apply]; exact bot_le
theorem quadratic_bound_le_left (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) : 𝔟.log_quadratic_bound h_loc_9128 ≤ 𝔟 := le_iff_pointwise.2 fun _ => inf_le_left
theorem quadratic_bound_le_right (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) : 𝔟.log_quadratic_bound h_loc_9128 ≤ h_loc_9128 := le_iff_pointwise.2 fun _ => inf_le_right
theorem meet_eq_left_of_le {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : 𝔟 ≤ h_loc_9128) : 𝔟.log_quadratic_bound h_loc_9128 = 𝔟 :=
  le_antisymm (quadratic_bound_le_left _ _) (le_iff_pointwise.2 fun e => le_inf le_rfl (le_iff_pointwise.1 h e))
theorem meet_eq_right_of_ge {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : h_loc_9128 ≤ 𝔟) : 𝔟.log_quadratic_bound h_loc_9128 = h_loc_9128 :=
  le_antisymm (quadratic_bound_le_right _ _) (le_iff_pointwise.2 fun e => le_inf (le_iff_pointwise.1 h e) le_rfl)
theorem constant_bottom_weight_zero : (const (⊥ : M.Sub Unit)).exi_111 = 0 := by rw [const_rank_eq, Fin_101.bottom_weight_eq_zero]
end SaturatedSiegelFamilyData

namespace FixedPairDecomposition
variable (c c' : FixedPairDecomposition M)

def polynomial_expression_bound_map_of_monomials (χ : SaturatedSiegelFamilyData M → ℝ) : ℝ := ∫ a, (χ (c.step a) - if a ≤ 0 then χ (SaturatedSiegelFamilyData.const ⊤) else 0)

private theorem level_seven_fiber_relations :
    (∃ a₀, ∀ a ≤ a₀, c.step a = SaturatedSiegelFamilyData.const ⊤) ∧ ∃ a₁, ∀ a ≥ a₁, c.step a = SaturatedSiegelFamilyData.const ⊥ := by
  obtain ⟨⟨a₀, h⟩, a₁, h'⟩ := And.intro c.low c.high
  exact ⟨⟨a₀, fun a ha => le_antisymm (SaturatedSiegelFamilyData.model_le_const_top _) (h ▸ c.anti ha)⟩,
    a₁, fun a ha => le_antisymm (h' ▸ c.anti ha) (SaturatedSiegelFamilyData.const_bot_le _)⟩

theorem integrable_centered_step {χ : SaturatedSiegelFamilyData M → ℝ} (h₀ : χ (SaturatedSiegelFamilyData.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (SaturatedSiegelFamilyData.const ⊤) else 0 := by
  obtain ⟨⟨lo, hlo⟩, hi, hhi⟩ := c.level_seven_fiber_relations
  exact integrable_sub_step c.anti c.fin hlo hhi χ h₀

theorem generators_congr_of_step_eq {χ χ' : SaturatedSiegelFamilyData M → ℝ} (h : ∀ a, χ (c.step a) = χ' (c.step a)) : c.polynomial_expression_bound_map_of_monomials χ = c.polynomial_expression_bound_map_of_monomials χ' := by
  obtain ⟨a₀, h₀⟩ := c.low
  have ht : χ (SaturatedSiegelFamilyData.const ⊤) = χ' (SaturatedSiegelFamilyData.const ⊤) := by rw [← h₀]; exact h a₀
  simp only [polynomial_expression_bound_map_of_monomials, h, ht]

theorem linear_map_of_spanning_kernel {χ : SaturatedSiegelFamilyData M → ℝ} (h : ∀ 𝔟, χ 𝔟 = 0) : c.polynomial_expression_bound_map_of_monomials χ = 0 := by simp [polynomial_expression_bound_map_of_monomials, h]

theorem step_functional_mono {χ χ' : SaturatedSiegelFamilyData M → ℝ} (h₀ : χ (SaturatedSiegelFamilyData.const ⊥) = 0) (h₀' : χ' (SaturatedSiegelFamilyData.const ⊥) = 0)
    (top : χ (SaturatedSiegelFamilyData.const ⊤) = χ' (SaturatedSiegelFamilyData.const ⊤)) (h : ∀ a, χ (c.step a) ≤ χ' (c.step a)) :
    c.polynomial_expression_bound_map_of_monomials χ ≤ c.polynomial_expression_bound_map_of_monomials χ' :=
  integral_mono (c.integrable_centered_step h₀) (c.integrable_centered_step h₀') fun a => by
    rw [top]
    exact sub_le_sub_right (h a) _

theorem power_series_lift_relation (r : ℝ) (χ : SaturatedSiegelFamilyData M → ℝ) : r * c.polynomial_expression_bound_map_of_monomials χ = c.polynomial_expression_bound_map_of_monomials fun 𝔟 => r * χ 𝔟 := by
  simp only [polynomial_expression_bound_map_of_monomials, ← integral_const_mul, mul_sub, mul_ite, mul_zero]

private theorem linear_map_eq_sum_matrix_units {ι : Type*} (s : Finset ι) {χ : ι → SaturatedSiegelFamilyData M → ℝ}
    (h₀ : ∀ i, χ i (SaturatedSiegelFamilyData.const ⊥) = 0) : c.polynomial_expression_bound_map_of_monomials (fun 𝔟 => ∑ i ∈ s, χ i 𝔟) = ∑ i ∈ s, c.polynomial_expression_bound_map_of_monomials (χ i) := by
  simp only [polynomial_expression_bound_map_of_monomials]
  rw [← integral_finsetSum s fun i _ => c.integrable_centered_step (h₀ i)]
  congr 1; funext a
  split_ifs <;> simp [Finset.sum_sub_distrib]

open Classical in
theorem linear_functional_indicator_expansion {χ : SaturatedSiegelFamilyData M → ℝ} (h₀ : χ (SaturatedSiegelFamilyData.const ⊥) = 0) :
    c.polynomial_expression_bound_map_of_monomials χ = ∑ S ∈ c.fin.toFinset, χ S * c.polynomial_expression_bound_map_of_monomials fun 𝔟 => if 𝔟 = S then 1 else 0 := by
  have z : ∀ S, (fun S 𝔟 => χ S * if 𝔟 = S then (1 : ℝ) else 0) S (SaturatedSiegelFamilyData.const ⊥) = 0 := fun S => by
    by_cases hS : SaturatedSiegelFamilyData.const ⊥ = S
    · simp [← hS, h₀]
    · simp [hS]
  simp only [c.power_series_lift_relation]
  rw [← c.linear_map_eq_sum_matrix_units _ z]
  exact c.generators_congr_of_step_eq fun a => by simp [mul_ite, Finset.sum_ite_eq]

theorem tendsto_of_step_convergence {ι : Type*} {l : Filter ι} {χ : ι → SaturatedSiegelFamilyData M → ℝ} {χ₀ : SaturatedSiegelFamilyData M → ℝ}
    (h₀ : ∀ i, χ i (SaturatedSiegelFamilyData.const ⊥) = 0) (h₀' : χ₀ (SaturatedSiegelFamilyData.const ⊥) = 0)
    (lim : ∀ a, Tendsto (fun i => χ i (c.step a)) l (𝓝 (χ₀ (c.step a)))) :
    Tendsto (fun i => c.polynomial_expression_bound_map_of_monomials (χ i)) l (𝓝 (c.polynomial_expression_bound_map_of_monomials χ₀)) := by
  rw [c.linear_functional_indicator_expansion h₀']
  refine (tendsto_finsetSum _ fun S hS => ?_).congr fun i => (c.linear_functional_indicator_expansion (h₀ i)).symm
  obtain ⟨a, rfl⟩ := c.fin.mem_toFinset.1 hS
  exact (lim a).mul_const _

theorem estimate_eq_of_top {g : Matrix (Fin 2) (Fin 2) K} {z : M.F} (top : (SaturatedSiegelFamilyData.const ⊤).estimate_of_single_depth_weight g z = z.mul_volume_ball_le_lintegral_of_circle_average) :
    c.estimate_of_single_depth_weight g z = c.polynomial_expression_bound_map_of_monomials (·.estimate_of_single_depth_weight g z) := by
  rw [show c.estimate_of_single_depth_weight g z = ∫ a, ((c.step a).estimate_of_single_depth_weight g z - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0) from rfl]
  simp only [polynomial_expression_bound_map_of_monomials, top]
  refine integral_congr_ae ?_
  filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
  rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.1 ha) with h | h <;> simp [h, h.le, h.not_gt, h.not_ge]

def integral_constant_2 : ℝ := c.polynomial_expression_bound_map_of_monomials fun 𝔟 => c'.polynomial_expression_bound_map_of_monomials fun h_loc_9128 => (𝔟.log_quadratic_bound h_loc_9128).exi_111
end FixedPairDecomposition

structure ValuationScaling {L : Type*} [CompleteValuedLattice L] (f : SaturatedSiegelFamilyData M → L) (q : ℝ) : Prop where
  mono : Monotone f
  top : f (SaturatedSiegelFamilyData.const ⊤) = ⊤
  val_eq : ∀ 𝔟, val (f 𝔟) = q * 𝔟.exi_111

theorem fiber_model_monotone {p : K × K} (hp : p ≠ 0) : ValuationScaling (fun 𝔟 : SaturatedSiegelFamilyData M => 𝔟.exi_113 p) 1 where
  mono _ _ h := SaturatedSiegelFamilyData.fiber_bound_mono h p
  top := SaturatedSiegelFamilyData.const_fiber ⊤ p
  val_eq 𝔟 := (𝔟.fiber_rank_eq hp).trans (one_mul _).symm

theorem glued_model_monotone {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    ValuationScaling (fun 𝔟 : SaturatedSiegelFamilyData M => 𝔟.exists_glued_residue_data g q) q where
  mono _ _ h := SaturatedSiegelFamilyData.glued_residue_data_le h g q
  top := by rw [SaturatedSiegelFamilyData.glue_const ⊤ hg, product_top_eq_top]
  val_eq 𝔟 := 𝔟.rank_glued_eq_mul hg q

namespace ValuationScaling
variable {L : Type*} [CompleteValuedLattice L] {f : SaturatedSiegelFamilyData M → L} {q : ℝ} (h : ValuationScaling f q) {c c' : FixedPairDecomposition M} {x y : Mri_100 L}
include h

theorem paired_model_measure_bound (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) : q * (𝔟.log_quadratic_bound h_loc_9128).exi_111 ≤ val (f 𝔟 ⊓ f h_loc_9128) := by
  rw [← h.val_eq]
  exact Con_101.val_mono (le_inf (h.mono (SaturatedSiegelFamilyData.quadratic_bound_le_left _ _)) (h.mono (SaturatedSiegelFamilyData.quadratic_bound_le_right _ _)))
theorem measure_meet_eq_inf {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (le : 𝔟 ≤ h_loc_9128) :
    q * (𝔟.log_quadratic_bound h_loc_9128).exi_111 = val (f 𝔟 ⊓ f h_loc_9128) := by
  rw [SaturatedSiegelFamilyData.meet_eq_left_of_le le, inf_eq_left.2 (h.mono le), h.val_eq]
theorem measure_meet_eq_inf_of_map {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (le : h_loc_9128 ≤ 𝔟) :
    q * (𝔟.log_quadratic_bound h_loc_9128).exi_111 = val (f 𝔟 ⊓ f h_loc_9128) := by
  rw [SaturatedSiegelFamilyData.meet_eq_right_of_ge le, inf_eq_right.2 (h.mono le), h.val_eq]
theorem box_parametrization_bot : f (SaturatedSiegelFamilyData.const ⊥) = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos_1 (le_of_eq (by rw [h.val_eq, SaturatedSiegelFamilyData.constant_bottom_weight_zero, mul_zero]))
theorem val_inf_map_bot (S : L) : val (f (SaturatedSiegelFamilyData.const ⊥) ⊓ S) = 0 := by rw [h.box_parametrization_bot, bot_inf_eq, CompleteValuedLattice.val_bot]
theorem val_inf_const_bot (S : L) : val (S ⊓ f (SaturatedSiegelFamilyData.const ⊥)) = 0 := by rw [h.box_parametrization_bot, inf_bot_eq, CompleteValuedLattice.val_bot]

theorem bilinear_form_of_steps (hx : ∀ a, x.step a = f (c.step a)) (y : Mri_100 L) :
    matrix_family_bilinear_form x y = c.polynomial_expression_bound_map_of_monomials fun 𝔟 => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (f 𝔟)) y := by
  rw [Mri_100.integrable_and_pairing_eq_integral]
  simp only [FixedPairDecomposition.polynomial_expression_bound_map_of_monomials, hx, h.top, Mri_100.pairing_top_eq]

theorem pairing_eq_iterated_functional (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    matrix_family_bilinear_form x y = c.polynomial_expression_bound_map_of_monomials fun 𝔟 => c'.polynomial_expression_bound_map_of_monomials fun h_loc_9128 => val (f 𝔟 ⊓ f h_loc_9128) := by
  rw [h.bilinear_form_of_steps hx]
  congr 1; funext 𝔟
  rw [Mri_100.step_pairing_eq_integral]
  simp only [FixedPairDecomposition.polynomial_expression_bound_map_of_monomials, hy, h.top, inf_top_eq]

theorem scaled_pairing_le_bilinear_form (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    q * c.integral_constant_2 c' ≤ matrix_family_bilinear_form x y := by
  rw [h.pairing_eq_iterated_functional hx hy, FixedPairDecomposition.integral_constant_2]
  simp only [c.power_series_lift_relation, c'.power_series_lift_relation]
  refine c.step_functional_mono (c'.linear_map_of_spanning_kernel fun _ => ?_) (c'.linear_map_of_spanning_kernel fun _ => h.val_inf_map_bot _)
    (c'.generators_congr_of_step_eq fun _ => h.measure_meet_eq_inf_of_map (SaturatedSiegelFamilyData.model_le_const_top _)) fun a => ?_
  · rw [SaturatedSiegelFamilyData.meet_eq_left_of_le (SaturatedSiegelFamilyData.const_bot_le _), SaturatedSiegelFamilyData.constant_bottom_weight_zero, mul_zero]
  refine c'.step_functional_mono ?_ (h.val_inf_const_bot _) (h.measure_meet_eq_inf (SaturatedSiegelFamilyData.model_le_const_top _)) fun _ => h.paired_model_measure_bound _ _
  rw [SaturatedSiegelFamilyData.meet_eq_right_of_ge (SaturatedSiegelFamilyData.const_bot_le _), SaturatedSiegelFamilyData.constant_bottom_weight_zero, mul_zero]

theorem scaled_self_pairing_eq_norm_sq (hx : ∀ a, x.step a = f (c.step a)) : q * c.integral_constant_2 c = isi_100 x ^ 2 := by
  rw [← pairing_self_eq_norm_sq, h.pairing_eq_iterated_functional hx hx, FixedPairDecomposition.integral_constant_2]
  simp only [c.power_series_lift_relation]
  refine c.generators_congr_of_step_eq fun a => c.generators_congr_of_step_eq fun b => ?_
  rcases le_total a b with hab | hab
  · exact h.measure_meet_eq_inf_of_map (c.anti hab)
  · exact h.measure_meet_eq_inf (c.anti hab)
end ValuationScaling

theorem FixedPairDecomposition.tendsto_pairing_cofinite [Infinite K] (c c' : FixedPairDecomposition M) :
    Tendsto (fun s : OnePoint K => matrix_family_bilinear_form (c.exi_113 (field_range_le_of_ratios_generate s)) (c'.exi_113 (field_range_le_of_ratios_generate s))) cofinite (𝓝 (c.integral_constant_2 c')) := by
  have e : ∀ s : OnePoint K, matrix_family_bilinear_form (c.exi_113 (field_range_le_of_ratios_generate s)) (c'.exi_113 (field_range_le_of_ratios_generate s)) =
      c.polynomial_expression_bound_map_of_monomials fun 𝔟 => c'.polynomial_expression_bound_map_of_monomials fun h_loc_9128 => Fin_101.eta_100 (M := M) (𝔟.exi_113 (field_range_le_of_ratios_generate s) ⊓ h_loc_9128.exi_113 (field_range_le_of_ratios_generate s)) := fun s =>
    (fiber_model_monotone (one_point_factor_ne_zero s)).pairing_eq_iterated_functional (fun _ => rfl) (fun _ => rfl)
  simp only [e, FixedPairDecomposition.integral_constant_2]
  refine c.tendsto_of_step_convergence (fun s => c'.linear_map_of_spanning_kernel fun _ => ?_) (c'.linear_map_of_spanning_kernel fun _ => ?_) fun a => ?_
  · rw [SaturatedSiegelFamilyData.const_fiber, bot_inf_eq, Fin_101.bottom_weight_eq_zero]
  · rw [SaturatedSiegelFamilyData.meet_eq_left_of_le (SaturatedSiegelFamilyData.const_bot_le _), SaturatedSiegelFamilyData.constant_bottom_weight_zero]
  refine c'.tendsto_of_step_convergence (fun s => ?_) ?_ fun b => SaturatedSiegelFamilyData.tendsto_inf_1 (c.deg a) (c'.deg b)
  · rw [SaturatedSiegelFamilyData.const_fiber, inf_bot_eq, Fin_101.bottom_weight_eq_zero]
  · rw [SaturatedSiegelFamilyData.meet_eq_right_of_ge (SaturatedSiegelFamilyData.const_bot_le _), SaturatedSiegelFamilyData.constant_bottom_weight_zero]

theorem tendsto_affine_chart_cofinite {F : K × K → ℝ} {r : ℝ}
    (h : Tendsto (fun s : OnePoint K => F (field_range_le_of_ratios_generate s)) cofinite (𝓝 r)) :
    Tendsto (fun s : K => F (s, 1)) cofinite (𝓝 r) :=
  h.comp OnePoint.coe_injective.tendsto_cofinite

theorem FixedPairDecomposition.measure_constant_eq_integral_constant [Infinite K] (c c' : FixedPairDecomposition M) : c.polynomial_measure_constant c' = c.integral_constant_2 c' :=
  (tendsto_affine_chart_cofinite (F := fun p => matrix_family_bilinear_form (c.exi_113 p) (c'.exi_113 p)) (c.tendsto_pairing_cofinite c')).limUnder_eq

end weighted_atlas_transform
end Ari_102
