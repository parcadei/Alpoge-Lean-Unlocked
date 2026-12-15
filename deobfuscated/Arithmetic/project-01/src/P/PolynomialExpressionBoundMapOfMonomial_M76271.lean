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
theorem model_le_const_top (𝔟 : SaturatedSiegelFamilyData M) : 𝔟 ≤ const ⊤ := fun e => le_top.trans (const_top_apply e).ge
theorem const_bot_le (𝔟 : SaturatedSiegelFamilyData M) : const ⊥ ≤ 𝔟 := fun e => (const_bot_apply e).le.trans bot_le
theorem quadratic_bound_le_left (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) : 𝔟.log_quadratic_bound h_loc_9128 ≤ 𝔟 := fun _ => inf_le_left
theorem quadratic_bound_le_right (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) : 𝔟.log_quadratic_bound h_loc_9128 ≤ h_loc_9128 := fun _ => inf_le_right
theorem meet_eq_left_of_le {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : 𝔟 ≤ h_loc_9128) : 𝔟.log_quadratic_bound h_loc_9128 = 𝔟 := SaturatedSiegelFamilyData.ext (funext fun e => inf_eq_left.2 (h e))
theorem meet_eq_right_of_ge {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : h_loc_9128 ≤ 𝔟) : 𝔟.log_quadratic_bound h_loc_9128 = h_loc_9128 :=
  SaturatedSiegelFamilyData.ext (funext fun e => inf_eq_right.2 (h e))
theorem constant_bottom_weight_zero : (const (⊥ : M.Sub Unit)).exi_111 = 0 := by rw [const_rank_eq, Fin_101.bottom_weight_eq_zero]
end SaturatedSiegelFamilyData

namespace FixedPairDecomposition
variable (c c' : FixedPairDecomposition M)

def polynomial_expression_bound_map_of_monomials (χ : SaturatedSiegelFamilyData M → ℝ) : ℝ := ∫ a, (χ (c.step a) - if a ≤ 0 then χ (SaturatedSiegelFamilyData.const ⊤) else 0)

theorem integrable_centered_step {χ : SaturatedSiegelFamilyData M → ℝ} (h₀ : χ (SaturatedSiegelFamilyData.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (SaturatedSiegelFamilyData.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrable_sub_step c.anti c.fin (lo := lo) (hi := hi)
    (fun a ha => (SaturatedSiegelFamilyData.model_le_const_top _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha : c.step a ≤ _).antisymm (SaturatedSiegelFamilyData.const_bot_le _)) χ h₀

theorem generators_congr_of_step_eq {χ χ' : SaturatedSiegelFamilyData M → ℝ} (h : ∀ a, χ (c.step a) = χ' (c.step a)) : c.polynomial_expression_bound_map_of_monomials χ = c.polynomial_expression_bound_map_of_monomials χ' := by
  obtain ⟨lo, hlo⟩ := c.low
  simp only [polynomial_expression_bound_map_of_monomials, ← hlo, h]

theorem linear_map_of_spanning_kernel {χ : SaturatedSiegelFamilyData M → ℝ} (h : ∀ 𝔟, χ 𝔟 = 0) : c.polynomial_expression_bound_map_of_monomials χ = 0 := by simp [polynomial_expression_bound_map_of_monomials, h]

theorem step_functional_mono {χ χ' : SaturatedSiegelFamilyData M → ℝ} (h₀ : χ (SaturatedSiegelFamilyData.const ⊥) = 0) (h₀' : χ' (SaturatedSiegelFamilyData.const ⊥) = 0)
    (top : χ (SaturatedSiegelFamilyData.const ⊤) = χ' (SaturatedSiegelFamilyData.const ⊤)) (h : ∀ a, χ (c.step a) ≤ χ' (c.step a)) : c.polynomial_expression_bound_map_of_monomials χ ≤ c.polynomial_expression_bound_map_of_monomials χ' :=
  integral_mono (c.integrable_centered_step h₀) (c.integrable_centered_step h₀') fun a => by
    simp only [top]
    exact sub_le_sub_right (h a) _

theorem power_series_lift_relation (r : ℝ) (χ : SaturatedSiegelFamilyData M → ℝ) : r * c.polynomial_expression_bound_map_of_monomials χ = c.polynomial_expression_bound_map_of_monomials fun 𝔟 => r * χ 𝔟 := by
  simp only [polynomial_expression_bound_map_of_monomials, ← integral_const_mul, mul_sub, mul_ite, mul_zero]

open Classical in
theorem linear_functional_indicator_expansion {χ : SaturatedSiegelFamilyData M → ℝ} (h₀ : χ (SaturatedSiegelFamilyData.const ⊥) = 0) :
    c.polynomial_expression_bound_map_of_monomials χ = ∑ S ∈ c.fin.toFinset, χ S * c.polynomial_expression_bound_map_of_monomials fun 𝔟 => if 𝔟 = S then 1 else 0 := by
  have split : ∀ a, ∑ S ∈ c.fin.toFinset, χ S * (if c.step a = S then 1 else 0) = χ (c.step a) := fun a => by simp
  obtain ⟨lo, hlo⟩ := c.low
  simp only [power_series_lift_relation]
  simp only [polynomial_expression_bound_map_of_monomials]
  rw [← integral_finsetSum _ fun S _ => c.integrable_centered_step (χ := fun 𝔟 => χ S * if 𝔟 = S then 1 else 0)
    (by split_ifs with h; exacts [by rw [← h, h₀, zero_mul], mul_zero _])]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [Finset.sum_sub_distrib, split, ← hlo]
  split_ifs
  · rw [split]
  · rw [Finset.sum_const_zero]

theorem tendsto_of_step_convergence {ι : Type*} {l : Filter ι} {χ : ι → SaturatedSiegelFamilyData M → ℝ} {χ₀ : SaturatedSiegelFamilyData M → ℝ}
    (h₀ : ∀ i, χ i (SaturatedSiegelFamilyData.const ⊥) = 0) (h₀' : χ₀ (SaturatedSiegelFamilyData.const ⊥) = 0)
    (lim : ∀ a, Tendsto (fun i => χ i (c.step a)) l (𝓝 (χ₀ (c.step a)))) :
    Tendsto (fun i => c.polynomial_expression_bound_map_of_monomials (χ i)) l (𝓝 (c.polynomial_expression_bound_map_of_monomials χ₀)) := by
  simp only [fun i => c.linear_functional_indicator_expansion (h₀ i), c.linear_functional_indicator_expansion h₀']
  refine tendsto_finsetSum _ fun S hS => Tendsto.mul_const _ ?_
  obtain ⟨a, rfl⟩ := c.fin.mem_toFinset.1 hS
  exact lim a

theorem estimate_eq_of_top {g : Matrix (Fin 2) (Fin 2) K} {z : M.F} (top : (SaturatedSiegelFamilyData.const ⊤).estimate_of_single_depth_weight g z = z.mul_volume_ball_le_lintegral_of_circle_average) :
    c.estimate_of_single_depth_weight g z = c.polynomial_expression_bound_map_of_monomials (·.estimate_of_single_depth_weight g z) := by
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]

def integral_constant_2 : ℝ := c.polynomial_expression_bound_map_of_monomials fun 𝔟 => c'.polynomial_expression_bound_map_of_monomials fun h_loc_9128 => (𝔟.log_quadratic_bound h_loc_9128).exi_111
end FixedPairDecomposition

structure ValuationScaling {L : Type*} [CompleteValuedLattice L] (f : SaturatedSiegelFamilyData M → L) (q : ℝ) : Prop where
  mono : Monotone f
  top : f (SaturatedSiegelFamilyData.const ⊤) = ⊤
  val_eq : ∀ 𝔟, val (f 𝔟) = q * 𝔟.exi_111

theorem fiber_model_monotone {p : K × K} (hp : p ≠ 0) : ValuationScaling (fun 𝔟 : SaturatedSiegelFamilyData M => 𝔟.exi_113 p) 1 :=
  ⟨fun _ _ h => SaturatedSiegelFamilyData.fiber_bound_mono h p, SaturatedSiegelFamilyData.const_fiber _ p, fun 𝔟 => (𝔟.fiber_rank_eq hp).trans (one_mul _).symm⟩

theorem glued_model_monotone {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    ValuationScaling (fun 𝔟 : SaturatedSiegelFamilyData M => 𝔟.exists_glued_residue_data g q) q :=
  ⟨fun _ _ h => SaturatedSiegelFamilyData.glued_residue_data_le h g q, (SaturatedSiegelFamilyData.glue_const _ hg q).trans product_top_eq_top, fun 𝔟 => 𝔟.rank_glued_eq_mul hg q⟩

namespace ValuationScaling
variable {L : Type*} [CompleteValuedLattice L] {f : SaturatedSiegelFamilyData M → L} {q : ℝ} (h : ValuationScaling f q) {c c' : FixedPairDecomposition M} {x y : Mri_100 L}
include h

theorem paired_model_measure_bound (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) : q * (𝔟.log_quadratic_bound h_loc_9128).exi_111 ≤ val (f 𝔟 ⊓ f h_loc_9128) :=
  h.val_eq _ ▸ Mri_100.val_mono (le_inf (h.mono (𝔟.quadratic_bound_le_left h_loc_9128)) (h.mono (𝔟.quadratic_bound_le_right h_loc_9128)))

theorem measure_meet_eq_inf {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (le : 𝔟 ≤ h_loc_9128) : q * (𝔟.log_quadratic_bound h_loc_9128).exi_111 = val (f 𝔟 ⊓ f h_loc_9128) := by
  rw [SaturatedSiegelFamilyData.meet_eq_left_of_le le, inf_eq_left.2 (h.mono le), h.val_eq]

theorem measure_meet_eq_inf_of_map {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (le : h_loc_9128 ≤ 𝔟) : q * (𝔟.log_quadratic_bound h_loc_9128).exi_111 = val (f 𝔟 ⊓ f h_loc_9128) := by
  rw [SaturatedSiegelFamilyData.meet_eq_right_of_ge le, inf_eq_right.2 (h.mono le), h.val_eq]

theorem box_parametrization_bot : f (SaturatedSiegelFamilyData.const ⊥) = ⊥ := CompleteValuedLattice.eq_bot_of_val_nonpos_1 (by rw [h.val_eq, SaturatedSiegelFamilyData.constant_bottom_weight_zero, mul_zero])

theorem val_inf_map_bot (S : L) : val (f (SaturatedSiegelFamilyData.const ⊥) ⊓ S) = 0 := by rw [h.box_parametrization_bot, bot_inf_eq, CompleteValuedLattice.val_bot]
theorem val_inf_const_bot (S : L) : val (S ⊓ f (SaturatedSiegelFamilyData.const ⊥)) = 0 := by rw [inf_comm, h.val_inf_map_bot]

theorem bilinear_form_of_steps (hx : ∀ a, x.step a = f (c.step a)) (y : Mri_100 L) :
    matrix_family_bilinear_form x y = c.polynomial_expression_bound_map_of_monomials fun 𝔟 => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (f 𝔟)) y := by
  simp only [Mri_100.integrable_and_pairing_eq_integral x, FixedPairDecomposition.polynomial_expression_bound_map_of_monomials, hx, h.top, Mri_100.pairing_top_eq]

theorem pairing_eq_iterated_functional (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    matrix_family_bilinear_form x y = c.polynomial_expression_bound_map_of_monomials fun 𝔟 => c'.polynomial_expression_bound_map_of_monomials fun h_loc_9128 => val (f 𝔟 ⊓ f h_loc_9128) := by
  rw [h.bilinear_form_of_steps hx]
  refine congrArg _ (funext fun 𝔟 => ?_)
  simp only [matrix_family_pairing_comm _ y, h.bilinear_form_of_steps hy, Mri_100.bilinear_residual_eq_val_inf, inf_comm (f 𝔟)]

theorem scaled_pairing_le_bilinear_form (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    q * c.integral_constant_2 c' ≤ matrix_family_bilinear_form x y := by
  have bot := fun 𝔟 => (h.measure_meet_eq_inf_of_map (SaturatedSiegelFamilyData.const_bot_le 𝔟)).trans (h.val_inf_const_bot _)
  have bot' := fun 𝔟 => (h.measure_meet_eq_inf (SaturatedSiegelFamilyData.const_bot_le 𝔟)).trans (h.val_inf_map_bot _)
  simp only [h.pairing_eq_iterated_functional hx hy, FixedPairDecomposition.integral_constant_2, FixedPairDecomposition.power_series_lift_relation]
  exact c.step_functional_mono (c'.linear_map_of_spanning_kernel bot') (c'.linear_map_of_spanning_kernel fun _ => h.val_inf_map_bot _)
    (c'.generators_congr_of_step_eq fun _ => h.measure_meet_eq_inf_of_map (SaturatedSiegelFamilyData.model_le_const_top _)) fun a =>
      c'.step_functional_mono (bot _) (h.val_inf_const_bot _) (h.measure_meet_eq_inf (SaturatedSiegelFamilyData.model_le_const_top _)) fun _ => h.paired_model_measure_bound _ _

theorem scaled_self_pairing_eq_norm_sq (hx : ∀ a, x.step a = f (c.step a)) : q * c.integral_constant_2 c = isi_100 x ^ 2 := by
  simp only [← pairing_self_eq_norm_sq, h.pairing_eq_iterated_functional hx hx, FixedPairDecomposition.integral_constant_2, FixedPairDecomposition.power_series_lift_relation]
  refine c.generators_congr_of_step_eq fun a => c.generators_congr_of_step_eq fun b => ?_
  rcases le_total a b with le | le
  exacts [h.measure_meet_eq_inf_of_map (c.anti le), h.measure_meet_eq_inf (c.anti le)]
end ValuationScaling

theorem FixedPairDecomposition.tendsto_pairing_cofinite [Infinite K] (c c' : FixedPairDecomposition M) :
    Tendsto (fun s : OnePoint K => matrix_family_bilinear_form (c.exi_113 (field_range_le_of_ratios_generate s)) (c'.exi_113 (field_range_le_of_ratios_generate s))) cofinite (𝓝 (c.integral_constant_2 c')) := by
  have read := fun s => fiber_model_monotone (M := M) (one_point_factor_ne_zero s)
  simp only [fun s => (read s).pairing_eq_iterated_functional (c := c) (c' := c') (x := c.exi_113 (field_range_le_of_ratios_generate s)) (y := c'.exi_113 (field_range_le_of_ratios_generate s))
    (fun _ => rfl) fun _ => rfl]
  refine c.tendsto_of_step_convergence (fun s => c'.linear_map_of_spanning_kernel fun _ => (read s).val_inf_map_bot _) (c'.linear_map_of_spanning_kernel fun 𝔟 => ?_) fun a =>
    c'.tendsto_of_step_convergence (fun s => (read s).val_inf_const_bot _) ?_ fun b => SaturatedSiegelFamilyData.tendsto_inf_1 (c.deg a) (c'.deg b)
  · rw [SaturatedSiegelFamilyData.meet_eq_left_of_le (SaturatedSiegelFamilyData.const_bot_le _), SaturatedSiegelFamilyData.constant_bottom_weight_zero]
  · rw [SaturatedSiegelFamilyData.meet_eq_right_of_ge (SaturatedSiegelFamilyData.const_bot_le _), SaturatedSiegelFamilyData.constant_bottom_weight_zero]

theorem tendsto_affine_chart_cofinite {F : K × K → ℝ} {r : ℝ} (h : Tendsto (fun s : OnePoint K => F (field_range_le_of_ratios_generate s)) cofinite (𝓝 r)) :
    Tendsto (fun s : K => F (s, 1)) cofinite (𝓝 r) :=
  h.comp OnePoint.coe_injective.tendsto_cofinite

theorem FixedPairDecomposition.measure_constant_eq_integral_constant [Infinite K] (c c' : FixedPairDecomposition M) : c.polynomial_measure_constant c' = c.integral_constant_2 c' :=
  (tendsto_affine_chart_cofinite (F := fun p => matrix_family_bilinear_form (c.exi_113 p) (c'.exi_113 p)) (c.tendsto_pairing_cofinite c')).limUnder_eq

end weighted_atlas_transform
end Ari_102
