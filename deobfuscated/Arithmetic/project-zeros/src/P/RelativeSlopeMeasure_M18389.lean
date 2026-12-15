module

public import P.IntegrableOnPositiveRay_M54974
import P.MulVolumeBallLeLintegralOfCircleAverag_M13674

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace Ari_102
namespace ProjectiveKobayashiChain
open Con_101 ShiftedValuedLattice
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]

structure RelativeSlopeMeasure (F G : ProjectiveKobayashiChain L) (μ : Measure ℝ) : Prop where
  mass : μ univ = ENNReal.ofReal (rank L)
  integrable : Integrable (fun a => a) μ
  mean : ∫ a, a ∂μ = F.compact_chart_density_gluing - G.compact_chart_density_gluing
  chain_eq_of_comparable_steps : ∀ r, exists_monic_annihilator_of_commute F G r = ∫ a, max (a - r) 0 ∂μ

theorem exists_relative_slope_measure (F G : ProjectiveKobayashiChain L) : ∃ μ, RelativeSlopeMeasure F G μ := by
  obtain ⟨μ, hm, hi, he, hl⟩ := ContinuousAverages.exists_measure_with_prescribed_moment (convex_on_rank_profile F G) (chain_error_tendsto_zero F G)
    (density_difference_limit_at_bot F G)
  exact ⟨μ, hm, hi, he, fun r => (hl r).symm⟩

namespace RelativeSlopeMeasure
variable {F G : ProjectiveKobayashiChain L} {μ : Measure ℝ} (h : RelativeSlopeMeasure F G μ)
include h

theorem finite_measure : IsFiniteMeasure μ :=
  ⟨by rw [h.mass]; exact ENNReal.ofReal_lt_top⟩

theorem flat_measure_univ : μ.real univ = rank L := by
  rw [Measure.real, h.mass, ENNReal.toReal_ofReal ShiftedValuedLattice.cyclic_kernel_rank_nonneg]

theorem negative_part_integral_formula (r : ℝ) : exists_monic_annihilator_of_commute G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.finite_measure
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := by
    funext a; rw [max_def, max_def]; split_ifs <;> linarith
  rw [e, integral_sub (g := fun a => a + r) (ContinuousAverages.int_107 h.integrable (-r))
    (h.integrable.add (integrable_const r)), integral_add h.integrable (integrable_const r), h.mean,
    integral_const, smul_eq_mul, h.flat_measure_univ, ← h.chain_eq_of_comparable_steps, filtration_comparison_neg F G r]
  ring

theorem chain_distance_shift_squared_eq_integral (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ chain_distance (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.finite_measure
  have e (r : ℝ) : exists_monic_annihilator_of_commute (F.shift s) G r + exists_monic_annihilator_of_commute G (F.shift s) r =
      ∫ a, max ((a + s) - r) 0 ∂μ + ∫ a, max (-(a + s) - r) 0 ∂μ := by
    have e1 : exists_monic_annihilator_of_commute (F.shift s) G r = exists_monic_annihilator_of_commute F G (r - s) := by
      simp only [exists_monic_annihilator_of_commute, residue_weight_pair_of_open_set]
      rw [← ShiftedValuedLattice.relation_shift s F.pt, ← ShiftedValuedLattice.shift_add, add_sub_cancel]
    have e2 : exists_monic_annihilator_of_commute G (F.shift s) r = exists_monic_annihilator_of_commute G F (r + s) := by
      simp only [exists_monic_annihilator_of_commute, residue_weight_pair_of_open_set, ← ShiftedValuedLattice.shift_add]
    rw [e1, e2, h.chain_eq_of_comparable_steps, h.negative_part_integral_formula]
    congr! 4 <;> ring
  obtain ⟨hi, hq⟩ := ContinuousAverages.integral_sq_tail_formula (X := fun a => a + s) (by fun_prop)
    (h.integrable.add (integrable_const s)) (((integrable_on_positive_ray_2 _ G).add
      (integrable_on_positive_ray_2 G _)).congr_fun (fun r _ => e r) measurableSet_Ioi)
  exact ⟨hi, by rw [ProjectiveKobayashiChain.chain_distance_sq_eq_integral, hq]; simp only [e]⟩

theorem sig_100 : Integrable (fun a => a ^ 2) μ := by
  simpa using (h.chain_distance_shift_squared_eq_integral 0).1

theorem chain_distance_sq_eq_integral : chain_distance F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have e : F.shift 0 = F := ProjectiveKobayashiChain.ext (by simp [ShiftedValuedLattice.shift_zero_eq_value])
  simpa [e] using (h.chain_distance_shift_squared_eq_integral 0).2

end RelativeSlopeMeasure

theorem density_difference_quadratic_formula (s : ℝ) (F G : ProjectiveKobayashiChain L) :
    chain_distance (F.shift s) G ^ 2 = chain_distance F G ^ 2 + 2 * s * (F.compact_chart_density_gluing - G.compact_chart_density_gluing) + s ^ 2 * rank L := by
  obtain ⟨μ, h⟩ := exists_relative_slope_measure F G
  have := h.finite_measure
  have j : Integrable (fun a : ℝ => 2 * s * a) μ := h.integrable.const_mul (2 * s)
  have e (a : ℝ) : (a + s) ^ 2 = a ^ 2 + 2 * s * a + s ^ 2 := by ring
  simp_rw [(h.chain_distance_shift_squared_eq_integral s).2, h.chain_distance_sq_eq_integral, e]
  rw [integral_add (f := fun a => a ^ 2 + 2 * s * a) (h.sig_100.add j) (integrable_const _),
    integral_add h.sig_100 j,
    integral_const_mul, h.mean, integral_const, smul_eq_mul, h.flat_measure_univ]
  ring

theorem controlled_product_le_chain_distance (F G : ProjectiveKobayashiChain L) : is_term_conditional_prod F.pt G.pt ≤ √(rank L) * chain_distance F G := by
  obtain ⟨μ, h⟩ := exists_relative_slope_measure F G
  have := h.finite_measure
  have hd : is_term_conditional_prod F.pt G.pt = exists_monic_annihilator_of_commute F G 0 + exists_monic_annihilator_of_commute G F 0 := by
    simp only [exists_monic_annihilator_of_commute, ShiftedValuedLattice.shift_zero_eq_value, is_term_conditional_prod, Con_101.rel]
    rw [inf_comm G.pt]; linarith [Con_101.sym_101 F.pt G.pt]
  rw [hd, h.chain_eq_of_comparable_steps, h.negative_part_integral_formula, ← integral_add (ContinuousAverages.int_107 h.integrable 0)
    (ContinuousAverages.int_107 (X := fun a => -a) h.integrable.neg 0)]
  simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  refine (ContinuousAverages.integral_abs_le_sqrt_mul_sqrt (X := fun a => a) h.integrable h.sig_100).trans_eq ?_
  rw [h.flat_measure_univ, ← h.chain_distance_sq_eq_integral, Real.sqrt_sq (chain_distance_nonneg F G)]

theorem chain_distance_le_of_vanishing {F G : ProjectiveKobayashiChain L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : exists_monic_annihilator_of_commute F G δ = 0)
    (h₂ : exists_monic_annihilator_of_commute G F δ = 0) :
    chain_distance F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := exists_relative_slope_measure F G
  have := h.finite_measure
  have map_zeta_ratio_inv_action := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
    (ContinuousAverages.int_107 h.integrable δ)).1 ((h.chain_eq_of_comparable_steps δ).symm.trans h₁)
  have determinant_product_equations_of_fintype := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
    (ContinuousAverages.int_107 (X := fun a => -a) h.integrable.neg δ)).1 ((h.negative_part_integral_formula δ).symm.trans h₂)
  have hb : ∀ᵐ a ∂μ, a ^ 2 ≤ δ ^ 2 := by
    filter_upwards [map_zeta_ratio_inv_action, determinant_product_equations_of_fintype] with a e1 e2
    simp only [Pi.zero_apply, max_eq_right_iff, sub_nonpos] at e1 e2
    nlinarith
  refine (pow_le_pow_iff_left₀ (chain_distance_nonneg F G) (mul_nonneg hδ (Real.sqrt_nonneg _))
    two_ne_zero).1 ?_
  rw [h.chain_distance_sq_eq_integral, mul_pow, Real.sq_sqrt ShiftedValuedLattice.cyclic_kernel_rank_nonneg, ← h.flat_measure_univ]
  exact (integral_mono_ae h.sig_100 (integrable_const _) hb).trans_eq (by simp [mul_comm])

end ProjectiveKobayashiChain
end Ari_102
