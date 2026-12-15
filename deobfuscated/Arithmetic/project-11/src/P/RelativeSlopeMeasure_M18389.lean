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
  obtain ⟨μ, mass, int, mean, eq⟩ :=
    ContinuousAverages.exists_measure_with_prescribed_moment (convex_on_rank_profile F G) (chain_error_tendsto_zero F G) (density_difference_limit_at_bot F G)
  exact ⟨μ, mass, int, mean, fun r => (eq r).symm⟩

namespace RelativeSlopeMeasure
variable {F G : ProjectiveKobayashiChain L} {μ : Measure ℝ} (h : RelativeSlopeMeasure F G μ)
include h

theorem finite_measure : IsFiniteMeasure μ := ⟨h.mass ▸ ENNReal.ofReal_lt_top⟩

theorem flat_measure_univ : μ.real univ = rank L := by rw [Measure.real, h.mass, ENNReal.toReal_ofReal cyclic_kernel_rank_nonneg]

theorem negative_part_integral_formula (r : ℝ) : exists_monic_annihilator_of_commute G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.finite_measure
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := funext fun a => by
    rw [← max_sub_sub_right, max_comm]
    congr 1 <;> ring
  have lin : Integrable (fun a => a + r) μ := h.integrable.add (integrable_const r)
  rw [e, integral_sub (ContinuousAverages.int_107 h.integrable _) lin, ← h.chain_eq_of_comparable_steps,
    integral_add h.integrable (integrable_const r), integral_const, h.mean, h.flat_measure_univ, filtration_comparison_neg, smul_eq_mul]
  ring

theorem chain_distance_shift_squared_eq_integral (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ chain_distance (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.finite_measure
  have e₁ : ∀ r, exists_monic_annihilator_of_commute (F.shift s) G r = ∫ a, max (a + s - r) 0 ∂μ := fun r => by
    have : exists_monic_annihilator_of_commute (F.shift s) G r = exists_monic_annihilator_of_commute F G (r - s) := by
      rw [exists_monic_annihilator_of_commute, exists_monic_annihilator_of_commute, ← relation_shift s F.pt, ← shift_add, add_sub_cancel, residue_weight_pair_of_open_set]
    simp only [this, h.chain_eq_of_comparable_steps, sub_sub_eq_add_sub]
  have e₂ : ∀ r, exists_monic_annihilator_of_commute G (F.shift s) r = ∫ a, max (-(a + s) - r) 0 ∂μ := fun r => by
    have : exists_monic_annihilator_of_commute G (F.shift s) r = exists_monic_annihilator_of_commute G F (s + r) := by rw [exists_monic_annihilator_of_commute, exists_monic_annihilator_of_commute, residue_weight_pair_of_open_set, ← shift_add, add_comm]
    simp only [this, h.negative_part_integral_formula, neg_add', sub_sub]
  have key := ContinuousAverages.integral_sq_tail_formula (X := fun a => a + s) (by fun_prop) (h.integrable.add (integrable_const s))
  simp only [← e₁, ← e₂] at key
  rw [chain_distance_sq_eq_integral]
  exact (key ((integrable_on_positive_ray_2 _ _).add (integrable_on_positive_ray_2 _ _))).imp_right .symm

theorem sig_100 : Integrable (fun a => a ^ 2) μ := by simpa only [add_zero] using (h.chain_distance_shift_squared_eq_integral 0).1

theorem chain_distance_sq_eq_integral : chain_distance F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have zero : F.shift 0 = F := ProjectiveKobayashiChain.ext (shift_zero_eq_value _)
  simpa only [add_zero, zero] using (h.chain_distance_shift_squared_eq_integral 0).2

end RelativeSlopeMeasure

theorem density_difference_quadratic_formula (s : ℝ) (F G : ProjectiveKobayashiChain L) :
    chain_distance (F.shift s) G ^ 2 = chain_distance F G ^ 2 + 2 * s * (F.compact_chart_density_gluing - G.compact_chart_density_gluing) + s ^ 2 * rank L := by
  obtain ⟨μ, h⟩ := exists_relative_slope_measure F G
  have := h.finite_measure
  have e : (fun a : ℝ => (a + s) ^ 2) = fun a => a ^ 2 + 2 * s * a + s ^ 2 := funext fun a => by ring
  have lin := h.integrable.const_mul (2 * s)
  have exists_hermitian_quadratic_potential : Integrable (fun a => a ^ 2 + 2 * s * a) μ := h.sig_100.add lin
  rw [(h.chain_distance_shift_squared_eq_integral s).2, e, integral_add exists_hermitian_quadratic_potential (integrable_const _), integral_add h.sig_100 lin,
    integral_const_mul, integral_const, h.mean, h.flat_measure_univ, h.chain_distance_sq_eq_integral, smul_eq_mul, mul_comm (rank L)]

theorem controlled_product_le_chain_distance (F G : ProjectiveKobayashiChain L) : is_term_conditional_prod F.pt G.pt ≤ √(rank L) * chain_distance F G := by
  obtain ⟨μ, h⟩ := exists_relative_slope_measure F G
  have := h.finite_measure
  have e : is_term_conditional_prod F.pt G.pt = ∫ a, |a| ∂μ := by
    have : is_term_conditional_prod F.pt G.pt = exists_monic_annihilator_of_commute F G 0 + exists_monic_annihilator_of_commute G F 0 := by simp only [exists_monic_annihilator_of_commute, shift_zero_eq_value, derivation_correction_formula]
    rw [this, h.chain_eq_of_comparable_steps, h.negative_part_integral_formula, ← integral_add (ContinuousAverages.int_107 h.integrable 0)
      (ContinuousAverages.int_107 (X := fun a => -a) h.integrable.neg 0)]
    simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  have cs := ContinuousAverages.integral_abs_le_sqrt_mul_sqrt h.integrable h.sig_100
  rwa [← e, h.flat_measure_univ, ← h.chain_distance_sq_eq_integral, Real.sqrt_sq (chain_distance_nonneg F G)] at cs

theorem chain_distance_le_of_vanishing {F G : ProjectiveKobayashiChain L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : exists_monic_annihilator_of_commute F G δ = 0) (h₂ : exists_monic_annihilator_of_commute G F δ = 0) :
    chain_distance F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := exists_relative_slope_measure F G
  have := h.finite_measure
  replace h₁ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (ContinuousAverages.int_107 h.integrable δ)).1 ((h.chain_eq_of_comparable_steps δ).symm.trans h₁)
  replace h₂ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (ContinuousAverages.int_107 (X := fun a => -a) h.integrable.neg δ)).1 ((h.negative_part_integral_formula δ).symm.trans h₂)
  have bound : ∫ a, a ^ 2 ∂μ ≤ ∫ _, δ ^ 2 ∂μ := by
    refine integral_mono_ae h.sig_100 (integrable_const _) ?_
    filter_upwards [h₁, h₂] with a up down
    have up : a - δ ≤ 0 := max_eq_right_iff.1 up
    have down : -a - δ ≤ 0 := max_eq_right_iff.1 down
    exact sq_le_sq' (by linarith) (by linarith)
  rw [integral_const, h.flat_measure_univ, ← h.chain_distance_sq_eq_integral, smul_eq_mul] at bound
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt cyclic_kernel_rank_nonneg, mul_comm]

end ProjectiveKobayashiChain
end Ari_102
