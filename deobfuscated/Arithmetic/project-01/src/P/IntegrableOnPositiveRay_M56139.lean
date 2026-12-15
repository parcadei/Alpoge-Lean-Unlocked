module

public import P.CompactChartDensityGluing_M31031
import P.RelativeSlopeMeasure_M18389

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace ProjectiveKobayashiChain
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]
theorem chain_distance_self (F : ProjectiveKobayashiChain L) : chain_distance F F = 0 := le_antisymm (by
  simpa using chain_distance_le_of_vanishing le_rfl (self_discrepancy_eq_zero F le_rfl) (self_discrepancy_eq_zero F le_rfl))
  (chain_distance_nonneg F F)
theorem chain_distance_symmetric (F G : ProjectiveKobayashiChain L) : chain_distance F G = chain_distance G F := by simp only [chain_distance, add_comm]
private theorem eq_of_chain_distance_nonpositive {F G : ProjectiveKobayashiChain L} (h : chain_distance F G ≤ 0) : F = G :=
  ProjectiveKobayashiChain.ext (Con_101.eq_of_rel_add_rel_eq_zero (le_antisymm
    ((controlled_product_le_chain_distance F G).trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h)) (Con_101.controlled_product_nonneg_1 _ _)))
theorem chain_distance_triangle (F G H : ProjectiveKobayashiChain L) : chain_distance F H ≤ chain_distance F G + chain_distance G H := by
  rcases le_or_gt (chain_distance F G) 0 with h₁ | h₁
  · rw [eq_of_chain_distance_nonpositive h₁, chain_distance_self, zero_add]
  rcases le_or_gt (chain_distance G H) 0 with h₂ | h₂
  · rw [eq_of_chain_distance_nonpositive h₂, chain_distance_self, add_zero]
  exact chain_distance_triangle_of_pos F G H h₁ h₂
theorem eq_of_chain_distance_zero {F G : ProjectiveKobayashiChain L} (h : chain_distance F G = 0) : F = G := eq_of_chain_distance_nonpositive h.le
instance : MetricSpace (ProjectiveKobayashiChain L) where
  dist := chain_distance
  dist_self := chain_distance_self
  dist_comm := chain_distance_symmetric
  dist_triangle := chain_distance_triangle
  eq_of_dist_eq_zero := eq_of_chain_distance_zero
theorem dist_eq_sqrt_integral (F G : ProjectiveKobayashiChain L) : dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ), (exists_monic_annihilator_of_commute F G r + exists_monic_annihilator_of_commute G F r)) := rfl
theorem torsion_lattice_criterion (F G : ProjectiveKobayashiChain L) : ∃ μ : Measure ℝ, μ Set.univ = ENNReal.ofReal (ShiftedValuedLattice.rank L) ∧
    (∀ r, exists_monic_annihilator_of_commute F G r = ∫ a, max (a - r) 0 ∂μ) ∧ (∀ r, exists_monic_annihilator_of_commute G F r = ∫ a, max (-a - r) 0 ∂μ) ∧
    dist F G ^ 2 = ∫ a, a ^ 2 ∂μ :=
  (exists_relative_slope_measure F G).imp fun _ h => ⟨h.mass, h.chain_eq_of_comparable_steps, h.negative_part_integral_formula, h.chain_distance_sq_eq_integral⟩
theorem integrable_on_positive_ray (F G : ProjectiveKobayashiChain L) : IntegrableOn (exists_monic_annihilator_of_commute F G) (Set.Ioi 0) := integrable_on_positive_ray_2 F G
theorem log_estimate_of_parameter_bounds (F G : ProjectiveKobayashiChain L) : Con_101.is_term_conditional_prod F.pt G.pt ≤ √(ShiftedValuedLattice.rank L) * dist F G := controlled_product_le_chain_distance F G
theorem continuous_chart_density : Continuous (compact_chart_density_gluing : ProjectiveKobayashiChain L → ℝ) :=
  (LipschitzWith.of_dist_le' (K := √(ShiftedValuedLattice.rank L)) fun F G =>
    (Con_101.abs_val_sub_le_controlled_product F.pt G.pt).trans (log_estimate_of_parameter_bounds F G)).continuous
theorem dist_shift (s : ℝ) (F G : ProjectiveKobayashiChain L) : dist (F.shift s) (G.shift s) = dist F G := by
  simp only [dist_eq_sqrt_integral, exists_monic_annihilator_of_commute, residue_weight_pair_of_open_set, ShiftedValuedLattice.shift_comm_1 _ s, ShiftedValuedLattice.relation_shift]
theorem dist_shift_sq (s : ℝ) (F G : ProjectiveKobayashiChain L) :
    dist (F.shift s) G ^ 2 = dist F G ^ 2 + 2 * s * (F.compact_chart_density_gluing - G.compact_chart_density_gluing) + s ^ 2 * ShiftedValuedLattice.rank L :=
  density_difference_quadratic_formula s F G
theorem shifted_meet_valuation_identity (F H : ProjectiveKobayashiChain L) : dist F H ^ 2 / 2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (ShiftedValuedLattice.shift β F.pt) - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt)) := by
  have low : ∀ β, val (ShiftedValuedLattice.shift β F.pt) - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt) = exists_monic_annihilator_of_commute F H (-β) := fun β => by
    rw [exists_monic_annihilator_of_commute, ← ShiftedValuedLattice.relation_shift β, ← ShiftedValuedLattice.shift_add, add_neg_cancel, ShiftedValuedLattice.shift_zero_eq_value, Con_101.rel, inf_comm]
  simp only [low]
  rw [integral_comp_neg_Iic 0 (exists_monic_annihilator_of_commute F H), neg_zero, show dist F H ^ 2 = _ from chain_distance_sq_eq_integral F H,
    integral_add (integrable_on_positive_ray F H) (integrable_on_positive_ray H F), mul_div_cancel_left₀ _ two_ne_zero, add_comm]
  rfl
theorem distance_bound_of_mutual_shifts {F G : ProjectiveKobayashiChain L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : F.pt ≤ ShiftedValuedLattice.shift δ G.pt)
    (h₂ : G.pt ≤ ShiftedValuedLattice.shift δ F.pt) : dist F G ≤ δ * √(ShiftedValuedLattice.rank L) :=
  chain_distance_le_of_vanishing hδ (Con_101.ree_100 h₁) (Con_101.ree_100 h₂)
variable {L' : Type*} [Lattice L'] [ShiftedValuedLattice L']
theorem isometry_of_integral_identity (f : L → L') (hi wed_100 hs hb) : Isometry (map_kobayashi_chain f hi wed_100 hs hb) :=
  Isometry.of_dist_eq fun F G => by simp only [dist_eq_sqrt_integral, exists_monic_annihilator_of_commute, map_kobayashi_chain, ← hs, Con_101.rel, ← hi, wed_100]
end ProjectiveKobayashiChain

end Ari_102
