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

theorem chain_distance_self (F : ProjectiveKobayashiChain L) : chain_distance F F = 0 := by
  have h := chain_distance_le_of_vanishing le_rfl (self_discrepancy_eq_zero F le_rfl)
    (self_discrepancy_eq_zero F le_rfl)
  simp only [zero_mul] at h
  exact le_antisymm h (chain_distance_nonneg F F)

theorem chain_distance_symmetric (F G : ProjectiveKobayashiChain L) : chain_distance F G = chain_distance G F := by
  simp only [chain_distance, add_comm (exists_monic_annihilator_of_commute F G _)]

theorem eq_of_chain_distance_zero {F G : ProjectiveKobayashiChain L} (h : chain_distance F G = 0) : F = G := by
  have h' := controlled_product_le_chain_distance F G
  rw [h, mul_zero] at h'
  exact ProjectiveKobayashiChain.ext (Con_101.eq_of_rel_add_rel_eq_zero (le_antisymm h' (Con_101.controlled_product_nonneg_1 _ _)))

theorem chain_distance_triangle (F G H : ProjectiveKobayashiChain L) : chain_distance F H ≤ chain_distance F G + chain_distance G H := by
  rcases (chain_distance_nonneg F G).eq_or_lt with h₁ | h₁
  · obtain rfl := eq_of_chain_distance_zero h₁.symm
    simp [chain_distance_self]
  rcases (chain_distance_nonneg G H).eq_or_lt with h₂ | h₂
  · obtain rfl := eq_of_chain_distance_zero h₂.symm
    simp [chain_distance_self]
  exact chain_distance_triangle_of_pos F G H h₁ h₂

instance : MetricSpace (ProjectiveKobayashiChain L) where
  dist := chain_distance
  dist_self := chain_distance_self
  dist_comm := chain_distance_symmetric
  dist_triangle := chain_distance_triangle
  eq_of_dist_eq_zero := eq_of_chain_distance_zero

theorem dist_eq_sqrt_integral (F G : ProjectiveKobayashiChain L) :
    dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ), (exists_monic_annihilator_of_commute F G r + exists_monic_annihilator_of_commute G F r)) := rfl

theorem torsion_lattice_criterion (F G : ProjectiveKobayashiChain L) :
    ∃ μ : Measure ℝ, μ Set.univ = ENNReal.ofReal (ShiftedValuedLattice.rank L) ∧
    (∀ r, exists_monic_annihilator_of_commute F G r = ∫ a, max (a - r) 0 ∂μ) ∧ (∀ r, exists_monic_annihilator_of_commute G F r = ∫ a, max (-a - r) 0 ∂μ) ∧
    dist F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  obtain ⟨μ, h⟩ := exists_relative_slope_measure F G
  exact ⟨μ, h.mass, h.chain_eq_of_comparable_steps, h.negative_part_integral_formula, h.chain_distance_sq_eq_integral⟩

theorem integrable_on_positive_ray (F G : ProjectiveKobayashiChain L) : IntegrableOn (exists_monic_annihilator_of_commute F G) (Set.Ioi 0) :=
  integrable_on_positive_ray_2 F G

theorem log_estimate_of_parameter_bounds (F G : ProjectiveKobayashiChain L) : Con_101.is_term_conditional_prod F.pt G.pt ≤ √(ShiftedValuedLattice.rank L) * dist F G :=
  controlled_product_le_chain_distance F G

theorem continuous_chart_density : Continuous (compact_chart_density_gluing : ProjectiveKobayashiChain L → ℝ) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal √(ShiftedValuedLattice.rank L)) fun F G => by
    rw [Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact (Con_101.abs_val_sub_le_controlled_product _ _).trans (log_estimate_of_parameter_bounds F G)).continuous

private theorem simultaneous_shift_invariant (s r : ℝ) (F G : ProjectiveKobayashiChain L) :
    exists_monic_annihilator_of_commute (F.shift s) (G.shift s) r = exists_monic_annihilator_of_commute F G r := by
  simp only [exists_monic_annihilator_of_commute, residue_weight_pair_of_open_set, ShiftedValuedLattice.shift_comm_1 r s, ShiftedValuedLattice.relation_shift]

theorem dist_shift (s : ℝ) (F G : ProjectiveKobayashiChain L) : dist (F.shift s) (G.shift s) = dist F G := by
  show chain_distance _ _ = chain_distance _ _
  simp only [chain_distance, simultaneous_shift_invariant]

theorem dist_shift_sq (s : ℝ) (F G : ProjectiveKobayashiChain L) :
    dist (F.shift s) G ^ 2 = dist F G ^ 2 + 2 * s * (F.compact_chart_density_gluing - G.compact_chart_density_gluing) + s ^ 2 * ShiftedValuedLattice.rank L :=
  density_difference_quadratic_formula s F G

theorem shifted_meet_valuation_identity (F H : ProjectiveKobayashiChain L) : dist F H ^ 2 / 2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (ShiftedValuedLattice.shift β F.pt) - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt)) := by
  have e : ∀ r, exists_monic_annihilator_of_commute F H r =
      val (ShiftedValuedLattice.shift (-r) F.pt) - val (H.pt ⊓ ShiftedValuedLattice.shift (-r) F.pt) := fun r => by
    rw [exists_monic_annihilator_of_commute, ← ShiftedValuedLattice.relation_shift (-r), ShiftedValuedLattice.shift_neg_shift_1, Con_101.rel, inf_comm]
  rw [show dist F H = chain_distance F H from rfl, chain_distance_sq_eq_integral,
    integral_add (integrable_on_positive_ray_2 F H) (integrable_on_positive_ray_2 H F)]
  simp only [e]
  rw [integral_comp_neg_Ioi (f := fun β => val (ShiftedValuedLattice.shift β F.pt) -
    val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt)), neg_zero]
  simp only [exists_monic_annihilator_of_commute, Con_101.rel]
  ring

theorem distance_bound_of_mutual_shifts {F G : ProjectiveKobayashiChain L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : F.pt ≤ ShiftedValuedLattice.shift δ G.pt)
    (h₂ : G.pt ≤ ShiftedValuedLattice.shift δ F.pt) : dist F G ≤ δ * √(ShiftedValuedLattice.rank L) :=
  chain_distance_le_of_vanishing hδ (Con_101.ree_100 h₁) (Con_101.ree_100 h₂)

variable {L' : Type*} [Lattice L'] [ShiftedValuedLattice L']

theorem isometry_of_integral_identity (f : L → L') (hi wed_100 hs hb) : Isometry (map_kobayashi_chain f hi wed_100 hs hb) :=
  Isometry.of_dist_eq fun F G => by
    have e : ∀ (A B : ProjectiveKobayashiChain L) r,
        exists_monic_annihilator_of_commute (map_kobayashi_chain f hi wed_100 hs hb A) (map_kobayashi_chain f hi wed_100 hs hb B) r = exists_monic_annihilator_of_commute A B r := fun A B r => by
      simp only [exists_monic_annihilator_of_commute, map_kobayashi_chain, Con_101.rel, ← hs, ← hi, wed_100]
    show chain_distance _ _ = chain_distance _ _
    simp only [chain_distance, e]
end ProjectiveKobayashiChain

end Ari_102
