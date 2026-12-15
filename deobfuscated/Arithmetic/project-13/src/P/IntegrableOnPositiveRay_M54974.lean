module

public import P.CompactChartDensityGluing_M31031
import P.IntegrableTranslateOfAntitone_M75145
import P.ConvexOfContinuousMidpoint_M68907

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace Ari_102
namespace ProjectiveKobayashiChain
open Con_101 ShiftedValuedLattice
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L] (F G H : ProjectiveKobayashiChain L)

theorem annihilator_bound_nonneg (r : ℝ) : 0 ≤ exists_monic_annihilator_of_commute F G r := rel_nonneg _ _

theorem antitone_pair_profile : Antitone (exists_monic_annihilator_of_commute F G) := fun _ _ h => rel_antitone_right_1 _ (G.monotone_shift_1 h)

theorem annihilator_triangle_bound (r r' : ℝ) : exists_monic_annihilator_of_commute F H (r + r') ≤ exists_monic_annihilator_of_commute F G r + exists_monic_annihilator_of_commute G H r' := by
  have := rel_triangle_1 F.pt (ShiftedValuedLattice.shift r G.pt) (ShiftedValuedLattice.shift (r + r') H.pt)
  rwa [shift_add, relation_shift, ← shift_add] at this

theorem filtration_comparison_neg (r : ℝ) : exists_monic_annihilator_of_commute F G (-r) = exists_monic_annihilator_of_commute G F r + (F.compact_chart_density_gluing - G.compact_chart_density_gluing) + r * rank L := by
  have h := valuation_sub_eq_relative_difference F.pt (ShiftedValuedLattice.shift (-r) G.pt)
  have back : ShiftedValuedLattice.shift r (ShiftedValuedLattice.shift (-r) G.pt) = G.pt := by rw [shift_comm_1, shift_neg_shift_1]
  rw [eval_append_replicate, ← relation_shift r (ShiftedValuedLattice.shift (-r) G.pt), back] at h
  simp only [exists_monic_annihilator_of_commute, compact_chart_density_gluing]
  linarith

theorem self_discrepancy_eq_zero {r : ℝ} (hr : 0 ≤ r) : exists_monic_annihilator_of_commute F F r = 0 := ree_100 (F.chain r hr)

theorem rank_shift_difference_le {r r' : ℝ} (h : r ≤ r') : exists_monic_annihilator_of_commute F G r - exists_monic_annihilator_of_commute F G r' ≤ (r' - r) * rank L := by
  have h₁ := annihilator_triangle_bound F G G r' (-(r' - r))
  rw [filtration_comparison_neg, self_discrepancy_eq_zero G (sub_nonneg.2 h), show r' + -(r' - r) = r by ring] at h₁
  linarith

theorem continuous_pair_profile : Continuous (exists_monic_annihilator_of_commute F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun r r' => ?_).continuous
  have pos : 0 ≤ rank L * dist r r' := mul_nonneg cyclic_kernel_rank_nonneg dist_nonneg
  rcases le_total r r' with h | h
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
    linarith [rank_shift_difference_le F G h]
  · linarith [antitone_pair_profile F G h]

theorem shifted_inf_valuation_bound {β β' γ γ' : ℝ} (hβ : β ≤ β') (hγ : γ ≤ γ') :
    val (ShiftedValuedLattice.shift β F.pt ⊓ ShiftedValuedLattice.shift γ' G.pt) + val (ShiftedValuedLattice.shift β' F.pt ⊓ ShiftedValuedLattice.shift γ G.pt) ≤
    val (ShiftedValuedLattice.shift β' F.pt ⊓ ShiftedValuedLattice.shift γ' G.pt) + val (ShiftedValuedLattice.shift β F.pt ⊓ ShiftedValuedLattice.shift γ G.pt) := by
  have hF := F.monotone_shift_1 hβ
  have hG := G.monotone_shift_1 hγ
  rw [← sym_101, inf_inf_inf_comm, inf_eq_left.2 hF, inf_eq_right.2 hG]
  exact add_le_add_left (val_mono (sup_le (inf_le_inf_right _ hF) (inf_le_inf_left _ hG))) _

theorem shifted_lattice_density_formula (β γ : ℝ) : val (ShiftedValuedLattice.shift β F.pt ⊓ ShiftedValuedLattice.shift γ G.pt) =
    F.compact_chart_density_gluing + β * rank L - exists_monic_annihilator_of_commute F G (γ - β) := by
  rw [exists_monic_annihilator_of_commute, ← relation_shift β, ← shift_add, add_sub_cancel, rel, eval_append_replicate, compact_chart_density_gluing, sub_sub_cancel]

theorem convex_on_rank_profile : ConvexOn ℝ univ (exists_monic_annihilator_of_commute F G) := by
  refine convex_of_continuous_midpoint (continuous_pair_profile F G) fun r h pos => ?_
  have := shifted_inf_valuation_bound F G pos (le_add_of_nonneg_right pos : r ≤ r + h)
  simp only [shifted_lattice_density_formula, sub_zero, add_sub_cancel_right] at this
  linarith

theorem integrable_on_pos_mul {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).2 (by rwa [mul_zero])

theorem integrable_on_positive_ray_2 : IntegrableOn (exists_monic_annihilator_of_commute F G) (Ioi 0) := by
  have mat_110 : (0:ℝ) < 1 / 2 := one_half_pos
  refine ((integrable_on_pos_mul F.integrable_point_shift_base mat_110).add (integrable_on_pos_mul G.integrable_base_shift_point mat_110)).mono_nonneg
    (continuous_pair_profile F G).aestronglyMeasurable (.of_forall (annihilator_bound_nonneg F G)) (.of_forall fun r => ?_)
  have := annihilator_triangle_bound F o G (1 / 2 * r) (1 / 2 * r)
  rwa [← add_mul, add_halves, one_mul] at this

theorem chain_error_tendsto_zero : Tendsto (exists_monic_annihilator_of_commute F G) atTop (𝓝 0) :=
  integrable_antitone_tendsto_zero (antitone_pair_profile F G) (annihilator_bound_nonneg F G) (integrable_on_positive_ray_2 F G)

theorem density_difference_limit_at_bot : Tendsto (fun r => exists_monic_annihilator_of_commute F G r + r * rank L) atBot (𝓝 (F.compact_chart_density_gluing - G.compact_chart_density_gluing)) := by
  have := ((chain_error_tendsto_zero G F).comp tendsto_neg_atBot_atTop).add_const (F.compact_chart_density_gluing - G.compact_chart_density_gluing)
  rw [zero_add] at this
  refine this.congr fun r => ?_
  have h := filtration_comparison_neg F G (-r)
  rw [neg_neg] at h
  simp only [Function.comp, h]
  ring

theorem chain_distance_nonneg : 0 ≤ chain_distance F G := Real.sqrt_nonneg _

theorem chain_distance_sq_eq_integral : chain_distance F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (exists_monic_annihilator_of_commute F G r + exists_monic_annihilator_of_commute G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (annihilator_bound_nonneg F G r) (annihilator_bound_nonneg G F r)))

theorem chain_distance_weighted_square_le {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    chain_distance F H ^ 2 ≤ chain_distance F G ^ 2 / t + chain_distance G H ^ 2 / t' := by
  have int : ∀ F G : ProjectiveKobayashiChain L, IntegrableOn (fun r => exists_monic_annihilator_of_commute F G r + exists_monic_annihilator_of_commute G F r) (Ioi 0) := fun F G =>
    (integrable_on_positive_ray_2 F G).add (integrable_on_positive_ray_2 G F)
  have scale : ∀ (F G : ProjectiveKobayashiChain L) {t : ℝ}, 0 < t →
      chain_distance F G ^ 2 / t = 2 * ∫ r in Ioi 0, (exists_monic_annihilator_of_commute F G (t * r) + exists_monic_annihilator_of_commute G F (t * r)) := fun F G t ht => by
    rw [integral_comp_mul_left_Ioi (fun r => exists_monic_annihilator_of_commute F G r + exists_monic_annihilator_of_commute G F r) 0 ht, mul_zero, chain_distance_sq_eq_integral, smul_eq_mul]
    ring
  have i₁ := integrable_on_pos_mul (int F G) ht
  have i₂ := integrable_on_pos_mul (int G H) ht'
  rw [scale F G ht, scale G H ht', chain_distance_sq_eq_integral, ← mul_add, ← integral_add i₁ i₂]
  refine mul_le_mul_of_nonneg_left (integral_mono (int F H) (i₁.add i₂) fun r => ?_) zero_le_two
  have h₁ := annihilator_triangle_bound F G H (t * r) (t' * r)
  have h₂ := annihilator_triangle_bound H G F (t' * r) (t * r)
  rw [← add_mul, sum, one_mul] at h₁
  rw [← add_mul, add_comm t', sum, one_mul] at h₂
  dsimp only
  linarith

theorem chain_distance_triangle_of_pos (h₁ : 0 < chain_distance F G) (h₂ : 0 < chain_distance G H) : chain_distance F H ≤ chain_distance F G + chain_distance G H := by
  have pos := add_pos h₁ h₂
  have := chain_distance_weighted_square_le F G H (div_pos h₁ pos) (div_pos h₂ pos) (by rw [← add_div, div_self pos.ne'])
  refine le_of_sq_le_sq (this.trans_eq ?_) pos.le
  field_simp

end ProjectiveKobayashiChain
end Ari_102
