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

theorem antitone_pair_profile : Antitone (exists_monic_annihilator_of_commute F G) := fun _ _ h => rel_antitone_right_1 _ (ProjectiveKobayashiChain.monotone_shift_1 G h)

theorem annihilator_triangle_bound (r r' : ℝ) : exists_monic_annihilator_of_commute F H (r + r') ≤ exists_monic_annihilator_of_commute F G r + exists_monic_annihilator_of_commute G H r' := by
  have h := rel_triangle_1 F.pt (ShiftedValuedLattice.shift r G.pt) (ShiftedValuedLattice.shift r (ShiftedValuedLattice.shift r' H.pt))
  rw [relation_shift] at h
  simpa only [exists_monic_annihilator_of_commute, ShiftedValuedLattice.shift_add] using h

theorem filtration_comparison_neg (r : ℝ) : exists_monic_annihilator_of_commute F G (-r) = exists_monic_annihilator_of_commute G F r + (F.compact_chart_density_gluing - G.compact_chart_density_gluing) + r * rank L := by
  have h := relation_shift r F.pt (ShiftedValuedLattice.shift (-r) G.pt)
  rw [ShiftedValuedLattice.shift_comm_1, ShiftedValuedLattice.shift_neg_shift_1] at h
  unfold exists_monic_annihilator_of_commute compact_chart_density_gluing
  linarith [valuation_sub_eq_relative_difference (ShiftedValuedLattice.shift r F.pt) G.pt, ShiftedValuedLattice.eval_append_replicate r F.pt]

theorem self_discrepancy_eq_zero {r : ℝ} (hr : 0 ≤ r) : exists_monic_annihilator_of_commute F F r = 0 := ree_100 (F.chain r hr)

theorem rank_shift_difference_le {r r' : ℝ} (h : r ≤ r') : exists_monic_annihilator_of_commute F G r - exists_monic_annihilator_of_commute F G r' ≤ (r' - r) * rank L := by
  have h1 := rel_triangle_1 F.pt (ShiftedValuedLattice.shift r' G.pt) (ShiftedValuedLattice.shift r G.pt)
  have h2 := valuation_sub_eq_relative_difference (ShiftedValuedLattice.shift r' G.pt) (ShiftedValuedLattice.shift r G.pt)
  rw [ree_100 (ProjectiveKobayashiChain.monotone_shift_1 G h), ShiftedValuedLattice.eval_append_replicate, ShiftedValuedLattice.eval_append_replicate] at h2
  unfold exists_monic_annihilator_of_commute
  linarith

theorem continuous_pair_profile : Continuous (exists_monic_annihilator_of_commute F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun x y => ?_).continuous
  rcases le_total x y with hxy | hxy
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)]
    linarith [rank_shift_difference_le F G hxy]
  · nlinarith [antitone_pair_profile F G hxy, ShiftedValuedLattice.cyclic_kernel_rank_nonneg (L := L), dist_nonneg (x := x) (y := y)]

private theorem val_inf_supermodular {a a' b b' : L} (ha : a ≤ a') (hb : b ≤ b') :
    val (a ⊓ b') + val (a' ⊓ b) ≤ val (a' ⊓ b') + val (a ⊓ b) := by
  have := Con_101.sym_101 (a ⊓ b') (a' ⊓ b)
  have := val_mono (sup_le (inf_le_inf_right b' ha) (inf_le_inf_left a' hb))
  have := val_mono (inf_le_inf (inf_le_left : a ⊓ b' ≤ a) (inf_le_right : a' ⊓ b ≤ b))
  linarith

theorem shifted_inf_valuation_bound {β β' γ γ' : ℝ} (hβ : β ≤ β') (hγ : γ ≤ γ') :
    val (ShiftedValuedLattice.shift β F.pt ⊓ ShiftedValuedLattice.shift γ' G.pt)
      + val (ShiftedValuedLattice.shift β' F.pt ⊓ ShiftedValuedLattice.shift γ G.pt) ≤
    val (ShiftedValuedLattice.shift β' F.pt ⊓ ShiftedValuedLattice.shift γ' G.pt)
      + val (ShiftedValuedLattice.shift β F.pt ⊓ ShiftedValuedLattice.shift γ G.pt) :=
  val_inf_supermodular (ProjectiveKobayashiChain.monotone_shift_1 F hβ) (ProjectiveKobayashiChain.monotone_shift_1 G hγ)

theorem shifted_lattice_density_formula (β γ : ℝ) : val (ShiftedValuedLattice.shift β F.pt ⊓ ShiftedValuedLattice.shift γ G.pt) =
    F.compact_chart_density_gluing + β * rank L - exists_monic_annihilator_of_commute F G (γ - β) := by
  have e : ShiftedValuedLattice.shift β F.pt ⊓ ShiftedValuedLattice.shift γ G.pt =
      ShiftedValuedLattice.shift β (F.pt ⊓ ShiftedValuedLattice.shift (γ - β) G.pt) := by
    rw [OrderIso.map_inf, ← ShiftedValuedLattice.shift_add, show β + (γ - β) = γ by ring]
  rw [e, ShiftedValuedLattice.eval_append_replicate]
  unfold exists_monic_annihilator_of_commute Con_101.rel compact_chart_density_gluing
  ring

theorem convex_on_rank_profile : ConvexOn ℝ univ (exists_monic_annihilator_of_commute F G) := by
  refine convex_of_continuous_midpoint (continuous_pair_profile F G) fun z h hh => ?_
  have e1 := shifted_lattice_density_formula F G 0 (z + h)
  have e2 := shifted_lattice_density_formula F G h z
  have spe_100 := shifted_lattice_density_formula F G h (z + h)
  have finite_prime_condition_of_max_valuation_diff := shifted_lattice_density_formula F G 0 z
  have t := shifted_inf_valuation_bound F G hh (le_add_of_nonneg_right hh : z ≤ z + h)
  simp only [sub_zero, add_sub_cancel_right] at e1 spe_100 finite_prime_condition_of_max_valuation_diff
  linarith

theorem integrable_on_pos_mul {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).mpr (by rwa [mul_zero])

theorem integrable_on_positive_ray_2 : IntegrableOn (exists_monic_annihilator_of_commute F G) (Ioi 0) := by
  refine ((integrable_on_pos_mul F.integrable_point_shift_base one_half_pos).add
    (integrable_on_pos_mul G.integrable_base_shift_point one_half_pos)).mono'
      (continuous_pair_profile F G).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_of_nonneg (annihilator_bound_nonneg F G r)]
  have h := annihilator_triangle_bound F o G (1 / 2 * r) (1 / 2 * r)
  rw [← add_mul, add_halves, one_mul] at h
  exact h

theorem chain_error_tendsto_zero : Tendsto (exists_monic_annihilator_of_commute F G) atTop (𝓝 0) :=
  integrable_antitone_tendsto_zero (antitone_pair_profile F G) (annihilator_bound_nonneg F G) (integrable_on_positive_ray_2 F G)

theorem density_difference_limit_at_bot :
    Tendsto (fun r => exists_monic_annihilator_of_commute F G r + r * rank L) atBot (𝓝 (F.compact_chart_density_gluing - G.compact_chart_density_gluing)) := by
  have h := ((chain_error_tendsto_zero G F).comp tendsto_neg_atBot_atTop).add_const (F.compact_chart_density_gluing - G.compact_chart_density_gluing)
  rw [zero_add] at h
  refine h.congr fun r => ?_
  have := filtration_comparison_neg F G (-r)
  simp only [neg_neg, Function.comp_apply] at this ⊢
  linarith

theorem chain_distance_nonneg : 0 ≤ chain_distance F G := Real.sqrt_nonneg _

theorem chain_distance_sq_eq_integral : chain_distance F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (exists_monic_annihilator_of_commute F G r + exists_monic_annihilator_of_commute G F r) :=
  Real.sq_sqrt (mul_nonneg two_pos.le (setIntegral_nonneg measurableSet_Ioi fun r _ =>
    add_nonneg (annihilator_bound_nonneg F G r) (annihilator_bound_nonneg G F r)))

theorem chain_distance_weighted_square_le {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    chain_distance F H ^ 2 ≤ chain_distance F G ^ 2 / t + chain_distance G H ^ 2 / t' := by
  have iA := integrable_on_pos_mul ((integrable_on_positive_ray_2 F G).add (integrable_on_positive_ray_2 G F)) ht
  have mem_period_index_set :=
    integrable_on_pos_mul ((integrable_on_positive_ray_2 G H).add (integrable_on_positive_ray_2 H G)) ht'
  have isa_101 := integral_comp_mul_left_Ioi (fun r => exists_monic_annihilator_of_commute F G r + exists_monic_annihilator_of_commute G F r) 0 ht
  have coordinate_transform := integral_comp_mul_left_Ioi (fun r => exists_monic_annihilator_of_commute G H r + exists_monic_annihilator_of_commute H G r) 0 ht'
  simp only [mul_zero, smul_eq_mul, Pi.add_apply] at isa_101 coordinate_transform iA mem_period_index_set
  have key : ∫ r in Ioi (0:ℝ), (exists_monic_annihilator_of_commute F H r + exists_monic_annihilator_of_commute H F r) ≤
      ∫ r in Ioi (0:ℝ), ((exists_monic_annihilator_of_commute F G (t * r) + exists_monic_annihilator_of_commute G F (t * r))
        + (exists_monic_annihilator_of_commute G H (t' * r) + exists_monic_annihilator_of_commute H G (t' * r))) := by
    refine setIntegral_mono ((integrable_on_positive_ray_2 F H).add (integrable_on_positive_ray_2 H F))
      (iA.add mem_period_index_set) fun r => ?_
    have h1 := annihilator_triangle_bound F G H (t * r) (t' * r)
    have h2 := annihilator_triangle_bound H G F (t' * r) (t * r)
    rw [← add_mul, sum, one_mul] at h1
    rw [← add_mul, add_comm t', sum, one_mul] at h2
    linarith
  rw [integral_add iA mem_period_index_set, isa_101, coordinate_transform] at key
  simp only [chain_distance_sq_eq_integral, div_eq_mul_inv]
  linarith

theorem chain_distance_triangle_of_pos (h₁ : 0 < chain_distance F G) (h₂ : 0 < chain_distance G H) :
    chain_distance F H ≤ chain_distance F G + chain_distance G H := by
  have hab := add_pos h₁ h₂
  have h := chain_distance_weighted_square_le F G H (div_pos h₁ hab) (div_pos h₂ hab)
    (by rw [← add_div, div_self hab.ne'])
  field_simp at h
  nlinarith [chain_distance_nonneg F H]

end ProjectiveKobayashiChain
end Ari_102
