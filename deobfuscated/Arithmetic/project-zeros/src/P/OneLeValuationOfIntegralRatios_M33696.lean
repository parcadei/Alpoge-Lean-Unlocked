module

public import P.LogQuadraticBound_M62385
import P.SingularChartDiscriminantCriterion_M61121

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace Ari_102.ContinuousIntegration_2
open ProjectiveKobayashiChain ShiftedValuedLattice Con_101
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L] (F G H : ProjectiveKobayashiChain L)

def one_le_valuation_of_integral_ratios (β γ : ℝ) : ProjectiveKobayashiChain L := (F.shift β).log_quadratic_bound (G.shift γ)
def term (τ s : ℝ) : ProjectiveKobayashiChain L := one_le_valuation_of_integral_ratios F G (τ * s) (-(1 - τ) * s)
def concatenate_intervals (τ a δ : ℝ) : ℕ → ProjectiveKobayashiChain L
  | 0 => term F G τ a
  | k + 1 => (concatenate_intervals τ a δ k).ana_100 (term F G τ (a + (k + 1) * δ))
def mat_100 (s : ℝ) : ℝ := ((F.shift s).log_quadratic_bound G).compact_chart_density_gluing
def wedge_derivative_formula (τ s : ℝ) : ℝ :=
  dist H ((F.shift s).log_quadratic_bound G) ^ 2 - 2 * (1 - τ) * (s * mat_100 F G s - ∫ r in (0:ℝ)..s, mat_100 F G r)

theorem galois_parameter_step_bound (β γ : ℝ) :
    (one_le_valuation_of_integral_ratios F G β γ).pt = ShiftedValuedLattice.shift β F.pt ⊓ ShiftedValuedLattice.shift γ G.pt := rfl

theorem shifted_bound_eq_shift_difference (β γ : ℝ) : one_le_valuation_of_integral_ratios F G β γ = ((F.shift (β - γ)).log_quadratic_bound G).shift γ := by
  ext1
  rw [galois_parameter_step_bound, residue_weight_pair_of_open_set, chain_meet_point, residue_weight_pair_of_open_set, OrderIso.map_inf, ← ShiftedValuedLattice.shift_add, add_sub_cancel]

theorem shifted_mean_square_bound (β γ : ℝ) : dist H (one_le_valuation_of_integral_ratios F G β γ) ^ 2 = dist H ((F.shift (β - γ)).log_quadratic_bound G) ^ 2 +
    2 * γ * (mat_100 F G (β - γ) - H.compact_chart_density_gluing) + γ ^ 2 * rank L := by
  rw [shifted_bound_eq_shift_difference, dist_comm, ProjectiveKobayashiChain.dist_shift_sq, dist_comm]
  rfl

theorem local_mean_square_estimate (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).log_quadratic_bound G) ^ 2 -
    2 * (1 - τ) * s * (mat_100 F G s - H.compact_chart_density_gluing) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, shifted_mean_square_bound, show τ * s - -(1 - τ) * s = s by ring]
  ring

theorem signed_indicator_eq_and_abs (s : ℝ) : mat_100 F G s = G.compact_chart_density_gluing - exists_monic_annihilator_of_commute G F s := by
  unfold mat_100 ProjectiveKobayashiChain.compact_chart_density_gluing ProjectiveKobayashiChain.exists_monic_annihilator_of_commute Con_101.rel
  rw [chain_meet_point, residue_weight_pair_of_open_set, inf_comm]
  ring

theorem log_quadratic_bound_shift (r : ℝ) : (F.shift (-r)).log_quadratic_bound G = ((G.shift r).log_quadratic_bound F).shift (-r) := by
  ext1
  simp only [chain_meet_point, residue_weight_pair_of_open_set, OrderIso.map_inf, ShiftedValuedLattice.shift_neg_shift_1, inf_comm]

theorem mean_square_neg (r : ℝ) : mat_100 F G (-r) = mat_100 G F r - r * rank L := by
  unfold mat_100
  rw [log_quadratic_bound_shift, ProjectiveKobayashiChain.density_shift]
  ring

theorem mean_square_monotone : Monotone (mat_100 F G) := fun _ _ h =>
  Con_101.val_mono (inf_le_inf_right _ (ProjectiveKobayashiChain.monotone_shift_1 F h))

theorem continuous_local_mean : Continuous (mat_100 F G) :=
  ProjectiveKobayashiChain.continuous_chart_density.comp (ProjectiveKobayashiChain.continuous_log_bound_shift F G)

private theorem continuous_dist_shift_pairing : Continuous fun s => dist H ((F.shift s).log_quadratic_bound G) :=
  continuous_const.dist (ProjectiveKobayashiChain.continuous_log_bound_shift F G)

theorem continuous_wedge_derivative (τ : ℝ) : Continuous (wedge_derivative_formula F G H τ) := by
  have := intervalIntegral.continuous_primitive
    ((continuous_local_mean F G).intervalIntegrable (μ := volume)) 0
  have := continuous_dist_shift_pairing F G H
  have := continuous_local_mean F G
  unfold wedge_derivative_formula
  fun_prop

theorem continuous_dist_term_sq (τ : ℝ) : Continuous fun s => dist H (term F G τ s) ^ 2 := by
  simp_rw [local_mean_square_estimate]
  have := continuous_dist_shift_pairing F G H
  have := continuous_local_mean F G
  fun_prop

variable {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)

theorem term_le_concatenate_intervals (τ a δ : ℝ) {j k : ℕ} (h : j ≤ k) :
    (term F G τ (a + j * δ)).pt ≤ (concatenate_intervals F G τ a δ k).pt := by
  induction k with
  | zero => simp [Nat.le_zero.mp h, concatenate_intervals]
  | succ k ih =>
    rcases Nat.le_succ_iff.mp h with h | rfl
    · exact (ih h).trans le_sup_left
    · simp [concatenate_intervals]

theorem concatenated_point_upper_bound {τ a δ : ℝ} {k : ℕ} {x : L} (h : ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x) :
    (concatenate_intervals F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [concatenate_intervals] using h 0 le_rfl
  | succ k ih =>
    exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by exact_mod_cast h (k + 1) le_rfl)

include hτ

theorem shifted_term_grid_identity (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (concatenate_intervals F G τ a δ k).log_quadratic_bound (term F G τ (a + (k + 1) * δ)) =
      one_le_valuation_of_integral_ratios F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have h0 := hτ.1
  have h1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  ext1
  refine le_antisymm (le_inf (inf_le_left.trans (concatenated_point_upper_bound F G fun j hj =>
    inf_le_left.trans (ProjectiveKobayashiChain.monotone_shift_1 F (by gcongr))))
      (inf_le_right.trans inf_le_right)) (le_inf ?_ ?_)
  · exact (inf_le_inf_left _ (ProjectiveKobayashiChain.monotone_shift_1 G (by nlinarith [mul_nonneg h1 hδ]))).trans
      (term_le_concatenate_intervals F G τ a δ le_rfl)
  · exact inf_le_inf_right _ (ProjectiveKobayashiChain.monotone_shift_1 F (by nlinarith [mul_nonneg h0 hδ]))

theorem witt_level_representation_bound (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (one_le_valuation_of_integral_ratios F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤
      wedge_derivative_formula F G H τ s - wedge_derivative_formula F G H τ (s - τ * δ) := by
  have hss : s - τ * δ ≤ s := by nlinarith [mul_nonneg hτ.1 hδ]
  have hc := continuous_local_mean F G
  have hint : (s - (s - τ * δ)) * mat_100 F G (s - τ * δ) ≤
      (∫ r in (0:ℝ)..s, mat_100 F G r) - ∫ r in (0:ℝ)..(s - τ * δ), mat_100 F G r := by
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    simpa using intervalIntegral.integral_mono_on (μ := volume)
      (f := fun _ => mat_100 F G (s - τ * δ)) hss
      intervalIntegrable_const (hc.intervalIntegrable _ _) (fun r hr => mean_square_monotone F G hr.1)
  rw [shifted_mean_square_bound, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, local_mean_square_estimate]
  unfold wedge_derivative_formula
  nlinarith [mul_le_mul_of_nonneg_left hint (sub_nonneg.mpr hτ.2)]

theorem wedge_derivative_difference_estimate (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dist H (concatenate_intervals F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k,
        (wedge_derivative_formula F G H τ (a + (j + 1) * δ) - wedge_derivative_formula F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [concatenate_intervals]
  | succ k ih =>
    have h := ProjectiveKobayashiChain.dist_sq_lattice_inequality H (concatenate_intervals F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have := witt_level_representation_bound F G H hτ (a + (k + 1) * δ) hδ
    rw [shifted_term_grid_identity F G hτ a hδ k] at h
    rw [show a + ((k:ℝ) + 1) * δ - δ = a + k * δ by ring] at this
    rw [Finset.sum_range_succ, concatenate_intervals]
    linarith

theorem rel_term_le_abs_sub_mul_rank (s t : ℝ) : rel (term F G τ s).pt (term F G τ t).pt ≤ |s - t| * rank L := by
  simp only [term, galois_parameter_step_bound]
  refine (rel_inf_le_add_1 _ _ _).trans ((add_le_add
    ((rel_monotone_left inf_le_left _).trans (ProjectiveKobayashiChain.rel_shift_le F _ _))
    ((rel_monotone_left inf_le_right _).trans (ProjectiveKobayashiChain.rel_shift_le G _ _))).trans ?_)
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_neg, abs_of_nonneg hτ.1,
    abs_of_nonneg (sub_nonneg.mpr hτ.2)]
  linarith

omit hτ

theorem dist_term_neg_sq (τ c : ℝ) :
    dist H (term F G τ (-c)) ^ 2 + τ * (wedge_derivative_formula F G H τ c - wedge_derivative_formula F G H τ (-c)) =
    (1 - τ) * dist H ((G.shift c).log_quadratic_bound F) ^ 2 + τ * dist H ((F.shift c).log_quadratic_bound G) ^ 2 -
      τ * (1 - τ) * (2 * (((∫ r in (0:ℝ)..c, exists_monic_annihilator_of_commute F G r) - c * exists_monic_annihilator_of_commute F G c) +
        ((∫ r in (0:ℝ)..c, exists_monic_annihilator_of_commute G F r) - c * exists_monic_annihilator_of_commute G F c))) := by
  have e : ∀ (X Y : ProjectiveKobayashiChain L) r, exists_monic_annihilator_of_commute Y X r = Y.compact_chart_density_gluing - mat_100 X Y r := fun X Y r => by
    rw [signed_indicator_eq_and_abs]; ring
  have h_loc_17204 : ∀ X Y : ProjectiveKobayashiChain L,
      ∫ r in (0:ℝ)..c, exists_monic_annihilator_of_commute Y X r = c * Y.compact_chart_density_gluing - ∫ r in (0:ℝ)..c, mat_100 X Y r := fun X Y => by
    simp_rw [e X Y]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_local_mean X Y).intervalIntegrable _ _)]
    simp
  have h_loc_25182 : ∫ r in (0:ℝ)..(-c), mat_100 F G r =
      -(∫ r in (0:ℝ)..c, mat_100 G F r) + rank L * c ^ 2 / 2 := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := c) (fun r => mat_100 F G r)
    simp only [mean_square_neg, neg_zero] at h
    rw [intervalIntegral.integral_sub ((continuous_local_mean G F).intervalIntegrable _ _)
      ((continuous_mul_const _).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, integral_id,
      intervalIntegral.integral_symm (0:ℝ) (-c)] at h
    linarith
  have hX : dist H ((F.shift (-c)).log_quadratic_bound G) ^ 2 =
      dist H ((G.shift c).log_quadratic_bound F) ^ 2 - 2 * c * (mat_100 G F c - H.compact_chart_density_gluing) + c ^ 2 * rank L := by
    rw [log_quadratic_bound_shift, dist_comm, ProjectiveKobayashiChain.dist_shift_sq, dist_comm]
    unfold mat_100
    ring
  unfold wedge_derivative_formula
  rw [local_mean_square_estimate, hX, mean_square_neg, h_loc_25182, h_loc_17204 F G, h_loc_17204 G F, e G F c, e F G c]
  ring

theorem limit_comparison_of_tendsto (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (wedge_derivative_formula F G H τ c - wedge_derivative_formula F G H τ (-c)))
      atTop (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  simp_rw [dist_term_neg_sq]
  have d (X Y : ProjectiveKobayashiChain L) := ((tendsto_const_nhds (x := H)).dist (ProjectiveKobayashiChain.tendsto_shifted_bound_at_top X Y)).pow 2
  have i (X Y : ProjectiveKobayashiChain L) := tendsto_integral_sub_endpoint (ProjectiveKobayashiChain.comparison_antitone X Y)
    (ProjectiveKobayashiChain.filtration_comparison_nonneg X Y) (ProjectiveKobayashiChain.integrable_on_positive_ray X Y)
  rw [ProjectiveKobayashiChain.frame_dist_sq_eq_integral F G, integral_add (ProjectiveKobayashiChain.integrable_on_positive_ray F G) (ProjectiveKobayashiChain.integrable_on_positive_ray G F)]
  exact ((tendsto_const_nhds.mul (d G F)).add (tendsto_const_nhds.mul (d F G))).sub
    (tendsto_const_nhds.mul (tendsto_const_nhds.mul ((i F G).add (i G F))))

end Ari_102.ContinuousIntegration_2
