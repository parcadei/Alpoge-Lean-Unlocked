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

theorem galois_parameter_step_bound (β γ : ℝ) : (one_le_valuation_of_integral_ratios F G β γ).pt = ShiftedValuedLattice.shift β F.pt ⊓ ShiftedValuedLattice.shift γ G.pt := rfl

theorem shifted_bound_eq_shift_difference (β γ : ℝ) : one_le_valuation_of_integral_ratios F G β γ = ((F.shift (β - γ)).log_quadratic_bound G).shift γ :=
  ProjectiveKobayashiChain.ext (by simp only [galois_parameter_step_bound, residue_weight_pair_of_open_set, chain_meet_point, OrderIso.map_inf, ← shift_add, add_sub_cancel])

theorem shifted_mean_square_bound (β γ : ℝ) : dist H (one_le_valuation_of_integral_ratios F G β γ) ^ 2 = dist H ((F.shift (β - γ)).log_quadratic_bound G) ^ 2 +
    2 * γ * (mat_100 F G (β - γ) - H.compact_chart_density_gluing) + γ ^ 2 * rank L := by
  rw [shifted_bound_eq_shift_difference, dist_comm, dist_shift_sq, dist_comm, mat_100]

theorem local_mean_square_estimate (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).log_quadratic_bound G) ^ 2 -
    2 * (1 - τ) * s * (mat_100 F G s - H.compact_chart_density_gluing) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, shifted_mean_square_bound, show τ * s - -(1 - τ) * s = s by ring]; ring

theorem signed_indicator_eq_and_abs (s : ℝ) : mat_100 F G s = G.compact_chart_density_gluing - exists_monic_annihilator_of_commute G F s := by
  simp only [mat_100, compact_chart_density_gluing, exists_monic_annihilator_of_commute, rel, chain_meet_point, residue_weight_pair_of_open_set, inf_comm G.pt, sub_sub_cancel]

theorem log_quadratic_bound_shift (r : ℝ) : (F.shift (-r)).log_quadratic_bound G = ((G.shift r).log_quadratic_bound F).shift (-r) :=
  ProjectiveKobayashiChain.ext (by simp only [residue_weight_pair_of_open_set, chain_meet_point, OrderIso.map_inf, shift_neg_shift_1, inf_comm])

theorem mean_square_neg (r : ℝ) : mat_100 F G (-r) = mat_100 G F r - r * rank L := by
  rw [mat_100, log_quadratic_bound_shift, density_shift, mat_100]; ring

theorem mean_square_monotone : Monotone (mat_100 F G) := fun _ _ h => val_mono (inf_le_inf_right _ (F.monotone_shift_1 h))

theorem continuous_local_mean : Continuous (mat_100 F G) := continuous_chart_density.comp (continuous_log_bound_shift F G)

theorem continuous_wedge_derivative (τ : ℝ) : Continuous (wedge_derivative_formula F G H τ) := by
  have h₁ := continuous_log_bound_shift F G
  have h₂ := continuous_local_mean F G
  have h₃ : Continuous fun s => ∫ r in (0:ℝ)..s, mat_100 F G r :=
    continuous_iff_continuousAt.2 fun s => (h₂.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  unfold wedge_derivative_formula
  fun_prop

theorem continuous_dist_term_sq (τ : ℝ) : Continuous fun s => dist H (term F G τ s) ^ 2 := by
  have h₁ := continuous_log_bound_shift F G
  have h₂ := continuous_local_mean F G
  simp only [local_mean_square_estimate]
  fun_prop

variable {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)

theorem term_le_concatenate_intervals (τ a δ : ℝ) {j k : ℕ} (h : j ≤ k) : (term F G τ (a + j * δ)).pt ≤ (concatenate_intervals F G τ a δ k).pt := by
  induction k, h using Nat.le_induction with
  | base =>
    rcases j with _ | j
    · simp [concatenate_intervals]
    · rw [Nat.cast_succ]; exact le_sup_right
  | succ k _ ih => exact ih.trans le_sup_left

theorem concatenated_point_upper_bound {τ a δ : ℝ} {k : ℕ} {x : L} (h : ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x) :
    (concatenate_intervals F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [concatenate_intervals] using h 0 le_rfl
  | succ k ih => exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by simpa using h (k + 1) le_rfl)

include hτ

theorem shifted_term_grid_identity (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (concatenate_intervals F G τ a δ k).log_quadratic_bound (term F G τ (a + (k + 1) * δ)) =
      one_le_valuation_of_integral_ratios F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have upper : (concatenate_intervals F G τ a δ k).pt ≤ ShiftedValuedLattice.shift (τ * (a + k * δ)) F.pt := concatenated_point_upper_bound F G fun j hj =>
    inf_le_left.trans (F.monotone_shift_1 (by have := hτ.1; gcongr))
  refine ProjectiveKobayashiChain.ext (le_antisymm (inf_le_inf upper inf_le_right)
    (le_inf (le_trans ?_ (term_le_concatenate_intervals F G τ a δ le_rfl)) ?_))
  · exact inf_le_inf_left _ (G.monotone_shift_1 (by nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) hδ]))
  · exact inf_le_inf_right _ (F.monotone_shift_1 (by nlinarith [mul_nonneg hτ.1 hδ]))

theorem witt_level_representation_bound (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (one_le_valuation_of_integral_ratios F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤ wedge_derivative_formula F G H τ s - wedge_derivative_formula F G H τ (s - τ * δ) := by
  have t₀ : 0 ≤ τ * δ := mul_nonneg hτ.1 hδ
  have int := fun a b => (mean_square_monotone F G).intervalIntegrable (μ := volume) (a := a) (b := b)
  have low : ∫ _ in (s - τ * δ)..s, mat_100 F G (s - τ * δ) ≤ ∫ r in (s - τ * δ)..s, mat_100 F G r :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (int ..) fun r hr => mean_square_monotone F G hr.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul,
    ← intervalIntegral.integral_interval_sub_left (int 0 s) (int 0 _)] at low
  rw [local_mean_square_estimate, shifted_mean_square_bound, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, wedge_derivative_formula, wedge_derivative_formula]
  nlinarith [mul_le_mul_of_nonneg_left low (sub_nonneg.2 hτ.2)]

theorem wedge_derivative_difference_estimate (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dist H (concatenate_intervals F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k, (wedge_derivative_formula F G H τ (a + (j + 1) * δ) - wedge_derivative_formula F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [concatenate_intervals]
  | succ k ih =>
    have sub := dist_sq_lattice_inequality H (concatenate_intervals F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have step := witt_level_representation_bound F G H hτ (a + (k + 1) * δ) hδ
    rw [show a + (k + 1) * δ - δ = a + k * δ by ring] at step
    rw [shifted_term_grid_identity F G hτ a hδ] at sub
    rw [Finset.sum_range_succ, concatenate_intervals]
    linarith

theorem rel_term_le_abs_sub_mul_rank (s t : ℝ) : rel (term F G τ s).pt (term F G τ t).pt ≤ |s - t| * rank L := by
  have h₁ := (rel_monotone_left (inf_le_left : (term F G τ s).pt ≤ _) _).trans (rel_shift_le F (τ * s) (τ * t))
  have h₂ := (rel_monotone_left (inf_le_right : (term F G τ s).pt ≤ _) _).trans
    (rel_shift_le G (-(1 - τ) * s) (-(1 - τ) * t))
  rw [← mul_sub, abs_mul, abs_of_nonneg hτ.1] at h₁
  rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 hτ.2)] at h₂
  exact (rel_inf_le_add_1 ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

omit hτ

theorem dist_term_neg_sq (τ c : ℝ) : dist H (term F G τ (-c)) ^ 2 + τ * (wedge_derivative_formula F G H τ c - wedge_derivative_formula F G H τ (-c)) =
    (1 - τ) * dist H ((G.shift c).log_quadratic_bound F) ^ 2 + τ * dist H ((F.shift c).log_quadratic_bound G) ^ 2 - τ * (1 - τ) *
      (2 * (((∫ r in (0:ℝ)..c, exists_monic_annihilator_of_commute F G r) - c * exists_monic_annihilator_of_commute F G c) + ((∫ r in (0:ℝ)..c, exists_monic_annihilator_of_commute G F r) - c * exists_monic_annihilator_of_commute G F c))) := by
  have right : ∀ F G : ProjectiveKobayashiChain L, ∫ r in (0:ℝ)..c, mat_100 F G r = c * G.compact_chart_density_gluing - ∫ r in (0:ℝ)..c, exists_monic_annihilator_of_commute G F r := fun F G => by
    simp only [signed_indicator_eq_and_abs]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (comparison_antitone G F).intervalIntegrable]
    simp
  have left : ∫ r in (0:ℝ)..(-c), mat_100 F G r = c ^ 2 / 2 * rank L - ∫ r in (0:ℝ)..c, mat_100 G F r := by
    have flip := intervalIntegral.integral_comp_neg (a := 0) (b := c) (mat_100 F G)
    simp only [mean_square_neg] at flip
    rw [intervalIntegral.integral_sub (mean_square_monotone G F).intervalIntegrable
      ((continuous_mul_const (rank L)).intervalIntegrable ..), intervalIntegral.integral_mul_const,
      integral_id, neg_zero, intervalIntegral.integral_symm 0 (-c)] at flip
    linarith
  have nonproportional_of_distinct_unit_residues : dist H ((F.shift (-c)).log_quadratic_bound G) ^ 2 =
      dist H ((G.shift c).log_quadratic_bound F) ^ 2 - 2 * c * (mat_100 G F c - H.compact_chart_density_gluing) + c ^ 2 * rank L := by
    rw [log_quadratic_bound_shift, dist_comm, dist_shift_sq, dist_comm, mat_100]; ring
  rw [local_mean_square_estimate, wedge_derivative_formula, wedge_derivative_formula, nonproportional_of_distinct_unit_residues, left, right, right, mean_square_neg, signed_indicator_eq_and_abs, signed_indicator_eq_and_abs]
  ring

theorem limit_comparison_of_tendsto (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (wedge_derivative_formula F G H τ c - wedge_derivative_formula F G H τ (-c))) atTop
      (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  have tail := fun F G : ProjectiveKobayashiChain L => tendsto_integral_sub_endpoint (comparison_antitone F G) (filtration_comparison_nonneg F G) (integrable_on_positive_ray F G)
  have mab_100 := fun F G : ProjectiveKobayashiChain L => (tendsto_const_nhds (x := H).dist (tendsto_shifted_bound_at_top F G)).pow 2
  simp only [dist_term_neg_sq]
  rw [frame_dist_sq_eq_integral F G, integral_add (integrable_on_positive_ray F G) (integrable_on_positive_ray G F)]
  exact (((mab_100 G F).const_mul _).add ((mab_100 F G).const_mul _)).sub
    ((((tail F G).add (tail G F)).const_mul 2).const_mul _)

end Ari_102.ContinuousIntegration_2
