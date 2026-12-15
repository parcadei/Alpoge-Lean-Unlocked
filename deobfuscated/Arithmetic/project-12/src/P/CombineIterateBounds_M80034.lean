module

public import P.ExistsBoundedLocalIdealExpansion_M19127

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone
namespace weighted_atlas_transform.FiniteMatrixSums_1
variable {K : Type} [Field K] {M : Fin_101.{0} K}

def relation_term_weight (δ θ : ℝ) (R : ℕ) (a : ℝ) : ℝ := (⌊max (-R : ℝ) (min R (a / δ + θ))⌋ : ℤ)

variable {δ θ : ℝ} {R : ℕ}

theorem le_clipped_weight_iff (hδ : 0 < δ) {m : ℤ} {a : ℝ} : m ≤ relation_term_weight δ θ R a ↔ m ≤ -(R : ℤ) ∨ (m ≤ R ∧ (m - θ) * δ ≤ a) := by
  rw [relation_term_weight, Int.cast_le, Int.le_floor, le_max_iff, le_min_iff, ← sub_le_iff_le_add, le_div_iff₀ hδ]
  norm_cast

theorem scale_radius_mono_1 (hδ : 0 < δ) : Monotone (relation_term_weight δ θ R) := fun a b h => by
  unfold relation_term_weight
  gcongr

theorem abs_clipped_weight_le (a : ℝ) : |relation_term_weight δ θ R a| ≤ R := by
  have hR : (-R : ℝ) ≤ R := neg_le_self R.cast_nonneg
  refine abs_le.2 ⟨?_, (Int.floor_le _).trans (max_le hR (min_le_left _ _))⟩
  have : -(R : ℤ) ≤ ⌊max (-R : ℝ) (min R (a / δ + θ))⌋ := Int.le_floor.2 (by push_cast; exact le_max_left _ _)
  rw [relation_term_weight]
  exact_mod_cast this

theorem backward_orbit_of_relation_weight (hδ : 0 < δ) : Mri_100.ThresholdIndexedPath (relation_term_weight δ θ R) :=
  ⟨scale_radius_mono_1 hδ, R, fun a => (abs_clipped_weight_le a).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem backward_orbit_of_reflected_weight (hδ : 0 < δ) : Mri_100.ThresholdIndexedPath fun a => -relation_term_weight δ θ R (-a) :=
  ⟨fun _ _ h => neg_le_neg (scale_radius_mono_1 hδ (neg_le_neg h)), R, fun a => by
    rw [abs_neg]
    exact (abs_clipped_weight_le _).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem filtration_comp_rescale {δ : ℝ≥0} (hδ : (0 : ℝ) < δ) (n : M.F) :
    Mri_100.comp (relation_term_weight δ θ R) (backward_orbit_of_relation_weight hδ) n = filtration_eq_self_of_bounded R ((δ⁻¹ • n).represents_ultralimit_scalar_action θ) := by
  ext1
  funext a
  have ceil : ∀ b, a ≤ relation_term_weight δ θ R b ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ relation_term_weight δ θ R b := fun b => by
    rw [relation_term_weight, Int.cast_le, Int.ceil_le]
  have ne : δ⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_pos.1 hδ).ne'
  simp only [Mri_100.comp_step, filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step, Mri_100.shift_step, Mri_100.smul_step_bounds ne, sub_zero,
    div_one, one_mul, zero_add, Set.mem_ofPred_eq, ceil, le_clipped_weight_iff hδ, NNReal.coe_natCast, NNReal.coe_inv,
    div_inv_eq_mul]
  norm_cast
  split_ifs with low high
  · simp only [low, true_or, iSup_pos, n.top]
  · simp only [low, high, false_or, true_and]
    exact le_antisymm (iSup₂_le fun _ hb => n.anti hb) (le_iSup₂_of_le _ le_rfl le_rfl)
  · simp only [low, high, false_and, or_false, iSup_false, iSup_bot]

theorem composition_step_eq (hδ : 0 < δ) (n' : M.F) {m : ℤ} (low : -(R : ℤ) < m) (high : m ≤ R) :
    (Mri_100.comp _ (backward_orbit_of_reflected_weight (θ := θ) (R := R) hδ) n').step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have cut : ∀ b : ℝ, 1 - (m : ℝ) ≤ -relation_term_weight δ θ R (-b) ↔ b > -((m - θ) * δ) := fun b => by
    have lt : 1 - (m : ℝ) ≤ -relation_term_weight δ θ R (-b) ↔ ¬ m ≤ relation_term_weight δ θ R (-b) := by
      rw [relation_term_weight]
      norm_cast
      omega
    rw [lt, le_clipped_weight_iff hδ, or_iff_right low.not_ge, and_iff_right high, not_le, gt_iff_lt, neg_lt]
  simp only [Mri_100.comp_step, Set.mem_ofPred_eq, cut]

end weighted_atlas_transform.FiniteMatrixSums_1
end Ari_102
