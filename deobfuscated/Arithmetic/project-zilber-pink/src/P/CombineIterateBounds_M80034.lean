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

theorem scale_radius_mono_1 (hδ : 0 < δ) : Monotone (relation_term_weight δ θ R) := fun a b h =>
  Int.cast_le.2 (Int.floor_mono (max_le_max le_rfl (min_le_min le_rfl (by gcongr))))

theorem abs_clipped_weight_le (a : ℝ) : |relation_term_weight δ θ R a| ≤ R := by
  rw [relation_term_weight, abs_le]
  exact ⟨by exact_mod_cast Int.le_floor.2 (by push_cast; exact le_max_left _ _),
    (Int.floor_le _).trans (max_le (by simp) (min_le_left _ _))⟩

private theorem combine_iterate_bounds (a : ℝ) : (R : ℝ) ≤ R * (1 + |a|) :=
  le_mul_of_one_le_right R.cast_nonneg (by linarith [abs_nonneg a])

theorem backward_orbit_of_relation_weight (hδ : 0 < δ) : Mri_100.ThresholdIndexedPath (relation_term_weight δ θ R) :=
  ⟨scale_radius_mono_1 hδ, R, fun a => (abs_clipped_weight_le a).trans (combine_iterate_bounds a)⟩

theorem backward_orbit_of_reflected_weight (hδ : 0 < δ) : Mri_100.ThresholdIndexedPath fun a => -relation_term_weight δ θ R (-a) :=
  ⟨((scale_radius_mono_1 hδ).comp_antitone monotone_id.neg).neg, R,
    fun a => by rw [abs_neg]; exact (abs_clipped_weight_le _).trans (combine_iterate_bounds a)⟩

theorem filtration_comp_rescale {δ : ℝ≥0} (hδ : (0 : ℝ) < δ) (n : M.F) :
    Mri_100.comp (relation_term_weight δ θ R) (backward_orbit_of_relation_weight hδ) n = filtration_eq_self_of_bounded R ((δ⁻¹ • n).represents_ultralimit_scalar_action θ) := by
  refine Mri_100.ext (funext fun a => ?_)
  have key b : a ≤ relation_term_weight δ θ R b ↔ _ := Int.ceil_le.symm.trans (Int.cast_le.symm.trans (le_clipped_weight_iff hδ))
  simp [Mri_100.comp_step, filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step, Mri_100.shift_step,
    Mri_100.smul_step_bounds (inv_ne_zero (NNReal.coe_pos.1 hδ).ne'), div_inv_eq_mul]
  norm_cast
  split_ifs with h₁ h₂
  · exact top_le_iff.1 (n.top.symm.le.trans (iSup_le fun b =>
      le_biSup n.step ((key b).2 (.inl h₁))))
  · exact le_antisymm (iSup₂_le fun b hb => n.anti (((key b).1 hb).resolve_left h₁).2)
      (le_biSup n.step ((key ((⌈a⌉ - θ) * δ)).2 (.inr ⟨h₂, le_rfl⟩)))
  · exact iSup₂_eq_bot.2 fun b hb => (h₂ (((key b).1 hb).resolve_left h₁).1).elim

theorem composition_step_eq (hδ : 0 < δ) (n' : M.F) {m : ℤ} (low : -(R : ℤ) < m) (high : m ≤ R) :
    (Mri_100.comp _ (backward_orbit_of_reflected_weight (θ := θ) (R := R) hδ) n').step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  refine iSup_congr fun b => iSup_congr_Prop ?_ fun _ => rfl
  obtain ⟨k, hk⟩ : ∃ k : ℤ, relation_term_weight δ θ R (-b) = k := ⟨_, rfl⟩
  have h := le_clipped_weight_iff (θ := θ) (R := R) hδ (m := m) (a := -b)
  rw [or_iff_right (by omega), and_iff_right high] at h
  simp only [Set.mem_ofPred_eq, gt_iff_lt]
  rw [neg_lt, ← not_le, ← h, not_le, hk]
  norm_cast
  omega

end weighted_atlas_transform.FiniteMatrixSums_1
end Ari_102
