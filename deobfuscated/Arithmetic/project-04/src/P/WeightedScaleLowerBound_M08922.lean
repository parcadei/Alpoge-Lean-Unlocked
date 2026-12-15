module
public import P.RelativeDegreeBound_M24373

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ArchimedeanEmbeddings

open Real

namespace relative_norm_condition_1

theorem weighted_scale_lower_bound (d p : ℕ) {h : ℝ} (hh : 0 ≤ h) : (10 : ℝ) ^ 8 ≤ eval_weighted_homogeneous_scale d h p := by
  unfold eval_weighted_homogeneous_scale
  have hp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  have : 0 ≤ (10 : ℝ) ^ 4 * d * (h + Real.log p + 1) := by positivity
  linarith

end relative_norm_condition_1

theorem relative_norm_estimate : relative_norm_condition_1 := by
  intro p d h _ hh hlt
  have h_loc_9582 := relative_norm_condition_1.weighted_scale_lower_bound d p (h := h) hh
  have h2 : (2 : ℝ) ≤ eval_weighted_homogeneous_scale d h p := le_trans (by norm_num) h_loc_9582
  have ten_101 : eval_weighted_homogeneous_scale d h p ≤ eval_weighted_homogeneous_scale d h p ^ 30 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hp : (2 : ℝ) < p := by linarith
  refine ⟨?_, h2⟩
  have : 2 < p := by exact_mod_cast hp
  omega

end Corollaries_1.zilber_pink_conjecture_1.ArchimedeanEmbeddings
