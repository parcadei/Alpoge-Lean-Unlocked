module
public import P.ExistsIterateCloseToConstant_M26719
import all P.ExistsIterateCloseToConstant_M26719
import P.LiftedFiltrationMono_M80197
import P.BilinearFormConvexLifts_M49388

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.ScaledFiltrationCompatibility
open MetricCone Had_100 PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p}

open weighted_witt_coordinate_set_inclusion in
theorem exists_prime_rich_interval [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l)
    (T : FiltrationBreakpoints D η l) (n : ℕ) :
    ∃ T' : SubobjectIntervalQuotient D n η l, ∀ j, T'.G j = (T.G j).up n := by
  have hG := T.good
  choose O hG' hq galois_valuation_estimate using fun j => id (T.step j)
  have exists_uniform_power_eq := fun {j} (hj : j ≤ n) => (hG j).lifted_filtration_properties h hj
  refine ⟨⟨fun j => (T.G j).up n, fun j => (reduction_compatible_succ (T.G j)).up n, fun j => (T.q j).up n,
    fun _ => congrFun T.zero _, fun _ hj => (exists_uniform_power_eq hj).1, fun _ hj _ _ => lift_eq_of_congruent hj _,
    fun _ hj => (exists_uniform_power_eq hj).2.2.2.1, fun _ _ => T.lifted_filtration_mono h, fun _ hj => (exists_uniform_power_eq hj).2.2.1,
    fun j hj _ hE => ⟨(exists_uniform_power_eq hj).2.2.2.2.1 _ hE, (hG j).norm_sq_eq_step_sum h (uniform_reduce_prime_power hj hE)⟩,
    fun _ hj => (exists_uniform_power_eq hj).2.2.2.2.2, fun j hj _ _ hL => by
      simpa only [one_smul] using exponential_coordinate_bound h (hG j) hj (hG' j) hL,
    fun j hj => equivariant_filtration_assignment_up hj ((hG j).filtration_assignment_equivariant h),
    fun j hj => lift_le_valuation_condition hj ((hG j).filtration_assignment_equivariant h).eqv ((hG j).measure_le_matrix_condition h),
    fun j hj _ hE => ((hG j).reduction_log_scale_identity h (uniform_reduce_prime_power hj hE)).2, fun _ hj _ _ => lift_eq_of_congruent hj _,
    fun j hj => lifted_filtration_mono hj ((hG j).le_refl_2 h), fun j hj _ _ hL => by
      rw [← local_section_transport j.le_succ hj (T.G j)]; exact lift_add_prime_mul hj (fun _ _ => (hG j).add_prime_mul_boxplus_up h) hL,
    fun j hj => lifted_filtration_mono hj ((hG' j).mono h (hG j) ((O j).unit_lift h (hG j)) le_rfl fun μ _ => by
      by_cases hμ : μ ∈ exists_group_factorization η l <;> simp [window_indicator, hμ]),
    fun j hj => equivariant_filtration_assignment_up hj (hq j).equivariant_filtration_assignment_of_approx, fun _ hj _ _ => lift_eq_of_congruent hj _,
    fun j hj β _ => lift_unit_invariant hj (fun β _ => (hq j).exists_adjoin_coeffs_of_valuation_cover h (hG j) β) β,
    fun j hj => lifted_filtration_mono hj ((hq j).mono h (hG j) (hq j) le_rfl fun _ _ => le_rfl),
    fun j hj => up_le_scaled_valuation hj (hq j).equivariant_filtration_assignment_of_approx.eqv (hq j).le,
    fun j hj _ hE => uniformization_norm_le h (hG j) (hq j) hj.le (uniform_reduce_prime_power hj hE),
    fun j hj _ _ => exponential_coordinate_bound h (hG j) hj (hq j),
    fun j hj _ => equivariant_intermediate_filtration h (hG j) hj (hG' j),
    fun j hj _ hα _ hα' _ => bilinear_form_iterates h (hG j) hj (hG' j) hα hα',
    fun j hj _ hα _ _ => sum_eq_of_add_prime_smul h (hG j) hj (hG' j) hα,
    fun j hj _ hα _ _ => integrable_character_sum h (hG j) hj (hG' j) (hq j) hα,
    fun j hj _ hx _ _ => lift_comparison h (hG j) hj (hG' j) (hq j) hx,
    fun j hj ρ hρ => equivariant_assignment_of_dist_bound h (hG j) hj (hq j) hρ (galois_valuation_estimate j ρ hρ),
    fun j hj _ _ h_loc_1054 _ _ => filtration_map_perturbation h (hG j) hj h_loc_1054,
    fun j hj _ hα C _ _ s => estimate_of_card_lower_bound h (hG j) hj (hG' j) hα C s,
    fun j hj C _ _ s => projective_set_estimate h (hG j) hj (hq j) C s⟩, fun _ => rfl⟩

end Ari_102.Pri_101.ScaledFiltrationCompatibility
