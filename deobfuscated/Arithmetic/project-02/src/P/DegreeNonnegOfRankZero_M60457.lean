module

public import P.PrimeWeightBoundOfUniformEstimate_M95573
import P.PairingSingletonEqIntegral_M11882
import P.EventuallyOneLeScale_M11041
import P.ExistsWeightedLocalFamily_M07773

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

open MetricCone HeightConvergence
namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)
private theorem height_set_nonempty (x : S.X) : {r | ∃ y, S.SubmoduleLimitModel y x.1 ∧ r = S.ht y}.Nonempty :=
  ⟨_, _, S.rep_limit_model x, rfl⟩
private theorem height_set_nonneg (x : S.X) : ∀ r ∈ {r | ∃ y, S.SubmoduleLimitModel y x.1 ∧ r = S.ht y}, 0 ≤ r := by
  rintro _ ⟨y, h, rfl⟩
  exact (SmallRangeSequence.tendsto_height_and_nonneg h.1).2

theorem degree_le_height_of_limit_model {x : S.X} {y} (h : S.SubmoduleLimitModel y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, S.height_set_nonneg x⟩ ⟨y, h, rfl⟩
theorem exists_integral_quadratic_vector (x : S.X) : ∃ y, S.SubmoduleLimitModel y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, rep, le⟩ := exists_limit_model_of_approx (S.rep_limit_model x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y, rep, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (S.height_set_nonempty x) (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y, rep, (dist_self _).trans_lt hε, lt⟩
  exact ⟨y, rep, le.antisymm (S.degree_le_height_of_limit_model rep)⟩
theorem filtration_bound_of_weight {a : ℝ≥0} {x : S.X} (hx : x ∈ S.derivation_coordinate_valuation a) :
    ∃ y, S.SubmoduleLimitModel y x.1 ∧ S.ht y = S.D x ∧ ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, rep, least⟩ := S.exists_integral_quadratic_vector x
  obtain ⟨y', sum_coeff_smul_monomial_eq_aeval, le, scaled_pair_sum⟩ := exists_nearby_comparison rep (n := fun i => ⌈(a : ℝ) * S.lam i⌉₊)
    (RealScaleEstimates.ceil_add_is_big_o_tenth_power (fun i => by positivity) ((RealScaleEstimates.lambda_is_big_o_tenth S).const_mul_left a) 0)
    fun ε hε => ⟨a, x.1, hx, (dist_self _).trans_lt hε, .of_forall fun _ => le_rfl⟩
  exact ⟨y', sum_coeff_smul_monomial_eq_aeval, (le.trans_eq least).antisymm (S.degree_le_height_of_limit_model sum_coeff_smul_monomial_eq_aeval), scaled_pair_sum⟩
theorem degree_nonneg_of_rank_zero (x : S.X) : 0 ≤ S.D x := le_csInf (S.height_set_nonempty x) (S.height_set_nonneg x)
private theorem functional_smul_le (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, rep, least⟩ := S.exists_integral_quadratic_vector x
  obtain ⟨y', sum_coeff_smul_monomial_eq_aeval, le, -⟩ := rep.smul t
  exact (S.degree_le_height_of_limit_model (x := t • x) sum_coeff_smul_monomial_eq_aeval).trans (least ▸ le)
theorem density_shift_smul (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine (S.functional_smul_le t x).antisymm ?_
  obtain rfl | ht := eq_or_ne t 0
  · simpa only [NNReal.coe_zero, zero_mul] using S.degree_nonneg_of_rank_zero _
  · have back := S.functional_smul_le t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    exact (le_inv_mul_iff₀ (NNReal.coe_pos.2 ht.bot_lt)).1 back
private theorem functional_action_le (g : ProjectiveVarieties_1) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.exists_integral_quadratic_vector x
  exact (S.degree_le_height_of_limit_model (x := g • x) (rep.aeval_preserves_congruence g).1).trans_eq ((rep.aeval_preserves_congruence g).2.trans least)
theorem functional_smul (g : ProjectiveVarieties_1) (x : S.X) : S.D (g • x) = S.D x :=
  (S.functional_action_le g x).antisymm (by simpa only [inv_smul_smul] using S.functional_action_le g⁻¹ (g • x))
theorem filtration_functional_add (x z : S.X) : S.D (x ⊞ z) ≤ S.D x + S.D z := by
  obtain ⟨y, rep, least⟩ := S.exists_integral_quadratic_vector x
  obtain ⟨y', sum_coeff_smul_monomial_eq_aeval, h_arg_11174⟩ := S.exists_integral_quadratic_vector z
  exact (S.degree_le_height_of_limit_model (x := x ⊞ z) (rep.box sum_coeff_smul_monomial_eq_aeval).1).trans (least ▸ h_arg_11174 ▸ (rep.box sum_coeff_smul_monomial_eq_aeval).2)
theorem lower_semicontinuous_functional : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, rep, le⟩ := exists_limit_model_of_approx (S.rep_limit_model x) (c := c) fun ε hε => by
    obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y, rep, least⟩ := S.exists_integral_quadratic_vector z
    exact ⟨z.1, z.2, y, rep, close, (least.trans_le hz).trans_lt (lt_add_of_pos_right c hε)⟩
  exact (S.degree_le_height_of_limit_model rep).trans le
theorem distance_nonincreasing (a : ℝ≥0) (x : S.X) : S.D (S.prime_weight_bound_of_uniform_estimate a x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.exists_integral_quadratic_vector x
  obtain ⟨y', sum_coeff_smul_monomial_eq_aeval, le, -⟩ := rep.prime_weight_bound_of_uniform_estimate a
  exact (S.degree_le_height_of_limit_model (x := S.prime_weight_bound_of_uniform_estimate a x) sum_coeff_smul_monomial_eq_aeval).trans (le.trans_eq least)
theorem weight_transform_le (a : ℝ≥0) (x : S.X) : isi_100 (S.prime_weight_bound_of_uniform_estimate a x) ≤ isi_100 x := by
  have short := (lipschitz_weight_projection S a).dist_le_mul x.1 0
  rwa [weight_projection_fixed zero_section_action (.of_forall fun _ => RealScaleEstimates.eventually_bounded_scaled_estimate _), NNReal.coe_one, one_mul] at short
theorem tendsto_approx_self (x : S.X) : Tendsto (fun a => S.prime_weight_bound_of_uniform_estimate a x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  filter_upwards [eventually_ge_atTop (a + 1)] with a' ha'
  have short := (lipschitz_weight_projection S a').dist_le_mul x.1 x'
  rw [comparison_map_eq_self ha ha', NNReal.coe_one, one_mul] at short
  change dist (S.root_span_scale a' x.1) x.1 < ε
  linarith [dist_triangle_right (S.root_span_scale a' x.1) x.1 x']
theorem dense_union_valuation_coordinates : Dense (⋃ a, S.derivation_coordinate_valuation a) := fun x =>
  mem_closure_of_tendsto (S.tendsto_approx_self x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.comparison_mem_double_radius a x.1 x.2⟩)
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
