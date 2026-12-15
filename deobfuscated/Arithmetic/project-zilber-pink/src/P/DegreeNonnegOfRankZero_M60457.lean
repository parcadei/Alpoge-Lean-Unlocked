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

theorem degree_le_height_of_limit_model {x : S.X} {y} (h : S.SubmoduleLimitModel y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, fun _ ⟨_, h', hr⟩ => hr ▸ (SmallRangeSequence.tendsto_height_and_nonneg h'.1).2⟩ ⟨y, h, rfl⟩
theorem exists_integral_quadratic_vector (x : S.X) : ∃ y, S.SubmoduleLimitModel y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, hy, le⟩ := exists_limit_model_of_approx (S.rep_limit_model x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y', hy', rfl⟩, lt⟩ :=
      exists_lt_of_csInf_lt (s := {r | ∃ y, S.SubmoduleLimitModel y x.1 ∧ r = S.ht y})
        ⟨_, S.rep x, S.rep_limit_model x, rfl⟩ (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y', hy', by rwa [dist_self], lt⟩
  exact ⟨y, hy, le_antisymm le (S.degree_le_height_of_limit_model hy)⟩
theorem filtration_bound_of_weight {a : ℝ≥0} {x : S.X} (hx : x ∈ S.derivation_coordinate_valuation a) :
    ∃ y, S.SubmoduleLimitModel y x.1 ∧ S.ht y = S.D x ∧ ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, hy, hD⟩ := S.exists_integral_quadratic_vector x
  have range := RealScaleEstimates.ceil_add_is_big_o_tenth_power (fun i => by positivity)
    ((RealScaleEstimates.lambda_is_big_o_tenth S).const_mul_left (a : ℝ)) 0
  simp only [add_zero] at range
  obtain ⟨y', hy', le, scaled_pair_sum⟩ := exists_nearby_comparison hy range fun ε hε =>
    ⟨a, x.1, hx, by rwa [dist_self], .of_forall fun _ => le_rfl⟩
  exact ⟨y', hy', le_antisymm (le.trans hD.le) (S.degree_le_height_of_limit_model hy'), scaled_pair_sum⟩
theorem degree_nonneg_of_rank_zero (x : S.X) : 0 ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.exists_integral_quadratic_vector x
  exact hD ▸ (SmallRangeSequence.tendsto_height_and_nonneg hy.1).2
private theorem functional_smul_le (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, hy, hD⟩ := S.exists_integral_quadratic_vector x
  obtain ⟨y', hy', le, -⟩ := SubmoduleLimitModel.smul hy t
  exact (S.degree_le_height_of_limit_model (x := t • x) hy').trans (le.trans_eq (by rw [hD]))
theorem density_shift_smul (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine le_antisymm (S.functional_smul_le t x) ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using S.degree_nonneg_of_rank_zero (0 • x)
  · have back := S.functional_smul_le t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    have tpos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    calc (t : ℝ) * S.D x ≤ t * ((t : ℝ)⁻¹ * S.D (t • x)) := by gcongr
      _ = S.D (t • x) := by rw [← mul_assoc, mul_inv_cancel₀ tpos.ne', one_mul]
private theorem functional_action_le (g : ProjectiveVarieties_1) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.exists_integral_quadratic_vector x
  obtain ⟨hy', e⟩ := SubmoduleLimitModel.aeval_preserves_congruence hy g
  exact (S.degree_le_height_of_limit_model (x := g • x) hy').trans (e.trans hD).le
theorem functional_smul (g : ProjectiveVarieties_1) (x : S.X) : S.D (g • x) = S.D x :=
  le_antisymm (S.functional_action_le g x) (by simpa using S.functional_action_le g⁻¹ (g • x))
theorem filtration_functional_add (x z : S.X) : S.D (x ⊞ z) ≤ S.D x + S.D z := by
  obtain ⟨y, hy, hD⟩ := S.exists_integral_quadratic_vector x
  obtain ⟨y', hy', hD'⟩ := S.exists_integral_quadratic_vector z
  obtain ⟨h, le⟩ := SubmoduleLimitModel.box hy hy'
  exact (S.degree_le_height_of_limit_model (x := x ⊞ z) h).trans (le.trans_eq (by rw [hD, hD']))
theorem lower_semicontinuous_functional : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c =>
    isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, hy, le⟩ := exists_limit_model_of_approx (S.rep_limit_model x) (c := c) fun ε hε => by
    obtain ⟨x', hx', mab_100⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y', hy', hD⟩ := S.exists_integral_quadratic_vector x'
    exact ⟨x'.1, x'.2, y', hy', mab_100, hD.trans_lt (lt_add_of_le_of_pos hx' hε)⟩
  exact (S.degree_le_height_of_limit_model hy).trans le
theorem distance_nonincreasing (a : ℝ≥0) (x : S.X) : S.D (S.prime_weight_bound_of_uniform_estimate a x) ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.exists_integral_quadratic_vector x
  obtain ⟨y', hy', le, -⟩ := SubmoduleLimitModel.prime_weight_bound_of_uniform_estimate hy a
  exact (S.degree_le_height_of_limit_model (x := S.prime_weight_bound_of_uniform_estimate a x) hy').trans (le.trans hD.le)
theorem weight_transform_le (a : ℝ≥0) (x : S.X) : isi_100 (S.prime_weight_bound_of_uniform_estimate a x) ≤ isi_100 x := by
  have fix : S.root_span_scale a 0 = 0 :=
    weight_projection_fixed (zero_section_action (S := S)) (.of_forall fun _ => RealScaleEstimates.eventually_bounded_scaled_estimate _)
  have short := (lipschitz_weight_projection S a).dist_le_mul x.1 0
  rw [fix, NNReal.coe_one, one_mul] at short
  exact short
theorem tendsto_approx_self (x : S.X) : Tendsto (fun a => S.prime_weight_bound_of_uniform_estimate a x) atTop (𝓝 x) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨x', hx', mab_100⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a + 1, fun a' ha' => ?_⟩
  have short := (lipschitz_weight_projection S a').dist_le_mul x.1 x'
  rw [comparison_map_eq_self ha ha', NNReal.coe_one, one_mul] at short
  exact (dist_triangle _ x' _).trans_lt
    ((add_lt_add (short.trans_lt mab_100) (dist_comm x.1 x' ▸ mab_100)).trans_eq (add_halves ε))
theorem dense_union_valuation_coordinates : Dense (⋃ a, S.derivation_coordinate_valuation a) := fun x =>
  mem_closure_of_tendsto (S.tendsto_approx_self x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.comparison_mem_double_radius a x.1 x.2⟩)
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
