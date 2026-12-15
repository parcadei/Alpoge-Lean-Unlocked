module

public import P.DegreeNonnegOfRankZero_M60457
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone

namespace ContinuousMeasure_2
variable {K : Type} [Field K] {M : Fin_101.{0} K} {y : M.F} {ρ ρ' : ℕ}

theorem bounded_integral_filtration_mono (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (hρ : ρ ≤ ρ') : weighted_atlas_transform.is_bounded_integral_filtration y ρ' := by
  have h_loc_17569 : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  refine ⟨h.1, top_le_iff.1 (h.2.1 ▸ y.anti (neg_le_neg h_loc_17569)), le_bot_iff.1 (h.2.2 ▸ y.anti ?_)⟩
  linarith

theorem bounded_filtration_permute {A : NormalizedMeasureAction K} {y : A.M.F} (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (g : configuration_permutation_subgroup) : weighted_atlas_transform.is_bounded_integral_filtration (A.aeval_preserves_congruence g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [A.action_step, A.action_step, ← h.1 a]
  · rw [A.action_step, h.2.1]; exact map_top _
  · rw [A.action_step, h.2.2]; exact map_bot _

theorem scale_bounded_sequence_mono {A : DenseRationalPlaceSystem} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.is_scale_bounded_sequence lam c y) (hc : c ≤ c') :
    A.is_scale_bounded_sequence lam c' y := fun i => ⟨(h i).1, bounded_integral_filtration_mono (h i).2 (Nat.mul_le_mul_right _ hc)⟩

theorem scale_bounded_action {A : DenseRationalPlaceSystem} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.is_scale_bounded_sequence lam c y) (g : ProjectiveVarieties_1) :
    A.is_scale_bounded_sequence lam c fun i => A.toNormalizedMeasureAction.aeval_preserves_congruence (g i) (y i) := fun i => ⟨(h i).1.aeval_preserves_congruence _, bounded_filtration_permute (h i).2 _⟩
end ContinuousMeasure_2

namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)

theorem tendsto_lambda_at_top : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendsto_lambda_at_top_1.mono_left R.hU)

theorem eventually_one_le_scale_1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.tendsto_lambda_at_top.eventually_ge_atTop 1

theorem eventually_lambda_sq_le_tenth_power : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.bounded_basis_of_large_gap, UltrafilterScale.index_tendsto_at_top.eventually_ge_atTop 1] with i hi blo_104
  constructor
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  · simpa using Real.rpow_le_rpow_of_exponent_le blo_104 (show (1 / 10 : ℝ) ≤ 1 by norm_num)

variable {S}
theorem SubmoduleLimitModel.exists_filtered_limit_model {x : S.root_coroot_span} {y : ℕ → S.A.M.F} (h : S.SubmoduleLimitModel y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.SubmoduleLimitModel y' x ∧ (∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y' i) (ρ i)) ∧ S.A.is_scale_bounded_sequence S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have exi_138 : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine IsBigO.of_bound c ?_
    filter_upwards [S.eventually_lambda_sq_le_tenth_power, S.eventually_one_le_scale_1] with i hi h1
    have h₁ : (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
    have h₂ : (S.lam i : ℝ) ≤ ‖R.J i ^ (1 / 10 : ℝ)‖ := le_trans (by nlinarith) (hi.1.trans (le_abs_self _))
    rw [Real.norm_natCast]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  obtain ⟨y', adm, scaled_pair_sum, e⟩ := eventual_weight_estimate y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) exi_138 h.1.mean h.1.height
  refine ⟨y', h.limit_model_of_dist_div_tendsto_zero adm (tendsto_const_nhds.congr' ?_), scaled_pair_sum,
    fun i => ⟨adm.fin i, ContinuousMeasure_2.bounded_integral_filtration_mono (scaled_pair_sum i) (hρ i)⟩, e⟩
  filter_upwards [e] with i hi
  rw [hi, dist_self, zero_div]

theorem exists_bounded_height_lift {a : ℝ≥0} {x : S.X} (hx : x ∈ S.derivation_coordinate_valuation a) :
    ∃ y, S.SubmoduleLimitModel y x.1 ∧ S.ht y = S.D x ∧ S.A.is_scale_bounded_sequence S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, h, hD, scaled_pair_sum⟩ := S.filtration_bound_of_weight hx
  refine ⟨y, h, hD, fun i => ⟨h.1.fin i, ContinuousMeasure_2.bounded_integral_filtration_mono (scaled_pair_sum i) (Nat.ceil_le.2 ?_)⟩⟩
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)

theorem exists_common_scale_lifts {x z : S.X} (hx : x ∈ ⋃ a, S.derivation_coordinate_valuation a) (hz : z ∈ ⋃ a, S.derivation_coordinate_valuation a) :
    ∃ c y y', 1 ≤ c ∧ S.SubmoduleLimitModel y x.1 ∧ S.SubmoduleLimitModel y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.is_scale_bounded_sequence S.lam c y ∧ S.A.is_scale_bounded_sequence S.lam c y' := by
  obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, h, hD, sl⟩ := exists_bounded_height_lift hx
  obtain ⟨y', h', hD', sl'⟩ := exists_bounded_height_lift hz
  exact ⟨⌈(a : ℝ)⌉₊ + ⌈(a' : ℝ)⌉₊ + 1, y, y', by omega, h, h', hD, hD', ContinuousMeasure_2.scale_bounded_sequence_mono sl (by omega),
    ContinuousMeasure_2.scale_bounded_sequence_mono sl' (by omega)⟩

theorem mem_union_coordinate_valuation {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.SubmoduleLimitModel y x.1) (sl : S.A.is_scale_bounded_sequence S.lam c y) :
    x ∈ ⋃ a, S.derivation_coordinate_valuation a := by
  refine Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => ?_⟩
  have := (sl i).2
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast]

theorem continuous_ext_of_dense {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.SubmoduleLimitModel y x.1 → S.A.is_scale_bounded_sequence S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  refine congrFun (Continuous.ext_on S.dense_union_valuation_coordinates hf hg fun x hx => ?_) x
  obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := exists_common_scale_lifts hx hx
  exact h x c y hy sl

theorem scale_bounded_model_comparison {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.SubmoduleLimitModel y x.1 → S.SubmoduleLimitModel y' z.1 → S.A.is_scale_bounded_sequence S.lam c y →
      S.A.is_scale_bounded_sequence S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  refine congrFun (Continuous.ext_on (S.dense_union_valuation_coordinates.prod S.dense_union_valuation_coordinates) hf hg fun p hp => ?_) (x, z)
  obtain ⟨c, y, y', -, hy, hy', -, -, sl, sl'⟩ := exists_common_scale_lifts hp.1 hp.2
  exact h p.1 p.2 c y y' hy hy' sl sl'

theorem isometry_smul_1 (g : ProjectiveVarieties_1) : Isometry fun x : S.X => g • x := Isometry.of_dist_eq fun x z => by
  have e : ∀ x z : S.X, MetricConeWithPairing.matrix_family_bilinear_form (g • x) (g • z) = MetricConeWithPairing.matrix_family_bilinear_form x z := fun x z => S.projective_action_preserves_form g x.1 z.1
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricConeWithPairing.frame_dist_sq_eq_integral, MetricConeWithPairing.frame_dist_sq_eq_integral, e, e, e]

theorem HadamardAction.EquivariantRadialContraction.continuous_radial_map {v : S.HadamardAction} (h : v.EquivariantRadialContraction) : Continuous v.ν :=
  (LipschitzWith.of_dist_le' (K := 1) fun x y => by simpa using h.dist_map_le_1 x y).continuous
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
