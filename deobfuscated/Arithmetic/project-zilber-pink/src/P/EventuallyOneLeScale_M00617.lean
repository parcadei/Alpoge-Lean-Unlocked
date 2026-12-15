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
  have hc : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  exact ⟨h.1, top_le_iff.1 (h.2.1.ge.trans (y.anti (by linarith))),
    le_bot_iff.1 ((y.anti (by linarith)).trans h.2.2.le)⟩

theorem bounded_filtration_permute {A : NormalizedMeasureAction K} {y : A.M.F} (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (g : configuration_permutation_subgroup) : weighted_atlas_transform.is_bounded_integral_filtration (A.aeval_preserves_congruence g y) ρ :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), (congrArg _ h.2.1).trans (int_102.Hom.app_top _),
    (congrArg _ h.2.2).trans (int_102.Hom.app_bot _)⟩

theorem scale_bounded_sequence_mono {A : DenseRationalPlaceSystem} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.is_scale_bounded_sequence lam c y) (hc : c ≤ c') :
    A.is_scale_bounded_sequence lam c' y :=
  fun J => ⟨(h J).1, bounded_integral_filtration_mono (h J).2 (Nat.mul_le_mul_right _ hc)⟩

theorem scale_bounded_action {A : DenseRationalPlaceSystem} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.is_scale_bounded_sequence lam c y) (g : ProjectiveVarieties_1) :
    A.is_scale_bounded_sequence lam c fun i => A.toNormalizedMeasureAction.aeval_preserves_congruence (g i) (y i) :=
  fun J => ⟨(h J).1.aeval_preserves_congruence _, bounded_filtration_permute (h J).2 (g J)⟩
end ContinuousMeasure_2

namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)

theorem tendsto_lambda_at_top : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendsto_lambda_at_top_1.mono_left R.hU)

theorem eventually_one_le_scale_1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.tendsto_lambda_at_top.eventually_ge_atTop 1

theorem eventually_lambda_sq_le_tenth_power : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.bounded_basis_of_large_gap, (R.blo_104.mono_left R.hU).eventually_ge_atTop 1] with i hi blo_104
  refine ⟨?_, by
    simpa using Real.rpow_le_rpow_of_exponent_le blo_104 (show (1 / 10 : ℝ) ≤ 1 by norm_num)⟩
  calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
    _ = R.J i ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num

variable {S}
theorem SubmoduleLimitModel.exists_filtered_limit_model {x : S.root_coroot_span} {y : ℕ → S.A.M.F} (h : S.SubmoduleLimitModel y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.SubmoduleLimitModel y' x ∧ (∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y' i) (ρ i)) ∧ S.A.is_scale_bounded_sequence S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have exi_138 : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine .of_bound (c : ℝ) ?_
    filter_upwards [S.eventually_lambda_sq_le_tenth_power, S.eventually_one_le_scale_1] with i hi h1
    rw [Real.norm_natCast, Real.norm_eq_abs]
    calc (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
      _ ≤ c * (S.lam i : ℝ) ^ 2 := by gcongr; nlinarith
      _ ≤ c * |R.J i ^ (1 / 10 : ℝ)| := by gcongr; exact hi.1.trans (le_abs_self _)
  obtain ⟨y', adm, scaled_pair_sum, sta_101⟩ :=
    S.eventual_weight_estimate y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) exi_138 h.1.mean h.1.height
  refine ⟨y', h.limit_model_of_dist_div_tendsto_zero adm ?_, scaled_pair_sum,
    fun i => ⟨adm.fin i, ContinuousMeasure_2.bounded_integral_filtration_mono (scaled_pair_sum i) (hρ i)⟩, sta_101⟩
  exact tendsto_const_nhds.congr' (sta_101.mono fun i hi => by simp only [hi, dist_self, zero_div])

theorem exists_bounded_height_lift {a : ℝ≥0} {x : S.X} (hx : x ∈ S.derivation_coordinate_valuation a) :
    ∃ y, S.SubmoduleLimitModel y x.1 ∧ S.ht y = S.D x ∧ S.A.is_scale_bounded_sequence S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, rep, ht, scaled_pair_sum⟩ := S.filtration_bound_of_weight hx
  refine ⟨y, rep, ht, fun i => ⟨rep.1.fin i, ContinuousMeasure_2.bounded_integral_filtration_mono (scaled_pair_sum i) (Nat.ceil_le.2 ?_)⟩⟩
  exact_mod_cast mul_le_mul_of_nonneg_right (Nat.le_ceil (a : ℝ)) (Nat.cast_nonneg (S.lam i))

theorem exists_common_scale_lifts {x z : S.X} (hx : x ∈ ⋃ a, S.derivation_coordinate_valuation a) (hz : z ∈ ⋃ a, S.derivation_coordinate_valuation a) :
    ∃ c y y', 1 ≤ c ∧ S.SubmoduleLimitModel y x.1 ∧ S.SubmoduleLimitModel y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.is_scale_bounded_sequence S.lam c y ∧ S.A.is_scale_bounded_sequence S.lam c y' := by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, ry, hy, auxiliary_polynomial_substitution_1⟩ := exists_bounded_height_lift ha
  obtain ⟨y', h_arg_2432, hy', h_loc_2054⟩ := exists_bounded_height_lift hb
  exact ⟨max 1 (max ⌈(a : ℝ)⌉₊ ⌈(b : ℝ)⌉₊), y, y', le_max_left _ _, ry, h_arg_2432, hy, hy',
    ContinuousMeasure_2.scale_bounded_sequence_mono auxiliary_polynomial_substitution_1 (le_max_of_le_right (le_max_left _ _)),
    ContinuousMeasure_2.scale_bounded_sequence_mono h_loc_2054 (le_max_of_le_right (le_max_right _ _))⟩

theorem mem_union_coordinate_valuation {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.SubmoduleLimitModel y x.1) (sl : S.A.is_scale_bounded_sequence S.lam c y) :
    x ∈ ⋃ a, S.derivation_coordinate_valuation a :=
  Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => by
    simpa only [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] using (sl i).2⟩

theorem continuous_ext_of_dense {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.SubmoduleLimitModel y x.1 → S.A.is_scale_bounded_sequence S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  have eq : Set.EqOn f g (⋃ a, S.derivation_coordinate_valuation a) := fun x hx => by
    obtain ⟨y, ry, -, auxiliary_polynomial_substitution_1⟩ := exists_bounded_height_lift (Set.mem_iUnion.1 hx).choose_spec
    exact h x _ y ry auxiliary_polynomial_substitution_1
  exact congrFun (Continuous.ext_on S.dense_union_valuation_coordinates hf hg eq) x

theorem scale_bounded_model_comparison {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.SubmoduleLimitModel y x.1 → S.SubmoduleLimitModel y' z.1 → S.A.is_scale_bounded_sequence S.lam c y →
      S.A.is_scale_bounded_sequence S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  have eq : Set.EqOn f g ((⋃ a, S.derivation_coordinate_valuation a) ×ˢ (⋃ a, S.derivation_coordinate_valuation a)) := fun p hp => by
    obtain ⟨c, y, y', -, ry, h_arg_2432, -, -, auxiliary_polynomial_substitution_1, h_loc_2054⟩ := exists_common_scale_lifts hp.1 hp.2
    exact h p.1 p.2 c y y' ry h_arg_2432 auxiliary_polynomial_substitution_1 h_loc_2054
  exact congrFun (Continuous.ext_on (S.dense_union_valuation_coordinates.prod S.dense_union_valuation_coordinates) hf hg eq) (x, z)

theorem isometry_smul_1 (g : ProjectiveVarieties_1) : Isometry fun x : S.X => g • x := by
  refine Isometry.of_dist_eq fun x z => ?_
  show dist (S.projective_action g x.1) (S.projective_action g z.1) = dist x.1 z.1
  refine tendsto_nhds_unique (((S.rep_limit_model x).aeval_preserves_congruence g).1.tendsto_dist_lift ((S.rep_limit_model z).aeval_preserves_congruence g).1)
    (((S.rep_limit_model x).tendsto_dist_lift (S.rep_limit_model z)).congr fun i => ?_)
  exact congrArg (· / (S.lam i : ℝ)) ((S.A.toNormalizedMeasureAction.isometry_configuration_permutation (g i)).dist_eq _ _).symm

theorem HadamardAction.EquivariantRadialContraction.continuous_radial_map {v : S.HadamardAction} (h : v.EquivariantRadialContraction) : Continuous v.ν :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x z => by simpa using h.dist_map_le_1 x z).continuous
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
