module

public import P.FieldRangeLeOfRatiosGenerate_M38207
import P.EqZeroOfDerivationRelation_M87397
import P.FinitePlaceSumBound_M08401

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

open MetricCone
namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)
theorem weighted_depth_sum_formula {ι : Type} [Fintype ι] (𝔭 : ι → PadicComplexValuation) (p : ∀ a, (S.exists_alg_closed_valuation_extension (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).AffineRelationSystem R) (hd : Pairwise fun a a' => (𝔭 a).places_coprime R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.exists_alg_closed_valuation_extension _).modular_matrix_entry x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.exists_alg_closed_valuation_extension _).modular_matrix_entry z (p a)) ≤
      -S.D (x ⊞ z) + ∑ a, (𝔭 a).depth R * (S.exists_alg_closed_valuation_extension _).modular_matrix_entry (x ⊞ z) (p a) := by
  have := modular_entry_sum_le_degree_defect h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  linarith
theorem valuation_dist_of_prime_selection (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (PadicComplexValuation.fin fun i => ∏ P ∈ Ps i, P).AffineRelationSystem R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.exists_alg_closed_valuation_extension (.fin P)).ν x) ((S.exists_alg_closed_valuation_extension (.fin P)).ν y) ≤ e) :
    dist ((S.exists_alg_closed_valuation_extension (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.exists_alg_closed_valuation_extension (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, mem, le⟩ := S.valuation_distance_le h (fun i => squarefree_prod_primes (hP i)) x y
  exact le.trans (he P (mem.mono fun i hi => Nat.primeFactors_prod (hP i) ▸ hi))

private theorem normalized_ratio_limit {u : ℕ → ℕ} {p q : ℕ → ℝ} {d p₀ q₀ : ℝ}
    (hu : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 d))
    (hp : Tendsto (fun i => p i / S.lam i) (R.U : Filter ℕ) (𝓝 p₀))
    (hq : Tendsto (fun i => q i / S.lam i) (R.U : Filter ℕ) (𝓝 q₀)) :
    Tendsto (fun i => Real.log |((u i : ℤ) : ℝ)| * (p i * q i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (d * (p₀ * q₀))) :=
  (hu.mul (hp.mul hq)).congr fun i => by rw [Int.cast_natCast, Nat.abs_cast]; ring

private theorem eval_weighted_scale_nonneg : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i :=
  S.eventually_one_le_scales.mono fun _ h => mul_nonneg (sq_nonneg _) (zero_le_one.trans h.2)

private theorem exists_submodule_limit_sequence {v : ℕ → ℕ} (wed_100 : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations v)) {x z x' z' : S.X} {y w y' w'}
    (hy : S.SubmoduleLimitModel y x.1) (hw : S.SubmoduleLimitModel w z.1) (hy' : S.SubmoduleLimitModel y' x'.1) (hw' : S.SubmoduleLimitModel w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((PadicComplexValuation.fin v).depth R * (dist x x' * isi_100 z + isi_100 x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.local_exponent_sum_sub_correction (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.local_exponent_sum_sub_correction (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  rw [mul_add]
  refine ⟨_, (S.normalized_ratio_limit wed_100.tendsto_log_ratio_and_nonneg.1 (hy.tendsto_scaled_dist_1 hy') hw.tendsto_integral_of_submodule).add
    (S.normalized_ratio_limit wed_100.tendsto_log_ratio_and_nonneg.1 hy'.tendsto_integral_of_submodule (hw.tendsto_scaled_dist_1 hw')), ?_⟩
  filter_upwards [S.eval_weighted_scale_nonneg] with i hi
  rw [← sub_div, ← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (DenseRationalPlaceSystem.bilinear_dist_le _ _ _ _ _) hi

private theorem eventually_weighted_measure_bounds {v : ℕ → ℕ} (wed_100 : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations v)) {x z : S.X} {y w}
    (hy : S.SubmoduleLimitModel y x.1) (hw : S.SubmoduleLimitModel w z.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((PadicComplexValuation.fin v).depth R * (isi_100 x * isi_100 z))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), |S.A.local_exponent_sum_sub_correction (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ f i := by
  refine ⟨_, S.normalized_ratio_limit wed_100.tendsto_log_ratio_and_nonneg.1 hy.tendsto_integral_of_submodule hw.tendsto_integral_of_submodule, ?_⟩
  filter_upwards [S.eval_weighted_scale_nonneg] with i hi
  rw [abs_div, abs_of_nonneg hi]
  exact div_le_div_of_nonneg_right (DenseRationalPlaceSystem.abs_weighted_pairing_le _ _ _) hi

private theorem tendsto_normalized_measure {v : ℕ → ℕ} (wed_100 : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations v)) {x z : S.X} {y w}
    (hy : S.SubmoduleLimitModel y x.1) (hw : S.SubmoduleLimitModel w z.1) :
    Tendsto (fun i => S.A.local_exponent_sum_sub_correction (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (exists_pointwise_ultrafilter_limit R.U fun i => S.A.local_exponent_sum_sub_correction (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i))) := by
  obtain ⟨f, lim, le⟩ := S.eventually_weighted_measure_bounds wed_100 hy hw
  refine tendsto_ultrafilter_of_bounded_1 R.U (C := (PadicComplexValuation.fin v).depth R * (isi_100 x * isi_100 z) + 1) ?_
  filter_upwards [le, lim.eventually_lt_const (lt_add_one _)] with i h₁ h₂ using h₁.trans h₂.le

theorem tendsto_normalized_pairing {v : ℕ → ℕ} (wed_100 : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations v)) {x z : S.X} {y y'} (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' z.1) :
    Tendsto (fun i => S.A.local_exponent_sum_sub_correction (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.configuration_distance v x z)) := by
  have lim := S.tendsto_normalized_measure wed_100 h h'
  have h_loc_7249 := S.tendsto_normalized_measure wed_100 (S.rep_limit_model x) (S.rep_limit_model z)
  obtain ⟨f, hf, le⟩ := S.exists_submodule_limit_sequence wed_100 h h' (S.rep_limit_model x) (S.rep_limit_model z)
  obtain ⟨g, hg, le'⟩ := S.exists_submodule_limit_sequence wed_100 (S.rep_limit_model x) (S.rep_limit_model z) h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at hf hg
  have up := le_of_tendsto_of_tendsto (lim.sub h_loc_7249) hf le
  have low := le_of_tendsto_of_tendsto (h_loc_7249.sub lim) hg le'
  exact lim.mono_right (le_of_eq (congrArg 𝓝 (le_antisymm (sub_nonpos.1 up) (sub_nonpos.1 low))))

private theorem finite_place_matrix_comparison {u : ℕ → ℕ} (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (y z : S.X) :
    S.configuration_distance u y z = (PadicComplexValuation.fin u).depth R * (S.exists_alg_closed_valuation_extension _).modular_matrix_entry y ((S.exists_alg_closed_valuation_extension (.fin u)).ν z) := by
  obtain ⟨b, e⟩ := (S.filter_of_affine_relations hu).submodule_limit_compatibility z _ (S.rep_limit_model z)
  rw [e]
  refine filter_value_eq_of_corner_bounds ((S.tendsto_normalized_scale_ratio hu ((S.filter_of_affine_relations hu).tendsto_of_limit_model y _ _ (S.rep_limit_model y) b)).congr' ?_)
  filter_upwards [hu.1] with i hi
  have h0 : u i ≠ 0 := fun h => by simp [PadicComplexValuation.u, h] at hi
  rw [DenseRationalPlaceSystem.weighted_bound_eq_prime_sum (Int.natCast_ne_zero.2 h0) _ _ (ultrametric_theta_torsion_criterion (u i)) fun ℓ hℓ =>
    mem_prime_factors_iff.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, h0⟩)]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [DenseRationalPlaceSystem.prime_shift_pairing, padicValInt.of_nat, Nat.factorization_def _ ℓ.2]

theorem relation_of_depth_zero_mul_pow (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (PadicComplexValuation.fin u).AffineRelationSystem R)
    (hd : (PadicComplexValuation.fin v').depth R = 0) (wed_100 : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.configuration_distance v y z = (PadicComplexValuation.fin u).depth R * (S.exists_alg_closed_valuation_extension _).modular_matrix_entry y ((S.exists_alg_closed_valuation_extension (.fin u)).ν ((r : ℝ≥0) • z)) := by
  obtain ⟨w, hw, -, mab_100, -⟩ := (S.rep_limit_model z).smul (r : ℝ≥0)
  have lim := S.tendsto_normalized_pairing hu.2.1 (z := (r : ℝ≥0) • z) (S.rep_limit_model y) hw
  have small : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun i => by positivity) (fun i => div_le_div_of_nonneg_right (mab_100 i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.scale_tendsto_at_top_1)
  have depth : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := hd ▸ wed_100.tendsto_log_ratio_and_nonneg.1
  have err := (S.normalized_ratio_limit depth (S.rep_limit_model y).tendsto_integral_of_submodule (S.rep_limit_model z).tendsto_integral_of_submodule).add
    (S.normalized_ratio_limit hu.tendsto_log_ratio_and_depth_nonneg (S.rep_limit_model y).tendsto_integral_of_submodule small)
  simp only [zero_mul, mul_zero, add_zero] at err
  rw [← S.finite_place_matrix_comparison hu]
  refine filter_value_eq_of_corner_bounds (lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err))
  filter_upwards [S.eval_weighted_scale_nonneg, h0, hu.1] with i hi hv' hi₂
  have hu0 : u i ≠ 0 := fun h => by simp [PadicComplexValuation.u, h] at hi₂
  rw [dist_comm, Real.dist_eq, ← sub_div, ← add_div, abs_div, abs_of_nonneg hi, e, Nat.cast_mul, Nat.cast_pow]
  exact div_le_div_of_nonneg_right
    (DenseRationalPlaceSystem.scaled_valuation_distance_bound (Int.natCast_ne_zero.2 hv') (Int.natCast_ne_zero.2 hu0) r _ _ _) hi
theorem vanishes_of_depth_zero (v) (y z : S.X) (hd : (PadicComplexValuation.fin v).depth R = 0) (wed_100 : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations v)) : S.configuration_distance v y z = 0 := by
  obtain ⟨f, lim, le⟩ := S.eventually_weighted_measure_bounds wed_100 (S.rep_limit_model y) (S.rep_limit_model z)
  rw [hd, zero_mul] at lim
  exact filter_value_eq_of_corner_bounds (squeeze_zero_norm' le lim)
theorem abs_weighted_diff_le_dist_mul_dist (v) (y z y' z' : S.X) (wed_100 : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations v)) : S.configuration_distance v y z - S.configuration_distance v y' z' ≤
    (PadicComplexValuation.fin v).depth R * (dist y y' * isi_100 z + isi_100 y' * dist z z') := by
  obtain ⟨f, lim, le⟩ := S.exists_submodule_limit_sequence wed_100 (S.rep_limit_model y) (S.rep_limit_model z) (S.rep_limit_model y') (S.rep_limit_model z')
  exact le_of_tendsto_of_tendsto ((S.tendsto_normalized_pairing wed_100 (S.rep_limit_model y) (S.rep_limit_model z)).sub
    (S.tendsto_normalized_pairing wed_100 (S.rep_limit_model y') (S.rep_limit_model z'))) lim le

private theorem initial_scale_bounds {i : ℕ} (h : 1 ≤ R.J i) :
    2 ≤ u₀ R i ∧ R.J i ≤ Real.log (u₀ R i) ∧ (u₀ R i : ℝ) ≤ Real.exp (R.J i + 1) := by
  have low : Real.exp (R.J i) ≤ u₀ R i := Nat.le_ceil _
  have up : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have two := Real.add_one_le_exp (R.J i)
  refine ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ u₀ R i),
    (Real.le_log_iff_exp_le (by linarith)).2 low, ?_⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

theorem inf_affine_relations_depth_one : (PadicComplexValuation.inf (u₀ R)).AffineRelationSystem R ∧ (PadicComplexValuation.inf (u₀ R)).depth R = 1 := by
  have ev := R.index_tendsto_at_top.eventually_ge_atTop 1
  have depth : (PadicComplexValuation.inf (u₀ R)).depth R = 1 := by
    have up : Tendsto (fun i => 1 + 1 / R.J i) (R.U : Filter ℕ) (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop R.index_tendsto_at_top (a := 1)).const_add 1
    refine UltrafilterScale.padic_limit_eq_of_congruent (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_)
    · filter_upwards [ev] with i hi using (one_le_div (by linarith)).2 (initial_scale_bounds hi).2.1
    · filter_upwards [ev] with i hi
      obtain ⟨two, -, le⟩ := initial_scale_bounds hi
      rw [one_add_div (by linarith)]
      exact div_le_div_of_nonneg_right
        ((Real.log_le_iff_le_exp (by exact_mod_cast two_pos.trans_le two)).2 le) (by linarith)
  refine ⟨⟨ev.mono fun i hi => (initial_scale_bounds hi).1, ⟨2, ev.mono fun i hi => ?_⟩, fun _ _ => depth ▸ one_pos⟩, depth⟩
  rw [PadicComplexValuation.u, algebraic_relation_of_cofinite_specializations, Int.cast_natCast, Nat.abs_cast]
  exact (initial_scale_bounds hi).2.2.trans (Real.exp_le_exp.2 (by linarith))

variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations c))
include hac hc
omit hc in
private theorem one_le_ratio (i : ℕ) : (1 : ℚ) ≤ c i / a i :=
  (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)

private theorem log_ratio_vanishing_bound_nonneg : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
    (𝓝 (R.hom_100 fun i => Real.log (c i / a i))) ∧ 0 ≤ R.hom_100 fun i => Real.log (c i / a i) := by
  have ev : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧
      Real.log (c i / a i) / R.J i ≤ Real.log (c i) / R.J i := by
    filter_upwards [R.index_tendsto_at_top.eventually_ge_atTop 0] with i hi
    have one : (1 : ℝ) ≤ c i / a i :=
      (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
    exact ⟨div_nonneg (Real.log_nonneg one) hi, div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
      (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (hac i).1))) hi⟩
  have lim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
      (𝓝 (R.hom_100 fun i => Real.log (c i / a i))) := by
    refine UltrafilterScale.tendsto_ultrafilter_of_bounded (C := R.hom_100 (fun i => Real.log (c i)) + 1) ?_
    filter_upwards [ev, hc.tendsto_log_ratio_and_nonneg.1.eventually_lt_const (lt_add_one _)] with i hi lt
    rw [abs_of_nonneg hi.1]
    exact hi.2.trans lt.le
  exact ⟨lim, ge_of_tendsto lim (ev.mono fun _ h => h.1)⟩

private theorem auxiliary_filtration_estimate {u : ℕ → ℕ} {ξ : ℝ≥0} (hu : (PadicComplexValuation.inf u).AffineRelationSystem R)
    (hξ : R.hom_100 (fun i => Real.log (c i / a i)) = ξ * (PadicComplexValuation.inf u).depth R)
    {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.leading_derivative_estimate (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((PadicComplexValuation.inf u).depth R * (S.exists_alg_closed_valuation_extension _).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension (.inf u)).ν (ξ • z)))) := by
  have hd := hu.2.2 u rfl
  have ratio := (log_ratio_vanishing_bound_nonneg hac hc).1.div hu.tendsto_log_ratio_and_depth_nonneg hd.ne'
  rw [hξ, mul_div_cancel_right₀ _ hd.ne'] at ratio
  refine S.tendsto_normalized_scale_ratio hu (((S.filtered_limit_of_affine_relation hu).leading_derivative_estimate x z y y' ρ ρ' e (fun i => c i / a i) ξ h h' ?_
    (ratio.congr' ?_)).congr fun i => by rw [mul_comm]; rfl)
  · filter_upwards [hρ] with i ⟨h₁, h₂, h₃, h₄⟩ using ⟨h₁, h₂, h₃, h₄, (one_le_ratio hac i).trans (le_abs_self _)⟩
  · filter_upwards [S.eventually_one_le_scales] with i ⟨_, blo_104⟩
    rw [Pi.div_apply, div_div_div_cancel_right₀ (by linarith), Real.log_abs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast]
    rfl

theorem exists_bounded_filtration_representatives {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.leading_derivative_estimate (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.sequence_pair_value a c x z)) := by
  have lim := S.auxiliary_filtration_estimate hac hc (ξ := (R.hom_100 fun i => Real.log (c i / a i)).toNNReal) inf_affine_relations_depth_one.1
    (by rw [inf_affine_relations_depth_one.2, mul_one, Real.coe_toNNReal _ (log_ratio_vanishing_bound_nonneg hac hc).2]) h h' hρ
  rwa [inf_affine_relations_depth_one.2, one_mul] at lim
theorem log_distance_eq_depth_mul (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (PadicComplexValuation.inf u).AffineRelationSystem R)
    (hξ : R.hom_100 (fun i => Real.log (c i / a i)) = ξ * (PadicComplexValuation.inf u).depth R) :
    S.sequence_pair_value a c y z = (PadicComplexValuation.inf u).depth R * (S.exists_alg_closed_valuation_extension _).modular_matrix_entry y ((S.exists_alg_closed_valuation_extension (.inf u)).ν (ξ • z)) := by
  refine tendsto_nhds_unique ((S.exists_bihomogeneous_coordinates inf_affine_relations_depth_one.1).tendsto_scaled_matrix_entry _ y z)
    ((((S.exists_bihomogeneous_coordinates hu).tendsto_scaled_matrix_entry ξ y z).const_mul _).congr fun A => ?_)
  obtain ⟨w, hw, -, int⟩ := exists_bounded_height_family (prime_weight_mem_filtration A y) (Nat.le_ceil _)
  obtain ⟨w', hw', -, is_integral_of_jet_coordinates⟩ := exists_bounded_height_family (prime_weight_mem_filtration A z) (Nat.le_ceil _)
  have hρ := Eventually.of_forall (f := (R.U : Filter ℕ)) fun i =>
    And.intro (int i) (And.intro (is_integral_of_jet_coordinates i) (And.intro (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le
      (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le))
  exact tendsto_nhds_unique (S.auxiliary_filtration_estimate hac hc hu hξ hw hw' hρ) (S.exists_bounded_filtration_representatives hac hc hw hw' hρ)
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
