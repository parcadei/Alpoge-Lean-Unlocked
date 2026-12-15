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
  have key := modular_entry_sum_le_degree_defect h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at key
  linarith

theorem valuation_dist_of_prime_selection (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (PadicComplexValuation.fin fun i => ∏ P ∈ Ps i, P).AffineRelationSystem R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.exists_alg_closed_valuation_extension (.fin P)).ν x) ((S.exists_alg_closed_valuation_extension (.fin P)).ν y) ≤ e) :
    dist ((S.exists_alg_closed_valuation_extension (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.exists_alg_closed_valuation_extension (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, h_loc_14659, hle⟩ := S.valuation_distance_le h (fun i => squarefree_prod_primes (hP i)) x y
  refine hle.trans (he P ?_)
  filter_upwards [h_loc_14659] with i hi
  rwa [Nat.primeFactors_prod (hP i)] at hi

private theorem exists_convergent_comparison_sequence {v : ℕ → ℕ} (wed_100 : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations v)) {x z x' z' : S.X} {y w y' w' : ℕ → S.A.M.F}
    (hy : S.SubmoduleLimitModel y x.1) (hw : S.SubmoduleLimitModel w z.1) (hy' : S.SubmoduleLimitModel y' x'.1) (hw' : S.SubmoduleLimitModel w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((PadicComplexValuation.fin v).depth R * (dist x x' * isi_100 z + isi_100 x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.local_exponent_sum_sub_correction (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.local_exponent_sum_sub_correction (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  have exh_100 : Tendsto (fun i => Real.log (v i) / R.J i) (R.U : Filter ℕ) (𝓝 ((PadicComplexValuation.fin v).depth R)) :=
    wed_100.tendsto_log_ratio_and_nonneg.1
  refine ⟨_, exh_100.mul (((SubmoduleLimitModel.tendsto_scaled_dist_1 hy hy').mul (SubmoduleLimitModel.tendsto_integral_of_submodule hw)).add
    ((SubmoduleLimitModel.tendsto_integral_of_submodule hy').mul (SubmoduleLimitModel.tendsto_scaled_dist_1 hw hw'))), ?_⟩
  filter_upwards [S.eventually_one_le_scales] with i hi
  have hl : (S.lam i : ℝ) ≠ 0 := by linarith [hi.1]
  have blo_104 : R.J i ≠ 0 := by linarith [hi.2]
  have h := S.A.bilinear_dist_le (v i) (y i) (y' i) (w i) (w' i)
  rw [Int.cast_natCast, Nat.abs_cast] at h
  rw [← sub_div, div_le_iff₀ (mul_pos (pow_pos (by linarith [hi.1]) 2) (by linarith [hi.2]))]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem tendsto_normalized_pairing {v : ℕ → ℕ} (wed_100 : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations v)) {x z : S.X} {y y'} (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' z.1) :
    Tendsto (fun i => S.A.local_exponent_sum_sub_correction (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.configuration_distance v x z)) := by
  have hr := S.rep_limit_model x
  have hr' := S.rep_limit_model z
  have h0 : S.SubmoduleLimitModel (fun _ => 0) (0 : S.X).1 := S.zero_section_action
  obtain ⟨f₁, t₁, b₁⟩ := exists_convergent_comparison_sequence S wed_100 hr hr' h0 h0
  obtain ⟨f₂, t₂, b₂⟩ := exists_convergent_comparison_sequence S wed_100 h0 h0 hr hr'
  obtain ⟨C₁, hC₁⟩ : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), f₁ i ≤ C :=
    ⟨_, (t₁.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), f₂ i ≤ C :=
    ⟨_, (t₂.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  have hlim : Tendsto (fun i => S.A.local_exponent_sum_sub_correction (v i) (S.rep x i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.configuration_distance v x z)) := by
    refine UltrafilterScale.tendsto_ultrafilter_of_bounded (C := max C₁ C₂) ?_
    filter_upwards [b₁, b₂, hC₁, hC₂] with i h1 h2 h3 h4
    simp only [DenseRationalPlaceSystem.weighted_bound_zero, zero_div, sub_zero, zero_sub] at h1 h2
    exact abs_le.2 ⟨by linarith [le_max_right C₁ C₂], by linarith [le_max_left C₁ C₂]⟩
  obtain ⟨f₃, t₃, b₃⟩ := exists_convergent_comparison_sequence S wed_100 h h' hr hr'
  obtain ⟨f₄, t₄, b₄⟩ := exists_convergent_comparison_sequence S wed_100 hr hr' h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at t₃ t₄
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using hlim.sub t₄)
    (by simpa only [add_zero] using hlim.add t₃) ?_ ?_
  · filter_upwards [b₄] with i hi
    linarith
  · filter_upwards [b₃] with i hi
    linarith

theorem abs_weighted_diff_le_dist_mul_dist (v) (y z y' z' : S.X) (wed_100 : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations v)) : S.configuration_distance v y z - S.configuration_distance v y' z' ≤
    (PadicComplexValuation.fin v).depth R * (dist y y' * isi_100 z + isi_100 y' * dist z z') := by
  obtain ⟨f, hf, hb⟩ := exists_convergent_comparison_sequence S wed_100 (S.rep_limit_model y) (S.rep_limit_model z) (S.rep_limit_model y') (S.rep_limit_model z')
  exact le_of_tendsto_of_tendsto ((S.tendsto_normalized_pairing wed_100 (S.rep_limit_model y) (S.rep_limit_model z)).sub
    (S.tendsto_normalized_pairing wed_100 (S.rep_limit_model y') (S.rep_limit_model z'))) hf hb

theorem relation_of_depth_zero_mul_pow (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (PadicComplexValuation.fin u).AffineRelationSystem R)
    (hd : (PadicComplexValuation.fin v').depth R = 0) (wed_100 : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.configuration_distance v y z = (PadicComplexValuation.fin u).depth R * (S.exists_alg_closed_valuation_extension _).modular_matrix_entry y ((S.exists_alg_closed_valuation_extension (.fin u)).ν ((r : ℝ≥0) • z)) := by
  have h_loc_23522 := S.rep_limit_model y
  have hu2 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := hu.1
  obtain ⟨w, hw, -, h_loc_19040, -⟩ := SubmoduleLimitModel.smul (S.rep_limit_model z) (r : ℝ≥0)
  have hL := S.filter_of_affine_relations hu
  obtain ⟨noe_100, hν⟩ := hL.submodule_limit_compatibility ((r : ℝ≥0) • z) w hw
  have h_loc_9018 := hL.tendsto_of_limit_model y (S.rep y) _ h_loc_23522 noe_100
  rw [← hν] at h_loc_9018
  have h_loc_4271 := S.tendsto_normalized_scale_ratio hu (f := fun i => S.A.local_exponent_sum_sub_correction (u i) (S.rep y i) (w i)) (h_loc_9018.congr' (by
    filter_upwards [hu2] with i hi
    have eva_108 : ((u i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (show u i ≠ 0 by omega)
    rw [DenseRationalPlaceSystem.weighted_bound_eq_prime_sum eva_108 _ _ (ultrametric_theta_torsion_criterion (u i)) fun ℓ hℓ =>
      mem_prime_factors_iff.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, by omega⟩)]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [DenseRationalPlaceSystem.prime_shift_pairing, padicValInt.of_nat, ← Nat.factorization_def _ ℓ.2]))
  have t₁ : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have := wed_100.tendsto_log_ratio_and_nonneg.1
    rwa [show R.hom_100 (fun i => Real.log (v' i : ℝ)) = 0 from hd] at this
  have t₂ : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((PadicComplexValuation.fin u).depth R)) :=
    hu.tendsto_log_ratio_and_depth_nonneg
  have first_factor_relation_of_product := SubmoduleLimitModel.tendsto_integral_of_submodule h_loc_23522
  have tendsto_padic_of_pow_dvd_sub := SubmoduleLimitModel.tendsto_integral_of_submodule (S.rep_limit_model z)
  have total_degree_aeval_le_sq : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun i => div_le_div_of_nonneg_right (h_loc_19040 i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.scale_tendsto_at_top_1)
  have hb := (t₁.mul (first_factor_relation_of_product.mul tendsto_padic_of_pow_dvd_sub)).add (t₂.mul (first_factor_relation_of_product.mul total_degree_aeval_le_sq))
  rw [zero_mul, mul_zero, mul_zero, add_zero] at hb
  have hdiff : Tendsto (fun i => S.A.local_exponent_sum_sub_correction (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
      S.A.local_exponent_sum_sub_correction (u i) (S.rep y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hu2, h0, S.eventually_one_le_scales] with i hi height_cons_one_le_sum hs
    have hl : (S.lam i : ℝ) ≠ 0 := by linarith [hs.1]
    have blo_104 : R.J i ≠ 0 := by linarith [hs.2]
    have hpos : (0 : ℝ) < (S.lam i : ℝ) ^ 2 * R.J i := mul_pos (by positivity) (by linarith [hs.2])
    have key := S.A.scaled_valuation_distance_bound (v' := v' i) (u := u i) (by exact_mod_cast height_cons_one_le_sum)
      (by exact_mod_cast (show u i ≠ 0 by omega)) r (S.rep y i) (S.rep z i) (w i)
    rw [Int.cast_natCast, Int.cast_natCast, Nat.abs_cast, Nat.abs_cast] at key
    rw [e i, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    push_cast
    refine key.trans (le_of_eq ?_)
    field_simp
  have hsum := h_loc_4271.add hdiff
  rw [add_zero] at hsum
  exact (hsum.congr fun i => by ring).limUnder_eq

theorem vanishes_of_depth_zero (v) (y z : S.X) (hd : (PadicComplexValuation.fin v).depth R = 0) (wed_100 : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations v)) : S.configuration_distance v y z = 0 := by
  have h0 : S.configuration_distance v 0 z = 0 := tendsto_nhds_unique (S.tendsto_normalized_pairing wed_100 (x := 0) S.zero_section_action (S.rep_limit_model z))
    (by simpa only [DenseRationalPlaceSystem.weighted_bound_zero, zero_div] using tendsto_const_nhds)
  have h1 := S.abs_weighted_diff_le_dist_mul_dist v y z 0 z wed_100
  have h2 := S.abs_weighted_diff_le_dist_mul_dist v 0 z y z wed_100
  rw [hd, zero_mul] at h1 h2
  linarith

private theorem eventually_log_parameter_bounds :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ 2 ≤ u₀ R i ∧
      R.J i ≤ Real.log (u₀ R i) ∧ Real.log (u₀ R i) ≤ R.J i + 1 := by
  filter_upwards [R.hU (R.blo_104.eventually_ge_atTop 1)] with i hi
  have hle : Real.exp (R.J i) ≤ (u₀ R i : ℝ) := Nat.le_ceil _
  have hlt : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h1 := Real.add_one_le_exp (R.J i)
  have h2 : Real.exp (R.J i) + 1 ≤ Real.exp (R.J i + 1) := by
    rw [Real.exp_add]; nlinarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨hi, by exact_mod_cast (show (2 : ℝ) ≤ u₀ R i by linarith), ?_, ?_⟩
  · simpa using Real.log_le_log (Real.exp_pos _) hle
  · simpa using Real.log_le_log (by linarith) (hlt.le.trans h2)

theorem inf_affine_relations_depth_one : (PadicComplexValuation.inf (u₀ R)).AffineRelationSystem R ∧ (PadicComplexValuation.inf (u₀ R)).depth R = 1 := by
  have blo_104 : Tendsto (fun i => (R.J i)⁻¹) (R.U : Filter ℕ) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp R.blo_104).mono_left R.hU
  have h_loc_13610 : (PadicComplexValuation.inf (u₀ R)).depth R = 1 := by
    refine UltrafilterScale.padic_limit_eq_of_congruent (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using blo_104.const_add (1 : ℝ)) ?_ ?_) <;>
      filter_upwards [eventually_log_parameter_bounds] with i hi <;> simp only [PadicComplexValuation.u]
    · rw [le_div_iff₀ (by linarith [hi.1])]; linarith [hi.2.2.1]
    · rw [div_le_iff₀ (by linarith [hi.1]), add_mul, one_mul, inv_mul_cancel₀ (by linarith [hi.1])]
      linarith [hi.2.2.2]
  refine ⟨⟨?_, ⟨2, ?_⟩, fun _ _ => by rw [h_loc_13610]; exact one_pos⟩, h_loc_13610⟩ <;>
    filter_upwards [eventually_log_parameter_bounds] with i hi
  · exact hi.2.1
  · have hpos : (0 : ℝ) < u₀ R i := Nat.cast_pos.2 (by omega)
    have := (Real.log_le_iff_le_exp hpos).1 (show Real.log (u₀ R i) ≤ 2 * R.J i by linarith)
    simpa [PadicComplexValuation.u] using this

variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations c))
include hac hc

private theorem log_ratio_vanishing_bound_nonneg :
    Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ) (𝓝 (R.hom_100 fun i => Real.log (c i / a i))) ∧
      0 ≤ R.hom_100 fun i => Real.log (c i / a i) := by
  obtain ⟨C, hC⟩ := hc
  have noe_100 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧ Real.log (c i / a i) / R.J i ≤ C := by
    filter_upwards [hC, R.hU (R.blo_104.eventually_gt_atTop 0)] with i hi blo_104
    have ha : (1 : ℝ) ≤ a i := by exact_mod_cast (hac i).1
    have h_le_8098 : (a i : ℝ) ≤ c i := by exact_mod_cast (hac i).2
    have hc1 : (0 : ℝ) < c i := by linarith
    refine ⟨div_nonneg (Real.log_nonneg ((one_le_div (by linarith)).2 h_le_8098)) blo_104.le, (div_le_iff₀ blo_104).2 ?_⟩
    calc Real.log (c i / a i) ≤ Real.log (c i) := Real.log_le_log (by positivity) (div_le_self hc1.le ha)
      _ ≤ C * R.J i := (Real.log_le_log hc1 (by simpa using hi)).trans_eq (Real.log_exp _)
  have ht := UltrafilterScale.tendsto_ultrafilter_of_bounded (noe_100.mono fun i hi => abs_le.2 ⟨by linarith [hi.1], hi.2⟩)
  exact ⟨ht, ge_of_tendsto ht (noe_100.mono fun i hi => hi.1)⟩

omit hc in
private theorem auxiliary_filtration_estimate {u : ℕ → ℕ} (hu : (PadicComplexValuation.inf u).AffineRelationSystem R) {ξ : ℝ≥0}
    (hlim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ) (𝓝 (ξ * (PadicComplexValuation.inf u).depth R)))
    {x z : S.X} {w w' : ℕ → S.A.M.F} {ρ ρ' : ℕ → ℕ} {C : ℝ} (hw : S.SubmoduleLimitModel w x.1) (hw' : S.SubmoduleLimitModel w' z.1)
    (outside_exceptional_primes : ∀ᶠ i in (R.U : Filter ℕ), weighted_atlas_transform.is_bounded_integral_filtration (w i) (ρ i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (w' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ C * S.lam i ∧ (ρ' i : ℝ) ≤ C * S.lam i) :
    Tendsto (fun i => S.d.leading_derivative_estimate (w i) (w' i) (ρ i) (ρ' i) ((c i : ℚ) / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((PadicComplexValuation.inf u).depth R * (S.exists_alg_closed_valuation_extension (.inf u)).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension (.inf u)).ν (ξ • z)))) := by
  have hpos : 0 < (PadicComplexValuation.inf u).depth R := hu.2.2 u rfl
  have h_loc_12721 : Tendsto (fun i => Real.log |(((c i : ℚ) / a i : ℚ) : ℝ)| / Real.log (u i))
      (R.U : Filter ℕ) (𝓝 (ξ : ℝ)) := by
    have := hlim.div hu.tendsto_log_ratio_and_depth_nonneg hpos.ne'
    rw [mul_div_cancel_right₀ _ hpos.ne'] at this
    refine this.congr' ?_
    filter_upwards [R.hU (R.blo_104.eventually_gt_atTop 0)] with i blo_104
    have hq : |(((c i : ℚ) / a i : ℚ) : ℝ)| = (c i : ℝ) / a i := by
      push_cast; exact abs_of_nonneg (by positivity)
    simp only [Pi.div_apply, hq, div_div_div_cancel_right₀ blo_104.ne']
    rfl
  have bounded_field_representation_one : ∀ᶠ i in (R.U : Filter ℕ), weighted_atlas_transform.is_bounded_integral_filtration (w i) (ρ i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (w' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ C * S.lam i ∧ (ρ' i : ℝ) ≤ C * S.lam i ∧ 1 ≤ |((c i : ℚ) / a i)| := by
    filter_upwards [outside_exceptional_primes] with i h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ((one_le_div (by exact_mod_cast (hac i).1)).2
      (by exact_mod_cast (hac i).2)).trans (le_abs_self _)⟩
  refine S.tendsto_normalized_scale_ratio hu (f := fun i => S.d.leading_derivative_estimate (w i) (w' i) (ρ i) (ρ' i) ((c i : ℚ) / a i))
    (((S.filtered_limit_of_affine_relation hu).leading_derivative_estimate x z w w' ρ ρ' C (fun i => (c i : ℚ) / a i) ξ hw hw' bounded_field_representation_one h_loc_12721).congr fun i => ?_)
  show _ / _ = _ / _
  rw [mul_comm]
  rfl

theorem exists_bounded_filtration_representatives {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.leading_derivative_estimate (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.sequence_pair_value a c x z)) := by
  obtain ⟨-, hs0⟩ := log_ratio_vanishing_bound_nonneg hac hc
  obtain ⟨h_mem_1062, hd₀⟩ := inf_affine_relations_depth_one (R := R)
  have := auxiliary_filtration_estimate S hac h_mem_1062 (ξ := (R.hom_100 fun i => Real.log (c i / a i)).toNNReal)
    (by rw [hd₀, mul_one, Real.coe_toNNReal _ hs0]; exact (log_ratio_vanishing_bound_nonneg hac hc).1) h h' hρ
  rwa [hd₀, one_mul] at this

theorem log_distance_eq_depth_mul (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (PadicComplexValuation.inf u).AffineRelationSystem R)
    (hξ : R.hom_100 (fun i => Real.log (c i / a i)) = ξ * (PadicComplexValuation.inf u).depth R) :
    S.sequence_pair_value a c y z = (PadicComplexValuation.inf u).depth R * (S.exists_alg_closed_valuation_extension _).modular_matrix_entry y ((S.exists_alg_closed_valuation_extension (.inf u)).ν (ξ • z)) := by
  obtain ⟨hs, hs0⟩ := log_ratio_vanishing_bound_nonneg hac hc
  obtain ⟨h_mem_1062, hd₀⟩ := inf_affine_relations_depth_one (R := R)
  set s := R.hom_100 fun i => Real.log (c i / a i)
  have h_le_3629 (A : ℝ≥0) : (S.exists_alg_closed_valuation_extension (.inf (u₀ R))).modular_matrix_entry (S.prime_weight_bound_of_uniform_estimate A y)
      ((S.exists_alg_closed_valuation_extension (.inf (u₀ R))).ν (s.toNNReal • S.prime_weight_bound_of_uniform_estimate A z)) =
      (PadicComplexValuation.inf u).depth R * (S.exists_alg_closed_valuation_extension (.inf u)).modular_matrix_entry (S.prime_weight_bound_of_uniform_estimate A y) ((S.exists_alg_closed_valuation_extension (.inf u)).ν (ξ • S.prime_weight_bound_of_uniform_estimate A z)) := by
    obtain ⟨w, hw, -, hwl⟩ := exists_bounded_height_family (prime_weight_mem_filtration A y) (Nat.le_ceil (2 * A))
    obtain ⟨w', hw', -, h_arg_11716⟩ := exists_bounded_height_family (prime_weight_mem_filtration A z) (Nat.le_ceil (2 * A))
    have outside_exceptional_primes : ∀ᶠ i in (R.U : Filter ℕ),
        weighted_atlas_transform.is_bounded_integral_filtration (w i) (⌈2 * A⌉₊ * S.lam i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (w' i) (⌈2 * A⌉₊ * S.lam i) ∧
          ((⌈2 * A⌉₊ * S.lam i : ℕ) : ℝ) ≤ (⌈2 * A⌉₊ : ℝ) * S.lam i ∧
          ((⌈2 * A⌉₊ * S.lam i : ℕ) : ℝ) ≤ (⌈2 * A⌉₊ : ℝ) * S.lam i :=
      Eventually.of_forall fun i => ⟨hwl i, h_arg_11716 i, by push_cast; rfl, by push_cast; rfl⟩
    have := tendsto_nhds_unique
      (auxiliary_filtration_estimate S hac h_mem_1062 (by rwa [hd₀, mul_one, Real.coe_toNNReal _ hs0]) hw hw' outside_exceptional_primes)
      (auxiliary_filtration_estimate S hac hu (by rwa [← hξ]) hw hw' outside_exceptional_primes)
    rwa [hd₀, one_mul] at this
  have hl := (S.exists_bihomogeneous_coordinates h_mem_1062).tendsto_scaled_matrix_entry s.toNNReal y z
  simp only [h_le_3629] at hl
  exact tendsto_nhds_unique hl (((S.exists_bihomogeneous_coordinates hu).tendsto_scaled_matrix_entry ξ y z).const_mul _)
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
