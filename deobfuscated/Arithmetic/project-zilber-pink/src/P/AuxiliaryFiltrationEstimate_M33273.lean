module

public import P.ExistsMultipleOfEigenvalueMem_M31322

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace SubspaceSequence
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {σ : DivergentUltrafilterScale} {d : SubspaceDegree A} (R : (exists_bounded_rational_witness d σ).Real)
  {𝔏 : Type} [CompleteValuedLattice 𝔏] (𝔘 : CompleteValuedLattice.UltraproductQuotient σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
  {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}

theorem auxiliary_filtration_estimate (hl : AuxiliarySizeBounds σ lam) {r' r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (h : ∀ J, A.type_a_weight_parity_condition (y J) ∧ A.type_a_weight_parity_condition (z J) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y J) (r' J) ∧ weighted_atlas_transform.is_bounded_integral_filtration (z J) (r J) ∧
      r' J ≤ c * lam J ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => d.leading_derivative_estimate (y J) (z J) (r' J) (r J) (x J) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam y) ((exists_alg_closed_valuation_extension R 𝔘).exists_fixed_tripotent_of_idempotent (ξ • exists_multiple_of_eigenvalue_mem 𝔘 lam z)))) := by
  have hz : A.is_scale_bounded_sequence lam c z := scale_bounded_sequence_of_estimate fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  obtain ⟨l, hf, hU, hb⟩ := exists_scaled_log_approximation R 𝔘 hl
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1, (h J).2.2.2.2.2.2⟩) hx
  have wed_100 : R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U l) = (ξ • exists_multiple_of_eigenvalue_mem 𝔘 lam z).mul_volume_ball_le_lintegral_of_circle_average := by
    rw [hU]
    exact (exists_alg_closed_valuation_extension R 𝔘).filtration_point_value _
  have hn : ((exists_alg_closed_valuation_extension R 𝔘).exists_fixed_tripotent_of_idempotent (ξ • exists_multiple_of_eigenvalue_mem 𝔘 lam z)).pt.1 =
      R.C.exists_uniform_valuation_bound_of_is_algebraic (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U l)) (R.U l) := by
    rw [wed_100, hU]
    exact (exists_alg_closed_valuation_extension R 𝔘).filtration_point_bound _
  refine (ultralimit_subspace_identity R 𝔘 hl hf
    (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _ hn
    (wed_100 ▸ tendsto_scaled_log_weight 𝔘 hl hz hx)).congr fun J => ?_
  rw [SubspaceDegree.leading_derivative_estimate]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [hb J _ ((h J).1.2 i)]
theorem matrix_projection_weight_estimate {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.GeneratedSublattice S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y)
    (finite_of_separating_valuations : A.type_a_weight_parity_condition z)
    (hy : weighted_atlas_transform.is_bounded_integral_filtration y r) (hz : weighted_atlas_transform.is_bounded_integral_filtration z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.finite_support_mul_log_norm S₀ t (y.step i) +
          ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.finite_support_mul_log_norm S₀ t (z.step i) -
        d.profile_distance y z - 24 * scaled_observable_preserves_invariant_tensors r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.finite_support_mul_log_norm S₀ t ((y ⊞₂ z).step i) := by
  have key := d.exists_common_support one_pos (by exact_mod_cast hr) exists_map_of_commuting_action finite_of_separating_valuations (scale_radius_one_iff.2 hy)
    (scale_radius_one_iff.2 hz)
    (fun U => d.finite_support_mul_log_norm S₀ t U + d.deg U) (by simp [d.log_norm_bot_eq_zero h₀, d.degree_bound_of_coordinates_mem]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι)
    (by positivity) fun S S' hS hS' => d.sublattice_prime_discrepancy_bound h₀ ht hS hS'
  have e : (2 * (r : ℤ)) = ((r + r : ℕ) : ℤ) := by push_cast; ring
  simp only [div_one, Nat.floor_natCast, mul_one, one_mul, e, Finset.sum_add_distrib] at key
  simp only [SubspaceDegree.profile_distance, SubspaceDegree.D, scaled_observable_preserves_invariant_tensors, hy.integral_step_eq_sum_1 (fun U => d.deg U) d.degree_bound_of_coordinates_mem d.degree_top_1,
    hz.integral_step_eq_sum_1 (fun U => d.deg U) d.degree_bound_of_coordinates_mem d.degree_top_1,
    (hy.bounded_integral_filtration_add_1 hz).integral_step_eq_sum_1 (fun U => d.deg U) d.degree_bound_of_coordinates_mem d.degree_top_1]
  linarith
theorem scaled_distance_estimate (hl : AuxiliarySizeBounds σ lam) (hc : 1 ≤ c) (hy : A.is_scale_bounded_sequence lam c y) (hz : A.is_scale_bounded_sequence lam c z)
    {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.profile_distance (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ poi_100 R) (h0 : R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing n.pt.1 = 0) :
    (exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam y) n + (exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam z) n - κ ≤
      (exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam y ⊞₂ exists_multiple_of_eigenvalue_mem 𝔘 lam z) n := by
  obtain ⟨l, hf, hnl⟩ := hn
  have wed_100 : R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U l) = 0 := hnl ▸ h0
  have exists_ad_nilpotent_eigenvector_of_row_pairings : n.pt.1 = R.C.exists_uniform_valuation_bound_of_is_algebraic (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U l)) (R.U l) := by
    rw [wed_100, Closed_1.zero_stage_eq_self (R.mem l)]
    exact hnl
  have L := fun {w : ℕ → A.M.F} {k : ℕ} (hw : A.is_scale_bounded_sequence lam k w) => subobject_weight_estimate R 𝔘 hl hf
    (r := fun J => k * lam J) (fun J => ⟨(hw J).1, (hw J).2, le_rfl⟩) n exists_ad_nilpotent_eigenvector_of_row_pairings
  have h_loc_23177 := L (hy.box hz)
  rw [scaled_limit_add 𝔘 hl hy hz] at h_loc_23177
  have hm : Tendsto (fun J => 24 * scaled_observable_preserves_invariant_tensors (c * lam J) * (4 * (l.m J : ℝ)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 0) := by
    refine (((DivergentUltrafilterScale.is_admissible_scale_sequence.expansion_const_mul hl.le c).add l.rank).tendsto_div_scale_zero (C := 96) ?_).congr'
      (.of_forall fun J => div_div _ _ _)
    filter_upwards [hl.local_factor_congruence] with J blo_104
    have := mul_le_mul (integral_bound_mono_1 (Nat.le_add_right (c * lam J) (l.m J)))
      (Nat.cast_le.2 (Nat.le_add_left (l.m J) (c * lam J))) (Nat.cast_nonneg _) (reciprocal_integral_bound_nonneg _)
    have h1 : (1 : ℝ) ≤ lam J := by exact_mod_cast Nat.one_le_iff_ne_zero.2 blo_104
    have g := reciprocal_integral_bound_nonneg (c * lam J)
    have symmetric_shear_conjugation := mul_nonneg g (Nat.cast_nonneg (α := ℝ) (l.m J))
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (symmetric_shear_conjugation.trans this)]
  refine le_of_tendsto_of_tendsto
    (by simpa only [wed_100, zero_mul, mul_zero, sub_zero] using
      (((L hy).add (L hz)).sub_const κ).sub hm)
    (by simpa only [wed_100, zero_mul, mul_zero, sub_zero] using h_loc_23177) ?_
  filter_upwards [h, hf.eventually_map_eq_top, hl.local_factor_congruence, σ.eventually_scale_pos] with J blo_104 top ne hu
  have box := matrix_projection_weight_estimate (d := d) (l.word J) top
    (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) ne))
    (hy J).1 (hz J).1 (hy J).2 (hz J).2
  rw [Fintype.card_fin, ← add_mul] at box
  have pos : 0 < (lam J : ℝ) * σ.u J := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero ne) hu
  rw [le_div_iff₀ pos, sub_mul, sub_mul, add_mul, div_mul_cancel₀ _ pos.ne',
    div_mul_cancel₀ _ pos.ne', div_mul_cancel₀ _ pos.ne']
  linarith
theorem chart_density_zero_imp (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) (hz : A.is_scale_bounded_sequence lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.profile_distance (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (exists_alg_closed_valuation_extension R 𝔘).B) (h0 : (exists_alg_closed_valuation_extension R 𝔘).compact_chart_density_gluing n = 0) :
    (exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam y) n + (exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam z) n - κ ≤
      (exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam y ⊞₂ exists_multiple_of_eigenvalue_mem 𝔘 lam z) n := by
  have bounded_weighted_family_estimate : ∀ w : Mri_100 𝔏, ContinuousWithinAt (fun n => (exists_alg_closed_valuation_extension R 𝔘).b w n)
      {x ∈ poi_100 R | R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing x.pt.1 = 0} n := fun w =>
    ((LipschitzOnWith.of_dist_le' (s := {x | (exists_alg_closed_valuation_extension R 𝔘).compact_chart_density_gluing x = 0}) fun a ha a' ha' => by
      simpa only [(exists_alg_closed_valuation_extension R 𝔘).bound_smul, NNReal.coe_zero, zero_mul, sub_zero, Real.dist_eq] using
        ((exists_alg_closed_valuation_extension R 𝔘).filtration_projection_properties w (((0 : ℝ≥0) • w).represents_ultralimit_scalar_action 0)).2.2.2.2 a a' ha ha').continuousOn
      n h0).mono fun x hx => hx.2
  exact ContinuousWithinAt.closure_le (mem_closure_chart_zero_locus R hn h0)
    (((bounded_weighted_family_estimate _).add (bounded_weighted_family_estimate _)).sub continuousWithinAt_const) (bounded_weighted_family_estimate _) fun p hp =>
      scaled_distance_estimate R 𝔘 hl (Nat.le_add_left 1 c) (hy.hei_100 c.le_succ) (hz.hei_100 c.le_succ) h hp.1
        hp.2
end SubspaceSequence
end Ari_102
