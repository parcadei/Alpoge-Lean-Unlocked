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
  obtain ⟨l, extend_assignment_admissible, hU, hb⟩ := exists_scaled_log_approximation (d := d) R 𝔘 hl (c := c)
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2⟩) hx
  have compact_chart_density_gluing : R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U l) = (ξ • exists_multiple_of_eigenvalue_mem 𝔘 lam z).mul_volume_ball_le_lintegral_of_circle_average := hU ▸ (exists_alg_closed_valuation_extension R 𝔘).filtration_point_value _
  have hz : A.is_scale_bounded_sequence lam c z := scale_bounded_sequence_of_estimate fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  refine (ultralimit_subspace_identity R 𝔘 hl extend_assignment_admissible (c := c) (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _
    (by rw [compact_chart_density_gluing, hU]; exact (exists_alg_closed_valuation_extension R 𝔘).filtration_point_bound _) (compact_chart_density_gluing ▸ tendsto_scaled_log_weight 𝔘 hl hz hx)).congr fun J => ?_
  simp only [hb J _ ((h J).1.2 _), SubspaceDegree.leading_derivative_estimate]

theorem matrix_projection_weight_estimate {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.GeneratedSublattice S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z)
    (hy : weighted_atlas_transform.is_bounded_integral_filtration y r) (hz : weighted_atlas_transform.is_bounded_integral_filtration z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.finite_support_mul_log_norm S₀ t (y.step i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.finite_support_mul_log_norm S₀ t (z.step i) -
        d.profile_distance y z - 24 * scaled_observable_preserves_invariant_tensors r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.finite_support_mul_log_norm S₀ t ((y ⊞₂ z).step i) := by
  have merge := d.exists_common_support one_pos (Nat.one_le_cast.2 hr) exists_map_of_commuting_action finite_of_separating_valuations (scale_radius_one_iff.2 hy) (scale_radius_one_iff.2 hz)
    (fun U => d.finite_support_mul_log_norm S₀ t U + d.deg U) (by rw [d.log_norm_bot_eq_zero h₀, d.degree_bound_of_coordinates_mem, add_zero]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι) (by positivity)
    fun _ _ => d.sublattice_prime_discrepancy_bound h₀ ht
  have D : ∀ {w : A.M.F} {r : ℕ}, weighted_atlas_transform.is_bounded_integral_filtration w r → d.D w = -∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.deg (w.step i) :=
    fun hw => by rw [SubspaceDegree.D, hw.integral_step_eq_sum_1 _ d.degree_bound_of_coordinates_mem d.degree_top_1]
  simp only [div_one, Nat.floor_natCast, one_mul, mul_one, Finset.sum_add_distrib] at merge
  rw [SubspaceDegree.profile_distance, D hy, D hz, D (hy.bounded_integral_filtration_add_1 hz), scaled_observable_preserves_invariant_tensors, Nat.cast_add, ← two_mul]
  linarith

theorem scaled_distance_estimate (hl : AuxiliarySizeBounds σ lam) (hc : 1 ≤ c) (hy : A.is_scale_bounded_sequence lam c y) (hz : A.is_scale_bounded_sequence lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.profile_distance (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ poi_100 R) (h0 : R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing n.pt.1 = 0) :
    (exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam y) n + (exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam z) n - κ ≤
      (exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam y ⊞₂ exists_multiple_of_eigenvalue_mem 𝔘 lam z) n := by
  obtain ⟨l, extend_assignment_admissible, hU⟩ := hn
  rw [hU] at h0
  have lim : ∀ {c : ℕ} {w : ℕ → A.M.F} {r : ℕ → ℕ}, (∀ J, r J = c * lam J) → A.is_scale_bounded_sequence lam c w → Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), d.finite_support_mul_log_norm (l.S J) (l.t J) ((w J).step i)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam w) n)) := fun hr hw => by
    simpa only [h0, zero_mul, mul_zero, sub_zero] using subobject_weight_estimate R 𝔘 hl extend_assignment_admissible
      (fun J => ⟨(hw J).1, hr J ▸ (hw J).2, (hr J).le⟩) n (by rw [h0, Closed_1.zero_stage_eq_self (R.mem l), hU])
  have err : Tendsto (fun J => 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine (DivergentUltrafilterScale.is_admissible_scale_sequence.add l.rank (DivergentUltrafilterScale.is_admissible_scale_sequence.expansion_const_mul hl.le c)).tendsto_div_scale_zero (C := 96 * c) ?_
    filter_upwards [hl.local_factor_congruence] with J blo_104
    have one : (1 : ℝ) ≤ (c * lam J : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos hc (Nat.pos_of_ne_zero blo_104))
    have m₀ : (0 : ℝ) ≤ l.m J := Nat.cast_nonneg _
    have log : 0 ≤ Real.log (2 * (c * lam J : ℕ)) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg (by positivity), scaled_observable_preserves_invariant_tensors, Nat.cast_add, ← one_mul (Real.log _)]
    gcongr <;> linarith
  have left := (((lim (fun _ => rfl) hy).add (lim (fun _ => rfl) hz)).sub_const κ).sub err
  rw [sub_zero] at left
  rw [← scaled_limit_add 𝔘 hl hy hz]
  refine le_of_tendsto_of_tendsto left (lim (r := fun J => c * lam J + c * lam J) (fun _ => (add_mul ..).symm)
    (hy.box hz)) ?_
  filter_upwards [h, hl.local_factor_congruence, extend_assignment_admissible.eventually_map_eq_top, σ.eventually_scale_pos] with J hκ blo_104 top hu
  have pos : (0 : ℝ) < lam J := by positivity
  have step := matrix_projection_weight_estimate (d := d) (l.word J) top (Nat.mul_pos hc (Nat.pos_of_ne_zero blo_104)) (hy J).1 (hz J).1
    (hy J).2 (hz J).2
  have e : 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J =
      24 * scaled_observable_preserves_invariant_tensors (c * lam J) * (4 * Fintype.card (Fin (l.m J))) / (lam J * σ.u J) := by
    rw [scaled_observable_preserves_invariant_tensors, Fintype.card_fin, Nat.cast_mul]
    field_simp
    ring
  rw [e, ← mul_div_cancel_right₀ κ (mul_pos pos hu).ne', ← add_div, ← sub_div, ← sub_div]
  gcongr
  linarith

theorem chart_density_zero_imp (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) (hz : A.is_scale_bounded_sequence lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.profile_distance (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (exists_alg_closed_valuation_extension R 𝔘).B) (h0 : (exists_alg_closed_valuation_extension R 𝔘).compact_chart_density_gluing n = 0) :
    (exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam y) n + (exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam z) n - κ ≤
      (exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam y ⊞₂ exists_multiple_of_eigenvalue_mem 𝔘 lam z) n := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 (mem_closure_chart_zero_locus R hn h0)
  have cont : ∀ w, Tendsto (fun i => (exists_alg_closed_valuation_extension R 𝔘).b w (a i)) atTop (𝓝 ((exists_alg_closed_valuation_extension R 𝔘).b w n)) := fun w => by
    have mab_100 := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul (2 * isi_100 w)
    rw [mul_zero] at mab_100
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (exists_alg_closed_valuation_extension R 𝔘).lipschitz_difference_bound w (ha i).2 h0) mab_100)
  exact le_of_tendsto_of_tendsto' (((cont _).add (cont _)).sub_const κ) (cont _) fun i => scaled_distance_estimate R 𝔘 hl
    (Nat.le_add_left 1 c) (hy.hei_100 (Nat.le_add_right c 1)) (hz.hei_100 (Nat.le_add_right c 1)) h (ha i).1 (ha i).2

end SubspaceSequence
end Ari_102
