module

public import P.UniformTestBounds_M81763

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.ModularMeasure_4
open PrimeWeightedMeasure
variable {R : UltrafilterScale} {σ : Type} [Fintype σ]

theorem finite_event_uniform_continuity (W : EquivariantCone R) {Z : σ → prime_residue_family} (h : EquivariantCone.Inv_100 R Z) :
    ∃ C : ℝ, ∀ a a' : σ × Fin R.n → ℝ≥0, (∀ p, |(a p : ℝ) - a' p| ≤ 1) → dist (W.K Z a) (W.K Z a') ≤ C := by
  refine ⟨√(∑ _α : σ, ∑ j : Fin R.n, ∑ j' : Fin R.n, (min (j : ℕ) j' + 1) * W.κ), fun a a' ha => ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [W.pairing_eq_sum_min h]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
  refine mul_le_of_le_one_left (mul_nonneg (by positivity) W.quadratic_bound.le) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (ha _)

omit [Fintype σ] in
theorem floor_coordinate_weight_error (o : σ → Fin R.n) (t : σ → ℝ≥0) (r : ℕ) (p : σ × Fin R.n) :
    |(indexed_coordinate_pair_weight o (fun α => (⌊(r : ℝ) * t α⌋₊ : ℝ≥0)) p : ℝ) - ((r : ℝ≥0) • indexed_coordinate_pair_weight o t) p| ≤ 1 := by
  simp only [indexed_coordinate_pair_weight, exists_character_of_lie_compatibility, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast
    have h₁ := Nat.floor_le (show (0 : ℝ) ≤ r * t p.1 by positivity)
    have h₂ := Nat.lt_floor_add_one ((r : ℝ) * t p.1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp

theorem exists_uniform_cone_tests (W : EquivariantCone R) {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α) {e : ℝ} (he : 0 < e) :
    ∃ (r : ℕ) (k : σ → ℕ), 0 < r ∧ (∀ α, 0 < k α ∧ (k α : ℝ) ≤ r * t α) ∧
      UniformTestBounds W Z z k (indexed_coordinate_pair_weight o fun α => k α) (e * r) ∧
      dist (W.K Z (indexed_coordinate_pair_weight o fun α => k α)) ((r : ℝ≥0) • W.K Z (indexed_coordinate_pair_weight o t)) ≤ e * r := by
  have pro_100 := EquivariantCone.Inv_100.invariant_siegel_family_of_specialization h
  obtain ⟨C, hC⟩ := finite_event_uniform_continuity W pro_100
  have exi_138 : ∀ {s : ℝ}, 0 < s → ∀ c : ℝ, ∀ᶠ r : ℕ in atTop, c ≤ r * s := fun hs c =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const hs).eventually_ge_atTop c
  obtain ⟨r, hr, one, nonproportional_of_distinct_unit_residues, step⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun α =>
    exi_138 (NNReal.coe_pos.2 (ht α)) 1).and ((exi_138 he C).and (W.eventually_uniform_residue_estimate (σ := σ) (∑ α, t α) he)))).exists
  have hk : ∀ α, (⌊(r : ℝ) * t α⌋₊ : ℝ) ≤ r * t α := fun α => Nat.floor_le (by positivity)
  refine ⟨r, fun α => ⌊(r : ℝ) * t α⌋₊, hr, fun α => ⟨Nat.floor_pos.2 (one α), hk α⟩,
    fun P Z₂ hP hg h₂ hc => step o _ (fun α => (hk α).trans ?_) hP hg (tower_constants_coordinate z) h h₂ hc, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun α => (t α : ℝ)) (fun α _ => (t α).coe_nonneg) (Finset.mem_univ α))
      r.cast_nonneg
  · rw [← W.kernel_smul pro_100, mul_comm e]
    exact (hC _ _ (floor_coordinate_weight_error o t r)).trans nonproportional_of_distinct_unit_residues

theorem theta_series_specialization {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c) {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.hom_100 (z α)) {e v : ℝ} (he : 0 < e) (wed_100 : 0 < v) :
    ∃ τ : W.toEquivariantCone.LocalDivisorSpaces, τ.m * v ≤ 1 ∧ τ.𝔞 = v * (isi_100 (W.K Z (indexed_coordinate_pair_weight o t)) + 2 * e) ∧
      ∀ x, matrix_family_bilinear_form x (W.K Z (indexed_coordinate_pair_weight o t)) - (v * isi_100 (W.K Z (indexed_coordinate_pair_weight o t)) + 2 * e) * isi_100 x ≤ τ.local_exponent_sum_sub_correction x := by
  set ω := W.K Z (indexed_coordinate_pair_weight o t)
  obtain ⟨r, k, hr, hk, st, close⟩ := exists_uniform_cone_tests W.toEquivariantCone h o (fun α => (ht α).1) he
  obtain ⟨m, hm, hm'⟩ := exists_log_exp_sandwich one_pos wed_100
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have comparison_value : ∀ α, m * (k α * (v / r)) < R.hom_100 (z α) := fun α => by
    have hα : (0 : ℝ) < t α := (ht α).1
    calc m * (k α * (v / r)) ≤ m * (r * t α * (v / r)) := by gcongr; exact (hk α).2
      _ = m * v * t α := by field_simp
      _ < 1 * t α := by gcongr
      _ ≤ R.hom_100 (z α) := (one_mul _).trans_le (ht α).2
  obtain ⟨u, pt, ok, eventually_distance_bound_of_rationality, weierstrass_pole_criterion, fixed, mab_100⟩ := approximate_translation_weight_bound W h st (fun α => (hk α).1) m (div_pos wed_100 hr') comparison_value
  have valuation_aeval_lt_one_iff_specialize : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • ω)) ≤ r * (2 * e) := fun β => by
    have := (dist_triangle _ _ _).trans (add_le_add (mab_100 β) ((W.dist_map_le_1 _ _ _ (ok β).1).trans close))
    linarith
  have depth_mul_dist_le : ∀ β, (PadicComplexValuation.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (isi_100 ω + 2 * e) := fun β => by
    have h₁ := dist_to_origin_le W.toEquivariantCone (ok β).1 _ _ (valuation_aeval_lt_one_iff_specialize β)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans_eq ?_) wed_100.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => eventually_distance_bound_of_rationality i h, weierstrass_pole_criterion, fixed, _, depth_mul_dist_le⟩,
    hm.le, rfl, fun x => ?_⟩
  have one : ∀ β, v * (matrix_family_bilinear_form x ω - 2 * e * isi_100 x) ≤ (PadicComplexValuation.fin (u β)).depth R * W.modular_matrix_entry _ x (pt β) := fun β => by
    rw [(ok β).2]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (modular_entry_lower_bound W.toEquivariantCone (ok β).1 x _ _ (valuation_aeval_lt_one_iff_specialize β)) (div_pos wed_100 hr').le)
    rw [NNReal.coe_natCast]
    field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, mul_sub] at total
  refine le_trans ?_ total
  have round : (1 - m * v) * matrix_family_bilinear_form x ω ≤ v * (isi_100 x * isi_100 ω) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (MetricConeWithPairing.abs_bilinear_form_le_1 x ω) (abs_nonneg _) wed_100.le
  have tail : m * v * (2 * e * isi_100 x) ≤ 2 * e * isi_100 x :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) dist_nonneg) hm.le
  linarith

theorem exists_small_positive_scale (M A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

theorem three_quarters_power_bound {m v : ℝ} (hm : 0 ≤ m) (wed_100 : 0 < v) (h : m * v ≤ 1) : m ^ (3 / 4 : ℝ) * v ≤ v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add wed_100]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm wed_100.le]
  exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one (by positivity) h (by norm_num))

end Ari_102.number_field_zeta_condition.ModularMeasure_4
