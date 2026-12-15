import P.FiniteDifferentialFieldCondition_M50800
import P.LaurentDerivativeCoeff_M06605

namespace w_arith.SmoothCurve_1.SublatticeShiftAndTailConditions
open PolynomialLinearAlgebra_1 Metric IntermediateField
open LaurentSeries (derivative)
open scoped LaurentSeries

private lemma of_power_series_coeff_neg_1 (p : PowerSeries ℂ) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  rw [ite_eq_left hn] at this
  exact this

private lemma hahn_coeff_zero_of_power_series (p : PowerSeries ℂ) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff 0 = PowerSeries.constantCoeff p := by
  have := LaurentSeries.coeff_coe_powerSeries p 0
  simpa using this

private lemma of_power_series_mk_coeff (x : ℂ⸨X⸩) (hx : ∀ n < 0, x.coeff n = 0) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun k => x.coeff k) = x := by
  ext n
  have := PowerSeries.coeff_coe (f := PowerSeries.mk fun k : ℕ => x.coeff k) n
  refine this.trans ?_
  split_ifs with hn
  · exact (hx n hn).symm
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hn)]

private lemma coeff_monomial_pow_mul (k : ℕ) (f : ℂ⸨X⸩) (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : ℂ) ^ k * f).coeff n = f.coeff (n - k) := by
  rw [HahnSeries.single_pow, HahnSeries.coeff_single_mul, one_pow, one_mul, nsmul_one]

private lemma coeff_laurent_constant (r : ℂ) (n : ℤ) : (algebraMap ℂ ℂ⸨X⸩ r).coeff n = if n = 0 then r else 0 := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hn : n = 0 <;> simp [hn]

private lemma has_sum_single_one (s : ℂ) :
    HasSum (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) s := by
  have h : (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) = fun n => if n = 1 then s else 0 := by
    ext n
    rw [HahnSeries.coeff_single]
    split_ifs with hn <;> simp [hn]
  rw [h]
  exact hasSum_ite_eq 1 s

private lemma exists_local_quotient_1 {B : Subalgebra ℂ ℂ⸨X⸩} {ev : ℂ → B →ₐ[ℂ] ℂ} (hB : evaluation_family_condition B ev) {k : ℕ} (hk : 0 < k)
    {η : ℂ⸨X⸩} (hη : laurent_subalgebra_condition_1 B k η) : ∃ (Q H : B) (h : ℂ → ℂ), H.1 = Q.1 * η ∧
      DifferentiableOn ℂ h (Metric.ball 0 (1 / 50)) ∧ h 0 = η.coeff 0 ∧
      ∀ s, 0 < ‖s‖ → ‖s‖ < 1 / 50 → ev s Q ≠ 0 ∧ h s = ev s H / ev s Q := by
  obtain ⟨hneg, y, n, N, c, hy, hc, h_loc_20170⟩ := hη
  set sequence_index_bound : ℂ⸨X⸩ := HahnSeries.single (1 : ℤ) (1 : ℂ) with hXs
  have hX : sequence_index_bound ∈ B := hB.1 _ fun k => by
    show ‖sequence_index_bound.coeff k‖ ≤ 1
    rw [hXs, HahnSeries.coeff_single]
    split_ifs <;> simp
  let SiegelGeometryCoreHypotheses : B := ⟨sequence_index_bound, hX⟩
  let rank_bound : B := ⟨y, hB.1 y hy.2⟩
  set K := k * n * N with hK
  let Alg_100 : B := SiegelGeometryCoreHypotheses ^ K * (∏ i, (rank_bound - algebraMap ℂ B (c i))) ^ N
  let S : Fin n → ℂ⸨X⸩ := fun i => sequence_index_bound ^ k * (y - algebraMap ℂ ℂ⸨X⸩ (c i))
  have h_lt_676 : ∀ i, ∀ l < 0, (S i).coeff l = 0 := by
    intro i l hl
    simp only [S]
    rw [coeff_monomial_pow_mul, HahnSeries.coeff_sub, coeff_laurent_constant, ite_eq_right (by omega), hy.1.2 _ (by omega),
      sub_zero]
  have hS0 : ∀ i, (S i).coeff 0 = 1 := by
    intro i
    simp only [S]
    rw [coeff_monomial_pow_mul, HahnSeries.coeff_sub, coeff_laurent_constant, ite_eq_right (by omega), zero_sub, hy.1.1, sub_zero]
  let p : Fin n → PowerSeries ℂ := fun i => PowerSeries.mk fun k => (S i).coeff k
  have hp : ∀ i, HahnSeries.ofPowerSeries ℤ ℂ (p i) = S i := fun i => of_power_series_mk_coeff _ (h_lt_676 i)
  have hp0 : ∀ i, PowerSeries.constantCoeff (p i) = 1 := fun i => by
    rw [← hahn_coeff_zero_of_power_series, hp, hS0]
  let h_loc_20596 : PowerSeries ℂ := PowerSeries.mk fun k => η.coeff k
  have h_loc_12330 : HahnSeries.ofPowerSeries ℤ ℂ h_loc_20596 = η := of_power_series_mk_coeff _ hneg
  have hQ : (Alg_100 : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N) := by
    rw [map_pow, map_prod]
    simp only [hp, S, Alg_100, SiegelGeometryCoreHypotheses, rank_bound]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
      ← pow_mul, hK, mul_assoc k n N]
  have h_ne_zero_368 : (Alg_100 : ℂ⸨X⸩).coeff 0 = 1 := by
    rw [hQ, hahn_coeff_zero_of_power_series, map_pow, map_prod]
    simp [hp0]
  let h_loc_14864 : B := SiegelGeometryCoreHypotheses ^ K * ⟨_, h_loc_20170⟩
  have h_loc_11784 : (h_loc_14864 : ℂ⸨X⸩) = (Alg_100 : ℂ⸨X⸩) * η := by
    simp only [h_loc_14864, Alg_100, SiegelGeometryCoreHypotheses, rank_bound]
    push_cast
    ring
  have h_loc_22100 : (h_loc_14864 : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N * h_loc_20596) := by
    rw [h_loc_11784, hQ, map_mul, h_loc_12330]
  have h_loc_24261 : (h_loc_14864 : ℂ⸨X⸩).coeff 0 = η.coeff 0 := by
    rw [h_loc_22100, hahn_coeff_zero_of_power_series, map_mul, ← hahn_coeff_zero_of_power_series, ← hahn_coeff_zero_of_power_series, ← hQ,
      h_ne_zero_368, h_loc_12330, one_mul]
  have h_ne_zero_514 : ∀ s, 0 < ‖s‖ → ‖s‖ < 1 / 50 → ev s Alg_100 ≠ 0 := by
    intro s h0 hs
    have h_loc_16563 : ev s SiegelGeometryCoreHypotheses = s := ((hB.2.2 SiegelGeometryCoreHypotheses).1 s (mem_punctured_unit_ball h0 hs)).unique (has_sum_single_one s)
    simp only [Alg_100, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, h_loc_16563]
    refine mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp h0))
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun h => ?_))
    have h1 := (laurent_series_condition_1.size hB (Y := rank_bound) hy h0 hs).1
    have ten_101 : ‖s‖ ^ k ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)
    rw [h] at h1
    have := mul_le_mul_of_nonneg_left (hc i) (pow_nonneg (norm_nonneg s) k)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    linarith
  have hf₁ := (hB.2.2 h_loc_14864).2.2.2 (fun k hk => by rw [h_loc_22100]; exact of_power_series_coeff_neg_1 _ hk)
  have hf₂ := (hB.2.2 Alg_100).2.2.2 (fun k hk => by rw [hQ]; exact of_power_series_coeff_neg_1 _ hk)
  let f₁ : ℂ → ℂ := Function.update (ev · h_loc_14864) 0 ((h_loc_14864 : ℂ⸨X⸩).coeff 0)
  let f₂ : ℂ → ℂ := Function.update (ev · Alg_100) 0 ((Alg_100 : ℂ⸨X⸩).coeff 0)
  have h_mem_1816 : ∀ s ∈ Metric.ball (0 : ℂ) (1 / 50), f₂ s ≠ 0 := by
    intro s hs
    by_cases h0 : s = 0
    · subst h0
      simp only [f₂, Function.update_self, h_ne_zero_368]
      exact one_ne_zero
    · simp only [f₂, Function.update_of_ne h0]
      exact h_ne_zero_514 s (norm_pos_iff.mpr h0) (mem_ball_zero_iff.mp hs)
  have hsub : Metric.ball (0 : ℂ) (1 / 50) ⊆ Metric.ball 0 1 := ball_subset_ball (by norm_num)
  refine ⟨Alg_100, h_loc_14864, fun s => f₁ s / f₂ s, h_loc_11784, (hf₁.mono hsub).div (hf₂.mono hsub) h_mem_1816, ?_, fun s h0 hs =>
    ⟨h_ne_zero_514 s h0 hs, ?_⟩⟩
  · simp only [f₁, f₂, Function.update_self, h_ne_zero_368, h_loc_24261, div_one]
  · simp only [f₁, f₂, Function.update_of_ne (norm_pos_iff.mp h0)]

private lemma dist_sq_integral_nonneg_kernel {B : Subalgebra ℂ ℂ⸨X⸩} {ev : ℂ → B →ₐ[ℂ] ℂ} (hB : evaluation_family_condition B ev) {L : Type} [Field L]
    [Countable L] (Θ : L →+* ℂ⸨X⸩) (hΘ : ∀ f, ∃ a b : B, b ≠ 0 ∧ b.1 * Θ f = a.1) : ∃ S : Set ℂ, S.Countable ∧
      ∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, s ∉ S → ∃ χ : L →+* ℂ, ∀ f (a b : B), b.1 * Θ f = a.1 → ev s b * χ f = ev s a := by
  choose a b hb hab using hΘ
  refine ⟨_, Set.countable_iUnion fun f => (hB.2.2 (b f)).2.2.1 (hb f), fun s hs hS => ?_⟩
  have ne : ∀ f, ev s (b f) ≠ 0 := fun f h => hS (Set.mem_iUnion.mpr ⟨f, hs, h⟩)
  obtain ⟨χ, key⟩ : ∃ χ : L → ℂ, ∀ f (a b : B), b.1 * Θ f = a.1 → ev s b * χ f = ev s a := by
    refine ⟨fun f => ev s (a f) / ev s (b f), fun f a' b' h => ?_⟩
    have e : b' * a f = a' * b f := Subtype.ext (by
      push_cast
      rw [← h, ← hab]
      ring)
    rw [← mul_div_assoc, ← map_mul, e, map_mul, mul_div_cancel_right₀ _ (ne f)]
  refine ⟨⟨⟨⟨χ, by simpa using key 1 1 1 (by simp)⟩, fun f g => ?_⟩, by simpa using key 0 0 1 (by simp), fun f g => ?_⟩,
    key⟩
  · have h := key (f * g) (a f * a g) (b f * b g) (by
      push_cast
      rw [← hab, ← hab, map_mul]
      ring)
    rw [map_mul, map_mul, ← key f _ _ (hab f), ← key g _ _ (hab g)] at h
    exact mul_left_cancel₀ (mul_ne_zero (ne f) (ne g)) (h.trans (by ring))
  · have h := key (f + g) (a f * b g + a g * b f) (b f * b g) (by
      push_cast
      rw [← hab, ← hab, map_add]
      ring)
    rw [map_add, map_mul, map_mul, map_mul, ← key f _ _ (hab f), ← key g _ _ (hab g)] at h
    exact mul_left_cancel₀ (mul_ne_zero (ne f) (ne g)) (h.trans (by ring))

theorem differential_field_condition_6 : specialization_condition := by
  classical
  intro slope k D M m N hk
  obtain ⟨c, slope⟩ := slope k D (M + M) hk
  refine ⟨max 1 (N * (c + c) ^ m), le_max_left _ _, ?_⟩
  intro B ev y z η L _ _ Θ Z hB hy hz hΘ hη int_109 hx hχ
  refine le_max_of_le_right ?_
  obtain ⟨Q, H, h, hH, hd, h0, hh⟩ := exists_local_quotient_1 hB hk hη
  choose! p q hpq using fun x (h : x ∈ Z) => (hx x h).2.1
  obtain ⟨r, ⟨tendsto_inv_pow_at_top_zero, hr⟩, slope⟩ := slope B ev y z (Z.image p ∪ Z.image q) hB hy hz
    ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans int_109) (Finset.card_image_le.trans int_109)))
  lift y to B using hB.1 y hy.2
  lift z to B using hB.1 z hz.2
  obtain ⟨S, hS, homogeneous_system_of_integral_extension⟩ := dist_sq_integral_nonneg_kernel hB Θ fun f => by
    have sub : Algebra.adjoin ℂ {y.1, z.1} ≤ B := Algebra.adjoin_le (Set.pair_subset y.2 z.2)
    obtain ⟨a, ha, b, hb, e⟩ := mem_adjoin_iff_div.mp (hΘ f)
    by_cases exi_122 : b = 0
    · exact ⟨0, 1, one_ne_zero, by simp [e, exi_122]⟩
    · exact ⟨⟨a, sub ha⟩, ⟨b, sub hb⟩, fun h => exi_122 (congrArg Subtype.val h), by
        rw [e]
        exact mul_div_cancel₀ _ exi_122⟩
  have good : ∀ s, ‖s‖ = r → s ∉ S → ‖h s‖ ≤ N * (c + c) ^ m := by
    intro s hs hsS
    obtain ⟨hQ, e⟩ := hh s (by linarith) (by linarith)
    obtain ⟨χ, key⟩ := homogeneous_system_of_integral_extension s (mem_punctured_unit_ball (by linarith) (by linarith)) hsS
    obtain ⟨x, h_loc_21712, hle⟩ := hχ χ fun f a hf => by
      simpa using key f (algebraMap ℂ B a) 1 (by rw [hf]; simp)
    obtain ⟨hu, -, complex_coordinates⟩ := hx x h_loc_21712
    obtain ⟨eva_108, h_le_5357⟩ := hpq x h_loc_21712
    obtain ⟨P, hP⟩ : ∃ P : B, P.1 = coordinate_representation_binop y.1 z.1 (p x) := ⟨_, coe_coordinate_representation y z _⟩
    obtain ⟨A, hA⟩ : ∃ A : B, A.1 = coordinate_representation_binop y.1 z.1 (q x) := ⟨_, coe_coordinate_representation y z _⟩
    obtain ⟨P', hP', -⟩ := (hB.2.2 P).2.1
    obtain ⟨A', hA', -⟩ := (hB.2.2 A).2.1
    have lower_block_projection_1 := fun h0 => slope (p x) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h_loc_21712)) h0 P P' hP hP' s hs
    have coordinate_row_pairing := fun h0 => slope (q x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h_loc_21712)) h0 A A' hA hA' s hs
    rw [← hP, ← hA] at h_le_5357
    have exists_preimage_of_mem_degree_zero : A.1 ≠ 0 := fun h0 => by
      have e₁ : A = 0 := Subtype.ext h0
      have e₂ : P = 0 := Subtype.ext (by rw [← h_le_5357, h0, mul_zero]; rfl)
      exact eva_108.elim (fun h => (lower_block_projection_1 h).1 (by rw [e₂, map_zero])) fun h => (coordinate_row_pairing h).1 (by rw [e₁, map_zero])
    have P0 : P.1 ≠ 0 := h_le_5357 ▸ mul_ne_zero hu exists_preimage_of_mem_degree_zero
    obtain ⟨prime_measure_cutoff, transform_root_certificate⟩ := lower_block_projection_1 fun h => P0 (by simp [hP, h, coordinate_representation_binop])
    obtain ⟨n746359, extend_rational_matrix_algebra⟩ := coordinate_row_pairing fun h => exists_preimage_of_mem_degree_zero (by simp [hA, h, coordinate_representation_binop])
    have log : derivative ℂ x.1 / x.1 * (P.1 * A.1) = P'.1 * A.1 - P.1 * A'.1 := by
      rw [hP', hA', ← h_le_5357, DifferentialExactness.ring_lift_compatible.intermediate_integrality_condition.laurent_derivative_mul]
      field_simp
      ring
    have rel := key x.2 (H * (P * A) ^ m) (Q * (P' * A - P * A') ^ m) (by
      push_cast
      rw [← log, hH, complex_coordinates, mul_pow]
      ring)
    simp only [map_mul, map_pow, map_sub] at rel
    have val : h s = χ x.2 * (ev s P' / ev s P - ev s A' / ev s A) ^ m := by
      rw [e, div_sub_div _ _ prime_measure_cutoff n746359, div_pow, ← mul_div_assoc,
        div_eq_div_iff hQ (pow_ne_zero _ (mul_ne_zero prime_measure_cutoff n746359)), ← rel]
      ring
    rw [val, norm_mul, norm_pow]
    have norm_sq_mul_pow_le_sum_of_squares : ‖ev s P' / ev s P - ev s A' / ev s A‖ ≤ c + c := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr prime_measure_cutoff)]
      · rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr n746359)]
    gcongr
  have nm : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ => by rw [norm_circleMap_zero, abs_of_pos tendsto_inv_pow_at_top_zero]
  have cont : Continuous fun θ => ‖h (circleMap 0 r θ)‖ :=
    (hd.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ => mem_ball_zero_iff.mpr (by rwa [nm])).norm
  have all : ∀ θ, ‖h (circleMap 0 r θ)‖ ≤ N * (c + c) ^ m := fun θ =>
    closure_minimal (fun θ hθ => good _ (nm θ) hθ) (isClosed_le cont continuous_const)
      ((hS.preimage_circleMap 0 tendsto_inv_pow_at_top_zero.ne').dense_compl ℝ θ)
  rw [← h0]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.diffContOnCl_ball (closedBall_subset_ball hr)) (fun s hs => ?_) (subset_closure (mem_ball_self tendsto_inv_pow_at_top_zero))
  rw [frontier_ball _ tendsto_inv_pow_at_top_zero.ne', ← abs_of_pos tendsto_inv_pow_at_top_zero, ← range_circleMap] at hs
  obtain ⟨θ, rfl⟩ := hs
  exact all θ

end w_arith.SmoothCurve_1.SublatticeShiftAndTailConditions
