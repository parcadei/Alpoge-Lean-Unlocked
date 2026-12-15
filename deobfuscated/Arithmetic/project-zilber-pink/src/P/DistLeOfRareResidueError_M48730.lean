module

public import P.TendstoCenteredValueLog_M46990
public import P.NormalizedMomentBounds_M89833
public import P.ExistsUniformAdjointResidualBound_M84161
public import P.EventFunctionalMono_M43777
public import P.ScalarRetractionFamily_M61577
import P.MemBoxOfWeightGap_M66599

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws
open MetricCone

theorem loc_exp_real (z : ℝ) : Loc (PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0) := by
  exact ⟨_, PrimeLocalAnalysis.depends_on_single_coordinate z 0⟩
theorem local_realization_nonpos {z : ℝ} (hz : 0 ≤ z) : valuation_bound_weighted_family (IntegralFieldRealization.map (PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0)) (exists_threshold_for_log_bound z) ≤ 0 := by
  classical
  obtain ⟨I, hI, h⟩ := PrimeLocalAnalysis.exp_satisfies_measure_bound (J := 0) le_rfl hz 0
  have hm := measurable_of_loc (loc_exp_real z)
  refine measure_distance_le_of_forall_le fun A => ?_
  have e := h A
  have c : (↑(valuation_extension_hypothesis_4.box z) ∩ A : Set ℤ) = ↑((valuation_extension_hypothesis_4.box z).filter (· ∈ A)) :=
    by ext; simp
  rw [inv_zero, zero_pow (by norm_num), abs_nonpos_iff, sub_eq_zero,
    ← PrimeLocalAnalysis.event_weight_eq_finite_weight (I := I) (A := fun ω => PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0 ω ∈ A)
      fun x y hxy => by beta_reduce; rw [PrimeLocalAnalysis.depends_on_iff_kernel_condition.2 hI hxy]] at e
  rw [map_measureReal_apply hm (.of_discrete), add_zero, valuation_extension_hypothesis_4.box_measure_eq_uniform,
    uniform_on_real_eq_div (Finset.finite_toSet _), c, Set.ncard_coe_finset, Set.ncard_coe_finset]
  refine e.le.trans_eq ?_
  congr 1
  have := Int.floor_nonneg.2 (Real.exp_pos z).le
  rw [valuation_extension_hypothesis_4.box, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast; ring
theorem residue_count_le_exp_div (z : ℝ) (q : ℕ) [NeZero q] : ∃ E : Unit → characteristic_locus → ZMod q,
    (siegel_uniformization_1 fun ω α => E α ω) ∧
    (0 ≤ z → (thi_100 fun ω => ∃ α, E α ω ≠ (PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) := by
  obtain ⟨E, hE, hpr⟩ := FinitePrimeMeasures.modular_reduction_distribution (σ := Unit) (q := q) fun _ => loc_exp_real z
  refine ⟨E, hE, fun hz => hpr.trans ?_⟩
  have hq : 1 ≤ q := NeZero.one_le
  have := is_probability_measure_of_one_le (u := q) (by exact_mod_cast hq)
  have hm := measurable_of_loc (loc_exp_real z)
  have e : (IntegralFieldRealization.map fun ω (_ : Unit) => PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0 ω) =
      (IntegralFieldRealization.map (PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0)).map fun x (_ : Unit) => x :=
    (Measure.map_map (Measurable.of_eval fun _ => measurable_id) hm).symm
  have law : valuation_bound_weighted_family (IntegralFieldRealization.map fun ω (_ : Unit) => PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0 ω)
      (Measure.pi fun _ => exists_threshold_for_log_bound z) ≤ 0 := by
    rw [e, ← valuation_extension_hypothesis_4.map_const_unit_eq_pi]
    exact (weight_distance_map_le _ _ _).trans (local_realization_nonpos hz)
  have := weighted_valuation_le_sum (fun _ : Unit => z) (fun _ => q) fun _ => hq
  simp only [Fintype.sum_unique] at this
  linarith [FinitePrimeMeasures.product_measure_le_weighted_bound (σ := Unit) (fun _ => loc_exp_real z) (fun _ => (q : ℤ))
    (fun _ => by exact_mod_cast hq)
    (Measure.pi fun _ => exists_threshold_for_log_bound z), residue_measure_error_le z hq]

abbrev weight_pairing_of_twisted_conjugacy (J : ℝ) : ℝ := (Real.log J)⁻¹ ^ 2
theorem weight_pairing_bounds {J : ℝ} (h : 3 ≤ Real.log J) : 0 < weight_pairing_of_twisted_conjugacy J ∧ weight_pairing_of_twisted_conjugacy J < 1 / 4 := by
  have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 3) h
  have h0 := inv_pos.2 (by linarith : (0 : ℝ) < Real.log J)
  exact ⟨pow_pos h0 2, by nlinarith⟩
abbrev finite_place_sum_bound (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).card
abbrev rational_place_approximation_data (A : DenseRationalPlaceSystem) (n : ℕ) (J : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → PrimeLocalAnalysis.NormalizedMomentBounds (p := p) (A.res p) n
    (weight_pairing_of_twisted_conjugacy J) Λ

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {n : ℕ} {J : ℝ} {Λ : Finset ℝ} (𝒥 : rational_place_approximation_data A n J Λ)

open Classical in
def CompatibleReductionLift (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : characteristic_locus → ℤ) (y : A.M.F) (reduction_of_canonical_height_hypotheses : Finset ℕ) : Prop :=
  A.type_a_weight_parity_condition y ∧ y.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy J) * z +
      Real.log J ^ C ∧
    (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * finite_place_sum_bound J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ reduction_of_canonical_height_hypotheses → ∀ (E : characteristic_locus → ZMod ((p : ℕ) ^ n)) (I : Finset prime_measure_index), siegel_uniformization_1 E →
      RelationTerm.power_series_evaluation_condition (Setoid.ker E) I → RelationTerm.power_series_evaluation_condition (Setoid.ker L) I → PrimeLocalAnalysis.finite_event_weight I (fun ω => E ω ≠ L ω) ≤
        J⁻¹ ^ 4 →
      dist (A.map_105 p y) ((𝒥 p h h').comb (fun _ : Unit => E)
          fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * (Real.log J)⁻¹ ^ 5

abbrev exists_integral_lift_of_integer (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy J)
abbrev frequency_weight_1 (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy J)

structure PrimeSumParameters_1 (b C : ℕ) (J : ℝ) (Λ : Finset ℝ)
    (ζ : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n) : Prop where
  fil_101 : 3 ≤ Real.log J
  mem : ∀ l ∈ Λ, 0 < l ∧ PrimeLocalAnalysis.specialize_at_vanishing_parameter (weight_pairing_of_twisted_conjugacy J) l ≤ Real.log J ^ b
  card : (Λ.card : ℝ) ≤ 2 * Real.log J ^ 2
  exists_nonsingular_derivative_matrix : ∃ 𝒥 : rational_place_approximation_data A n J Λ, (∀ P h h', (𝒥 P h h').normalized_moment_condition_1 ∧ @ζ P = @tendsto_centered_value_log _ _ _ _ _ _ _
    (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : characteristic_locus → ℤ),
      C * Real.log J ≤ z → z ≤ 2 * J → PrimeLocalAnalysis.locus_weight_bound J z L →
      ∃ y reduction_of_canonical_height_hypotheses, CompatibleReductionLift d 𝒥 C l j z L y reduction_of_canonical_height_hypotheses

structure PrimeSumParameters (c : ℝ) (b C : ℕ) (J κ : ℝ) (ζ : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n)
    (j : Fin n) (z : ℝ)
    (L : characteristic_locus → ℤ) (y : A.M.F) (reduction_of_canonical_height_hypotheses : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ 4 * Real.log J ^ 2
  error_bound_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √(Real.log J)) * (j + 1) * κ * z +
      2 * Real.log J ^ 2 * (Real.log J ^ b * Real.log J ^ C + 2 * c * (Real.log J ^ (b + 5)) ^ 2)
  card_le_inverse_cube : (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ 2 * (Real.log J)⁻¹ ^ 3 * finite_place_sum_bound J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ reduction_of_canonical_height_hypotheses →
    ∀ E : Unit → characteristic_locus → ZMod ((P : ℕ) ^ n), (siegel_uniformization_1 fun ω α => E α ω) →
    (thi_100 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.map_105 P y)
      (ζ P E (Pi.single ((), j) 1)) ≤
      2 * Real.log J ^ 2 * (2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) +
        √(8 * Real.log J ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : characteristic_locus → ℤ} {y : A.M.F} {reduction_of_canonical_height_hypotheses : Finset ℕ}

theorem CompatibleReductionLift.exists_computable_growth_exponent (h : CompatibleReductionLift d 𝒥 C l j z L y reduction_of_canonical_height_hypotheses) : y.BoundedFiltration (Real.log J + 2) := by
  refine ⟨fun a ha => top_unique ?_, fun a ha => le_bot_iff.1 ?_⟩
  · rw [← h.2.2.2.1]; exact y.anti ha
  · rw [← h.2.2.1]; exact y.anti ha.le
open Classical in
theorem CompatibleReductionLift.dist_le_of_rare_residue_error (h : CompatibleReductionLift d 𝒥 C l j z L y reduction_of_canonical_height_hypotheses) (hL : Loc L) {P : Nat.Primes} (h₁ h₂)
    (hP : P.1 ∉ reduction_of_canonical_height_hypotheses)
    {E : Unit → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (hat : (thi_100 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.map_105 P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤
      2 * (Real.log J)⁻¹ ^ 5 := by
  have number_field_polynomial_4 : siegel_uniformization_1 (E ()) := PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hE (Equiv.funUnique Unit _)
  obtain ⟨I, hI, hI'⟩ := PrimeLocalAnalysis.FiniteMeasureModels.exists_common_finite_support_1 number_field_polynomial_4.1 hL
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I number_field_polynomial_4 (PrimeLocalAnalysis.depends_on_iff_kernel_condition.1 hI)
    (PrimeLocalAnalysis.depends_on_iff_kernel_condition.1 hI') ?_
  rw [← PrimeLocalAnalysis.event_weight_eq_finite_weight (A := fun ω => E () ω ≠ (L ω : ZMod _))
    (I := I) fun x y hxy => by beta_reduce; rw [hI hxy, hI' hxy]]
  exact (FinitePrimeMeasures.event_functional_mono fun ω hω => ⟨(), hω⟩).trans hat
open Classical in
theorem local_weight_eq_sum_indicators (η : ℝ) (j : Fin n) :
    (fun q : Unit × Λ × Fin n => (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) (q.1, q.2.2) *
      (PrimeLocalAnalysis.lo η q.2.1).toNNReal) =
      ∑ l : Λ, (PrimeLocalAnalysis.lo η l).toNNReal • fun q : Unit × Λ × Fin n => if q.2 = (l, j) then
        (1 : ℝ≥0) else 0 := by
  funext ⟨u, l, i⟩
  simp [Pi.single_apply, Finset.sum_apply, ite_and]
theorem weighted_sum_le_of_margin {t : ℝ} (ht : 3 ≤ t) (b : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ 2 * t ^ 2) :
    N * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ ⌊t ^ (b + 5)⌋₊ := by
  have exc_101 : (0 : ℝ) ≤ t := by linarith
  have hb : 1 ≤ t ^ b := one_le_pow₀ (by linarith)
  have h3 : 2 * t + 8 ≤ t ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 ht)) exc_101]
  apply Nat.le_floor
  push_cast
  rw [pow_add]
  nlinarith [mul_le_mul hN (add_le_add_right (Nat.ceil_lt_add_one
      (mul_nonneg (pow_nonneg exc_101 b) (by linarith : (0 : ℝ) ≤ t + 2))).le 1) (by positivity)
        (by positivity),
    mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg t) (zero_le_one.trans hb)),
    mul_nonneg (sq_nonneg t) (sub_nonneg.2 hb)]
theorem PrimeSumParameters_1.exists_bounded_filtration_of_box_bounds {c : ℝ} (hA : d.UniformBoxBounds c) {b : ℕ} {ζ} (h : PrimeSumParameters_1 d b C J Λ ζ)
    (j : Fin n)
    (hz : C * Real.log J ≤ z) (hz' : z ≤ 2 * J) (size : PrimeLocalAnalysis.locus_weight_bound J z L) : ∃ y reduction_of_canonical_height_hypotheses err,
      (A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y ⌊Real.log J ^ (b + 5)⌋₊) ∧ PrimeSumParameters d c b C J (exists_integral_lift_of_integer J Λ) ζ j z L y
        reduction_of_canonical_height_hypotheses err := by
  obtain ⟨𝒥, h_arg_1708, lifts⟩ := h.exists_nonsingular_derivative_matrix
  choose y reduction_of_canonical_height_hypotheses hy using fun l : Λ => lifts l j z L hz hz' size
  have t0 : (0 : ℝ) < Real.log J := by linarith [h.fil_101]
  have hη := weight_pairing_bounds h.fil_101
  have c0 := mul_nonneg zero_le_two hA.nonneg
  have normal_level_polynomial_bound : 0 ≤ 2 * (Real.log J)⁻¹ ^ 5 := mul_nonneg zero_le_two (pow_nonneg (inv_nonneg.2 t0.le) 5)
  have lam : ∀ l : Λ, 0 ≤ PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l ∧ PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l ≤ Real.log J ^ b :=
    fun l =>
    ⟨mul_nonneg (h.mem l l.2).1.le (by linarith [hη.2]),
      le_trans (mul_le_mul_of_nonneg_left (by linarith [hη.1]) (h.mem l l.2).1.le) (h.mem l l.2).2⟩
  set t : Λ → ℝ≥0 := fun l => (PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l).toNNReal
  have ht : ∀ l, (t l : ℝ) = PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l := fun l => Real.coe_toNNReal _ (lam l).1
  choose y' h_loc_5030 h_arg_12282 h_loc_11471 h_arg_14614 using fun l => exists_scaled_filtration_approximation_1 d (hy l).1 (hy l).exists_computable_growth_exponent (t l)
  have hcard : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * Real.log J ^ 2 := by simpa using h.card
  have hs := weighted_sum_le_of_margin h.fil_101 b hcard
  have hρ := Nat.floor_le (pow_nonneg t0.le (b + 5))
  obtain ⟨Y, err, prime_exponent, hY⟩ := exists_bounded_scalar_retraction d y' hA
    (Nat.le_floor (by push_cast; exact one_le_pow₀ (by linarith [h.fil_101]))) h_loc_5030
      (fun l => (h_arg_12282 l).mono
      (Nat.add_le_add_right (Nat.ceil_mono (by
        rw [ht]; exact mul_le_mul_of_nonneg_right (lam l).2 (by linarith))) 1)) Finset.univ hs
  refine ⟨Y, Finset.univ.biUnion reduction_of_canonical_height_hypotheses, err, ⟨hY.fin, prime_exponent.mono hs⟩, ?_, hY.error_bound_nonneg, fun T => ?_,
    ?_, ?_⟩
  ·
    have e : ∀ l, |(y' l).mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 := fun l => by
      simpa [Mri_100.residue_weight_eq_succ, (hy l).2.1] using
        (Mri_100.abs_sub_le_dist_of_normalized (RealScaleEstimates.pairing_singleton_eq_integral A) (y' l) (t l • y l)).trans (h_arg_14614 l)
    have := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => e l)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    rw [hY.mean]; linarith
  ·
    have hD : ∀ l : Λ, d.D (y' l) ≤ (1 + 3 / √(Real.log J)) * (j + 1) *
        (PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy J)) * z + Real.log J ^ b * Real.log J ^ C :=
      fun l => by
        have := (h_loc_11471 l).trans (mul_le_mul_of_nonneg_left (hy l).2.2.2.2.1 (t l).2)
        rw [ht] at this
        linarith [mul_le_mul_of_nonneg_right (lam l).2 (pow_nonneg t0.le C)]
    have s := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hD l
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy J)] at s
    rw [exists_integral_lift_of_integer]
    linarith [hY.height T, mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (pow_nonneg t0.le b) (pow_nonneg t0.le C)),
      mul_le_mul hcard (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hρ 2) c0)
        (mul_nonneg c0 (sq_nonneg _)) (by positivity)]
  ·
    have e : Real.log J ^ 2 * ((Real.log J)⁻¹ ^ 5 * finite_place_sum_bound J) = (Real.log J)⁻¹ ^ 3 * finite_place_sum_bound J := by
      rw [← mul_assoc, show 5 = 2 + 3 from rfl, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ t0.ne',
        one_pow, one_mul]
    have s := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => (hy l).2.2.2.2.2.1
    rw [Finset.sum_const, nsmul_eq_mul] at s
    have := (Nat.cast_le (α := ℝ)).2 (Finset.card_biUnion_le (s := Finset.univ) (t := reduction_of_canonical_height_hypotheses))
    push_cast at this
    linarith [mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (pow_nonneg (inv_nonneg.2 t0.le) 5) (Nat.cast_nonneg (finite_place_sum_bound J)))]
  ·
    intro P h₁ h₂ hP E hE hat
    have hl : ∀ l : Λ, dist (A.map_105 P (y' l)) ((𝒥 P h₁ h₂).comb E (t l • fun q : Unit × Λ × Fin n =>
        if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤ 2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) :=
          fun l => by
      have e := mul_le_mul_of_nonneg_left ((hy l).dist_le_of_rare_residue_error size.exists_column_choice_for_det_product h₁ h₂
        (fun h => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, h⟩)) hE hat) (t l).coe_nonneg
      rw [← MetricCone.dist_smul_smul] at e
      have e' : dist (A.map_105 P (y' l)) (t l • A.map_105 P (y l)) ≤ 2 := by
        rw [← DenseRationalPlaceSystem.map_to_residue_field_smul_2]
        exact ((DenseRationalPlaceSystem.dist_map_to_residue_field_le (P := P)).dist_le_mul _ _).trans (by simpa using h_arg_14614 l)
      rw [(𝒥 P h₁ h₂).valuation_witness_smul E _ _ hE]
      have := (dist_triangle _ _ _).trans (add_le_add e' e)
      rw [ht] at this
      linarith [mul_le_mul_of_nonneg_right (lam l).2 normal_level_polynomial_bound]
    rw [(h_arg_1708 P h₁ h₂).2]; unfold tendsto_centered_value_log; rw [local_weight_eq_sum_indicators]
    refine (hY.red P ((𝒥 P h₁ h₂).comb E) _ (by simpa using (𝒥 P h₁ h₂).valuation_witness_smul E 0 0 hE)
      fun u v => (𝒥 P h₁ h₂).weierstrass_operator_add E u v hE).trans ((add_le_add
        (Finset.sum_le_sum fun l _ => hl l)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρ (by norm_num : (0 : ℝ) ≤ 8)) (hY.error_bound_nonneg P)))
            (Nat.cast_nonneg _))).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_right hcard (add_nonneg (add_nonneg zero_le_two
      (mul_nonneg (pow_nonneg t0.le b) normal_level_polynomial_bound)) (Real.sqrt_nonneg _))
end Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws
