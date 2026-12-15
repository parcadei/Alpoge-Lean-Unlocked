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

theorem loc_exp_real (z : ℝ) : Loc (PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0) := ⟨_, PrimeLocalAnalysis.depends_on_single_coordinate z 0⟩

theorem local_realization_nonpos {z : ℝ} (hz : 0 ≤ z) : valuation_bound_weighted_family (IntegralFieldRealization.map (PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0)) (exists_threshold_for_log_bound z) ≤ 0 := by
  classical
  obtain ⟨I, hI, h⟩ := PrimeLocalAnalysis.exp_satisfies_measure_bound (J := 0) le_rfl hz 0
  refine ciSup_le fun S => ?_
  have dep : DependsOn (fun ω => PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0 ω ∈ S) (I : Set prime_measure_index) := fun ω ω' e => by
    simp only [PrimeLocalAnalysis.depends_on_iff_kernel_condition.2 hI e]
  have card : ((valuation_extension_hypothesis_4.box z).card : ℝ) = 2 * ⌊Real.exp z⌋ + 1 := by
    have := Int.card_Icc_of_le (a := -⌊Real.exp z⌋) (b := ⌊Real.exp z⌋)
      (by linarith [Int.floor_nonneg.2 (Real.exp_pos z).le])
    rw [valuation_extension_hypothesis_4.box, ← Int.cast_natCast, this]
    push_cast
    ring
  have inter : (valuation_extension_hypothesis_4.box z : Set ℤ) ∩ S = ((valuation_extension_hypothesis_4.box z).filter (· ∈ S) : Finset ℤ) := by
    ext x
    simp
  rw [map_measureReal_apply (measurable_of_loc (loc_exp_real z)) MeasurableSet.of_discrete, valuation_extension_hypothesis_4.box_measure_eq_uniform,
    uniform_on_real_eq_div (Finset.finite_toSet _), inter, Set.ncard_coe_finset, Set.ncard_coe_finset, card]
  have := h S
  rw [← PrimeLocalAnalysis.event_weight_eq_finite_weight dep] at this
  simpa [thi_100, valuation_extension_hypothesis_4.box, Set.preimage] using this

theorem residue_count_le_exp_div (z : ℝ) (q : ℕ) [NeZero q] : ∃ E : Unit → characteristic_locus → ZMod q, (siegel_uniformization_1 fun ω α => E α ω) ∧
    (0 ≤ z → (thi_100 fun ω => ∃ α, E α ω ≠ (PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := is_probability_measure_of_one_le (u := q) (by exact_mod_cast hq)
  obtain ⟨E, hE, h⟩ := FinitePrimeMeasures.modular_reduction_distribution (q := q) (Z := fun _ : Unit => PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0) fun _ => loc_exp_real z
  refine ⟨E, hE, fun hz => h.trans ?_⟩
  rw [FinitePrimeMeasures.product_measure_weight_map (Z := fun ω => PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0 ω % (q : ℤ)) ((loc_exp_real z).comp (· % (q : ℤ)))]
  refine (valuation_bound_triangle _ ((exists_threshold_for_log_bound z).map (· % (q : ℤ))) _).trans ?_
  linarith [FinitePrimeMeasures.valuation_bound_of_probability (loc_exp_real z) (· % (q : ℤ)) (exists_threshold_for_log_bound z), local_realization_nonpos hz, residue_measure_error_le z hq]

abbrev weight_pairing_of_twisted_conjugacy (J : ℝ) : ℝ := (Real.log J)⁻¹ ^ 2
theorem weight_pairing_bounds {J : ℝ} (h : 3 ≤ Real.log J) : 0 < weight_pairing_of_twisted_conjugacy J ∧ weight_pairing_of_twisted_conjugacy J < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [weight_pairing_of_twisted_conjugacy, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev finite_place_sum_bound (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).card
abbrev rational_place_approximation_data (A : DenseRationalPlaceSystem) (n : ℕ) (J : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → PrimeLocalAnalysis.NormalizedMomentBounds (p := p) (A.res p) n (weight_pairing_of_twisted_conjugacy J) Λ

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {n : ℕ} {J : ℝ} {Λ : Finset ℝ} (𝒥 : rational_place_approximation_data A n J Λ)

open Classical in
def CompatibleReductionLift (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : characteristic_locus → ℤ) (y : A.M.F) (reduction_of_canonical_height_hypotheses : Finset ℕ) : Prop :=
  A.type_a_weight_parity_condition y ∧ y.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy J) * z + Real.log J ^ C ∧
    (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * finite_place_sum_bound J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ reduction_of_canonical_height_hypotheses → ∀ (E : characteristic_locus → ZMod ((p : ℕ) ^ n)) (I : Finset prime_measure_index), siegel_uniformization_1 E →
      RelationTerm.power_series_evaluation_condition (Setoid.ker E) I → RelationTerm.power_series_evaluation_condition (Setoid.ker L) I → PrimeLocalAnalysis.finite_event_weight I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
      dist (A.map_105 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * (Real.log J)⁻¹ ^ 5

abbrev exists_integral_lift_of_integer (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy J)
abbrev frequency_weight_1 (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy J)

structure PrimeSumParameters_1 (b C : ℕ) (J : ℝ) (Λ : Finset ℝ) (ζ : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n) : Prop where
  fil_101 : 3 ≤ Real.log J
  mem : ∀ l ∈ Λ, 0 < l ∧ PrimeLocalAnalysis.specialize_at_vanishing_parameter (weight_pairing_of_twisted_conjugacy J) l ≤ Real.log J ^ b
  card : (Λ.card : ℝ) ≤ 2 * Real.log J ^ 2
  exists_nonsingular_derivative_matrix : ∃ 𝒥 : rational_place_approximation_data A n J Λ, (∀ P h h', (𝒥 P h h').normalized_moment_condition_1 ∧ @ζ P = @tendsto_centered_value_log _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : characteristic_locus → ℤ), C * Real.log J ≤ z → z ≤ 2 * J → PrimeLocalAnalysis.locus_weight_bound J z L →
      ∃ y reduction_of_canonical_height_hypotheses, CompatibleReductionLift d 𝒥 C l j z L y reduction_of_canonical_height_hypotheses

structure PrimeSumParameters (c : ℝ) (b C : ℕ) (J κ : ℝ) (ζ : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n) (j : Fin n) (z : ℝ)
    (L : characteristic_locus → ℤ) (y : A.M.F) (reduction_of_canonical_height_hypotheses : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ 4 * Real.log J ^ 2
  error_bound_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √(Real.log J)) * (j + 1) * κ * z +
      2 * Real.log J ^ 2 * (Real.log J ^ b * Real.log J ^ C + 2 * c * (Real.log J ^ (b + 5)) ^ 2)
  card_le_inverse_cube : (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ 2 * (Real.log J)⁻¹ ^ 3 * finite_place_sum_bound J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ reduction_of_canonical_height_hypotheses →
    ∀ E : Unit → characteristic_locus → ZMod ((P : ℕ) ^ n), (siegel_uniformization_1 fun ω α => E α ω) →
    (thi_100 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.map_105 P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * Real.log J ^ 2 * (2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) + √(8 * Real.log J ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : characteristic_locus → ℤ} {y : A.M.F} {reduction_of_canonical_height_hypotheses : Finset ℕ}

theorem CompatibleReductionLift.exists_computable_growth_exponent (h : CompatibleReductionLift d 𝒥 C l j z L y reduction_of_canonical_height_hypotheses) : y.BoundedFiltration (Real.log J + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem CompatibleReductionLift.dist_le_of_rare_residue_error (h : CompatibleReductionLift d 𝒥 C l j z L y reduction_of_canonical_height_hypotheses) (hL : Loc L) {P : Nat.Primes} (h₁ h₂) (hP : P.1 ∉ reduction_of_canonical_height_hypotheses)
    {E : Unit → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (hat : (thi_100 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.map_105 P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤ 2 * (Real.log J)⁻¹ ^ 5 := by
  have hle_121 : siegel_uniformization_1 (E ()) := (PrimeLocalAnalysis.joint_iff_marginals_and_independence.1 hE).1 ()
  obtain ⟨I, hI⟩ := hle_121.1.exi_114 hL
  have deriv_adjoint_exponential : DependsOn (E ()) (I : Set prime_measure_index) := fun _ _ e => congrArg Prod.fst (hI e)
  have inst_normalized_inverse_data_linear : DependsOn L (I : Set prime_measure_index) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set prime_measure_index) := fun _ _ e => by simp only [deriv_adjoint_exponential e, inst_normalized_inverse_data_linear e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I hle_121 (PrimeLocalAnalysis.depends_on_iff_kernel_condition.1 deriv_adjoint_exponential) (PrimeLocalAnalysis.depends_on_iff_kernel_condition.1 inst_normalized_inverse_data_linear) ?_
  rw [← PrimeLocalAnalysis.event_weight_eq_finite_weight dep]
  exact (FinitePrimeMeasures.event_functional_mono fun ω hω => ⟨(), hω⟩).trans hat

open Classical in
theorem local_weight_eq_sum_indicators (η : ℝ) (j : Fin n) :
    (fun q : Unit × Λ × Fin n => (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) (q.1, q.2.2) * (PrimeLocalAnalysis.lo η q.2.1).toNNReal) =
      ∑ l : Λ, (PrimeLocalAnalysis.lo η l).toNNReal • fun q : Unit × Λ × Fin n => if q.2 = (l, j) then (1 : ℝ≥0) else 0 := by
  funext ⟨u, l, j'⟩
  rw [Finset.sum_apply, Finset.sum_eq_single l (fun l' _ ne => by simp [ne.symm]) (by simp)]
  by_cases e : j' = j <;> simp [e]

theorem weighted_sum_le_of_margin {t : ℝ} (ht : 3 ≤ t) (b : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ 2 * t ^ 2) :
    N * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ ⌊t ^ (b + 5)⌋₊ := by
  have u : 1 ≤ t ^ b := one_le_pow₀ (by linarith)
  have ceil := (Nat.ceil_lt_add_one (show 0 ≤ t ^ b * (t + 2) by positivity)).le
  have mem_of_coordinate_extension : 2 * (t + 4) ≤ t ^ 3 := by nlinarith [mul_le_mul ht ht (by norm_num) (by linarith)]
  refine Nat.le_floor ?_
  push_cast
  calc (N : ℝ) * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ 2 * t ^ 2 * (t ^ b * (t + 4)) := by
        gcongr
        linarith
    _ = t ^ b * t ^ 2 * (2 * (t + 4)) := by ring
    _ ≤ t ^ b * t ^ 2 * t ^ 3 := by gcongr
    _ = t ^ (b + 5) := by ring

theorem PrimeSumParameters_1.exists_bounded_filtration_of_box_bounds {c : ℝ} (hA : d.UniformBoxBounds c) {b : ℕ} {ζ} (h : PrimeSumParameters_1 d b C J Λ ζ) (j : Fin n)
    (hz : C * Real.log J ≤ z) (hz' : z ≤ 2 * J) (size : PrimeLocalAnalysis.locus_weight_bound J z L) : ∃ y reduction_of_canonical_height_hypotheses err,
      (A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y ⌊Real.log J ^ (b + 5)⌋₊) ∧ PrimeSumParameters d c b C J (exists_integral_lift_of_integer J Λ) ζ j z L y reduction_of_canonical_height_hypotheses err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, complex_coordinates⟩ := weight_pairing_bounds ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l ∧ PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l ≤ Real.log J ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.exists_column_choice_for_det_product
  choose y₀ h_loc_21291 lift using fun l => h l j z L hz hz' size
  choose y₁ fin scaled_pair_sum ht₁ mab_100 using fun l : Λ =>
    exists_scaled_filtration_approximation_1 d (lift l).1 (lift l).exists_computable_growth_exponent (PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l).toNNReal
  have coe : ∀ l : Λ, ((PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l).toNNReal : ℝ) = PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l := fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at scaled_pair_sum ht₁
  set t := Real.log J
  have t₀ : 0 < t := by linarith
  have h_loc_22378 : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * t ^ 2 := by simpa using card
  have valuation_monomial_lt_comparison : ∀ {f : Λ → ℝ} {m : ℝ}, 0 ≤ m → (∀ l, f l ≤ m) → ∑ l, f l ≤ 2 * t ^ 2 * m := fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right h_loc_22378 hm))
  have range := weighted_sum_le_of_margin ht b h_loc_22378
  have floor : (⌊t ^ (b + 5)⌋₊ : ℝ) ≤ t ^ (b + 5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, prime_power_place_element, sum⟩ := exists_bounded_scalar_retraction d y₁ hA (r := ⌈t ^ b * (t + 2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ t))) fin
    (fun l => (scaled_pair_sum l).hei_100 (by gcongr; exact (hΛ l l.2).2)) Finset.univ range
  refine ⟨y, Finset.univ.biUnion h_loc_21291, err, ⟨sum.fin, prime_power_place_element.hei_100 range⟩, ?_, sum.error_bound_nonneg, fun T => ?_, ?_,
    fun P h₁ h₂ hP E hE hat => ?_⟩
  ·
    have one : ∀ l, |(y₁ l).mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 := fun l => by
      have := (Mri_100.abs_sub_le_dist_of_normalized (RealScaleEstimates.pairing_singleton_eq_integral A) _ _).trans (mab_100 l)
      rwa [Mri_100.residue_weight_eq_succ, (lift l).2.1, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => (y₁ l).mul_volume_ball_le_lintegral_of_circle_average) Finset.univ, valuation_monomial_lt_comparison zero_le_two one]
  ·
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) * (PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy J)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := valuation_monomial_lt_comparison (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy J)] at all
    have height_margin_inequality : (Finset.univ : Finset Λ).card * (2 * c * (⌊t ^ (b + 5)⌋₊ : ℝ) ^ 2) ≤
        2 * t ^ 2 * (2 * c * (t ^ (b + 5)) ^ 2) := by
      have := hA.nonneg
      gcongr
    linarith [sum.height T]
  ·
    have union : ((Finset.univ.biUnion h_loc_21291).card : ℝ) ≤ ∑ l, ((h_loc_21291 l).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((valuation_monomial_lt_comparison (by positivity) fun l => (lift l).2.2.2.2.2.1).trans_eq ?_)
    change 2 * t ^ 2 * (t⁻¹ ^ 5 * _) = 2 * t⁻¹ ^ 3 * _
    field_simp
  ·
    have zero : (𝒥 P h₁ h₂).comb E 0 = 0 := by simpa using (𝒥 P h₁ h₂).valuation_witness_smul E 0 0 hE
    have main := sum.red P ((𝒥 P h₁ h₂).comb E)
      (fun l => (PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).weierstrass_operator_add E u v hE
    have one : ∀ l : Λ, dist (A.map_105 P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
        2 + t ^ b * (2 * t⁻¹ ^ 5) := fun l => by
      have round := ((DenseRationalPlaceSystem.dist_map_to_residue_field_le P).dist_le_mul _ _).trans ((one_mul _).trans_le (mab_100 l))
      have red := (lift l).dist_le_of_rare_residue_error hL h₁ h₂ (fun hb => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
      rw [(𝒥 P h₁ h₂).valuation_witness_smul E _ _ hE]
      rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2] at round
      refine (dist_triangle _ _ _).trans (add_le_add round ?_)
      rw [MetricCone.dist_smul_smul, coe]
      exact mul_le_mul (hΛ l l.2).2 red dist_nonneg (by positivity)
    have local_derivation_defect : (Finset.univ : Finset Λ).card * √(8 * (⌊t ^ (b + 5)⌋₊ : ℝ) * err P) ≤
        2 * t ^ 2 * √(8 * t ^ (b + 5) * err P) := by
      have := sum.error_bound_nonneg P
      gcongr
    rw [(hζ P h₁ h₂).2, tendsto_centered_value_log, local_weight_eq_sum_indicators]
    linarith [valuation_monomial_lt_comparison (by positivity) one]

end Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws
