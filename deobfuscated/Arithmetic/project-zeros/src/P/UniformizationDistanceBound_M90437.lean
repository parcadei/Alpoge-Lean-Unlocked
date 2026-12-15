module
public import P.ConfigurationMapNormalization_M98452
public import P.CharacterSumOfUniformFamily_M87691
public import P.WeightedFiberPairEstimate_M67834
public import P.SubgradientEstimateOfAntitone_M92748
public import P.WeightedFiberComparison_M05796
public import P.WeightedFiberEstimateSmul_M47365

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.FinitePlaceMeasure_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)

theorem weighted_fiber_estimate_transfer (hω : w.GeneratedFunctionAlgebra sc.ω) (h_loc_6340 : w.extension_set_of_finset ≤ sc.T) {x x' : w.W.M.F} {R' B' e' η ε : ℝ}
    (hx : w.WeightedFiberEstimate x sc.G sc.G (sc.e / sc.T ^ 2)) (hx' : w.WeightedFiberEstimate x' R' B' e') (hR' : R' ≤ 5 * sc.G)
    (hB' : B' ≤ 100 * sc.G ^ 5 / sc.e) (lie_bracket_eq_zero_of_ne : e' ≤ sc.e / sc.T) (hε : ε ≤ 1 / 2)
    (h : sc.ω.hol_101 ε fun P => dist (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P x') ≤ η) :
    dist x x' ≤ η + 10 * sc.e := by
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have he0 := sc.ramification_index_pos
  have hG : 100 ≤ sc.G := hT.trans hle_120
  have he1 : sc.e ≤ 1 / 100 := sc.linear_count_le_log_cube.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have hK : 0 < sc.e ^ 2 / (8 * (6 * sc.G)) := by positivity
  have h_le_2615 : sc.G ≤ 100 * sc.G ^ 5 / sc.e := by
    have h1 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : sc.G ^ 5 ≤ sc.G ^ 5 / sc.e := le_div_self (by positivity) he0 (by linarith)
    have h3 : 100 * sc.G ^ 5 / sc.e = 100 * (sc.G ^ 5 / sc.e) := by ring
    rw [h3]
    nlinarith
  have h_loc_13512 := EquivariantMatrixBounds.subgradient_estimate_of_antitone (d := (Fintype.card w.D : ℝ)) (cl := w.extension_set_of_finset) (B₁ := sc.G) (B₂ := B')
    (Λ := sc.ω.Λ) hG he0 he1 (by linarith) (by linarith) (by linarith) h_le_2615 hB' sc.bound_trans_eq
  have hε' : ε + (Fintype.card w.D : ℝ) * (sc.G + B' + w.extension_set_of_finset * (6 * sc.G) * (2 * (6 * sc.G) / sc.e)) /
      (sc.e ^ 2 / (8 * (6 * sc.G)) * sc.ω.Λ) < 1 := by linarith
  have hd := w.weighted_fiber_comparison hx hx' he0 (by linarith) (by linarith) hK sc.ω hω h hε'
  have hsq : Real.sqrt (8 * (6 * sc.G) * (sc.e ^ 2 / (8 * (6 * sc.G)))) = sc.e := by
    rw [mul_div_cancel₀ _ (by positivity : (8 * (6 * sc.G) : ℝ) ≠ 0)]
    exact Real.sqrt_sq he0.le
  rw [hsq] at hd
  have pol_110 : sc.e / sc.T ≤ sc.e / 100 := div_le_div_of_nonneg_left he0.le (by norm_num) hT
  have polynomial_relation_iff : sc.e / sc.T ^ 2 ≤ sc.e / 100 := div_le_div_of_nonneg_left he0.le (by norm_num) (by nlinarith)
  linarith

theorem bounded_sum_implies_family_bound {m : ℕ} {a : galois_weight_type L} (ha : SublatticeShiftAndTailConditions w sc c B m a) : ∀ τ, nonnegative_function_family_bound m (a τ) := by
  obtain ⟨-, -, g, -, -, h_mem_1067⟩ := ha
  exact fun τ => (h_mem_1067 τ).1

theorem prime_power_residue_condition_mono {P : Nat.Primes} {n : ℕ} {E : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)}
    {V : Unit → characteristic_locus → 𝓞 L} (h : w.prime_power_approximation_1 P n (sc.τ / 4) E V) : w.prime_power_approximation_1 P n sc.τ E V :=
  ⟨h.1, fun α τ' => (h.2 α τ').trans (by linarith [sc.tau_pos])⟩

open Classical in
theorem bounded_sum_abs_pair {m q : ℕ} [NeZero q] {a a' : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a)
    (ha' : SublatticeShiftAndTailConditions w sc c B m a') (idempotent_1 : SublatticeShiftAndTailConditions w sc c B m (a + a')) (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    (hX : siegel_uniformization_1 X) : dist (R.pow_100 (a + a') q X) (R.pow_100 a q X ⊞₂ R.pow_100 a' q X) ≤ 15 * sc.e := by
  obtain ⟨h_loc_6340, hIn, hn⟩ := ArithmeticVolume_6.configuration_map_normalization ha
  obtain ⟨-, -, M0⟩ := ArithmeticVolume_6.depth_approximation_condition R idempotent_1 hq hX
  obtain ⟨hy0, -, FreeGradedGenerators⟩ := ArithmeticVolume_6.depth_approximation_condition R ha hq hX
  obtain ⟨h_loc_1219, -, M2⟩ := ArithmeticVolume_6.depth_approximation_condition R ha' hq hX
  rw [hn] at M0 FreeGradedGenerators M2
  obtain ⟨hA, hC⟩ := GlobalMeasure_3.weighted_fiber_pair_estimate sc hIn h_loc_6340 hy0 h_loc_1219 (R.approx X ha hq hX) (R.approx X ha' hq hX)
  have he0 := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 / 100 := sc.linear_count_le_log_cube.trans (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power)
  have hM := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω M0 FreeGradedGenerators) M2) hC
  have hlo_102 : sc.ω.hol_101 (1 / 10 + 1 / 10 + 1 / 10 + sc.e) fun P =>
      dist (w.dist_le_of_rare_residue_error P (R.pow_100 (a + a') q X)) (w.dist_le_of_rare_residue_error P (R.pow_100 a q X ⊞₂ R.pow_100 a' q X)) ≤ 5 * sc.e := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω hM le_rfl ?_
    rintro P hP ⟨⟨⟨d0, d1⟩, d2⟩, d3⟩
    obtain ⟨E, hE⟩ := ArithmeticVolume_6.residue_value_ne_base hc idempotent_1 hq hX P hP
    have hle_121 := prime_power_residue_condition_mono (sc := sc) hE
    have e0 : dist (w.dist_le_of_rare_residue_error P (R.pow_100 (a + a') q X))
        (prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P m ((a + a') p.2) (E p)) ≤ sc.e := d0 E hle_121
    have e1 : dist (w.dist_le_of_rare_residue_error P (R.pow_100 a q X))
        (prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P m (a p.2) (E p)) ≤ sc.e := d1 E hle_121
    have e2 : dist (w.dist_le_of_rare_residue_error P (R.pow_100 a' q X))
        (prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P m (a' p.2) (E p)) ≤ sc.e := d2 E hle_121
    have hCA := NumberFieldMeasure_23.character_sum_of_uniform_family (w := w) P (bounded_sum_implies_family_bound ha) (bounded_sum_implies_family_bound ha') E (by convert hE.1)
    replace e0 : dist (w.dist_le_of_rare_residue_error P (R.pow_100 (a + a') q X))
        ((prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P m (a p.2) (E p)) ⊞₂
          (prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P m (a' p.2) (E p))) ≤ sc.e :=
      (congrArg (dist (w.dist_le_of_rare_residue_error P (R.pow_100 (a + a') q X))) hCA.symm).trans_le e0
    have h_loc_20796 := dist_translate_scaled_sum (w.dist_le_of_rare_residue_error P (R.pow_100 a q X)) (w.dist_le_of_rare_residue_error P (R.pow_100 a' q X))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P m (a p.2) (E p))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P m (a' p.2) (E p))
    have t1 := dist_triangle (w.dist_le_of_rare_residue_error P (R.pow_100 (a + a') q X))
      ((prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P m (a p.2) (E p)) ⊞₂
        (prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P m (a' p.2) (E p)))
      (w.dist_le_of_rare_residue_error P (R.pow_100 a q X) ⊞₂ w.dist_le_of_rare_residue_error P (R.pow_100 a' q X))
    have t2 := dist_triangle (w.dist_le_of_rare_residue_error P (R.pow_100 (a + a') q X)) (w.dist_le_of_rare_residue_error P (R.pow_100 a q X) ⊞₂ w.dist_le_of_rare_residue_error P (R.pow_100 a' q X))
      (w.dist_le_of_rare_residue_error P (R.pow_100 a q X ⊞₂ R.pow_100 a' q X))
    rw [dist_comm] at h_loc_20796 d3
    linarith
  have := weighted_fiber_estimate_transfer hIn h_loc_6340 (R.approx X idempotent_1 hq hX) hA le_rfl le_rfl le_rfl (by linarith) hlo_102
  linarith

open Classical in
theorem dist_scaled_weight_le {m q : ℕ} [NeZero q] {a : galois_weight_type L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c)
    (ha : SublatticeShiftAndTailConditions w sc c B m a) (h_loc_9485 : SublatticeShiftAndTailConditions w sc c B m (κ • a)) (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    (hX : siegel_uniformization_1 X) : dist (R.pow_100 (κ • a) q X) (κ • R.pow_100 a q X) ≤ 12 * sc.e := by
  obtain ⟨h_loc_6340, hIn, hn⟩ := ArithmeticVolume_6.configuration_map_normalization ha
  obtain ⟨-, -, M0⟩ := ArithmeticVolume_6.depth_approximation_condition R h_loc_9485 hq hX
  obtain ⟨-, -, FreeGradedGenerators⟩ := ArithmeticVolume_6.depth_approximation_condition R ha hq hX
  rw [hn] at M0 FreeGradedGenerators
  have hT := sc.hundred_le_thirtieth_power
  have he0 := sc.ramification_index_pos
  have hG : 100 ≤ sc.G := hT.trans sc.cubic_splitting_bound
  have hA := com_125.Field.Quantitative_1.FlatUltrafilterModel.weighted_fiber_estimate_smul_1 w (R.approx X ha hq hX) hκ (by linarith)
  have hM := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω M0 FreeGradedGenerators
  have hlo_102 : sc.ω.hol_101 (1 / 10 + 1 / 10) fun P =>
      dist (w.dist_le_of_rare_residue_error P (R.pow_100 (κ • a) q X)) (w.dist_le_of_rare_residue_error P (κ • R.pow_100 a q X)) ≤ 2 * sc.e := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω hM le_rfl ?_
    rintro P hP ⟨d0, d1⟩
    obtain ⟨E, hE⟩ := ArithmeticVolume_6.residue_value_ne_base hc ha hq hX P hP
    have hle_121 := prime_power_residue_condition_mono (sc := sc) hE
    have e0 : dist (w.dist_le_of_rare_residue_error P (R.pow_100 (κ • a) q X))
        (prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P m ((κ • a) p.2) (E p)) ≤ sc.e := d0 E hle_121
    have e1 : dist (w.dist_le_of_rare_residue_error P (R.pow_100 a q X))
        (prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P m (a p.2) (E p)) ≤ sc.e := d1 E hle_121
    have hCS := EquivariantMatrixBounds.uniform_prime_power_weight w P (bounded_sum_implies_family_bound ha) κ E (by convert hE.1)
    replace e0 : dist (w.dist_le_of_rare_residue_error P (R.pow_100 (κ • a) q X))
        (κ • prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P m (a p.2) (E p)) ≤ sc.e :=
      (congrArg (dist (w.dist_le_of_rare_residue_error P (R.pow_100 (κ • a) q X))) hCS.symm).trans_le e0
    rw [com_125.Field.Quantitative_1.FlatUltrafilterModel.residue_algebra_map_mul]
    have h_loc_19995 : dist (κ • w.dist_le_of_rare_residue_error P (R.pow_100 a q X))
        (κ • prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P m (a p.2) (E p)) ≤ sc.e := by
      refine (le_of_eq (Ari_102.MetricCone.dist_smul_smul κ _ _)).trans ?_
      have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
      exact (mul_le_of_le_one_left dist_nonneg hκ').trans e1
    exact (dist_triangle _ (κ • prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P m (a p.2) (E p))
      _).trans ((add_le_add e0 ((dist_comm _ _).trans_le h_loc_19995)).trans (by linarith))
  have h_loc_17865 : sc.e / sc.T ^ 2 ≤ sc.e / sc.T := div_le_div_of_nonneg_left he0.le (by linarith) (by nlinarith)
  have h_le_2615 : sc.G ≤ 100 * sc.G ^ 5 / sc.e := by
    have h1 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : sc.G ^ 5 ≤ sc.G ^ 5 / sc.e :=
      le_div_self (by positivity) he0 (sc.linear_count_le_log_cube.trans (by rw [div_le_one (by linarith)]; linarith))
    have h3 : 100 * sc.G ^ 5 / sc.e = 100 * (sc.G ^ 5 / sc.e) := by ring
    rw [h3]
    nlinarith
  have := weighted_fiber_estimate_transfer hIn h_loc_6340 (R.approx X h_loc_9485 hq hX) hA (by linarith) h_le_2615 h_loc_17865 (by norm_num) hlo_102
  linarith

theorem sum_galois_weight_estimate {ν : Type} [DecidableEq ν] {m q : ℕ} [NeZero q] {a : ν → galois_weight_type L} (hc : 1 ≤ c)
    (ha : ∀ i, SublatticeShiftAndTailConditions w sc c B m (a i)) (shear_error_le_max : ∀ s : Finset ν, SublatticeShiftAndTailConditions w sc c B m (∑ i ∈ s, a i))
    (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) (l : List ν) (hl : l.Nodup) :
    dist (R.pow_100 (l.map a).sum q X) ((l.map fun i => R.pow_100 (a i) q X).foldr (· ⊞₂ ·) 0) ≤
      15 * sc.e * l.length := by
  induction l with
  | nil => simp [R.zero q X]
  | cons i l ih =>
    have hl' : l.Nodup := (List.nodup_cons.1 hl).2
    have hS : SublatticeShiftAndTailConditions w sc c B m (l.map a).sum := by
      have h := shear_error_le_max l.toFinset
      rwa [List.sum_toFinset _ hl'] at h
    have hiS : SublatticeShiftAndTailConditions w sc c B m (a i + (l.map a).sum) := by
      have h := shear_error_le_max (i :: l).toFinset
      rwa [List.sum_toFinset _ hl, List.map_cons, List.sum_cons] at h
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, List.length_cons]
    have h1 := bounded_sum_abs_pair R hc (ha i) hS hiS hq hX
    have h2 := dist_translate_scaled_sum (R.pow_100 (a i) q X) (R.pow_100 (l.map a).sum q X) (R.pow_100 (a i) q X)
      ((l.map fun i => R.pow_100 (a i) q X).foldr (· ⊞₂ ·) 0)
    rw [dist_self, zero_add] at h2
    have h3 := dist_triangle (R.pow_100 (a i + (l.map a).sum) q X) (R.pow_100 (a i) q X ⊞₂ R.pow_100 (l.map a).sum q X)
      (R.pow_100 (a i) q X ⊞₂ (l.map fun i => R.pow_100 (a i) q X).foldr (· ⊞₂ ·) 0)
    have ih' := ih hl'
    push_cast
    linarith

theorem coordinate_extension_uniformization_2 {m q : ℕ} [NeZero q] {a a' : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (ha' : SublatticeShiftAndTailConditions w sc c B m a')
    (idempotent_1 : SublatticeShiftAndTailConditions w sc c B m (a + a')) (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    dist (R.pow_100 (a + a') q X) (R.pow_100 a q X ⊞₂ R.pow_100 a' q X) ≤ sc.e * sc.T ^ 2 := by
  have h := bounded_sum_abs_pair R hc ha ha' idempotent_1 hq hX
  have hT := sc.hundred_le_thirtieth_power
  have he := sc.ramification_index_pos
  have polynomial_relation_iff : (15 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith

theorem uniformization_distance_bound {m q : ℕ} [NeZero q] {a : galois_weight_type L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a)
    (h_loc_9485 : SublatticeShiftAndTailConditions w sc c B m (κ • a)) (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    dist (R.pow_100 (κ • a) q X) (κ • R.pow_100 a q X) ≤ sc.e * sc.T ^ 2 := by
  have h := dist_scaled_weight_le R hκ hc ha h_loc_9485 hq hX
  have hT := sc.hundred_le_thirtieth_power
  have he := sc.ramification_index_pos
  have polynomial_relation_iff : (12 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith

theorem bounded_partial_sum_estimate {ν : Type} [Fintype ν] {m q : ℕ} [NeZero q] {a : ν → galois_weight_type L}
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, SublatticeShiftAndTailConditions w sc c B m (a i)) (hs : SublatticeShiftAndTailConditions w sc c B m (∑ i, a i))
    (shear_error_le_max : ∀ s : Finset ν, SublatticeShiftAndTailConditions w sc c B m (∑ i ∈ s, a i))
    (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    dist (R.pow_100 (∑ i, a i) q X) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a i) q X) ≤ sc.e * sc.T ^ 2 := by
  classical
  have h := sum_galois_weight_estimate R hc ha shear_error_le_max hq hX (Finset.univ : Finset ν).toList (Finset.nodup_toList _)
  rw [Finset.sum_map_toList, Finset.length_toList, Finset.card_univ] at h
  have hb : (prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a i) q X) =
      (((Finset.univ : Finset ν).toList.map fun i => R.pow_100 (a i) q X).foldr (· ⊞₂ ·) 0) := rfl
  rw [hb]
  have hT := sc.hundred_le_thirtieth_power
  have he := sc.ramification_index_pos
  have h1 : 15 * sc.e * (Fintype.card ν : ℝ) ≤ 15 * sc.e * sc.T := mul_le_mul_of_nonneg_left hν (by positivity)
  have hp : 0 ≤ sc.e * sc.T := by positivity
  have h2 : 15 * sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show (15 : ℝ) ≤ sc.T by linarith) hp
    nlinarith
  refine h.trans ?_
  linarith

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.FinitePlaceMeasure_1
