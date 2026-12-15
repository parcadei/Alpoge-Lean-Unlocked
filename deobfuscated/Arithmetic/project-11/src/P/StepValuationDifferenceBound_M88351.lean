import P.CutoffDistLeOfRowBounds_M60317
import P.ContDiffClmApplyOfContDiff_M96521
import P.SiegelUniformizationOfFamily_M15248
import P.AdBracketEigenvalueAdd_M17587
import P.PrimeFinsetPrinciple_M48787

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

private theorem normalized_weight_mod_unit {ι : Type} {dep : ι → ℕ} {N q : ℕ}
    (hq : IsUnit (q : ZMod N)) (InvolutionPreservingRepresentation : ι → ℕ) (z : ι → ℤ) (E : NormalizedWeightCoordinates dep → characteristic_locus → ZMod N) :
    residue_linear_combination_2 q InvolutionPreservingRepresentation z E = fun α ω =>
      ((if α.2 then hq.unit ^ InvolutionPreservingRepresentation (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
        G.coordinate_translation (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [residue_linear_combination_2, G.coordinate_translation, G.exists_fraction_of_adjoin_eq]

private theorem step_valuation_difference_bound {L : Type*} [CompleteValuedLattice L] (w : Mri_100 L) (x x' : ℝ) :
    Con_101.is_term_conditional_prod (w.step x) (w.step x') ≤ |Con_101.val (w.step x) - Con_101.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [Con_101.controlled_product_with_indicator_comm, Con_101.relative_value_eq_sub_of_le (w.anti h)]
    exact le_abs_self _
  · rw [Con_101.relative_value_eq_sub_of_le (w.anti h), abs_sub_comm]
    exact le_abs_self _

private theorem inverse_power_sum_le (Q : ℝ) (hQ : 100 ≤ Q) :
    8 / Q ^ 34 + 4 / Q ^ 35 ≤ 1 / Q ^ 32 := by
  have h0 : 0 < Q := by linarith
  have h_loc_21546 : 8 * Q + 4 ≤ Q ^ 3 := by nlinarith [mul_le_mul hQ hQ (by norm_num) h0.le]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  calc (8 * Q ^ 35 + Q ^ 34 * 4) * Q ^ 32 = (8 * Q + 4) * Q ^ 66 := by ring
    _ ≤ Q ^ 3 * Q ^ 66 := by gcongr
    _ = 1 * (Q ^ 34 * Q ^ 35) := by ring

namespace PrimeTestData
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimeTestData K dep τ)

private theorem quarter_le_sum_weights (hs : BoundedGeneratorDepths K dep τ) {κ : ℝ} (hκ : 0 ≤ κ)
    {s t : FilteredNilpotentGenerators dep → ℝ≥0} (hw : filtration_weight_comparison s t) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * sum_100 (NormalizedWeightCoordinates dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * sum_100 (NormalizedWeightCoordinates dep) n κ x y * G.wt dep s t y :=
    fun x y => by
      have : 0 ≤ sum_100 (NormalizedWeightCoordinates dep) n κ x y := by unfold sum_100; split_ifs <;> positivity
      positivity
  obtain ⟨β, hβ⟩ := hw.2
  have hj := G.generator_depth_lt (fun l => (hs.depth_bounds l).2) β
  obtain ⟨x₀, hx₀, hg⟩ : ∃ x₀ : NormalizedWeightCoordinates dep × Fin n, 1 / 2 ≤ G.wt (n := n) dep s t x₀ ∧
      κ ≤ sum_100 (NormalizedWeightCoordinates dep) n κ x₀ x₀ := by
    have hg : ∀ b, κ ≤ sum_100 (NormalizedWeightCoordinates dep) n κ ((β, b), ⟨_, hj⟩) ((β, b), ⟨_, hj⟩) := fun b => by
      simp [sum_100]; nlinarith
    rcases hβ with hβ | hβ
    exacts [⟨((β, false), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩,
      ⟨((β, true), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩]
  have hdiag := (Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ x₀)).trans
    (Finset.single_le_sum (f := fun x => ∑ y, _) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
      (Finset.mem_univ x₀))
  have hx : (1 / 2 : ℝ) ≤ G.wt (n := n) dep s t x₀ := by exact_mod_cast hx₀
  nlinarith [mul_le_mul hx hx (by norm_num) (by linarith)]

theorem weighted_residue_of_bounded_depth (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (N c : ℕ) (z : ι → ℤ)
    (s t : FilteredNilpotentGenerators dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b δ : ℝ) (hN : 0 < N) (hw : filtration_weight_comparison s t)
    (hy : K.weighted_residue_condition_1 (G.exists_fraction_of_adjoin_eq dep z a.frame) ((N : ℝ≥0) • G.wt dep s t) y (N * K.number_field_rank_parameter 52) 90 c)
    (hl : |(l : ℝ) / N - b| ≤ δ) :
    a.period_derivation_condition (y.step l) (a.normalized_weight_vector z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.prime_sum_constant)
      (c + 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := auxiliary_arithmetic_condition_holds
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_loc_17465, h_loc_19944, -, h_loc_19003⟩ := PrimeIndexedFamilies.prime_finset_principle
  obtain ⟨h_arg_7523, B, hB, hT⟩ := hy
  obtain ⟨h_loc_999, exists_weighted_homogeneous_monic_relation⟩ := h_arg_7523.con_101 h l
  have homogeneous_pred := h.prime_constant_pos
  refine ⟨h_loc_999, ?_, insert a.q B, ?_, fun P hP h_loc_24806 => ?_⟩
  · have h_loc_18083 : (100 : ℝ) ≤ K.D₀ := by
      have := h.hundred_mul_pow_le_pow (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (h.scale_power_mul_succ_le.trans h.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [h.one_le_mu]
  rw [Finset.mem_insert, not_or] at h_loc_24806
  refine ⟨h_loc_24806.1, fun E hE => ?_⟩
  set E' : NormalizedWeightCoordinates dep → characteristic_locus → ZMod ((P : ℕ) ^ n) :=
    fun α ω => G.coordinate_translation (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ n))) (fun α => E α ω) α
  have hle_121 : modular_event_bound ((P : ℕ) ^ n) (G.exists_fraction_of_adjoin_eq dep z a.frame) E' (90 * K.π) :=
    hH _ a.frame E _ (G.exists_fraction_of_adjoin_eq dep z a.frame) (G.coordinate_translation fun l => (z l : ZMod ((P : ℕ) ^ n))) hE
      (G.witt_coordinate_hom_surjective _) fun ω => by
        funext ⟨β, b⟩
        cases b <;> simp [G.coordinate_translation, G.exists_fraction_of_adjoin_eq]
  have hdy :
      dist (A.map_105 P y) (K.level.exists_nonsingular_derivative_matrix P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * K.number_field_rank_parameter 52 :=
    hT P hP h_loc_24806.2 E' (by exact_mod_cast hle_121)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun e => h_loc_24806.1 (Subtype.ext e.symm)
  have h_loc_1570 : siegel_uniformization_1 fun ω α => residue_linear_combination_2 (a.q : ℕ) a.exponents_1 z E α ω :=
    siegel_uniformization_of_family _ z E hq hE.1
  have hunit : K.level.exists_nonsingular_derivative_matrix P (residue_linear_combination_2 (a.q : ℕ) a.exponents_1 z E) (G.wt dep s t) =
      K.level.exists_nonsingular_derivative_matrix P E' (G.wt dep s t) := by
    rw [normalized_weight_mod_unit hq]
    exact K.level.local_estimate P hP E' _ _ hle_121.1
  set w := K.level.weight_eq P (residue_linear_combination_2 (a.q : ℕ) a.exponents_1 z E) (G.wt dep s t)
  have h_loc_19040 : dist w (K.level.exists_nonsingular_derivative_matrix P E' (G.wt dep s t)) ≤
      K.level.prime_scale * ∑ x, (G.wt (n := n) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.level.local_bound_1 P hP _ _ h_loc_1570
  have lie_103 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h_le_1119 : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with h_arg_1939
  have hzs : K.level.exists_nonsingular_derivative_matrix P E' (G.wt dep s t) =
      (N : ℝ≥0)⁻¹ • K.level.exists_nonsingular_derivative_matrix P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.level.local_bound P hP).smul E' _ _ hle_121.1, inv_smul_smul₀ h_le_1119.ne']
  have exists_normalized_moment_derivative : dist (A.map_105 P y') (K.level.exists_nonsingular_derivative_matrix P E' (G.wt dep s t)) ≤ K.number_field_rank_parameter 52 := by
    rw [hzs, h_arg_1939, DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.map_105 P y) (K.level.exists_nonsingular_derivative_matrix P E' ((N : ℝ≥0) • G.wt dep s
        t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.number_field_rank_parameter 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.number_field_rank_parameter 52 := by push_cast; field_simp
  set e := K.number_field_rank_parameter 52 + K.level.prime_scale * ∑ x, (G.wt (n := n) dep s t x : ℝ) with h_arg_11472
  have has_deriv_at_linear_mul_difference : dist (A.map_105 P y') w ≤ e := by
    linarith [dist_triangle (A.map_105 P y') (K.level.exists_nonsingular_derivative_matrix P E' (G.wt dep s t)) w, dist_comm w
      (K.level.exists_nonsingular_derivative_matrix P E' (G.wt dep s t))]
  have hex := K.level.isExact P hP
  have hnorm : w.exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 (isi_100 w ^ 2).toNNReal :=
    hex.normal _ _ h_loc_1570
  set v : ℝ≥0 := (isi_100 w ^ 2).toNNReal with h_arg_12360
  obtain ⟨hκ₁, hκ₂, -⟩ := h.int_to_lex_product
  have wed_100 : K.prime_sum_constant ^ 2 / 12 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have h_loc_3952 : isi_100 w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) *
        sum_100 (NormalizedWeightCoordinates dep) n K.level.κ' x y * G.wt dep s t y := by
      rw [← MetricCone.pairing_self_eq_norm_sq]
      exact hz.gram _ _ _ h_loc_1570
    rw [h_arg_12360, Real.coe_toNNReal _ (sq_nonneg _), h_loc_3952]
    linarith [quarter_le_sum_weights hs (K.level.parameter_nonneg_4.trans hκ₂) hw]
  have height_cons_one_le_sum : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) wed_100
  have h_lt_791 : 0 < v := by exact_mod_cast height_cons_one_le_sum
  have hsq : K.prime_sum_constant / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul height_cons_one_le_sum.le]
    exact Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
  have h_le_1978 : K.prime_sum_constant / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rwa [mul_comm (2 * Real.pi), Real.sqrt_mul height_cons_one_le_sum.le]
  have exists_square_parameter_configuration : y'.step ((l : ℝ) / N) = y.step l := by
    rw [h_arg_1939, Mri_100.smul_step_bounds (inv_ne_zero h_le_1119.ne')]
    congr 1
    push_cast
    field_simp
  have hr := h.log_scale_pos 35
  have hR := h_loc_19003 A P y' w v e (K.number_field_rank_parameter 35) ((l : ℝ) / N) h_lt_791 hr hnorm has_deriv_at_linear_mul_difference
  rw [exists_square_parameter_configuration] at hR
  have hshift : Con_101.is_term_conditional_prod (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * δ / K.prime_sum_constant := by
    refine (step_valuation_difference_bound w _ _).trans ?_
    rw [h_loc_19944 _ w v h_lt_791 hnorm, h_loc_19944 _ w v h_lt_791 hnorm]
    refine (h_loc_17465 _ _ _ (Real.sqrt_pos.2 height_cons_one_le_sum)).trans ?_
    have hδ : 0 ≤ δ := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) homogeneous_pred]
    nlinarith [mul_le_mul_of_nonneg_left hsq hδ, mul_le_mul_of_nonneg_right hl homogeneous_pred.le]
  have he : e ≤ 2 * K.number_field_rank_parameter 52 := by
    have h_loc_18941 := (prime_cutoff_weight_bounds h hs 1 s t hw.1).2
    have h_le_2297 : 100 * K.number_field_rank_parameter 60 ≤ K.number_field_rank_parameter 52 := h.hundred_mul_scale_le (by norm_num)
    have hX : K.level.prime_scale * (K.Q : ℝ) ≤ K.number_field_rank_parameter 60 :=
      le_trans (mul_le_mul_of_nonneg_left (by nlinarith [h.one_le_scale_q]) h.level_bounds_1.1) h.level_bounds_1.2
    have := mul_le_mul_of_nonneg_left h_loc_18941 h.level_bounds_1.1
    rw [h_arg_11472]
    linarith [(h.log_scale_pos 60).le]
  have h_loc_12721 : e / K.number_field_rank_parameter 35 ≤ 2 / (K.Q : ℝ) ^ 17 := by
    rw [div_le_div_iff₀ hr (h.q_pow_pos 17)]
    have := h.pow_mul_log_bound_shift (a := 17) (i := 35) (j := 52) rfl
    linarith [mul_le_mul_of_nonneg_right he (h.q_pow_pos 17).le]
  have h_le_7863 : 2 * (e / K.number_field_rank_parameter 35) ^ 2 ≤ 8 / (K.Q : ℝ) ^ 34 := by
    have he0 : 0 ≤ e / K.number_field_rank_parameter 35 := div_nonneg (dist_nonneg.trans has_deriv_at_linear_mul_difference) hr.le
    have h1 := pow_le_pow_left₀ he0 h_loc_12721 2
    rw [show (2 / (K.Q : ℝ) ^ 17) ^ 2 = 4 / (K.Q : ℝ) ^ 34 by rw [div_pow, ← pow_mul]; norm_num]
      at h1
    rw [show 8 / (K.Q : ℝ) ^ 34 = 2 * (4 / (K.Q : ℝ) ^ 34) by ring]
    linarith
  have h_loc_1568 : 2 * K.number_field_rank_parameter 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h_le_1978) (h.q_pow_pos 35)]
    have := h.pow_mul_log_bound_shift (a := 35) (i := 0) (j := 35) rfl
    rw [LevelParameters.log_bound_zero] at this
    linarith
  have h_loc_18716 := inverse_power_sum_le (K.Q : ℝ) h.hundred_le_q
  calc Con_101.is_term_conditional_prod (A.red P (y.step l)) (w.step b)
      ≤ Con_101.is_term_conditional_prod (A.red P (y.step l)) (w.step ((l : ℝ) / N)) +
          Con_101.is_term_conditional_prod (w.step ((l : ℝ) / N)) (w.step b) := Con_101.symm_rel_triangle _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.prime_sum_constant := by linarith

end PrimeTestData

end ExplicitBounds_1.RationalUltrascale
