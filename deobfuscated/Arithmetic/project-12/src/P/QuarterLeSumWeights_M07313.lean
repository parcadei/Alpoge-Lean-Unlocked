import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878
import P.AdBracketEigenvalueAdd_M17587

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem fraction_modular_condition (hH : modular_measure_condition_2) {dep : ι → ℕ} (N : ℕ) [NeZero N] (z : ι → ℤ) (F : NormalizedWeightCoordinates dep → augmented_index_sum)
    (E : NormalizedWeightCoordinates dep → characteristic_locus → ZMod N) (p : ℝ) (hE : modular_observable_condition N F E p) :
    modular_observable_condition N (G.exists_fraction_of_adjoin_eq dep z F) (fun α ω => G.coordinate_translation (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α) p :=
  hH N F E p (G.exists_fraction_of_adjoin_eq dep z F) (G.coordinate_translation fun l => (z l : ZMod N)) hE (G.witt_coordinate_hom_surjective _) fun ω => by
    funext ⟨β, b⟩
    cases b <;> simp [G.coordinate_translation, G.exists_fraction_of_adjoin_eq]

theorem modular_weighted_product_identity {dep : ι → ℕ} {N q : ℕ} (hq : IsUnit (q : ZMod N)) (InvolutionPreservingRepresentation : ι → ℕ) (z : ι → ℤ)
    (E : NormalizedWeightCoordinates dep → characteristic_locus → ZMod N) :
    shear_residue_pair q InvolutionPreservingRepresentation z E = fun α ω => ((if α.2 then hq.unit ^ InvolutionPreservingRepresentation (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
      G.coordinate_translation (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [shear_residue_pair, G.coordinate_translation, G.exists_fraction_of_adjoin_eq]

theorem quarter_le_sum_weights {n : ℕ} {dep : ι → ℕ} (h_linIndep_45 : ∀ l, dep l ≤ n) (κ : ℝ) (hκ : 0 ≤ κ)
    (s t : FilteredNilpotentGenerators dep → ℝ≥0) (β : FilteredNilpotentGenerators dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * sum_100 (NormalizedWeightCoordinates dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * sum_100 (NormalizedWeightCoordinates dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ sum_100 (NormalizedWeightCoordinates dep) n κ x y := by
      unfold sum_100
      split_ifs <;> positivity
    positivity
  have hj : G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β < n := G.generator_depth_lt h_linIndep_45 β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * sum_100 (NormalizedWeightCoordinates dep) n κ x y * G.wt dep s t y := by
    intro b u hu valuation_polynomial_data
    set x₀ : NormalizedWeightCoordinates dep × Fin n := ((β, b), ⟨G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, valuation_polynomial_data]
    have hg : sum_100 (NormalizedWeightCoordinates dep) n κ x₀ x₀ = ((G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β : ℕ) + 1) * κ := by
      simp [sum_100, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    calc κ / 4 ≤ (u : ℝ) * (((G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β : ℕ))])
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * sum_100 (NormalizedWeightCoordinates dep) n κ x₀ x₀ * G.wt dep s t x₀ := by rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * sum_100 (NormalizedWeightCoordinates dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) * sum_100 (NormalizedWeightCoordinates dep) n κ x y *
            G.wt dep s t y) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y) (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

theorem step_valuation_difference_bound {L : Type*} [CompleteValuedLattice L] (w : Mri_100 L) (x x' : ℝ) :
    Con_101.is_term_conditional_prod (w.step x) (w.step x') ≤ |Con_101.val (w.step x) - Con_101.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [Con_101.controlled_product_with_indicator_comm, Con_101.relative_value_eq_sub_of_le (w.anti h)]
    exact le_abs_self _
  · rw [Con_101.relative_value_eq_sub_of_le (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem modular_finset_property : finite_model_condition := by
  intro logarithmic_bound_data projective_residue_product_formula h_arg_12429 box_index_data A d n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := logarithmic_bound_data.var
  obtain ⟨-, -, -, -, -, -, -, -, -, h_loc_17465, h_loc_19944, -, h_loc_19003⟩ := logarithmic_bound_data.steps
  have hM := h_arg_12429 K hK
  have hG := projective_residue_product_formula K dep τ hK hS
  obtain ⟨h_arg_7523, B, hB, hT⟩ := hy
  obtain ⟨h_loc_999, exists_weighted_homogeneous_monic_relation⟩ := hM.step c y l h_arg_7523
  have homogeneous_pred := hK.eventually_lambda_pos
  have hQ := hK.re_quadratic_form_pos
  unfold PrimeTestData.weighted_residue_bound ThresholdIndexedPath.hol_101
  refine ⟨h_loc_999, ?_, insert a.q B, ?_, fun P hP h_loc_24806 => ?_⟩
  · have h_loc_18083 : (100 : ℝ) ≤ K.D₀ := by
      have := hK.mul_pow_le_of_mul_le (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.scale_power_mul_succ_le.trans hK.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [hK.one_le_mu]
  rw [Finset.mem_insert, not_or] at h_loc_24806
  refine ⟨h_loc_24806.1, fun E hE => ?_⟩
  set E' : NormalizedWeightCoordinates dep → characteristic_locus → ZMod ((P : ℕ) ^ n) := fun α ω => G.coordinate_translation (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ n))) (fun α => E α ω) α with h_arg_9805
  have hle_121 : modular_observable_condition ((P : ℕ) ^ n) (G.exists_fraction_of_adjoin_eq dep z a.F) E' (90 * K.π) := fraction_modular_condition hH _ z a.F E _ hE
  have hdy : dist (A.map_105 P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * K.eval_append_rename_right 52 :=
    hT P hP h_loc_24806.2 E' (by exact_mod_cast hle_121)
  have eva_108 : (a.q : ℕ) ≠ (P : ℕ) := fun e => h_loc_24806.1 (Subtype.ext e.symm)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 eva_108))
  have h_loc_1570 : siegel_uniformization_1 fun ω α => shear_residue_pair (a.q : ℕ) a.InvolutionPreservingRepresentation z E α ω := (box_index_data _ _ a.InvolutionPreservingRepresentation z E hq).1 hE.1
  have hunit : K.S.ζ P (shear_residue_pair (a.q : ℕ) a.InvolutionPreservingRepresentation z E) (G.wt dep s t) = K.S.ζ P E' (G.wt dep s t) := by
    rw [modular_weighted_product_identity hq]
    exact K.S.unit P hP E' _ _ hle_121.1
  set w := K.S.ζ' P (shear_residue_pair (a.q : ℕ) a.InvolutionPreservingRepresentation z E) (G.wt dep s t) with h_arg_5646
  have h_loc_19040 : dist w (K.S.ζ P E' (G.wt dep s t)) ≤ K.S.residue_coordinate_1 * ∑ x, (G.wt (n := n) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.S.mab_100 P hP _ _ h_loc_1570
  have h_le_1119 : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with h_arg_1939
  have hzs : K.S.ζ P E' (G.wt dep s t) = (N : ℝ≥0)⁻¹ • K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.S.moment_bounds_of_normalization P hP).smul E' _ _ hle_121.1, inv_smul_smul₀ h_le_1119.ne']
  have exists_normalized_moment_derivative : dist (A.map_105 P y') (K.S.ζ P E' (G.wt dep s t)) ≤ K.eval_append_rename_right 52 := by
    rw [hzs, h_arg_1939, DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.map_105 P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.eval_append_rename_right 52) := mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.eval_append_rename_right 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  set e := K.eval_append_rename_right 52 + K.S.residue_coordinate_1 * ∑ x, (G.wt (n := n) dep s t x : ℝ) with h_arg_11472
  have has_deriv_at_linear_mul_difference : dist (A.map_105 P y') w ≤ e := by
    calc dist (A.map_105 P y') w ≤ dist (A.map_105 P y') (K.S.ζ P E' (G.wt dep s t)) + dist (K.S.ζ P E' (G.wt dep s t)) w :=
          dist_triangle _ _ _
      _ ≤ e := by rw [dist_comm] at h_loc_19040; linarith
  have hex := K.S.exact P hP
  have hnorm : w.exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 (isi_100 w ^ 2).toNNReal := hex.normal _ _ h_loc_1570
  set v : ℝ≥0 := (isi_100 w ^ 2).toNNReal with h_arg_12360
  have wed_100 : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have h_loc_3952 : isi_100 w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * sum_100 (NormalizedWeightCoordinates dep) n K.S.κ' x y * G.wt dep s t y := by
      rw [← MetricCone.pairing_self_eq_norm_sq]
      exact hz.gram _ _ _ h_loc_1570
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := quarter_le_sum_weights (fun l => (hS.depth_bounds_1 l).2) K.S.κ' (K.S.parameter_nonneg_4.trans hK.exists_integral_lift_of_integer.2.1) s t β hβ
    rw [h_arg_12360, Real.coe_toNNReal _ (sq_nonneg _), h_loc_3952]
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := hK.exists_integral_lift_of_integer
    linarith
  have height_cons_one_le_sum : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) wed_100
  have h_lt_791 : 0 < v := by exact_mod_cast height_cons_one_le_sum
  have hsq : K.lam / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul height_cons_one_le_sum.le]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have h_le_1978 : K.lam / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul height_cons_one_le_sum.le]
    exact hsq
  have exists_square_parameter_configuration : y'.step ((l : ℝ) / N) = y.step l := by
    rw [h_arg_1939, Mri_100.smul_step_bounds (inv_ne_zero h_le_1119.ne')]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hr := hK.scale_function_pos 35
  have hR := h_loc_19003 A P y' w v e (K.eval_append_rename_right 35) ((l : ℝ) / N) h_lt_791 hr hnorm has_deriv_at_linear_mul_difference
  rw [exists_square_parameter_configuration] at hR
  have hshift : Con_101.is_term_conditional_prod (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (step_valuation_difference_bound w _ _).trans ?_
    rw [h_loc_19944 _ w v h_lt_791 hnorm, h_loc_19944 _ w v h_lt_791 hnorm]
    refine (h_loc_17465 _ _ _ (Real.sqrt_pos.2 height_cons_one_le_sum)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) homogeneous_pred]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl homogeneous_pred.le]
  have he : e ≤ 2 * K.eval_append_rename_right 52 := by
    have hs := (hG.bounded_weight_comparison_1 1 s t hw.1).2
    have h_le_2297 : 100 * K.eval_append_rename_right 60 ≤ K.eval_append_rename_right 52 := hK.hundred_mul_later_le_earlier (by norm_num)
    have h_loc_3705 := hK.one_le_scale_q
    have hX : K.S.residue_coordinate_1 * (K.Q : ℝ) ≤ K.eval_append_rename_right 60 := by
      refine le_trans ?_ hK.residue_coordinate_1.2
      have : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this hK.residue_coordinate_1.1
    have : K.S.residue_coordinate_1 * ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ K.S.residue_coordinate_1 * (2 * K.Q) := mul_le_mul_of_nonneg_left hs hK.residue_coordinate_1.1
    rw [h_arg_11472]
    linarith [(hK.scale_function_pos 60).le]
  have h_loc_12721 : e / K.eval_append_rename_right 35 ≤ 2 / (K.Q : ℝ) ^ 17 := by
    rw [div_le_div_iff₀ hr (hK.prime_pow_pos 17)]
    have := hK.scale_pow_mul_shift (a := 17) (i := 35) (j := 52) rfl
    have h2 := mul_le_mul_of_nonneg_right he (hK.prime_pow_pos 17).le
    linarith
  have h_le_7863 : 2 * (e / K.eval_append_rename_right 35) ^ 2 ≤ 8 / (K.Q : ℝ) ^ 34 := by
    have he0 : 0 ≤ e / K.eval_append_rename_right 35 := div_nonneg (le_trans dist_nonneg has_deriv_at_linear_mul_difference) hr.le
    have h1 := pow_le_pow_left₀ he0 h_loc_12721 2
    have h2 : (2 / (K.Q : ℝ) ^ 17) ^ 2 = 4 / (K.Q : ℝ) ^ 34 := by rw [div_pow, ← pow_mul]; norm_num
    rw [h2] at h1
    have h3 : 8 / (K.Q : ℝ) ^ 34 = 2 * (4 / (K.Q : ℝ) ^ 34) := by ring
    rw [h3]
    linarith
  have h_loc_1568 : 2 * K.eval_append_rename_right 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h_le_1978) (hK.prime_pow_pos 35)]
    have h1 := hK.scale_pow_mul_shift (a := 35) (i := 0) (j := 35) rfl
    rw [BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1] at h1
    linarith
  have h_loc_18716 : 8 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.prime_pow_pos 32
    have h_loc_4531 : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have h_loc_18621 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have h_le_3344 : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.hundred_le_scale_1 hK.hundred_le_scale_1 (by norm_num) hQ.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have h_loc_21546 : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul h_le_3344 hK.hundred_le_scale_1 (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [h_loc_4531, h_loc_18621, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 8 / (K.Q : ℝ) ^ 2 ≤ 8 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_le_3344
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_loc_21546
    linarith
  show Con_101.is_term_conditional_prod (A.red P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc Con_101.is_term_conditional_prod (A.red P (y.step l)) (w.step b)
      ≤ Con_101.is_term_conditional_prod (A.red P (y.step l)) (w.step ((l : ℝ) / N)) + Con_101.is_term_conditional_prod (w.step ((l : ℝ) / N)) (w.step b) :=
        Con_101.symm_rel_triangle _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end w_arith.E.RationalUltrascale
