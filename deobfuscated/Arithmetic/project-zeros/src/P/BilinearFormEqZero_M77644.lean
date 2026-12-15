module
public import P.SiegelScaleEstimate_M48164
public import P.UniformizationAddLeft_M43040
public import P.SumIteratesEqIterateSum_M44202
public import P.EventFunctionalMono_M01626
public import P.FinsetSumCharacterCongr_M81169
public import P.SqLeSumNormPowSq_M04517
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.LieRepresentationOfAdjointGeneration_M73837
public import P.DistAddRight_M67763

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.configuration_space
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone Had_100 ExtendedRiemannHypothesis_1.Full_1

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem equivariant_sum_coordinates {K : Type} [Field K] {W : NormalizedMeasureAction K} {m : ℕ} [NeZero m] (θ : ℝ≥0)
    {yp : (characteristic_locus → σ → ZMod m) → W.M.F} (hy : Eqv yp) :
    Eqv fun E : characteristic_locus → σ → ZMod m => prime_power_fiber_scaling_finset_sum Finset.univ (fun α => θ • witt_lift_matrix_condition W fun o => E o α) ⊞₂ yp E := by
  intro g E hE
  simp only
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.action_map_add, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, smul_finset_sum_character_1,
    hy g E hE]
  congr 1
  refine finset_sum_character_congr_1 fun α _ => ?_
  rw [smul_comm, smul_local_observable g (Loc.smooth_curve_pair_function hE.1 fun o o' h => by rw [h])]
  rfl

private theorem bilinear_form_eq_zero_1 {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {Γ Δ : Type} {Z : characteristic_locus → Γ}
    {Z' : characteristic_locus → Δ} (h : Indep Z Z') {N u : W.M.F} (hN : mem_polar_cone_1 N) (h_loc_23878 : bou_100 Z N) (hu : bou_100 Z' u) : matrix_family_bilinear_form N u = 0 := by
  have e := PrimeAverages.pairing_add_of_indep h hN h_loc_23878 (ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z') hu
  rwa [box_zero_eq_top, bilinear_form_zero_left] at e

private theorem bounded_parameter_comparison {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {Γ Δ : Type} {Z : characteristic_locus → Γ}
    {Z' : characteristic_locus → Δ} (h : Indep Z Z') {N a M y : W.M.F} (hN : mem_polar_cone_1 N) (h_loc_23878 : bou_100 Z N) (ha : bou_100 Z' a)
    (hM : bou_100 Z' M) (hy : bou_100 Z' y) : a ⊞₂ ((M ⊞₂ N) ⊞₂ y) = N ⊞₂ (a ⊞₂ (M ⊞₂ y)) := by
  have hz : bou_100 Z' (M ⊞₂ y) := ModularMeasure_3.exists_uniform_witt_bound_1 hM hy
  have s1 : (M ⊞₂ N) ⊞₂ y = N ⊞₂ (M ⊞₂ y) := by
    have c1 : matrix_family_bilinear_form y (N ⊞₂ M) ≤ matrix_family_bilinear_form y N + matrix_family_bilinear_form y M := by
      rw [matrix_family_pairing_comm y (N ⊞₂ M), PrimeAverages.pairing_add_of_indep h hN h_loc_23878 hM hy, matrix_family_pairing_comm y N,
        bilinear_form_eq_zero_1 h hN h_loc_23878 hy, matrix_family_pairing_comm M y]
      linarith
    have c2 : matrix_family_bilinear_form N (y ⊞₂ M) ≤ matrix_family_bilinear_form N y + matrix_family_bilinear_form N M := by
      rw [bilinear_form_eq_zero_1 h hN h_loc_23878 (ModularMeasure_3.exists_uniform_witt_bound_1 hy hM), bilinear_form_eq_zero_1 h hN h_loc_23878 hy,
        bilinear_form_eq_zero_1 h hN h_loc_23878 hM]
      norm_num
    calc (M ⊞₂ N) ⊞₂ y = y ⊞₂ (N ⊞₂ M) := by rw [binary_sum_comm, binary_sum_comm M N]
      _ = N ⊞₂ (y ⊞₂ M) := Top.add_left_comm_of_bilinear c1     c2
      _ = N ⊞₂ (M ⊞₂ y) := by rw [binary_sum_comm y M]
  rw [s1]
  have c1 : matrix_family_bilinear_form a (N ⊞₂ (M ⊞₂ y)) ≤ matrix_family_bilinear_form a N + matrix_family_bilinear_form a (M ⊞₂ y) := by
    rw [matrix_family_pairing_comm a (N ⊞₂ _), PrimeAverages.pairing_add_of_indep h hN h_loc_23878 hz ha, matrix_family_pairing_comm a N,
      bilinear_form_eq_zero_1 h hN h_loc_23878 ha, matrix_family_pairing_comm (M ⊞₂ y) a]
    linarith
  have c2 : matrix_family_bilinear_form N (a ⊞₂ (M ⊞₂ y)) ≤ matrix_family_bilinear_form N a + matrix_family_bilinear_form N (M ⊞₂ y) := by
    rw [bilinear_form_eq_zero_1 h hN h_loc_23878 (ModularMeasure_3.exists_uniform_witt_bound_1 ha hz), bilinear_form_eq_zero_1 h hN h_loc_23878 ha, bilinear_form_eq_zero_1 h hN h_loc_23878 hz]
    norm_num
  exact Top.add_left_comm_of_bilinear c1 c2

private theorem bounded_parameters_pair {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {Γ Δ : Type} {Z : characteristic_locus → Γ}
    {Z' : characteristic_locus → Δ} (h : Indep Z Z') {N u v : W.M.F} (hN : mem_polar_cone_1 N) (h_loc_23878 : bou_100 Z N) (hu : bou_100 Z' u)
    (wed_100 : bou_100 Z' v) : dist (N ⊞₂ u) (N ⊞₂ v) = dist u v := by
  rw [binary_sum_comm N u, binary_sum_comm N v]
  refine dist_add_right_2 ?_
  rw [bilinear_form_eq_zero_1 h hN h_loc_23878 (ModularMeasure_3.exists_uniform_witt_bound_1 hu wed_100), bilinear_form_eq_zero_1 h hN h_loc_23878 hu, bilinear_form_eq_zero_1 h hN h_loc_23878 wed_100]
  norm_num

private theorem constant_weight_eq_smul {K : Type} [Field K] (W : NormalizedMeasureAction K) {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {Z : characteristic_locus → ∀ α, Γ α} (int_109 : siegel_uniformization_1 Z) (θ : ℝ≥0) :
    exists_iterate_close_to_constant W (fun α o => Z o α) (fun _ => θ) = θ • witt_lift_matrix_condition W Z := by
  have hI := (joint_iff_marginals_and_independence (E := fun α o => Z o α)).1 int_109
  have e1 : (fun _ : σ => θ) = θ • (1 : σ → ℝ≥0) := by funext; simp
  rw [e1, close_to_constant_smul, first_iterate_eq_joint_value W hI.2 fun α => (hI.1 α).1]

theorem uniform_digit_pair {K : Type} [Field K] {W : NormalizedMeasureAction K} (h_arg_14814 : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (c : Core W)
    {m : ℕ} [NeZero m] {matrix_bound_le_polynomial_bound uni_109 : characteristic_locus → σ → ZMod m} {T : characteristic_locus → ∀ α, Fin (q α / m)}
    (hE : siegel_uniformization_1 (fun o => (matrix_bound_le_polynomial_bound o, uni_109 o))) (h_le_4120 : Indep (fun o => (matrix_bound_le_polynomial_bound o, uni_109 o)) T) (h_loc_10148 : siegel_uniformization_1 (exi_114 uni_109 T))
    {x y : (characteristic_locus → σ → ZMod m) → c.W'.M.F} (hx : Eqv x) (hy : Eqv y) (θ : ℝ≥0) :
    dist (x (fun o => matrix_bound_le_polynomial_bound o + uni_109 o) ⊞₂ (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => θ • witt_lift_matrix_condition c.W' fun o => uni_109 o α) ⊞₂ y uni_109))
        (x matrix_bound_le_polynomial_bound ⊞₂ (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => θ • witt_lift_matrix_condition c.W' fun o => uni_109 o α) ⊞₂ y uni_109)) =
      dist (c.exi_102 (x (fun o => matrix_bound_le_polynomial_bound o + uni_109 o)) ⊞₂
          (exists_iterate_close_to_constant W (fun α => exi_114 (fun o => uni_109 o α) (fun o => T o α)) (fun _ => θ) ⊞₂ c.exi_102 (y uni_109)))
        (c.exi_102 (x matrix_bound_le_polynomial_bound) ⊞₂ (exists_iterate_close_to_constant W (fun α => exi_114 (fun o => uni_109 o α) (fun o => T o α)) (fun _ => θ) ⊞₂ c.exi_102 (y uni_109))) := by
  classical
  obtain ⟨h_arg_14320, h_loc_9654, -⟩ := uniform_pair_iff.1 hE
  obtain ⟨-, h_loc_23, h_loc_732⟩ := uniform_pair_iff.1 h_loc_10148
  set Z' : characteristic_locus → (σ → ZMod m) × (σ → ZMod m) := fun o => (matrix_bound_le_polynomial_bound o, uni_109 o) with hZ'
  have hind : Indep T Z' := h_le_4120.symm
  let e : (σ → ZMod m) × (∀ α, Fin (q α / m)) ≃ ∀ α, ZMod m × Fin (q α / m) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : siegel_uniformization_1 fun ω α => exi_114 (fun o => uni_109 o α) (fun o => T o α) ω := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_10148 e
  have h_mem_2304 := (joint_iff_marginals_and_independence (E := fun α => exi_114 (fun o => uni_109 o α) (fun o => T o α))).1 hP
  have hM : prime_power_fiber_scaling_finset_sum Finset.univ (fun α => θ • witt_lift_matrix_condition c.W' fun o => uni_109 o α) = θ • witt_lift_matrix_condition c.W' uni_109 :=
    constant_weight_eq_smul c.W' h_loc_9654 θ
  have h_loc_7251 : exists_iterate_close_to_constant c.W' (fun α => exi_114 (fun o => uni_109 o α) (fun o => T o α)) (fun _ => θ) =
      θ • witt_lift_matrix_condition c.W' uni_109 ⊞₂ θ • witt_lift_matrix_condition c.W' T := by
    have e1 : (fun _ : σ => θ) = θ • (1 : σ → ℝ≥0) := by funext; simp
    rw [e1, close_to_constant_smul, first_iterate_eq_joint_value c.W' h_mem_2304.2 fun α => (h_mem_2304.1 α).1]
    have e2 : witt_lift_matrix_condition c.W' (fun ω α => exi_114 (fun o => uni_109 o α) (fun o => T o α) ω) = witt_lift_matrix_condition c.W' (exi_114 uni_109 T) :=
      valuation_matrix_eq_of_same_fibers (observable_relation_comp_1 (exi_114 uni_109 T) fun p α => (p.1 α, p.2 α))
        (observable_relation_comp_1 (fun ω α => exi_114 (fun o => uni_109 o α) (fun o => T o α) ω) fun f => (fun α => (f α).1, fun α => (f α).2))
    rw [e2, (independent_sum_and_orthogonality h_loc_732).1, smul_metric_cone_box]
  have h_loc_11891 : mem_polar_cone_1 (θ • witt_lift_matrix_condition c.W' T) := mem_polar_cone_1.smul (mem_polar_cone_of_local h_loc_23.1) θ
  have h_loc_23878 : bou_100 T (θ • witt_lift_matrix_condition c.W' T) := ModularMeasure_3.bounded_and_zero_smul (bounded_parameter_set_of_loc h_loc_23.1) θ
  have hMf : bou_100 Z' (θ • witt_lift_matrix_condition c.W' uni_109) :=
    bou_100.mono (ModularMeasure_3.bounded_and_zero_smul (bounded_parameter_set_of_loc h_loc_9654.1) θ) (observable_relation_comp_1 Z' Prod.snd)
  have hyf : bou_100 Z' (y uni_109) := bou_100.mono (Eqv.exists_base_coordinates_of_galois_stable_line hy h_loc_9654) (observable_relation_comp_1 Z' Prod.snd)
  have hx0 : bou_100 Z' (x matrix_bound_le_polynomial_bound) := bou_100.mono (Eqv.exists_base_coordinates_of_galois_stable_line hx h_arg_14320) (observable_relation_comp_1 Z' Prod.fst)
  have hx1 : bou_100 Z' (x fun o => matrix_bound_le_polynomial_bound o + uni_109 o) :=
    bou_100.mono (Eqv.exists_base_coordinates_of_galois_stable_line hx (FiniteFieldMeasure.uniformization_add_left hE)) (observable_relation_comp_1 Z' fun p => p.1 + p.2)
  have hLP : ∀ α, Loc (exi_114 (fun o => uni_109 o α) (fun o => T o α)) := fun α => (h_mem_2304.1 α).1
  rw [← core_approximation_eq W c hLP, ← c.map_pair_add, ← c.map_pair_add, ← c.map_pair_add, c.coordinate_map_isometry.dist_eq, h_loc_7251, hM,
    bounded_parameter_comparison hind h_loc_11891 h_loc_23878 hx1 hMf hyf, bounded_parameter_comparison hind h_loc_11891 h_loc_23878 hx0 hMf hyf,
    bounded_parameters_pair hind h_loc_11891 h_loc_23878 (ModularMeasure_3.exists_uniform_witt_bound_1 hx1 (ModularMeasure_3.exists_uniform_witt_bound_1 hMf hyf))
      (ModularMeasure_3.exists_uniform_witt_bound_1 hx0 (ModularMeasure_3.exists_uniform_witt_bound_1 hMf hyf))]

theorem uniform_of_digit_decomposition {K : Type} [Field K] (W : NormalizedMeasureAction K) (h_arg_14814 : ∃ a : K, a ≠ 0 ∧ a ≠ 1) {m : ℕ} [NeZero m]
    {X : characteristic_locus → ∀ α, ZMod (q α)} {uni_109 : characteristic_locus → σ → ZMod m} {T : characteristic_locus → ∀ α, Fin (q α / m)} (hX : siegel_uniformization_1 X)
    (h_loc_10148 : siegel_uniformization_1 (exi_114 uni_109 T))
    (h_arg_14302 : joint_observable_condition (fun α => exi_114 (fun o => X o α) (exi_114 (fun o => uni_109 o α) (fun o => T o α))))
    (hc : ∀ α, thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => X o α) o ≠ exists_uniform_adjoint_residual_bound (fun o => uni_109 o α) o + (m : ℤ) * ((T o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (parabolic_lie_automorphism_iff_real : ∀ α, m ≤ q α) (θ : ℝ≥0) :
    dist (exists_iterate_close_to_constant W (fun α o => X o α) (fun _ => θ)) (exists_iterate_close_to_constant W (fun α => exi_114 (fun o => uni_109 o α) (fun o => T o α)) (fun _ => θ)) ≤
      θ * ∑ α, 2 * int_to_lex_product ((m : ℝ) / q α) (Real.log (q α)) := by
  classical
  have h_loc_2770 : ∀ α, siegel_uniformization_1 fun o => X o α := ((joint_iff_marginals_and_independence (E := fun α o => X o α)).1 hX).1
  let e : (σ → ZMod m) × (∀ α, Fin (q α / m)) ≃ ∀ α, ZMod m × Fin (q α / m) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : siegel_uniformization_1 fun ω α => exi_114 (fun o => uni_109 o α) (fun o => T o α) ω := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_10148 e
  have hPα := ((joint_iff_marginals_and_independence (E := fun α => exi_114 (fun o => uni_109 o α) (fun o => T o α))).1 hP).1
  have hd : ∀ α, dist (witt_lift_matrix_condition W fun o => X o α) (witt_lift_matrix_condition W (exi_114 (fun o => uni_109 o α) (fun o => T o α))) ≤
      2 * int_to_lex_product ((m : ℝ) / q α) (Real.log (q α)) := by
    intro α
    have map_zeta_ratio : siegel_uniformization_1 (fun o (_ : Unit) => X o α) :=
      FiniteMeasureModels.siegel_uniformization_comp_equiv (h_loc_2770 α) (Equiv.funUnique Unit (ZMod (q α))).symm
    have h_loc_3372 : siegel_uniformization_1 (exi_114 (fun o (_ : Unit) => uni_109 o α) (fun o (_ : Unit) => T o α)) :=
      FiniteMeasureModels.siegel_uniformization_comp_equiv (hPα α)
        ((Equiv.funUnique Unit (ZMod m)).symm.prodCongr (Equiv.funUnique Unit (Fin (q α / m))).symm)
    have h1 : ∑ _a : Unit, (m : ℝ) / q α ≤ 1 := by
      rw [Finset.univ_unique, Finset.sum_singleton]
      exact div_le_one_of_le₀ (by exact_mod_cast parabolic_lie_automorphism_iff_real α) (by positivity)
    have h := com_125.MatrixSplittingConditions.siegel_uniformization_estimate (σ := Unit) (q := fun _ => q α) W map_zeta_ratio (m := m) h_loc_3372 (fun _ => hc α) h1
    have e1 : witt_lift_matrix_condition W (fun o (_ : Unit) => X o α) = witt_lift_matrix_condition W fun o => X o α :=
      valuation_matrix_eq_of_same_fibers (observable_relation_comp_1 (fun o => X o α) fun a (_ : Unit) => a) (observable_relation_comp_1 (fun o (_ : Unit) => X o α) fun f => f ())
    have e2 : witt_lift_matrix_condition W (exi_114 (fun o (_ : Unit) => uni_109 o α) (fun o (_ : Unit) => T o α)) =
        witt_lift_matrix_condition W (exi_114 (fun o => uni_109 o α) (fun o => T o α)) :=
      valuation_matrix_eq_of_same_fibers (observable_relation_comp_1 (exi_114 (fun o => uni_109 o α) (fun o => T o α)) fun p => (fun _ : Unit => p.1, fun _ : Unit => p.2))
        (observable_relation_comp_1 (exi_114 (fun o (_ : Unit) => uni_109 o α) (fun o (_ : Unit) => T o α)) fun p => (p.1 (), p.2 ()))
    rw [e1, e2] at h
    simpa [Finset.univ_unique, Fintype.card_fun, ZMod.card] using h
  calc dist (exists_iterate_close_to_constant W (fun α o => X o α) (fun _ => θ)) (exists_iterate_close_to_constant W (fun α => exi_114 (fun o => uni_109 o α) (fun o => T o α)) (fun _ => θ))
      ≤ ∑ α, dist (θ • witt_lift_matrix_condition W fun o => X o α) (θ • witt_lift_matrix_condition W (exi_114 (fun o => uni_109 o α) (fun o => T o α))) := dist_finset_sum_le_sum_dist_1 _ _ _
    _ = ∑ α, (θ : ℝ) * dist (witt_lift_matrix_condition W fun o => X o α) (witt_lift_matrix_condition W (exi_114 (fun o => uni_109 o α) (fun o => T o α))) :=
        Finset.sum_congr rfl fun α _ => dist_smul_smul_1 _ _ _
    _ ≤ ∑ α, (θ : ℝ) * (2 * int_to_lex_product ((m : ℝ) / q α) (Real.log (q α))) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hd α) θ.2
    _ = θ * ∑ α, 2 * int_to_lex_product ((m : ℝ) / q α) (Real.log (q α)) := by rw [Finset.mul_sum]

theorem small_modulus_ratio_estimate {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {m : ℕ}
    (h_cont_80 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hm : ∀ α, (m : ℝ) / q α ≤ sc.τ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    θ * ∑ α, 2 * int_to_lex_product ((m : ℝ) / q α) (Real.log (q α)) ≤ 1 / sc.T := by
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  set u := 1 / sc.T with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_loc_22210
  have h_loc_23 : sc.T = 1 / u := by rw [hu, one_div_one_div]
  have he : sc.e ≤ u ^ 20 := by
    have h := hT.2.2
    have e : sc.T ^ (-20 : ℝ) = u ^ 20 := by
      rw [Real.rpow_neg adj_101.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hu, div_pow,
        one_pow, one_div]
    linarith
  have hτ : sc.τ ≤ u ^ 84 := by
    have h2 : sc.e / sc.T ≤ u ^ 21 := by
      rw [div_eq_mul_one_div, ← hu, pow_succ]
      exact mul_le_mul_of_nonneg_right he hu0.le
    have h3 : (sc.e / sc.T) ^ 4 ≤ (u ^ 21) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.ramification_index_pos.le adj_101.le) h2 4
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_eq_1
      _ ≤ (u ^ 21) ^ 4 := h3
      _ = u ^ 84 := by ring
  have pol_110 : sc.T ^ (1 / 1000 : ℝ) ≤ 1 / u := by
    rw [← h_loc_23]
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hk : ∀ α, int_to_lex_product ((m : ℝ) / q α) (Real.log (q α)) ≤ u ^ 31 := by
    intro α
    have exc_101 : 0 ≤ (m : ℝ) / q α := by positivity
    have ht : (m : ℝ) / q α ≤ u ^ 84 := (hm α).trans hτ
    have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have log_height_linear_family : 0 ≤ Real.log (q α) := Real.log_nonneg tangent_size_one_of_height_axioms
    have hh : Real.log (q α) ≤ 1 / u := (hlq α).trans pol_110
    have neg_three_quarters_lt_im : ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) ≤ u ^ 63 := by
      calc ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) ≤ (u ^ 84) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow exc_101 ht (by norm_num)
        _ = u ^ 63 := by
          rw [← Real.rpow_natCast u 84, ← Real.rpow_mul hu0.le,
            show ((84 : ℕ) : ℝ) * (3 / 4) = ((63 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have height_bound_prod : (m : ℝ) / q α * Real.log (q α) ≤ u ^ 84 * (1 / u) := mul_le_mul ht hh log_height_linear_family (by positivity)
    have h_loc_14441 : u ^ 84 * (1 / u) = u ^ 83 := by field_simp
    have h_loc_16742 : u ^ 83 ≤ u ^ 63 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h4 : 4 * u ^ 63 ≤ u ^ 62 := by
      have e : u ^ 63 = u * u ^ 62 := by ring
      rw [e]
      nlinarith [pow_pos hu0 62]
    have combine_arithmetic_bounds : 3 * ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) + (m : ℝ) / q α * Real.log (q α) ≤ (u ^ 31) ^ 2 := by
      have e : (u ^ 31) ^ 2 = u ^ 62 := by ring
      rw [e]
      linarith
    unfold int_to_lex_product
    calc Real.sqrt _ ≤ Real.sqrt ((u ^ 31) ^ 2) := Real.sqrt_le_sqrt combine_arithmetic_bounds
      _ = u ^ 31 := Real.sqrt_sq (by positivity)
  have hsum : ∑ α, 2 * int_to_lex_product ((m : ℝ) / q α) (Real.log (q α)) ≤ (Fintype.card σ : ℝ) * (2 * u ^ 31) := by
    calc ∑ α, 2 * int_to_lex_product ((m : ℝ) / q α) (Real.log (q α)) ≤ ∑ _α : σ, 2 * u ^ 31 :=
          Finset.sum_le_sum fun α _ => by linarith [hk α]
      _ = (Fintype.card σ : ℝ) * (2 * u ^ 31) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card σ : ℝ) ≤ 1 / u := h_cont_80.trans pol_110
  have h_loc_10794 : (θ : ℝ) ≤ 1 / u := hθ.trans pol_110
  have hs0 : 0 ≤ ∑ α, 2 * int_to_lex_product ((m : ℝ) / q α) (Real.log (q α)) :=
    Finset.sum_nonneg fun α _ => by unfold int_to_lex_product; positivity
  have h_loc_20446 : u ^ 28 ≤ u := by
    calc u ^ 28 ≤ u ^ 1 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      _ = u := pow_one u
  calc (θ : ℝ) * ∑ α, 2 * int_to_lex_product ((m : ℝ) / q α) (Real.log (q α))
      ≤ (1 / u) * ((1 / u) * (2 * u ^ 31)) :=
        mul_le_mul h_loc_10794 (hsum.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) hs0 (by positivity)
    _ = 2 * u ^ 29 := by field_simp
    _ ≤ u := by
        have e : 2 * u ^ 29 = u * (2 * u ^ 28) := by ring
        rw [e]
        nlinarith

end ExtendedRiemannHypothesis_1.configuration_space
