module

public import P.LargeScaleUniformEstimate_M53687
public import P.ProductBoxFamily_M54296
public import P.LocalComponentLifting_M51577
public import P.EventFunctionalMono_M01626
public import P.RatioLeLocalLifting_M76368
public import P.ReindexInvReindex_M06724
public import P.FinsetSumMemCone_M52545
public import P.WeightLeOfValuationLe_M20557
public import P.SiegelUniformizationReindex_M04096

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasureAverage

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2

private theorem frame_matrix_mul_apply_mono_1 {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B :=
  measureReal_mono fun o ho => h o ho

private theorem frame_mass_union_le_sum {ι : Type} [Fintype ι] (A : ι → characteristic_locus → Prop) :
    thi_100 (fun o => ∃ i, A i o) ≤ ∑ i, thi_100 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold thi_100
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem observable_comp {Γ Δ : Type} (f : Γ → Δ) (Z : characteristic_locus → Γ) : observable_relation (fun o => f (Z o)) Z :=
  fun ω ω' h => by simp only [h]

private theorem residue_coordinate_index_injective {Pl h_arg_11590 σ : Type} (e : endpoint_order_condition Pl h_arg_11590 σ) : Function.Injective (residue_coordinate_index e) := by
  rintro (a | a) (b | b) h <;> simp only [residue_coordinate_index, Sum.elim_inl, Sum.elim_inr, endpoint_order_condition.lo] at h
  · have := e.injective h; simp only [Sum.inl.injEq, Prod.mk.injEq] at this; rw [this.1]
  · exact absurd (e.injective h) (by simp)
  · exact absurd (e.injective h) (by simp)
  · have := e.injective h; simp only [Sum.inr.injEq] at this; rw [this]

private theorem subgradient_estimate_of_antitone {T : ℝ} (hT : 100 ≤ T) {k c : ℕ} (h_cont_126 : k + 2 ≤ c) :
    2 * T * (T ^ c)⁻¹ ≤ (T ^ k)⁻¹ := by
  have pol_110 : 1 ≤ T := by linarith
  have h_loc_1420 : 0 < T ^ c := by positivity
  have h_le_5515 : 0 < T ^ k := by positivity
  have hk : T ^ k * T ^ 2 ≤ T ^ c := by rw [← pow_add]; exact pow_le_pow_right₀ pol_110 h_cont_126
  rw [← div_eq_mul_inv, div_le_iff₀ h_loc_1420]
  calc 2 * T ≤ T ^ 2 := by nlinarith
    _ = (T ^ k)⁻¹ * (T ^ k * T ^ 2) := by field_simp
    _ ≤ (T ^ k)⁻¹ * T ^ c := mul_le_mul_of_nonneg_left hk (by positivity)

private theorem valuation_matrix_eq_sum {K : Type} [Field K] (W : NormalizedMeasureAction K) {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} [NeZero m] {HasComplexityBound : characteristic_locus → ι → ZMod m} (h_loc_1938 : siegel_uniformization_1 HasComplexityBound) :
    witt_lift_matrix_condition W HasComplexityBound = prime_power_fiber_scaling_finset_sum Finset.univ fun x => witt_lift_matrix_condition W (fun o => HasComplexityBound o x) := by
  obtain ⟨hu, hI⟩ := (joint_iff_marginals_and_independence (E := fun x o => HasComplexityBound o x)).1 h_loc_1938
  have h := first_iterate_eq_joint_value W hI fun x => (hu x).1
  simp only [com_125.exists_iterate_close_to_constant, Pi.one_apply, one_smul] at h
  exact h.symm

private theorem residue_family_comparison {K : Type} [Field K] (W : NormalizedMeasureAction K) {ι : Type} [Fintype ι] [DecidableEq ι]
    {N' q : ι → ℕ} [∀ x, NeZero (N' x)] [∀ x, NeZero (q x)] {m : ℕ} [NeZero m]
    {lie_functional_bound : characteristic_locus → ∀ x, ZMod (N' x)} {polar_bilinear_form : characteristic_locus → ∀ x, ZMod (q x)} (hU : siegel_uniformization_1 (exi_114 lie_functional_bound polar_bilinear_form))
    {HasComplexityBound : characteristic_locus → ι → ZMod m} (h_loc_1938 : siegel_uniformization_1 HasComplexityBound) {τ : ℝ}
    (hE : ∀ x, thi_100 (fun o => HasComplexityBound o x ≠ ((polar_bilinear_form o x).val : ZMod m)) ≤ τ) (hm : ∀ x, m ≤ q x)
    (h₁ : ∑ x, (m : ℝ) / q x ≤ 1) (h₂ : ∑ x, (τ + (m : ℝ) / q x) ≤ 1) :
    ∃ embed_doubled_index : W.M.F, admissible_parameter embed_doubled_index ∧ dist (witt_lift_matrix_condition W (exi_114 lie_functional_bound polar_bilinear_form)) (witt_lift_matrix_condition W HasComplexityBound ⊞₂ embed_doubled_index) ≤
      2 * int_to_lex_product (∑ x, (m : ℝ) / q x) (Real.log (Fintype.card (∀ x, ZMod (q x)))) +
      2 * int_to_lex_product (∑ x, (τ + (m : ℝ) / q x)) (Real.log (Fintype.card (ι → ZMod m))) := by
  obtain ⟨h_loc_8499, h_ne_zero_1238, h_le_7942⟩ := uniform_pair_iff.1 hU
  obtain ⟨h_loc_18442, Qh, h_le_784, h_loc_10636, h_loc_20222⟩ := uniformization_of_indep_local (X := fun x o => polar_bilinear_form o x) h_ne_zero_1238 h_loc_8499.1 h_le_7942.symm hm
  set F : characteristic_locus → ι → ZMod m := fun o x => h_loc_18442 x o with h_loc_13165
  set NoetherianSetSystem : characteristic_locus → ∀ x, Fin (q x / m) := fun o x => Qh x o with h_arg_7478
  let eval_eq_of_coordinate_change : (∀ x, ZMod m × Fin (q x / m)) ≃ (ι → ZMod m) × (∀ x, Fin (q x / m)) :=
    { toFun := fun f => (fun x => (f x).1, fun x => (f x).2)
      invFun := fun p x => (p.1 x, p.2 x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_loc_3372 : siegel_uniformization_1 (exi_114 F NoetherianSetSystem) := FiniteMeasureModels.siegel_uniformization_comp_equiv h_le_784 eval_eq_of_coordinate_change
  have exists_normalized_moment_derivative := MatrixSplittingConditions.siegel_uniformization_estimate W h_ne_zero_1238 h_loc_3372 h_loc_20222 h₁
  have h_loc_25 : Indep lie_functional_bound (exi_114 F NoetherianSetSystem) :=
    h_loc_10636.symm.mono (FiniteMeasureModels.random_variable_relation_refl lie_functional_bound) (fun ω ω' h => congrArg (fun t => (t.2.1, t.2.2)) h)
  have h_loc_23802 : Indep F NoetherianSetSystem := (uniform_pair_iff.1 h_loc_3372).2.2
  have h_loc_14992 : Indep F (exi_114 lie_functional_bound NoetherianSetSystem) := (Indep.indep_pair_reassoc h_loc_25 h_loc_23802).2
  have h_le_659 : Indep lie_functional_bound NoetherianSetSystem := h_loc_25.mono (FiniteMeasureModels.random_variable_relation_refl lie_functional_bound) (FiniteMeasureModels.coordinate_pair_relation F NoetherianSetSystem)
  have h_loc_17207 : Loc (exi_114 lie_functional_bound NoetherianSetSystem) := (uniform_pair_iff.2 ⟨h_loc_8499, FiniteMeasureModels.uniformization_right h_loc_3372, h_le_659⟩).1
  have e1 : witt_lift_matrix_condition W (exi_114 lie_functional_bound polar_bilinear_form) = witt_lift_matrix_condition W lie_functional_bound ⊞₂ witt_lift_matrix_condition W polar_bilinear_form := (independent_sum_and_orthogonality (W := W) h_le_7942).1
  have e2 : witt_lift_matrix_condition W lie_functional_bound ⊞₂ witt_lift_matrix_condition W (exi_114 F NoetherianSetSystem) = witt_lift_matrix_condition W F ⊞₂ witt_lift_matrix_condition W (exi_114 lie_functional_bound NoetherianSetSystem) := by
    rw [← (independent_sum_and_orthogonality (W := W) h_loc_25).1, ← (independent_sum_and_orthogonality (W := W) h_loc_14992).1]
    exact valuation_matrix_eq_of_same_fibers (fun ω ω' h => congrArg (fun t => (t.2.1, (t.1, t.2.2))) h)
      (fun ω ω' h => congrArg (fun t => (t.2.1, (t.1, t.2.2))) h)
  have hFE : thi_100 (fun o => F o ≠ HasComplexityBound o) ≤ ∑ x, (τ + (m : ℝ) / q x) := by
    refine (frame_matrix_mul_apply_mono_1 fun o ho => Function.ne_iff.1 ho).trans ((frame_mass_union_le_sum _).trans
      (Finset.sum_le_sum fun x _ => ?_))
    have a := MatrixSplittingConditions.disagreement_triangle_le (fun o => F o x) (fun o => ((polar_bilinear_form o x).val : ZMod m)) (fun o => HasComplexityBound o x)
    have b : thi_100 (fun o => F o x ≠ ((polar_bilinear_form o x).val : ZMod m)) ≤ (m : ℝ) / q x :=
      MatrixSplittingConditions.residual_ne_add_modulus (Z := polar_bilinear_form) (F := F) (Q := NoetherianSetSystem) h_loc_20222 x
    have c := hE x
    linarith
  have hr : ∀ Y : characteristic_locus → ι → ZMod m, (Set.range Y).ncard ≤ Fintype.card (ι → ZMod m) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have h_le_4907 : 0 ≤ ∑ x, (τ + (m : ℝ) / q x) := le_trans (FiniteMeasureModels.frame_weight_nonneg _) hFE
  have has_deriv_at_linear_mul_difference := normalized_action_comparison W (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_3372).1 h_loc_1938.1 (hr F) (hr HasComplexityBound) h_le_4907 h₂ hFE
  refine ⟨witt_lift_matrix_condition W (exi_114 lie_functional_bound NoetherianSetSystem), bou_100.parameter_condition_of_local (bounded_parameter_set_of_loc (W := W) h_loc_17207) h_loc_17207, ?_⟩
  calc dist (witt_lift_matrix_condition W (exi_114 lie_functional_bound polar_bilinear_form)) (witt_lift_matrix_condition W HasComplexityBound ⊞₂ witt_lift_matrix_condition W (exi_114 lie_functional_bound NoetherianSetSystem))
      ≤ dist (witt_lift_matrix_condition W (exi_114 lie_functional_bound polar_bilinear_form)) (witt_lift_matrix_condition W lie_functional_bound ⊞₂ witt_lift_matrix_condition W (exi_114 F NoetherianSetSystem)) +
        dist (witt_lift_matrix_condition W lie_functional_bound ⊞₂ witt_lift_matrix_condition W (exi_114 F NoetherianSetSystem)) (witt_lift_matrix_condition W HasComplexityBound ⊞₂ witt_lift_matrix_condition W (exi_114 lie_functional_bound NoetherianSetSystem)) := dist_triangle _ _ _
    _ ≤ (dist (witt_lift_matrix_condition W lie_functional_bound) (witt_lift_matrix_condition W lie_functional_bound) + dist (witt_lift_matrix_condition W polar_bilinear_form) (witt_lift_matrix_condition W (exi_114 F NoetherianSetSystem))) +
        (dist (witt_lift_matrix_condition W F) (witt_lift_matrix_condition W HasComplexityBound) + dist (witt_lift_matrix_condition W (exi_114 lie_functional_bound NoetherianSetSystem)) (witt_lift_matrix_condition W (exi_114 lie_functional_bound NoetherianSetSystem))) := by
        refine add_le_add ?_ ?_
        · rw [e1]; exact dist_translate_scaled_sum _ _ _ _
        · rw [e2]; exact dist_translate_scaled_sum _ _ _ _
    _ ≤ _ := by simp only [dist_self, zero_add, add_zero]; exact add_le_add exists_normalized_moment_derivative has_deriv_at_linear_mul_difference

open Classical in
theorem endpoint_coordinate_estimate (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) →
      sc.ω.hol_101 (sc.T ^ c₁)⁻¹ fun P => ∀ (h_le_1176 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), prime_power_residue_condition_1 sc.τ E (fun α => exists_uniform_adjoint_residual_bound fun o => combine_residue_families_1 (B' o) (Z o) α) →
          ∃ embed_doubled_index : (w.core P).W'.M.F, admissible_parameter embed_doubled_index ∧
            dist (w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B')))
              ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
                (fun π => sum_filtration_increments (w.sys P h_le_1176) sc.n (pri_103 sc.n fun _ => 1) (E (e.lo π)))
                (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (pri_103 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ embed_doubled_index)) ≤
              (sc.T ^ c₁)⁻¹ := by
  refine ⟨19 * (c₁ + 1) + 2, ?_⟩
  intro c hc w sc g h_loc_2028 h_mem_1191 Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hcs B' Z hU
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have hinj := residue_coordinate_index_injective e
  set coordinate_scale_bound : characteristic_locus → Box Q := fun o => combine_residue_families_1 (B' o) (Z o) with h_loc_12674
  let eqv : (Box Q × Box N) ≃ (Box Q × Box N) :=
    { toFun := fun V => (combine_residue_families_1 V.1 V.2, V.2)
      invFun := fun V => (fun α => V.1 α - ((V.2 α).val : ZMod (Q α)), V.2)
      left_inv := fun V => Prod.ext (funext fun α => by simp [combine_residue_families_1]) rfl
      right_inv := fun V => Prod.ext (funext fun α => by simp [combine_residue_families_1]) rfl }
  have double_le_scaled_pow : siegel_uniformization_1 (exi_114 coordinate_scale_bound Z) := FiniteMeasureModels.siegel_uniformization_comp_equiv hU eqv
  obtain ⟨-, h_loc_8499, h_loc_24924⟩ := uniform_pair_iff.1 hU
  obtain ⟨h_ne_zero_1238, -, h_mem_481⟩ := uniform_pair_iff.1 double_le_scaled_pow
  have h_loc_18142 : siegel_uniformization_1 (reindex_box_coordinates e Z) := DiscreteScaleBounds.PrimeMeasure_21.siegel_uniformization_reindex_1 N (residue_coordinate_index e) hinj (fun β o => Z o β) h_loc_8499
  have h_loc_5694 : siegel_uniformization_1 (reindex_box_coordinates e coordinate_scale_bound) := DiscreteScaleBounds.PrimeMeasure_21.siegel_uniformization_reindex_1 Q (residue_coordinate_index e) hinj (fun β o => coordinate_scale_bound o β) h_ne_zero_1238
  have h_loc_16248 : Indep (reindex_box_coordinates e Z) (reindex_box_coordinates e B') :=
    h_loc_24924.symm.mono (fun ω ω' h => congrArg (fun z x => z (residue_coordinate_index e x)) h)
      (fun ω ω' h => congrArg (fun z x => z (residue_coordinate_index e x)) h)
  have h_loc_3710 : Indep (reindex_box_coordinates e Z) (reindex_box_coordinates e coordinate_scale_bound) :=
    h_mem_481.symm.mono (fun ω ω' h => congrArg (fun z x => z (residue_coordinate_index e x)) h)
      (fun ω ω' h => congrArg (fun z x => z (residue_coordinate_index e x)) h)
  have hle_119 : siegel_uniformization_1 (exi_114 (reindex_box_coordinates e Z) (reindex_box_coordinates e coordinate_scale_bound)) := uniform_pair_iff.2 ⟨h_loc_18142, h_loc_5694, h_loc_3710⟩
  have h_loc_22401 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B') =
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (reindex_box_coordinates e Z) (reindex_box_coordinates e coordinate_scale_bound)) := by
    rw [← (independent_sum_and_orthogonality (W := w.A.toNormalizedMeasureAction) h_loc_16248).1]
    refine valuation_matrix_eq_of_same_fibers ?_ ?_
    · intro ω ω' h
      simp only [exi_114, Prod.mk.injEq] at h ⊢
      refine ⟨h.1, funext fun x => ?_⟩
      have e1 := congrFun h.1 x
      have e2 := congrFun h.2 x
      simp only [reindex_box_coordinates, h_loc_12674, combine_residue_families_1] at e1 e2 ⊢
      rw [e1] at e2
      exact add_right_cancel e2
    · intro ω ω' h
      simp only [exi_114, Prod.mk.injEq] at h ⊢
      refine ⟨h.1, funext fun x => ?_⟩
      have e1 := congrFun h.1 x
      have e2 := congrFun h.2 x
      simp only [reindex_box_coordinates, h_loc_12674, combine_residue_families_1] at e1 e2 ⊢
      rw [e1, e2]
  have h_le_1908 : (Fintype.card (Pl ⊕ h_arg_11590) : ℝ) ≤ sc.T := by
    have h1 : Fintype.card (Pl ⊕ h_arg_11590) ≤ Fintype.card σ := Fintype.card_le_of_injective _ hinj
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := hcs.card_le
    have h3 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
        _ = sc.T := Real.rpow_one _
    calc (Fintype.card (Pl ⊕ h_arg_11590) : ℝ) ≤ Fintype.card σ := by exact_mod_cast h1
      _ ≤ sc.T := h2.trans h3
  have h_loc_6168 : sc.τ ≤ (sc.T ^ c)⁻¹ := by
    have he0 := sc.ramification_index_pos
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le pol_110
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one adj_101]; linarith [sc.linear_count_le_log_cube, (div_le_one adj_101).mpr (show (1 : ℝ) ≤ sc.T from pol_110)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.tau_eq_1, h_loc_2028.1.1]
  have h_mem_2083 : sc.T ^ c ≤ (g.β * sc.T) ^ c := by
    have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_2028.2.2.2.1
    exact pow_le_pow_left₀ adj_101.le (by nlinarith) c
  have h_loc_13512 := subgradient_estimate_of_antitone hT (show 19 * (c₁ + 1) + 2 ≤ c by omega)
  have h_loc_8817 : (sc.T ^ (19 * (c₁ + 1)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  have h_le_3443 : 0 ≤ (sc.T ^ c)⁻¹ := by positivity
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall sc.ω fun P hP => hP) (by positivity) fun P hP _ => ?_
  intro h_le_1176 _ E hE
  have h_loc_14536 := sc.exists_computable_growth_exponent P hP
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
  have h_loc_13118 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0.le h_loc_14536.2 _
  have h_loc_17958 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ (sc.T ^ c)⁻¹ * Q α := by
    intro α
    have hQ := hcs.measure_family α
    calc (((P : ℕ) ^ sc.n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n := by push_cast; ring
      _ ≤ sc.Y ^ sc.n := h_loc_13118
      _ = (sc.T ^ c)⁻¹ * (sc.Y ^ sc.n * sc.T ^ c) := by field_simp
      _ ≤ (sc.T ^ c)⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ c) := by
          have : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_loc_13118
          gcongr
      _ ≤ (sc.T ^ c)⁻¹ * Q α := by gcongr
  have parabolic_lie_automorphism_iff_real : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q α ≤ (sc.T ^ c)⁻¹ := fun α => by
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α)))]
    exact h_loc_17958 α
  have h_le_4818 : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h1 : (sc.T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
    have h_ne_zero_368 : (0 : ℝ) ≤ Q α := Nat.cast_nonneg _
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ Q α := by nlinarith [h_loc_17958 α]
    exact_mod_cast h2
  have h_loc_17797 : ∑ x : Pl ⊕ h_arg_11590, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q (residue_coordinate_index e x) ≤ sc.T * (sc.T ^ c)⁻¹ := by
    calc _ ≤ ∑ _x : Pl ⊕ h_arg_11590, (sc.T ^ c)⁻¹ := Finset.sum_le_sum fun x _ => parabolic_lie_automorphism_iff_real _
      _ = Fintype.card (Pl ⊕ h_arg_11590) * (sc.T ^ c)⁻¹ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (sc.T ^ c)⁻¹ := mul_le_mul_of_nonneg_right h_le_1908 h_le_3443
  have h_loc_4651 : ∑ x : Pl ⊕ h_arg_11590, (sc.τ + (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q (residue_coordinate_index e x)) ≤
      2 * sc.T * (sc.T ^ c)⁻¹ := by
    calc _ ≤ ∑ _x : Pl ⊕ h_arg_11590, 2 * (sc.T ^ c)⁻¹ := Finset.sum_le_sum fun x _ => by linarith [parabolic_lie_automorphism_iff_real (residue_coordinate_index e x)]
      _ = Fintype.card (Pl ⊕ h_arg_11590) * (2 * (sc.T ^ c)⁻¹) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (2 * (sc.T ^ c)⁻¹) := mul_le_mul_of_nonneg_right h_le_1908 (by positivity)
      _ = 2 * sc.T * (sc.T ^ c)⁻¹ := by ring
  have hs1 : sc.T * (sc.T ^ c)⁻¹ ≤ 2 * sc.T * (sc.T ^ c)⁻¹ := by nlinarith
  have h_loc_22855 := (joint_iff_marginals_and_independence.1 hE.1).1
  have h_loc_1938 : siegel_uniformization_1 (fun o x => E (residue_coordinate_index e x) o) :=
    DiscreteScaleBounds.PrimeMeasure_21.siegel_uniformization_reindex_1 (fun _ => (P : ℕ) ^ sc.n) (residue_coordinate_index e) hinj E hE.1
  have h_loc_4299 : ∀ x, thi_100 (fun o => (fun o x => E (residue_coordinate_index e x) o) o x ≠
      ((reindex_box_coordinates e coordinate_scale_bound o x).val : ZMod ((P : ℕ) ^ sc.n))) ≤ sc.τ := by
    intro x
    refine le_trans (frame_matrix_mul_apply_mono_1 ?_) (hE.2 (residue_coordinate_index e x))
    intro o ho he
    apply ho
    show E (residue_coordinate_index e x) o = _
    rw [he]
    exact Int.cast_natCast _
  obtain ⟨embed_doubled_index, five_dimensional_bracket, hdist⟩ := residue_family_comparison (w.core P).W' hle_119 h_loc_1938 h_loc_4299 (fun x => h_le_4818 _)
    (h_loc_17797.trans (hs1.trans (h_loc_13512.trans h_loc_8817))) (h_loc_4651.trans (h_loc_13512.trans h_loc_8817))
  refine ⟨embed_doubled_index, five_dimensional_bracket, ?_⟩
  rw [h_loc_22401, com_125.PrimeResidues_1.valuation_matrix_residue w P hle_119.1, ← (w.core P).map_valuation_matrix_of_loc hle_119.1, (w.core P).coordinate_map_isometry.dist_eq]
  have height_bound_scaled_monomial : prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
      (fun π => sum_filtration_increments (w.sys P h_le_1176) sc.n (pri_103 sc.n fun _ => 1) (E (e.lo π)))
      (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (pri_103 sc.n fun _ => 1) (E (e (Sum.inr i))))) =
      witt_lift_matrix_condition (w.core P).W' (fun o x => E (residue_coordinate_index e x) o) := by
    rw [valuation_matrix_eq_sum _ h_loc_1938]
    congr 1
    funext x
    rcases x with π | i
    · simp only [Sum.elim_inl]
      rw [← com_125.PrimeIntegrability_2.constant_profile_filtration_sum (w.sys P h_le_1176) w.exists_int_of_linear_tests (h_loc_22855 (e.lo π)) 1, one_smul]; rfl
    · simp only [Sum.elim_inr]
      rw [← com_125.PrimeIntegrability_2.constant_profile_filtration_sum (w.sys P h_le_1176) w.exists_int_of_linear_tests (h_loc_22855 (e (Sum.inr i))) 1, one_smul]; rfl
  rw [height_bound_scaled_monomial]
  refine hdist.trans ?_
  have h_loc_2220 : (100 : ℝ) ≤ sc.T ^ (c₁ + 1) := le_trans hT (le_self_pow₀ pol_110 (by omega))
  have hTS : sc.T ≤ sc.T ^ (c₁ + 1) := le_self_pow₀ pol_110 (by omega)
  have hS0 : 0 < sc.T ^ (c₁ + 1) := by positivity
  have h_mem_2526 : (sc.T ^ (c₁ + 1))⁻¹ ^ 19 = (sc.T ^ (19 * (c₁ + 1)))⁻¹ := by
    rw [inv_pow, ← pow_mul, mul_comm]
  have polynomial_relation_iff : sc.T ^ 2 ≤ (sc.T ^ (c₁ + 1)) ^ 2 := pow_le_pow_left₀ adj_101.le hTS 2
  have h_le_3732 := (MatrixSplittingConditions.entropy_and_log_card_le_sq h_loc_5694 adj_101.le (fun x => (hcs.pointwise_pos _).trans (by linarith)) h_le_1908).2
  have h_le_4430 : Real.log ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) ≤ sc.T := by
    rw [Nat.cast_pow, Real.log_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_loc_14536.2) (Nat.cast_nonneg _)) sc.log_bound_eq
  have h_loc_110 := (MatrixSplittingConditions.entropy_and_log_card_le_sq (q := fun _ : Pl ⊕ h_arg_11590 => (P : ℕ) ^ sc.n) h_loc_1938 adj_101.le (fun _ => h_le_4430) h_le_1908).2
  have val_151 := MatrixSplittingConditions.twice_lex_product_le h_loc_2220 (Finset.sum_nonneg fun x _ => by positivity)
    (h_loc_17797.trans (hs1.trans (h_loc_13512.trans h_mem_2526.symm.le))) (Real.log_natCast_nonneg _) (h_le_3732.trans polynomial_relation_iff)
  have valuation_condition_of_analytic_hypotheses := MatrixSplittingConditions.twice_lex_product_le h_loc_2220 (Finset.sum_nonneg fun x _ => by have := sc.tau_pos; positivity)
    (h_loc_4651.trans (h_loc_13512.trans h_mem_2526.symm.le)) (Real.log_natCast_nonneg _) (h_loc_110.trans polynomial_relation_iff)
  have h_le_6181 : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ / 100 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) (by positivity)
  have h_le_1860 : (sc.T ^ (c₁ + 1))⁻¹ ^ 6 ≤ (sc.T ^ (c₁ + 1))⁻¹ :=
    pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have hc0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
  calc _ ≤ (sc.T ^ (c₁ + 1))⁻¹ ^ 6 + (sc.T ^ (c₁ + 1))⁻¹ ^ 6 := add_le_add val_151 valuation_condition_of_analytic_hypotheses
    _ ≤ (sc.T ^ c₁)⁻¹ := by linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasureAverage
