module

public import P.ExistsFiniteMeasureRepresentation_M48627

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100.Flat
open MetricCone
variable {L : Type*} [CompleteValuedLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g h : Ω → ℝ} {x y z : Mri_100 L} {A B : Set Ω} {S T : L}

theorem norm_sq_eq_step_sum (hx : Φ.Rep f x) : isi_100 x ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [← pairing_self_eq_norm_sq, Φ.independent_sum_matrix_estimate hx hx]
  simp only [sq]

theorem frame_dist_sq_eq_integral (hx : Φ.Rep f x) (hy : Φ.Rep g y) : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  have i₁ := (Φ.memLp hx).integrable_sq
  have i₂ := (Φ.memLp hy).integrable_sq
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : Integrable (fun ω => f ω ^ 2 + g ω ^ 2) ν := i₁.add i₂
  rw [dist_sq_eq_symm_integral, norm_sq_eq_step_sum hx, norm_sq_eq_step_sum hy, Φ.independent_sum_matrix_estimate hx hy, ← integral_add i₁ i₂, ← integral_const_mul,
    ← integral_sub i₄ i₃]
  congr 1
  ext ω
  ring

theorem plane_interpolation_bound (hx : Φ.Rep f x) (hy : Φ.Rep f y) : x = y := by
  simpa using frame_dist_sq_eq_integral hx hy

theorem exists_bounded_local_ideal_expansion (Φ : Flat L ν) : Φ.Rep (fun _ => 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ => 0) measurable_const MemLp.zero'
  simpa using Φ.smul 0 hx

theorem flat_measure_univ (Φ : Flat L ν) : ν.real univ = paired_integrals_eq_diagonal L := by
  rw [← measure_real_univ 0, Φ.law Φ.exists_bounded_local_ideal_expansion, map_measureReal_apply measurable_const .univ, preimage_univ]

theorem valuation_configuration_insert (hx : Φ.Rep f x) (a : ℝ) : val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← measure_ici_eq_step, Φ.law hx, map_measureReal_apply (Φ.mea_102 hx) measurableSet_Ici]

theorem level_pairing_eq_integral (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) : ∫ t, F t ∂x.exists_computable_theta_level = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.mea_102 hx).aemeasurable hF.aestronglyMeasurable]

theorem integrable_iff_comp_rep (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F x.exists_computable_theta_level ↔ Integrable (fun ω => F (f ω)) ν := by
  rw [Φ.law hx, integrable_map_measure hF.aestronglyMeasurable (Φ.mea_102 hx).aemeasurable]
  rfl

structure IntegralMatrixHypotheses (Φ : Flat L ν) (A : Set Ω) (S : L) : Prop where
  mea_102 : MeasurableSet A
  rep : Φ.Rep (A.indicator 1) (algebraic_independent_of_adjoin_eq_top S)

theorem IntegralMatrixHypotheses.independent_sum_matrix_estimate (hS : Φ.IntegralMatrixHypotheses A S) (hx : Φ.Rep f x) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.independent_sum_matrix_estimate hS.rep hx, ← integral_indicator hS.mea_102]
  simp only [← indicator_mul_left, Pi.one_apply, one_mul]

theorem IntegralMatrixHypotheses.val_inf_eq_measure_inter (hS : Φ.IntegralMatrixHypotheses A S) (hT : Φ.IntegralMatrixHypotheses B T) : val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← bilinear_residual_eq_val_inf, hS.independent_sum_matrix_estimate hT.rep, integral_indicator_one hT.mea_102, measureReal_restrict_apply hT.mea_102, inter_comm]

theorem IntegralMatrixHypotheses.transfer_of_surjective_reindexing (hS : Φ.IntegralMatrixHypotheses A S) : val S = ν.real A := by simpa using hS.val_inf_eq_measure_inter hS

theorem IntegralMatrixHypotheses.mono (hS : Φ.IntegralMatrixHypotheses A S) (hT : Φ.IntegralMatrixHypotheses B T) (h : A ⊆ B) : S ≤ T :=
  inf_eq_left.1 (Con_101.eq_of_le_of_val_ge inf_le_left (by rw [hS.val_inf_eq_measure_inter hT, inter_eq_left.2 h, hS.transfer_of_surjective_reindexing]))

variable [IsFiniteMeasure ν]
theorem exists_power_series_eval_hom (Φ : Flat L ν) (hA : MeasurableSet A) : ∃ S, Φ.IntegralMatrixHypotheses A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1 : ℝ)).indicator hA)
  refine ⟨x.step 1, hA, ?_⟩
  have one : ∀ {a : ℝ}, 0 < a → a ≤ 1 → A.indicator (1 : Ω → ℝ) ⁻¹' Ici a = A := fun h₀ h₁ => by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω, h₀, h₁]
  have range : ∀ ω, A.indicator (1 : Ω → ℝ) ω ∈ Icc (0 : ℝ) 1 := fun ω => by by_cases hω : ω ∈ A <;> simp [hω]
  convert hx
  ext1
  funext a
  rcases le_or_gt a 0 with h₀ | h₀
  · rw [step_eq_top_of_nonpos _ h₀, eq_comm]
    refine CompleteValuedLattice.eq_top_of_le_val ?_
    rw [valuation_configuration_insert hx, eq_univ_of_forall (s := _ ⁻¹' Ici a) fun ω => h₀.trans (range ω).1, Φ.flat_measure_univ]
  rcases le_or_gt a 1 with h₁ | h₁
  · rw [step_indicator _ h₀ h₁]
    exact Con_101.eq_of_le_of_val_ge (x.anti h₁) (by rw [valuation_configuration_insert hx, valuation_configuration_insert hx, one h₀ h₁, one one_pos le_rfl])
  · rw [step_eq_bot_of_one_lt _ h₁, eq_comm]
    refine CompleteValuedLattice.eq_bot_of_val_nonpos_1 ?_
    rw [valuation_configuration_insert hx, eq_empty_of_forall_notMem (s := _ ⁻¹' Ici a) fun ω hω => ((range ω).2.trans_lt h₁).not_ge hω,
      measureReal_empty]

theorem IntegralMatrixHypotheses.log_quadratic_bound (hS : Φ.IntegralMatrixHypotheses A S) (hT : Φ.IntegralMatrixHypotheses B T) : Φ.IntegralMatrixHypotheses (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := Φ.exists_power_series_eval_hom (hS.mea_102.inter hT.mea_102)
  rwa [← Con_101.eq_of_le_of_val_ge (le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right))
    (by rw [hS.val_inf_eq_measure_inter hT, hU.transfer_of_surjective_reindexing])]

theorem IntegralMatrixHypotheses.ana_100 (hS : Φ.IntegralMatrixHypotheses A S) (hT : Φ.IntegralMatrixHypotheses B T) : Φ.IntegralMatrixHypotheses (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := Φ.exists_power_series_eval_hom (hS.mea_102.union hT.mea_102)
  have sym_101 := Con_101.sym_101 S T
  rw [hS.val_inf_eq_measure_inter hT, hS.transfer_of_surjective_reindexing, hT.transfer_of_surjective_reindexing, ← measureReal_union_add_inter hT.mea_102, ← hU.transfer_of_surjective_reindexing] at sym_101
  rwa [Con_101.eq_of_le_of_val_ge (sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right))
    (by linarith)]

theorem represents_superlevel_step (hx : Φ.Rep f x) (a : ℝ) : Φ.IntegralMatrixHypotheses (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨S, hS⟩ := Φ.exists_power_series_eval_hom (Φ.mea_102 hx measurableSet_Ici)
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  have i₁ : Integrable (fun p : ℝ × ℝ => max (p.2 - a) 0) (theta_add_two_smul (algebraic_independent_of_adjoin_eq_top S) x) :=
    ((integrable_snd_1 _ _).sub (integrable_const a)).pos_part
  have i₂ : Integrable (fun p : ℝ × ℝ => a * p.1) (theta_add_two_smul (algebraic_independent_of_adjoin_eq_top S) x) := (integrable_fst_joint_measure _ _).const_mul a
  have i₃ : Integrable (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) (theta_add_two_smul (algebraic_independent_of_adjoin_eq_top S) x) :=
    (integrable_coordinate_product _ _).sub i₂
  have e₁ : ∫ p, max (p.2 - a) 0 ∂theta_add_two_smul (algebraic_independent_of_adjoin_eq_top S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [← integral_map (f := fun t => max (t - a) 0) measurable_snd.aemeasurable (by fun_prop), coupling_snd_marginal,
      level_pairing_eq_integral hx (by fun_prop), ← integral_indicator hS.mea_102]
    congr 1
    ext ω
    by_cases hω : a ≤ f ω
    · rw [indicator_of_mem (s := f ⁻¹' Ici a) hω, max_eq_left (sub_nonneg.2 hω)]
    · rw [indicator_of_notMem (s := f ⁻¹' Ici a) hω, max_eq_right (sub_nonpos.2 (not_le.1 hω).le)]
  have e₂ : ∫ p, (p.1 * p.2 - a * p.1) ∂theta_add_two_smul (algebraic_independent_of_adjoin_eq_top S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [integral_sub (integrable_coordinate_product _ _) i₂, integral_const_mul, ← Mri_100.independent_sum_matrix_estimate, ← eq_integral_fst, residual_total_eq_val,
      hS.independent_sum_matrix_estimate hx, hS.transfer_of_surjective_reindexing, integral_sub int.integrableOn (integrable_const a).integrableOn, setIntegral_const,
      smul_eq_mul, mul_comm]
  have range : ∀ᵐ p ∂theta_add_two_smul (algebraic_independent_of_adjoin_eq_top S) x, p.1 ∈ Icc (0 : ℝ) 1 := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rw [map_fst_joint_measure, Φ.law hS.rep]
    refine (ae_map_iff (Φ.mea_102 hS.rep).aemeasurable measurableSet_Icc).2 (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ f ⁻¹' Ici a <;> simp only [hω, indicator_of_mem, indicator_of_notMem, not_false_eq_true] <;> simp
  have le : (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) ≤ᵐ[theta_add_two_smul (algebraic_independent_of_adjoin_eq_top S) x] fun p => max (p.2 - a) 0 :=
    range.mono fun p hp => by
      nlinarith [mul_nonneg hp.1 (sub_nonneg.2 (le_max_left (p.2 - a) 0)),
        mul_nonneg (sub_nonneg.2 hp.2) (le_max_right (p.2 - a) 0)]
  have sub : Ici (1 : ℝ) ×ˢ (univ : Set ℝ) ≤ᵐ[theta_add_two_smul (algebraic_independent_of_adjoin_eq_top S) x] Ici (1 : ℝ) ×ˢ Ici a := by
    filter_upwards [range, (integral_eq_iff_of_ae_le i₃ i₁ le).1 (e₂.trans e₁.symm)] with p hp eq mem
    have one : p.1 = 1 := le_antisymm hp.2 mem.1
    rw [one] at eq
    exact ⟨mem.1, mem_Ici.2 (by linarith [le_max_right (p.2 - a) 0])⟩
  have below : S ≤ x.step a := inf_eq_left.1 (Con_101.eq_of_le_of_val_ge inf_le_left (by
    have := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
    rwa [← Measure.real, ← Measure.real, measure_upper_rectangle_eq_inf, real_ici_prod_univ, residual_filtration_step_one] at this))
  rwa [← Con_101.eq_of_le_of_val_ge below (by rw [valuation_configuration_insert hx, hS.transfer_of_surjective_reindexing])]

theorem plane_distance_and_measure (hx : Φ.Rep f x) (hy : Φ.Rep g y) : theta_add_two_smul x y = ν.map fun ω => (f ω, g ω) :=
  joint_measure_eq_of_upper_rectangles _ _ fun a b => by
    rw [map_measureReal_apply ((Φ.mea_102 hx).prodMk (Φ.mea_102 hy)) (measurableSet_Ici.prod measurableSet_Ici),
      (represents_superlevel_step hx a).val_inf_eq_measure_inter (represents_superlevel_step hy b)]
    rfl

theorem indicator_pairing_vanishes (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z)
    (inf : ∀ a b, 0 ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (y.step a ⊓ z.step b)) x) (sup : ∀ a b, 0 ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (y.step a ⊔ z.step b)) x)
    (hy0 : ∀ a, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (y.step a)) x = 0) (h_loc_8439 : ∀ b, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step b)) x = 0) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (is_integral_of_jet_coordinates : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  refine integral_eq_zero_of_upper_rectangles (Φ.mea_102 hx) int ((Φ.mea_102 hy).prodMk (Φ.mea_102 hz)) (fun a b => ?_) hF is_integral_of_jet_coordinates
  have uniform_bound_self_adjoint_integral_matrix := represents_superlevel_step hy a
  have exists_subst_hom_preserving_constant := represents_superlevel_step hz b
  have h₁ := inf a b
  have h₂ := sup a b
  have h₃ := hy0 a
  have h₄ := h_loc_8439 b
  rw [(uniform_bound_self_adjoint_integral_matrix.log_quadratic_bound exists_subst_hom_preserving_constant).independent_sum_matrix_estimate hx] at h₁
  rw [(uniform_bound_self_adjoint_integral_matrix.ana_100 exists_subst_hom_preserving_constant).independent_sum_matrix_estimate hx] at h₂
  rw [uniform_bound_self_adjoint_integral_matrix.independent_sum_matrix_estimate hx] at h₃
  rw [exists_subst_hom_preserving_constant.independent_sum_matrix_estimate hx] at h₄
  have sym_101 := Measure.restrict_union_add_inter (μ := ν) (g ⁻¹' Ici a) exists_subst_hom_preserving_constant.mea_102
  have := congrArg (fun m => ∫ ω, f ω ∂m) sym_101
  simp only [integral_add_measure int.integrableOn int.integrableOn] at this
  change ∫ ω in g ⁻¹' Ici a ∩ h ⁻¹' Ici b, f ω ∂ν = 0
  linarith

theorem pairing_integrand_eq_integral_sq (hx : Φ.Rep f x) (hy : Φ.Rep g y) (a : ℝ) : filtration_pairing_integrand x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  rw [filtration_pairing_integrand, plane_distance_and_measure hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici) (by fun_prop)
    ((Φ.mea_102 hx).prodMk (Φ.mea_102 hy)).aemeasurable]
  simp [mk_preimage_prod]

theorem filtration_pairing_integrand_smul_left (hx : Φ.Rep f x) (hy : Φ.Rep g y) (c : ℝ≥0) (a : ℝ) : filtration_pairing_integrand (c • x) y a = c ^ 2 * filtration_pairing_integrand x y a := by
  simp only [pairing_integrand_eq_integral_sq (Φ.smul c hx) hy, pairing_integrand_eq_integral_sq hx hy, mul_pow, integral_const_mul]

theorem pairing_zero_comparison (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ)
    (h0 : ∫ ω in h ⁻¹' Ici a, f ω * g ω ∂ν = 0) : filtration_pairing_integrand (x ⊞₂ y) z a = filtration_pairing_integrand x z a + filtration_pairing_integrand y z a := by
  have i₁ := (Φ.memLp hx).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₂ := (Φ.memLp hy).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : IntegrableOn (fun ω => f ω ^ 2 + g ω ^ 2) (h ⁻¹' Ici a) ν := i₁.add i₂
  have e : ∀ ω, (f ω + g ω) ^ 2 = f ω ^ 2 + g ω ^ 2 + 2 * (f ω * g ω) := fun ω => by ring
  simp only [pairing_integrand_eq_integral_sq (Φ.add hx hy) hz, pairing_integrand_eq_integral_sq hx hz, pairing_integrand_eq_integral_sq hy hz, e]
  rw [integral_add i₄ i₃.integrableOn, integral_add i₁ i₂, integral_const_mul, h0, mul_zero, add_zero]

theorem sqrt_pairing_sub_le_dist (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ) :
    |√(filtration_pairing_integrand x z a) - √(filtration_pairing_integrand y z a)| ≤ dist x y := by
  have hA : MeasurableSet (h ⁻¹' Ici a) := Φ.mea_102 hz measurableSet_Ici
  have cut : ∀ {f x}, Φ.Rep f x → ∃ u, Φ.Rep ((h ⁻¹' Ici a).indicator f) u ∧ √(filtration_pairing_integrand x z a) = isi_100 u := fun hx => by
    obtain ⟨u, hu⟩ := Φ.ex ((Φ.mea_102 hx).indicator hA) ((Φ.memLp hx).indicator hA)
    refine ⟨u, hu, ?_⟩
    rw [← Real.sqrt_sq (matrix_norm_nonneg u), norm_sq_eq_step_sum hu, pairing_integrand_eq_integral_sq hx hz, ← integral_indicator hA]
    simp only [sq, ← indicator_mul_left, ← indicator_mul_right, indicator_indicator, inter_self]
  obtain ⟨u, hu, map_partial_sum⟩ := cut hx
  obtain ⟨v, wed_100, ev⟩ := cut hy
  rw [map_partial_sum, ev]
  refine (abs_dist_sub_le u v 0).trans ((sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_)
  rw [frame_dist_sq_eq_integral hu wed_100, frame_dist_sq_eq_integral hx hy]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq
    (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ h ⁻¹' Ici a
  · simp only [indicator_of_mem hω, le_refl]
  · simpa only [indicator_of_notMem hω, sub_self, zero_pow two_ne_zero] using sq_nonneg _

theorem integral_sq_mul_comparison (hx : Φ.Rep f x) (hy : Φ.Rep g y) {c : ℝ} (hc : ∀ a, filtration_pairing_integrand x y a = val (y.step a) * c)
    {F : ℝ → ℝ} (hF : Measurable F) (i₁ : Integrable (fun ω => f ω ^ 2 * F (g ω)) ν)
    (i₂ : Integrable (fun ω => F (g ω)) ν) : ∫ ω, f ω ^ 2 * F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  have int := (Φ.memLp hx).integrable_sq
  have := integral_eq_zero_of_upper_rectangles (f := fun ω => f ω ^ 2 - c) (G := fun ω => (g ω, g ω))
    (((Φ.mea_102 hx).pow_const 2).sub_const c) (int.sub (integrable_const c)) ((Φ.mea_102 hy).prodMk (Φ.mea_102 hy))
    (fun a b => ?_) (hF.comp measurable_fst) (by simp only [sub_mul]; exact i₁.sub (i₂.const_mul c))
  · simp only [sub_mul, Function.comp_apply] at this
    rwa [integral_sub i₁ (i₂.const_mul c), integral_const_mul, sub_eq_zero] at this
  · rw [mk_preimage_prod, ← preimage_inter, Ici_inter_Ici,
      integral_sub int.integrableOn (integrable_const c).integrableOn, ← pairing_integrand_eq_integral_sq hx hy, hc, setIntegral_const,
      valuation_configuration_insert hy, smul_eq_mul, sub_self]

end Ari_102.Mri_100.Flat
