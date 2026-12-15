module

public import P.ExistsFiniteMeasureRepresentation_M48627

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100.Flat
open MetricCone
open Con_101 (eq_of_le_of_val_ge)
variable {L : Type*} [CompleteValuedLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g h : Ω → ℝ} {x y z : Mri_100 L} {A B : Set Ω} {S T : L}

private theorem interval_integral_formula (hx : Φ.Rep f x) : Integrable (fun ω => f ω ^ 2) ν :=
  (Φ.memLp hx).integrable_sq

private theorem den_mul_matrix_eq_one (hx : Φ.Rep f x) (hy : Φ.Rep g y) :
    Integrable (fun ω => f ω * g ω) ν :=
  (Φ.memLp hx).integrable_mul (Φ.memLp hy)

theorem norm_sq_eq_step_sum (hx : Φ.Rep f x) : isi_100 x ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [← pairing_self_eq_norm_sq, Φ.independent_sum_matrix_estimate hx hx]; simp only [sq]

theorem frame_dist_sq_eq_integral (hx : Φ.Rep f x) (hy : Φ.Rep g y) : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  rw [dist_sq_eq_symm_integral, norm_sq_eq_step_sum hx, norm_sq_eq_step_sum hy, Φ.independent_sum_matrix_estimate hx hy, ← integral_add (interval_integral_formula hx) (interval_integral_formula hy),
    ← integral_const_mul, ← integral_sub (f := fun ω => f ω ^ 2 + g ω ^ 2)
    ((interval_integral_formula hx).add (interval_integral_formula hy)) ((den_mul_matrix_eq_one hx hy).const_mul 2)]
  congr 1; funext ω; ring

theorem plane_interpolation_bound (hx : Φ.Rep f x) (hy : Φ.Rep f y) : x = y := by
  simpa using frame_dist_sq_eq_integral hx hy

theorem exists_bounded_local_ideal_expansion (Φ : Flat L ν) : Φ.Rep (fun _ => 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ => (0 : ℝ)) measurable_const MemLp.zero'
  have : isi_100 x ^ 2 = 0 := by simpa using norm_sq_eq_step_sum hx
  rwa [gauge_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 this)] at hx

theorem flat_measure_univ (Φ : Flat L ν) : ν.real univ = paired_integrals_eq_diagonal L := by
  have h := measure_real_univ (0 : Mri_100 L)
  rw [Φ.law (exists_bounded_local_ideal_expansion Φ), measureReal_def, Measure.map_apply measurable_const MeasurableSet.univ,
    preimage_univ] at h
  rw [measureReal_def, h]

theorem valuation_configuration_insert (hx : Φ.Rep f x) (a : ℝ) : val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← measure_ici_eq_step, Φ.law hx, measureReal_def, measureReal_def,
    Measure.map_apply (Φ.mea_102 hx) measurableSet_Ici]

theorem level_pairing_eq_integral (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ t, F t ∂x.exists_computable_theta_level = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.mea_102 hx).aemeasurable hF.aestronglyMeasurable]

theorem integrable_iff_comp_rep (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F x.exists_computable_theta_level ↔ Integrable (fun ω => F (f ω)) ν := by
  rw [Φ.law hx]
  exact integrable_map_measure hF.aestronglyMeasurable (Φ.mea_102 hx).aemeasurable

structure IntegralMatrixHypotheses (Φ : Flat L ν) (A : Set Ω) (S : L) : Prop where
  mea_102 : MeasurableSet A
  rep : Φ.Rep (A.indicator 1) (algebraic_independent_of_adjoin_eq_top S)

theorem IntegralMatrixHypotheses.independent_sum_matrix_estimate (hS : Φ.IntegralMatrixHypotheses A S) (hx : Φ.Rep f x) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.independent_sum_matrix_estimate hS.rep hx, ← integral_indicator hS.mea_102]
  congr 1; funext ω
  by_cases hω : ω ∈ A <;> simp [hω]

theorem IntegralMatrixHypotheses.val_inf_eq_measure_inter (hS : Φ.IntegralMatrixHypotheses A S) (hT : Φ.IntegralMatrixHypotheses B T) : val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← bilinear_residual_eq_val_inf, Φ.independent_sum_matrix_estimate hS.rep hT.rep, ← integral_indicator_one (hS.mea_102.inter hT.mea_102)]
  rw [inter_indicator_one]; rfl

theorem IntegralMatrixHypotheses.transfer_of_surjective_reindexing (hS : Φ.IntegralMatrixHypotheses A S) : val S = ν.real A := by
  simpa using hS.val_inf_eq_measure_inter hS

theorem IntegralMatrixHypotheses.mono (hS : Φ.IntegralMatrixHypotheses A S) (hT : Φ.IntegralMatrixHypotheses B T) (h : A ⊆ B) : S ≤ T :=
  inf_eq_left.1 <| eq_of_le_of_val_ge inf_le_left <| le_of_eq <| by
    rw [hS.val_inf_eq_measure_inter hT, inter_eq_left.2 h, hS.transfer_of_surjective_reindexing]

variable [IsFiniteMeasure ν]
theorem exists_power_series_eval_hom (Φ : Flat L ν) (hA : MeasurableSet A) : ∃ S, Φ.IntegralMatrixHypotheses A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1 : ℝ)).indicator hA)
  refine ⟨x.step 1, hA, ?_⟩
  have pre : ∀ a, A.indicator (1 : Ω → ℝ) ⁻¹' Ici a =
      if a ≤ 0 then univ else if a ≤ 1 then A else ∅ := fun a => by
    ext ω; by_cases hω : ω ∈ A <;> split_ifs <;> simp [hω] <;> linarith
  have hx' : x = algebraic_independent_of_adjoin_eq_top (x.step 1) := by
    ext a
    have wed_100 := valuation_configuration_insert hx a
    rw [pre] at wed_100
    rw [single_step_apply]
    split_ifs at wed_100 ⊢ with h0 h1
    · exact eq_of_le_of_val_ge le_top (by rw [wed_100, flat_measure_univ Φ]; rfl)
    · refine (eq_of_le_of_val_ge (x.anti h1) ?_).symm
      rw [wed_100, valuation_configuration_insert hx 1, pre]; norm_num
    · exact (eq_of_le_of_val_ge bot_le (by simp [wed_100, CompleteValuedLattice.val_bot (L := L)])).symm
  exact hx' ▸ hx

theorem IntegralMatrixHypotheses.log_quadratic_bound (hS : Φ.IntegralMatrixHypotheses A S) (hT : Φ.IntegralMatrixHypotheses B T) : Φ.IntegralMatrixHypotheses (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := exists_power_series_eval_hom Φ (hS.mea_102.inter hT.mea_102)
  have hle : U ≤ S ⊓ T := le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right)
  exact eq_of_le_of_val_ge hle (le_of_eq (by rw [hS.val_inf_eq_measure_inter hT, hU.transfer_of_surjective_reindexing])) ▸ hU

theorem IntegralMatrixHypotheses.ana_100 (hS : Φ.IntegralMatrixHypotheses A S) (hT : Φ.IntegralMatrixHypotheses B T) : Φ.IntegralMatrixHypotheses (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := exists_power_series_eval_hom Φ (hS.mea_102.union hT.mea_102)
  have hle : S ⊔ T ≤ U := sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right)
  have wed_100 : val U ≤ val (S ⊔ T) := by
    linarith [Con_101.sym_101 S T, measureReal_union_add_inter (μ := ν) (s := A) hT.mea_102,
      hS.val_inf_eq_measure_inter hT, hS.transfer_of_surjective_reindexing, hT.transfer_of_surjective_reindexing, hU.transfer_of_surjective_reindexing]
  exact (eq_of_le_of_val_ge hle wed_100).symm ▸ hU

private theorem theta_self_eq_map_diagonal (x : Mri_100 L) : theta_add_two_smul x x = x.exists_computable_theta_level.map fun t => (t, t) := by
  refine (joint_measure_eq_of_upper_rectangles (μ := x.exists_computable_theta_level.map fun t => (t, t)) x x fun a b => ?_)
  rw [measureReal_def, Measure.map_apply (measurable_id'.prodMk measurable_id')
    (measurableSet_Ici.prod measurableSet_Ici), ← measureReal_def]
  have e : (fun t : ℝ => (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) := by ext t; simp
  rw [e, measure_ici_eq_step]
  rcases le_total a b with hab | hab <;> simp [hab, x.anti hab]

private theorem step_pairing_eq_tail_integral (hx : Φ.Rep f x) (a : ℝ) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) x = ∫ ω in f ⁻¹' Ici a, f ω ∂ν := by
  have hm : Measurable fun t : ℝ => if a ≤ t then t else 0 :=
    Measurable.ite measurableSet_Ici measurable_id measurable_const
  have par_101 : Measurable fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0 :=
    Measurable.ite (measurableSet_Ici.preimage measurable_fst) measurable_snd measurable_const
  rw [transition_eq_integral_threshold, theta_self_eq_map_diagonal, integral_map (measurable_id'.prodMk measurable_id').aemeasurable
    par_101.aestronglyMeasurable]
  dsimp only
  rw [level_pairing_eq_integral hx hm, ← integral_indicator (measurableSet_Ici.preimage (Φ.mea_102 hx))]
  congr 1

theorem represents_superlevel_step (hx : Φ.Rep f x) (a : ℝ) : Φ.IntegralMatrixHypotheses (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨U, hU⟩ := exists_power_series_eval_hom Φ (measurableSet_Ici.preimage (Φ.mea_102 hx))
  have hvU : val U = val (x.step a) := by rw [hU.transfer_of_surjective_reindexing, valuation_configuration_insert hx]
  have hip := sub_eq_zero.2 ((step_pairing_eq_tail_integral hx a).trans (hU.independent_sum_matrix_estimate hx).symm)
  rw [step_pairing_eq_integral, step_pairing_eq_integral,
    ← integral_sub (integrable_meet_step_sub _ x) (integrable_meet_step_sub _ x)] at hip
  have hnn : ∀ b, 0 ≤ (val (x.step a ⊓ x.step b) - if b ≤ 0 then val (x.step a) else 0) -
      (val (U ⊓ x.step b) - if b ≤ 0 then val U else 0) := fun b => by
    rw [hvU, sub_sub_sub_cancel_right, sub_nonneg]
    rcases le_or_gt b a with hb | hb
    · rw [inf_eq_left.2 (x.anti hb), ← hvU]; exact val_mono inf_le_left
    · rw [inf_eq_right.2 (x.anti hb.le)]; exact val_mono inf_le_right
  have hae := (integral_eq_zero_iff_of_nonneg hnn
    ((integrable_meet_step_sub _ x).sub (integrable_meet_step_sub _ x))).1 hip
  have hle : U ≤ x.step a := by
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    have eva_108 : (ae (volume.restrict (Ioo b a))).NeBot := by
      rw [ae_neBot]; simpa using hb
    obtain ⟨t, ht, h_loc_9617⟩ := ((ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo b a))).and
      (ae_restrict_of_ae hae)).exists
    have e : val (U ⊓ x.step t) = val U := by
      simp only [Pi.zero_apply, hvU, sub_sub_sub_cancel_right, inf_eq_left.2 (x.anti ht.2.le)]
        at h_loc_9617
      linarith
    exact (inf_eq_left.1 (eq_of_le_of_val_ge inf_le_left e.ge)).trans (x.anti ht.1.le)
  exact eq_of_le_of_val_ge hle hvU.ge ▸ hU

theorem plane_distance_and_measure (hx : Φ.Rep f x) (hy : Φ.Rep g y) : theta_add_two_smul x y = ν.map fun ω => (f ω, g ω) := by
  refine joint_measure_eq_of_upper_rectangles x y fun a b => ?_
  rw [measureReal_def, Measure.map_apply ((Φ.mea_102 hx).prodMk (Φ.mea_102 hy))
    (measurableSet_Ici.prod measurableSet_Ici), mk_preimage_prod, ← measureReal_def,
    (represents_superlevel_step hx a).val_inf_eq_measure_inter (represents_superlevel_step hy b)]

theorem indicator_pairing_vanishes (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z)
    (inf : ∀ a b, 0 ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (y.step a ⊓ z.step b)) x)
    (sup : ∀ a b, 0 ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (y.step a ⊔ z.step b)) x)
    (hy0 : ∀ a, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (y.step a)) x = 0) (h_loc_8439 : ∀ b, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step b)) x = 0) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (is_integral_of_jet_coordinates : Integrable (fun ω => f ω * F (g ω, h ω)) ν) :
    ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hf := (Φ.memLp hx).integrable one_le_two
  refine integral_eq_zero_of_upper_rectangles (G := fun ω => (g ω, h ω)) (Φ.mea_102 hx) hf
    ((Φ.mea_102 hy).prodMk (Φ.mea_102 hz)) (fun a b => ?_) hF is_integral_of_jet_coordinates
  have hA := represents_superlevel_step hy a
  have hB := represents_superlevel_step hz b
  have key : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (y.step a ⊔ z.step b)) x + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (y.step a ⊓ z.step b)) x
      = matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (y.step a)) x + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step b)) x := by
    rw [(hA.ana_100 hB).independent_sum_matrix_estimate hx, (hA.log_quadratic_bound hB).independent_sum_matrix_estimate hx, hA.independent_sum_matrix_estimate hx, hB.independent_sum_matrix_estimate hx,
      ← integral_indicator (hA.mea_102.union hB.mea_102), ← integral_indicator (hA.mea_102.inter hB.mea_102),
      ← integral_indicator hA.mea_102, ← integral_indicator hB.mea_102,
      ← integral_add (hf.indicator (hA.mea_102.union hB.mea_102)) (hf.indicator (hA.mea_102.inter hB.mea_102)),
      ← integral_add (hf.indicator hA.mea_102) (hf.indicator hB.mea_102)]
    simp only [indicator_union_add_inter_apply]
  rw [mk_preimage_prod, ← (hA.log_quadratic_bound hB).independent_sum_matrix_estimate hx]
  linarith [inf a b, sup a b, hy0 a, h_loc_8439 b]

theorem pairing_integrand_eq_integral_sq (hx : Φ.Rep f x) (hy : Φ.Rep g y) (a : ℝ) :
    filtration_pairing_integrand x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  have hG := (Φ.mea_102 hx).prodMk (Φ.mea_102 hy)
  rw [filtration_pairing_integrand, plane_distance_and_measure hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici)
    (measurable_fst.pow_const 2).aestronglyMeasurable hG.aemeasurable, mk_preimage_prod,
    preimage_univ, univ_inter]

theorem filtration_pairing_integrand_smul_left (hx : Φ.Rep f x) (hy : Φ.Rep g y) (c : ℝ≥0) (a : ℝ) :
    filtration_pairing_integrand (c • x) y a = c ^ 2 * filtration_pairing_integrand x y a := by
  rw [pairing_integrand_eq_integral_sq (Φ.smul c hx) hy, pairing_integrand_eq_integral_sq hx hy, ← integral_const_mul]
  congr 1; funext ω; ring

theorem pairing_zero_comparison (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ)
    (h0 : ∫ ω in h ⁻¹' Ici a, f ω * g ω ∂ν = 0) :
    filtration_pairing_integrand (x ⊞₂ y) z a = filtration_pairing_integrand x z a + filtration_pairing_integrand y z a := by
  rw [pairing_integrand_eq_integral_sq (Φ.add hx hy) hz, pairing_integrand_eq_integral_sq hx hz, pairing_integrand_eq_integral_sq hy hz]
  simp only [add_sq', mul_assoc]
  have ist_101 := (interval_integral_formula hx).restrict (s := h ⁻¹' Ici a)
  have ite_101 := (interval_integral_formula hy).restrict (s := h ⁻¹' Ici a)
  rw [integral_add (f := fun ω => f ω ^ 2 + g ω ^ 2) (ist_101.add ite_101)
    (((den_mul_matrix_eq_one hx hy).restrict).const_mul 2), integral_add ist_101 ite_101, integral_const_mul, h0,
    mul_zero, add_zero]

theorem sqrt_pairing_sub_le_dist (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ) :
    |√(filtration_pairing_integrand x z a) - √(filtration_pairing_integrand y z a)| ≤ dist x y := by
  have hB : MeasurableSet (h ⁻¹' Ici a) := measurableSet_Ici.preimage (Φ.mea_102 hz)
  obtain ⟨x', hx'⟩ := Φ.ex ((Φ.mea_102 hx).indicator hB) ((Φ.memLp hx).indicator hB)
  obtain ⟨y', hy'⟩ := Φ.ex ((Φ.mea_102 hy).indicator hB) ((Φ.memLp hy).indicator hB)
  have e : ∀ {k : Ω → ℝ} {w w' : Mri_100 L}, Φ.Rep k w → Φ.Rep ((h ⁻¹' Ici a).indicator k) w' →
      filtration_pairing_integrand w z a = isi_100 w' ^ 2 := fun hw hw' => by
    rw [pairing_integrand_eq_integral_sq hw hz, norm_sq_eq_step_sum hw', ← integral_indicator hB]
    congr 1; funext ω
    by_cases hω : ω ∈ h ⁻¹' Ici a <;> simp [hω]
  have hd : dist x' y' ^ 2 ≤ dist x y ^ 2 := by
    rw [frame_dist_sq_eq_integral hx' hy', frame_dist_sq_eq_integral hx hy]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
      ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ h ⁻¹' Ici a <;> simp [hω, sq_nonneg]
  rw [e hx hx', e hy hy', Real.sqrt_sq (matrix_norm_nonneg _), Real.sqrt_sq (matrix_norm_nonneg _)]
  exact (abs_dist_sub_le x' y' 0).trans
    ((pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hd)

theorem integral_sq_mul_comparison (hx : Φ.Rep f x) (hy : Φ.Rep g y) {c : ℝ}
    (hc : ∀ a, filtration_pairing_integrand x y a = val (y.step a) * c) {F : ℝ → ℝ} (hF : Measurable F)
    (i₁ : Integrable (fun ω => f ω ^ 2 * F (g ω)) ν) (i₂ : Integrable (fun ω => F (g ω)) ν) :
    ∫ ω, f ω ^ 2 * F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  rcases lt_or_ge c 0 with hc0 | hc0
  · have wed_100 : ∀ a, val (y.step a) = 0 := fun a => le_antisymm
      (by nlinarith [padic_val_rat_nonneg_of_abs_le_one (y.step a), filtration_pairing_integrand_nonneg x y a, hc a]) (padic_val_rat_nonneg_of_abs_le_one _)
    have r := flat_measure_univ Φ
    rw [← (by simpa [wed_100] using tendsto_step_neg_nat y : 0 = paired_integrals_eq_diagonal L), measureReal_eq_zero_iff] at r
    simp [Measure.measure_univ_eq_zero.1 r]
  · have hg := Φ.mea_102 hy
    have fin : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)) :=
      isFiniteMeasure_withDensity (interval_integral_formula hx).lintegral_lt_top.ne
    have hmeas : (ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)).map g =
        ENNReal.ofReal c • ν.map g := by
      refine Measure.ext_of_Ici _ _ fun a => ?_
      rw [Measure.map_apply hg measurableSet_Ici,
        withDensity_apply _ (measurableSet_Ici.preimage hg), Measure.smul_apply,
        Measure.map_apply hg measurableSet_Ici, smul_eq_mul,
        ← ofReal_integral_eq_lintegral_ofReal (interval_integral_formula hx).integrableOn
          (Eventually.of_forall fun ω => sq_nonneg (f ω)), ← pairing_integrand_eq_integral_sq hx hy, hc a, valuation_configuration_insert hy,
        ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
    have e1 : ∫ t, F t ∂((ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)).map g) =
        ∫ ω, f ω ^ 2 * F (g ω) ∂ν := by
      rw [integral_map hg.aemeasurable hF.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul
          ((Φ.mea_102 hx).pow_const 2).ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext ω; simp [sq_nonneg]
    rw [← e1, hmeas, integral_smul_measure, integral_map hg.aemeasurable hF.aestronglyMeasurable,
      ENNReal.toReal_ofReal hc0, smul_eq_mul]

end Ari_102.Mri_100.Flat
