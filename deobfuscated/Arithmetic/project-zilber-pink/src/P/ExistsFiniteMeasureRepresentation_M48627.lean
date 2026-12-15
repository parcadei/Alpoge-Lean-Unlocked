module

public import P.ExistsCellMeasureOfSteps_M56375
public import P.StepPairingEqIntegral_M95519

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102

theorem integral_eq_zero_of_upper_rectangles {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f : Ω → ℝ} {G : Ω → ℝ × ℝ} (hf : Measurable f) (int : Integrable f ν) (hG : Measurable G)
    (h : ∀ a b, ∫ ω in G ⁻¹' (Ici a ×ˢ Ici b), f ω ∂ν = 0) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (is_integral_of_jet_coordinates : Integrable (fun ω => f ω * F (G ω)) ν) : ∫ ω, f ω * F (G ω) ∂ν = 0 := by
  let μ₁ := (ν.withDensity fun ω => ENNReal.ofReal (f ω)).map G
  let μ₂ := (ν.withDensity fun ω => ENNReal.ofReal (-f ω)).map G
  have : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (f ω)) :=
    isFiniteMeasure_withDensity_ofReal int.2
  have : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (-f ω)) :=
    isFiniteMeasure_withDensity_ofReal int.neg.2
  have push : ∀ g : Ω → ℝ, Measurable g → ∀ H : ℝ × ℝ → ℝ, Measurable H →
      ∫ p, H p ∂(ν.withDensity fun ω => ENNReal.ofReal (g ω)).map G
        = ∫ ω, max (g ω) 0 * H (G ω) ∂ν := by
    intro g hg H hH
    rw [integral_map hG.aemeasurable hH.aestronglyMeasurable]
    erw [integral_withDensity_eq_integral_smul hg.real_toNNReal]
    simp [NNReal.smul_def, Real.coe_toNNReal']
  have split : ∀ H : ℝ × ℝ → ℝ, Measurable H → Integrable (fun ω => f ω * H (G ω)) ν →
      ∫ ω, f ω * H (G ω) ∂ν = ∫ p, H p ∂μ₁ - ∫ p, H p ∂μ₂ := by
    intro H hH hi
    have part : ∀ g : Ω → ℝ, Measurable g → (∀ ω, |g ω| ≤ |f ω|) →
        Integrable (fun ω => max (g ω) 0 * H (G ω)) ν := fun g hg hgf =>
      hi.norm.mono' ((hg.max measurable_const).mul (hH.comp hG)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          simp only [norm_mul, Real.norm_eq_abs]; gcongr ?_ * _
          rcases le_total (g ω) 0 with hg0 | hg0 <;> simp [hg0, hgf ω])
    rw [push f hf H hH, push (fun ω => -f ω) hf.neg H hH,
      ← integral_sub (part f hf fun _ => le_rfl)
        (part (fun ω => -f ω) hf.neg fun _ => (abs_neg _).le)]
    congr 1 with ω
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have eq : μ₁ = μ₂ := by
    refine Mri_100.measure_ext_upper_orthants fun a b => ?_
    have hQ : MeasurableSet (Ici a ×ˢ Ici b) := measurableSet_Ici.prod measurableSet_Ici
    have e : (fun ω => f ω * (Ici a ×ˢ Ici b).indicator 1 (G ω))
        = (G ⁻¹' (Ici a ×ˢ Ici b)).indicator f := by
      ext ω; simp only [Set.indicator, Pi.one_apply, mem_preimage]; split_ifs <;> simp
    have := split ((Ici a ×ˢ Ici b).indicator 1) (measurable_const.indicator hQ)
      (e ▸ int.indicator (hG hQ))
    rw [integral_indicator_one hQ, integral_indicator_one hQ, e, integral_indicator (hG hQ), h]
      at this
    linarith
  rw [split F hF is_integral_of_jet_coordinates, eq, sub_self]

namespace Mri_100
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

private theorem eq_zero_of_ae_zero_left_continuous {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  by_contra eva_108
  obtain ⟨l, hl, hsub⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.1 (cont.eventually (eventually_ne_nhds eva_108))
  have h_loc_13536 : volume (Ioo l a) = 0 :=
    measure_mono_null (fun b hb => by simpa using hsub hb) (ae_iff.1 ae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h_loc_13536
  linarith [mem_Iio.1 hl]

theorem bilinear_form_step_eq_zero {x y : Mri_100 L} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (h : ∀ a, 0 ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (y.step a)) x) (h0 : matrix_family_bilinear_form y x = 0)
    (a : ℝ) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (y.step a)) x = 0 := by
  let g : ℝ → ℝ := fun b => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (y.step b)) x
  have hg : (fun b => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (y.step b)) x - if b ≤ 0 then x.mul_volume_ball_le_lintegral_of_circle_average else 0) = g := by
    ext b; simp [g, hx]
  have int : Integrable g := hg ▸ integrable_centered_weighted_tail y x
  have hint : ∫ b, g b = 0 := by rw [← h0, integrable_and_pairing_eq_integral y x, hg]
  refine eq_zero_of_ae_zero_left_continuous ((integral_eq_zero_iff_of_nonneg (fun b => h b) int).1 hint) ?_
  exact ((continuous_bilinear_form_1.comp (continuous_id.prodMk continuous_const)).tendsto _).comp
    (tendsto_step_left y a)

theorem distribution_smul (c : ℝ≥0) (x : Mri_100 L) : (c • x).exists_computable_theta_level = x.exists_computable_theta_level.map fun t : ℝ => c * t := by
  have hm : Measurable fun t : ℝ => (c : ℝ) * t := measurable_const.mul measurable_id
  refine (mee_100 (c • x) (μ := x.exists_computable_theta_level.map fun t : ℝ => (c : ℝ) * t) fun a => ?_)
  rw [map_measureReal_apply hm measurableSet_Ici]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [MetricCone.nnreal_zero_smul, zero_step]
    by_cases ha : a ≤ 0 <;> simp [ha, measure_real_univ, paired_integrals_eq_diagonal, CompleteValuedLattice.val_bot]
  · have hc' : (0 : ℝ) < c := by positivity
    have : (fun t : ℝ => (c : ℝ) * t) ⁻¹' Ici a = Ici (a / c) := by
      ext t; simp [div_le_iff₀' hc']
    rw [this, measure_ici_eq_step, smul_step_bounds hc]

theorem product_measure_identity {x y : Mri_100 L}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b)) :
    theta_add_two_smul x y = x.exists_computable_theta_level.prod y.exists_computable_theta_level := by
  refine (joint_measure_eq_of_upper_rectangles x y (μ := x.exists_computable_theta_level.prod y.exists_computable_theta_level) fun a b => ?_)
  rw [measureReal_prod_prod, measure_ici_eq_step, measure_ici_eq_step, h]

def filtration_pairing_integrand (x y : Mri_100 L) (a : ℝ) : ℝ := ∫ p in univ ×ˢ Ici a, p.1 ^ 2 ∂theta_add_two_smul x y

theorem filtration_pairing_integrand_nonneg (x y : Mri_100 L) (a : ℝ) : 0 ≤ filtration_pairing_integrand x y a :=
  integral_nonneg fun p => sq_nonneg p.1

theorem filtration_pairing_integrand_le (x y : Mri_100 L) (a : ℝ) : filtration_pairing_integrand x y a ≤ isi_100 x ^ 2 := by
  rw [norm_sq_eq_integral_sq, ← map_fst_joint_measure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact setIntegral_le_integral (fst_mem_lp_two x y).integrable_sq
    (Eventually.of_forall fun p => sq_nonneg p.1)

theorem pairing_integrand_eq {x y : Mri_100 L}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b))
    (a : ℝ) : filtration_pairing_integrand x y a = val (y.step a) * isi_100 x ^ 2 := by
  rw [filtration_pairing_integrand, product_measure_identity h, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_fun_fst (fun t : ℝ => t ^ 2), measureReal_restrict_apply_univ, measure_ici_eq_step, norm_sq_eq_integral_sq,
    smul_eq_mul]

structure Flat (L : Type*) [CompleteValuedLattice L] {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) where
  Rep : (Ω → ℝ) → Mri_100 L → Prop
  mea_102 : ∀ {f x}, Rep f x → Measurable f
  memLp : ∀ {f x}, Rep f x → MemLp f 2 ν
  ex : ∀ {f}, Measurable f → MemLp f 2 ν → ∃ x, Rep f x
  add : ∀ {f g x y}, Rep f x → Rep g y → Rep (fun ω => f ω + g ω) (x ⊞₂ y)
  smul : ∀ (c : ℝ≥0) {f x}, Rep f x → Rep (fun ω => c * f ω) (c • x)
  independent_sum_matrix_estimate : ∀ {f g x y}, Rep f x → Rep g y → matrix_family_bilinear_form x y = ∫ ω, f ω * g ω ∂ν
  law : ∀ {f x}, Rep f x → x.exists_computable_theta_level = ν.map f

theorem Pai_100.exists_finite_measure_representation {J : Type} [Fintype J] {x x' : J → Mri_100 L} (h : Pai_100 x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Flat L ν),
      ∀ j, Φ.Rep (fun ω => ω j) (x j) := by
  obtain ⟨ν, fin, norm_kronecker_eq_mul, iso, log_height_add_le_of_finrank_le, aeval_smul_of_homogeneous_2, h_loc_18213, h_loc_11455, -⟩ := h.exists_additive_lp_isometry
  have exists_arithmetic_family : norm_kronecker_eq_mul 0 = 0 := by simpa using aeval_smul_of_homogeneous_2 0 0
  have h_loc_1189 : ∀ F, isi_100 (norm_kronecker_eq_mul F) = ‖F‖ := fun F => by
    rw [MetricCone.isi_100, ← exists_arithmetic_family, iso.dist_eq, dist_zero_right]
  have bilinear_form_eq_inner : ∀ F G : Lp ℝ 2 ν, matrix_family_bilinear_form (norm_kronecker_eq_mul F) (norm_kronecker_eq_mul G) = ∫ ω, F ω * G ω ∂ν := fun F G => by
    have hi : inner ℝ F G = ∫ ω, F ω * G ω ∂ν := by simp [L2.inner_def, mul_comm]
    rw [MetricCone.matrix_family_bilinear_form, h_loc_1189, h_loc_1189, iso.dist_eq, dist_eq_norm, norm_sub_sq_real, ← hi]; ring
  have toLp_eq : ∀ {g : (J → ℝ) → ℝ} (hg : MemLp g 2 ν) (F : Lp ℝ 2 ν),
      (F : (J → ℝ) → ℝ) =ᵐ[ν] g → hg.toLp g = F := fun hg F hF =>
    Lp.ext (hg.coeFn_toLp.trans hF.symm)
  refine ⟨ν, fin,
    { Rep := fun f z => Measurable f ∧ ∃ hf : MemLp f 2 ν, norm_kronecker_eq_mul (hf.toLp f) = z
      mea_102 := fun hz => hz.1
      memLp := fun hz => hz.2.1
      ex := fun matrix_coordinate_polynomial_of_nondegenerate hf => ⟨_, matrix_coordinate_polynomial_of_nondegenerate, hf, rfl⟩
      add := ?_
      smul := ?_
      independent_sum_matrix_estimate := ?_
      law := ?_ }, fun j => ?_⟩
  · rintro f g _ _ ⟨matrix_coordinate_polynomial_of_nondegenerate, hf, rfl⟩ ⟨scaled_observable_preserves_invariant_tensors, hg, rfl⟩
    refine ⟨matrix_coordinate_polynomial_of_nondegenerate.add scaled_observable_preserves_invariant_tensors, hf.add hg, ?_⟩
    rw [← log_height_add_le_of_finrank_le, toLp_eq _ _]
    exact (Lp.coeFn_add _ _).trans (hf.coeFn_toLp.add hg.coeFn_toLp)
  · rintro c f _ ⟨matrix_coordinate_polynomial_of_nondegenerate, hf, rfl⟩
    refine ⟨measurable_const.mul matrix_coordinate_polynomial_of_nondegenerate, hf.const_mul _, ?_⟩
    rw [← aeval_smul_of_homogeneous_2, toLp_eq _ _]
    exact (Lp.coeFn_smul _ _).trans (hf.coeFn_toLp.mono fun ω e => by simp [e])
  · rintro f g _ _ ⟨-, hf, rfl⟩ ⟨-, hg, rfl⟩
    rw [bilinear_form_eq_inner]
    exact integral_congr_ae (hf.coeFn_toLp.mul hg.coeFn_toLp)
  · rintro f _ ⟨-, hf, rfl⟩
    rw [h_loc_11455]
    exact Measure.map_congr hf.coeFn_toLp
  · obtain ⟨F, hF, hx, -⟩ := h_loc_18213 j
    exact ⟨measurable_pi_apply j, (Lp.memLp F).ae_eq hF, by rw [toLp_eq _ F hF, hx]⟩

end Mri_100
end Ari_102
