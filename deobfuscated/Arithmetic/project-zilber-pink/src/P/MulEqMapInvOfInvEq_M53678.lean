module

public import P.BalancedIndicesEstimate_M12747
public import P.FrameSquareEqGaloisWeight_M11194
public import P.FinsetSumCharacterCongr_M94857

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6

open MetricCone EquivariantVectorCovectorFamily

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} {L : Type}

theorem map_finset_sum_character_1 {K : Type} [Field K] {M N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102) (h)
    (s : Finset L) (u : L → M.F) :
    Fin_101.map_mem_cone_of_maps_generators φ h (prime_power_fiber_scaling_finset_sum s u) = prime_power_fiber_scaling_finset_sum s fun l => Fin_101.map_mem_cone_of_maps_generators φ h (u l) := by
  unfold prime_power_fiber_scaling_finset_sum; induction s.toList <;> simp_all [Fin_101.cone_map_zero, Fin_101.map_binary_sum]

theorem frame_vector_bound (B : NormalizedActionData p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (d : finite_coordinate_space p) :
    B.F γ d = Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) ((B.B.frame_vanishing_and_independence ⟨γ, hγ⟩).F d) := by
  simp [NormalizedActionData.F, hγ]

theorem frame_covector_bound (B : NormalizedActionData p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (φ : CommonFormallyEtaleHypersurfaceChart p) :
    B.H γ φ = Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) ((B.B.frame_vanishing_and_independence ⟨γ, hγ⟩).H φ) := by
  simp [NormalizedActionData.H, hγ]

theorem exists_subquotient_order_hom (B : NormalizedActionData p M) (ι : ℕ ↪ ℕ) : ∃ B' : NormalizedActionData p M, ∀ γ, measurable_bounded_on_fundamental_interval p γ →
    (∀ d, B'.F γ d = B.F γ (rescale_invariant_form ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (chart_condition_reindex ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, B.X.exists_residue_specialization ι, B.B.exists_residue_specialization B.mass ι, B.φ, B.eta_100⟩,
    fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩ <;>
  simp only [frame_vector_bound _ hγ, frame_covector_bound _ hγ, FundamentalIntervalMeasure.frame_reindex_eq B.B B.mass ι ⟨γ, hγ⟩] <;> rfl

def mul_eq_map_inv_of_inv_eq {c : ℝ≥0} (hc : 0 < c) (γ : galois_weight_type (p := p)) : galois_weight_type (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ eventually_exists_algebraic_model p c), (measurable_bounded_model_comp (p := p) γ.2 hc).smul _⟩

theorem galois_weight_interval_estimate {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : galois_weight_type (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (mul_eq_map_inv_of_inv_eq hc γ).1 μ = 0 ∨ ∃ n : ℤ, (mul_eq_map_inv_of_inv_eq hc γ).1 μ = μ * (p : ℝ) ^ n := by
  simp only [mul_eq_map_inv_of_inv_eq, Pi.smul_apply, Function.comp_apply, smul_eq_mul, h]
  by_cases hI : eventually_exists_algebraic_model p c μ ∈ I
  · refine Or.inr ⟨-⌊Real.logb p (c * μ)⌋, ?_⟩
    have h_loc_21134 : 0 ≤ eventually_exists_algebraic_model p c μ := by unfold eventually_exists_algebraic_model; have := hμ.1; positivity
    simp only [Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ h_loc_21134]
    unfold eventually_exists_algebraic_model; rw [zpow_neg]; field_simp
  · simp [Set.indicator_of_notMem hI]

theorem integral_galois_weight_mul_map_scale {c : ℝ≥0} (hc : 0 < c) (γ γ' : galois_weight_type (p := p)) (m : Measure ℝ) (n : ℝ≥0) :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (eventually_exists_algebraic_model p c) =
      n * ∫ μ, ((mul_eq_map_inv_of_inv_eq hc γ).1 μ * (mul_eq_map_inv_of_inv_eq hc γ').1 μ : ℝ) ∂m := by
  have hmeas : Measurable fun μ : ℝ => ((γ.1 μ : ℝ) * (γ'.1 μ : ℝ)) :=
    (measurable_coe_nnreal_real.comp γ.2.1).mul (measurable_coe_nnreal_real.comp γ'.2.1)
  rw [integral_smul_nnreal_measure, integral_map (measurable_parameter_map (p := p) c).aemeasurable
    hmeas.aestronglyMeasurable]
  simp only [mul_eq_map_inv_of_inv_eq, Pi.smul_apply, Function.comp_apply, smul_eq_mul, NNReal.smul_def, NNReal.coe_mul,
    ← integral_const_mul]
  congr 1; ext μ; push_cast; ring

theorem character_sum_action (B : NormalizedActionData p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : quadruple_pair_condition t)
    {c : ℝ≥0} (hc : 0 < c) :
    ∃ B' : NormalizedActionData p M, ∀ γ, measurable_bounded_on_fundamental_interval p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun l => B.F (γ ∘ eventually_exists_algebraic_model p c) (rescale_invariant_form (t l) d)) ∧
      ∀ φ, etale_chart_condition p φ →
        B'.H γ φ = c⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun l => B.H (γ ∘ eventually_exists_algebraic_model p c) (chart_condition_reindex (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := exists_weighted_local_family (p := p) ht Finset.univ
  have := B.B.fin
  let Y : galois_weight_type (p := p) → L → EquivariantVectorCovectorFamily (B.a.comp δ) := fun γ l =>
    bal_100 ht hδ (B.B.frame_vanishing_and_independence (mul_eq_map_inv_of_inv_eq hc γ)) l
  have h_exists_169 : ∀ γ γ' l l', (Y γ l).theta_transformation_law (Y γ' l') := fun γ γ' l l' =>
    theta_transformation_reindex ht hδ (B.B.local_sections_of_radial_contraction _ _) l l'
  choose Z h_loc_12230 h_arg_3038 h_loc_6571 hZU using fun γ => exi_105 B.mass (Y γ (Classical.arbitrary L))
    (Y γ) (fun i j => h_exists_169 γ γ i j)
  have h_loc_1991 : ∀ γ γ' l, (Y γ l).theta_transformation_law (Z γ') := fun γ γ' l =>
    ((h_loc_6571 γ' (Y γ l) fun j => h_exists_169 γ' γ j l).1).symm
  have hZc : ∀ γ γ', (Z γ).theta_transformation_law (Z γ') := fun γ γ' => (h_loc_6571 γ (Z γ') (h_loc_1991 γ γ')).1
  let m' : Measure ℝ := ((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • Measure.map (eventually_exists_algebraic_model p c) B.B.m
  have hc' : (0 : ℝ) < c := hc
  have hsupp : m' (Set.Ico 1 (p : ℝ))ᶜ = 0 := by simp [m', map_compl_fundamental_interval_zero B.B.supp hc']
  have hip : ∀ γ γ', (Z γ).has_line_deriv_at_pairing (Z γ') = ∫ μ, (γ.1 μ : ℝ) * (γ'.1 μ : ℝ) ∂m' := by
    intro γ γ'
    have hl : ∀ l, (Y γ l).has_line_deriv_at_pairing (Z γ') = (B.B.frame_vanishing_and_independence (mul_eq_map_inv_of_inv_eq hc γ)).has_line_deriv_at_pairing (B.B.frame_vanishing_and_independence (mul_eq_map_inv_of_inv_eq hc γ')) :=
      fun l => by
      rw [EquivariantVectorCovectorFamily.has_line_deriv_at_pairing, MetricCone.matrix_family_pairing_comm, ← EquivariantVectorCovectorFamily.has_line_deriv_at_pairing, (h_loc_6571 γ' (Y γ l) fun j => h_exists_169 γ' γ j l).2]
      simp [Y, balanced_pairing_eq_ite ht hδ (B.B.local_sections_of_radial_contraction _ _), EquivariantVectorCovectorFamily.has_line_deriv_at_pairing, MetricCone.matrix_family_pairing_comm]
    rw [(h_loc_6571 γ (Z γ') (h_loc_1991 γ γ')).2, integral_galois_weight_mul_map_scale hc γ γ' B.B.m]
    simp [hl, B.B.independent_sum_matrix_estimate]
  refine ⟨⟨B.M₀, B.mass, B.a.comp δ, Z (galois_weight_type.const 1), induced_galois_weight Z m' hsupp hZc hip
      (fun I γ hγ => hZU γ (fun i j hij => by simp [Y, balanced_pairing_eq_ite ht hδ (B.B.local_sections_of_radial_contraction _ _), hij])
        fun i => (B.B.equivariant_frame_of_prime_powers B.mass _ fun μ hμ => galois_weight_interval_estimate hc hγ hμ).exists_residue_specialization B.mass (t i)),
      B.φ, B.eta_100⟩,
    fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩ <;>
  have h_loc_21134 := measurable_bounded_model_comp hγ hc' <;>
  have h_loc_12630 := B.B.smul c⁻¹ ⟨γ ∘ eventually_exists_algebraic_model p c, h_loc_21134⟩ (mul_eq_map_inv_of_inv_eq hc ⟨γ, hγ⟩) fun μ => rfl
  · rw [frame_vector_bound _ hγ]; refine (congrArg _ (h_loc_12230 ⟨γ, hγ⟩ d)).trans ?_
    simp only [map_finset_sum_character_1, smul_finset_sum_character, frame_vector_bound B h_loc_21134]
    exact congrArg _ (funext fun l => (congrArg _ (h_loc_12630.F (rescale_invariant_form_ne_zero hd))).trans
      (Fin_101.map_cone_smul _ _ _ _))
  · rw [frame_covector_bound _ hγ]; refine (congrArg _ (h_arg_3038 ⟨γ, hγ⟩ φ)).trans ?_
    simp only [map_finset_sum_character_1, smul_finset_sum_character, frame_covector_bound B h_loc_21134]
    exact congrArg _ (funext fun l => (congrArg _ (h_loc_12630.H (hφ.chart_condition_reindex _))).trans
      (Fin_101.map_cone_smul _ _ _ _))

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
