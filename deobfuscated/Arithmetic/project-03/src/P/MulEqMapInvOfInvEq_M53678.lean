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

theorem map_finset_sum_character_1 {K : Type} [Field K] {M N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102) (h) (s : Finset L) (u : L → M.F) :
    Fin_101.map_mem_cone_of_maps_generators φ h (prime_power_fiber_scaling_finset_sum s u) = prime_power_fiber_scaling_finset_sum s fun l => Fin_101.map_mem_cone_of_maps_generators φ h (u l) := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => exact cone_map_zero φ h
  | cons a l ih => rw [List.map_cons, List.foldr_cons, map_binary_sum, ih, List.map_cons, List.foldr_cons]

theorem frame_vector_bound (B : NormalizedActionData p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (d : finite_coordinate_space p) :
    B.F γ d = Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) ((B.B.frame_vanishing_and_independence ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem frame_covector_bound (B : NormalizedActionData p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (φ : CommonFormallyEtaleHypersurfaceChart p) :
    B.H γ φ = Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) ((B.B.frame_vanishing_and_independence ⟨γ, hγ⟩).H φ) := dite_eq_left hγ

theorem exists_subquotient_order_hom (B : NormalizedActionData p M) (ι : ℕ ↪ ℕ) : ∃ B' : NormalizedActionData p M, ∀ γ, measurable_bounded_on_fundamental_interval p γ →
    (∀ d, B'.F γ d = B.F γ (rescale_invariant_form ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (chart_condition_reindex ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, _, B.B.exists_residue_specialization B.mass ι, B.φ, B.eta_100⟩, fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩
  · rw [frame_vector_bound _ hγ, frame_vector_bound _ hγ]
    exact congrArg (fun X : EquivariantVectorCovectorFamily _ => Fin_101.map_mem_cone_of_maps_generators B.φ _ (X.F d)) (B.B.frame_reindex_eq B.mass ι ⟨γ, hγ⟩)
  · rw [frame_covector_bound _ hγ, frame_covector_bound _ hγ]
    exact congrArg (fun X : EquivariantVectorCovectorFamily _ => Fin_101.map_mem_cone_of_maps_generators B.φ _ (X.H φ)) (B.B.frame_reindex_eq B.mass ι ⟨γ, hγ⟩)

def mul_eq_map_inv_of_inv_eq {c : ℝ≥0} (hc : 0 < c) (γ : galois_weight_type (p := p)) : galois_weight_type (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ eventually_exists_algebraic_model p c), (measurable_bounded_model_comp (p := p) γ.2 hc).smul _⟩

theorem galois_weight_interval_estimate {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : galois_weight_type (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (mul_eq_map_inv_of_inv_eq hc γ).1 μ = 0 ∨ ∃ n : ℤ, (mul_eq_map_inv_of_inv_eq hc γ).1 μ = μ * (p : ℝ) ^ n := by
  have e : (mul_eq_map_inv_of_inv_eq hc γ).1 μ = c⁻¹ * I.indicator Real.toNNReal (eventually_exists_algebraic_model p c μ) := congrArg (c⁻¹ * ·) (h _)
  by_cases hI : eventually_exists_algebraic_model p c μ ∈ I
  · refine .inr ⟨-⌊Real.logb p (c * μ)⌋, ?_⟩
    have : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc.ne'
    rw [e, Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv,
      Real.coe_toNNReal _ (zero_le_one.trans (algebraic_model_mem_interval (NNReal.coe_pos.2 hc) hμ).1), eventually_exists_algebraic_model, zpow_neg]
    field_simp
  · exact .inl (by rw [e, Set.indicator_of_notMem hI, mul_zero])

theorem integral_galois_weight_mul_map_scale {c : ℝ≥0} (hc : 0 < c) (γ γ' : galois_weight_type (p := p)) (m : Measure ℝ) (n : ℝ≥0) :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (eventually_exists_algebraic_model p c) =
      n * ∫ μ, ((mul_eq_map_inv_of_inv_eq hc γ).1 μ * (mul_eq_map_inv_of_inv_eq hc γ').1 μ : ℝ) ∂m := by
  have mea_102 : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [integral_smul_nnreal_measure, integral_map (measurable_parameter_map _).aemeasurable mea_102.aestronglyMeasurable,
    NNReal.smul_def, smul_eq_mul, NNReal.coe_mul, mul_assoc, ← integral_const_mul]
  refine congrArg _ (integral_congr_ae (.of_forall fun μ => ?_))
  simp only [mul_eq_map_inv_of_inv_eq, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_pow, Function.comp_apply]
  ring

theorem character_sum_action (B : NormalizedActionData p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : quadruple_pair_condition t) {c : ℝ≥0}
    (hc : 0 < c) :
    ∃ B' : NormalizedActionData p M, ∀ γ, measurable_bounded_on_fundamental_interval p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun l => B.F (γ ∘ eventually_exists_algebraic_model p c) (rescale_invariant_form (t l) d)) ∧
      ∀ φ, etale_chart_condition p φ → B'.H γ φ = c⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun l => B.H (γ ∘ eventually_exists_algebraic_model p c) (chart_condition_reindex (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := exists_weighted_local_family (p := p) ht Finset.univ
  let Y : galois_weight_type → L → EquivariantVectorCovectorFamily (B.a.comp δ) := fun γ => bal_100 ht hδ (B.B.frame_vanishing_and_independence (mul_eq_map_inv_of_inv_eq hc γ))
  have compat : ∀ γ γ' l l', theta_transformation_law (Y γ l) (Y γ' l') := fun γ γ' => theta_transformation_reindex ht hδ (B.B.local_sections_of_radial_contraction _ _)
  have prod : ∀ γ γ' l l', has_line_deriv_at_pairing (Y γ l) (Y γ' l') =
      if l = l' then ∫ μ, ((mul_eq_map_inv_of_inv_eq hc γ).1 μ * (mul_eq_map_inv_of_inv_eq hc γ').1 μ : ℝ) ∂B.B.m else 0 := fun γ γ' l l' => by
    rw [balanced_pairing_eq_ite ht hδ (B.B.local_sections_of_radial_contraction _ _), B.B.independent_sum_matrix_estimate]
  choose Z hF hH hV hU using fun γ => exi_105 B.mass (Y γ (Classical.arbitrary L)) (Y γ) (compat γ γ)
  have mat_110 : ∀ γ γ' l, theta_transformation_law (Y γ l) (Z γ') := fun γ γ' l => (hV γ' _ fun l' => compat γ' γ l' l).1.symm
  have := B.B.fin
  let S := induced_galois_weight Z (((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • B.B.m.map (eventually_exists_algebraic_model p c))
    (by rw [Measure.smul_apply, map_compl_fundamental_interval_zero B.B.supp (NNReal.coe_pos.2 hc), _root_.smul_zero])
    (fun γ γ' => (hV γ _ (mat_110 γ γ')).1) (fun γ γ' => ?_)
    fun I γ hγ => hU γ (fun l l' ne => by rw [prod, ite_eq_right ne]) fun l => ?_
  · refine ⟨⟨B.M₀, B.mass, _, _, S, B.φ, B.eta_100⟩, fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩
    · rw [frame_vector_bound _ hγ, smul_finset_sum_character]
      refine (congrArg _ (hF ⟨γ, hγ⟩ d)).trans ((map_finset_sum_character_1 _ _ _ _).trans (finset_sum_character_congr_1 fun l _ => ?_))
      exact (frame_vector_bound B (mul_eq_map_inv_of_inv_eq hc ⟨γ, hγ⟩).2 _).symm.trans (B.map_smul_of_ne_zero (measurable_bounded_model_comp hγ hc) _ (rescale_invariant_form_ne_zero hd))
    · rw [frame_covector_bound _ hγ, smul_finset_sum_character]
      refine (congrArg _ (hH ⟨γ, hγ⟩ φ)).trans ((map_finset_sum_character_1 _ _ _ _).trans (finset_sum_character_congr_1 fun l _ => ?_))
      exact (frame_covector_bound B (mul_eq_map_inv_of_inv_eq hc ⟨γ, hγ⟩).2 _).symm.trans (B.h_smul (measurable_bounded_model_comp hγ hc) _ (hφ.chart_condition_reindex _))
  · have one : ∀ l, has_line_deriv_at_pairing (Y γ l) (Z γ') = ∫ μ, ((mul_eq_map_inv_of_inv_eq hc γ).1 μ * (mul_eq_map_inv_of_inv_eq hc γ').1 μ : ℝ) ∂B.B.m := fun l => by
      rw [has_line_deriv_at_pairing, matrix_family_pairing_comm]
      refine (hV γ' _ fun l' => compat γ' γ l' l).2.trans ?_
      simp only [prod, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]
    rw [(hV γ _ (mat_110 γ γ')).2, integral_galois_weight_mul_map_scale hc]
    simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_natCast]
  · exact (B.B.equivariant_frame_of_prime_powers B.mass _ fun μ => galois_weight_interval_estimate hc hγ).exists_residue_specialization B.mass (t l)

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
