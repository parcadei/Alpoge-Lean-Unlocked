module
public import P.NatCastMemAndResidueEq_M19878
public import P.FrobeniusSubstitutionBound_M19839
public import P.DegreeMapDomain_M53249
public import P.RatFuncDerivationSelf_M67968

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}
variable [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility]

omit [IsAlgClosed k] [IsAlgClosed analytic_growth_bound_of_local_estimates] in
private theorem DegreePreservingParameter.derivation_preserves_maximal_ideal_1 {t : L} (ht : R.DegreePreservingParameter t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) {f : L} (wed_100 : R.induced_real_valuation f < 1) : R.induced_real_valuation (d f) < 1 := by
  rcases eq_or_ne f 0 with rfl | eq_zero_of_rat_mul_integral
  · simp
  obtain ⟨c, hc⟩ := ht.exists_smul_valuation_eq_one eq_zero_of_rat_mul_integral
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hcf : c • f ∈ R.W := mem_iff_valuation_le_one.2 hc.le
  have e : f = c⁻¹ • (c • f) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hvc : R.induced_real_valuation (algebraMap k L c⁻¹) = R.induced_real_valuation f := by
    have h := congrArg R.induced_real_valuation e
    rw [Algebra.smul_def c⁻¹, map_mul, hc, mul_one] at h
    exact h.symm
  have transformed_vector_eigenvalue : d f = c⁻¹ • d (c • f) := by rw [← d.map_smul, ← e]
  rw [transformed_vector_eigenvalue, Algebra.smul_def, map_mul, hvc]
  calc R.induced_real_valuation f * R.induced_real_valuation (d (c • f)) ≤ R.induced_real_valuation f * 1 :=
        mul_le_mul_of_nonneg_left (mem_iff_valuation_le_one.1 (hd _ hcf)) zero_le
    _ < 1 := by rwa [mul_one]

omit [IsAlgClosed k] [IsAlgClosed analytic_growth_bound_of_local_estimates] in
private theorem DegreePreservingParameter.residue_derivation_congr_1 {t : L} (ht : R.DegreePreservingParameter t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) (hfg : R.exists_surjective_residue_map_1 f = R.exists_surjective_residue_map_1 g) :
    R.exists_surjective_residue_map_1 (d f) = R.exists_surjective_residue_map_1 (d g) := by
  have wed_100 : R.induced_real_valuation (f - g) < 1 :=
    (residue_eq_zero_iff_val_lt_one (sub_mem hf hg)).1 (by rw [residue_factorization_sub hf hg, hfg, sub_self])
  have h := ht.derivation_preserves_maximal_ideal_1 d hd wed_100
  rw [map_sub] at h
  have h0 := (residue_eq_zero_iff_val_lt_one (sub_mem (hd f hf) (hd g hg))).2 h
  rwa [residue_factorization_sub (hd f hf) (hd g hg), sub_eq_zero] at h0

omit [IsAlgClosed k] [IsAlgClosed analytic_growth_bound_of_local_estimates] in
theorem DegreePreservingParameter.residue_derivation_apply {t : L} (ht : R.DegreePreservingParameter t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) :
    ∃ pulled_back_operator_condition : Derivation analytic_growth_bound_of_local_estimates ArithmeticCompatibility ArithmeticCompatibility, ∀ f ∈ R.W, R.exists_surjective_residue_map_1 (d f) = pulled_back_operator_condition (R.exists_surjective_residue_map_1 f) := by
  choose lift h_arg_4850 hlift using R.exists_residue_factorization_preimage
  have hφ : ∀ f ∈ R.W, R.exists_surjective_residue_map_1 (d (lift (R.exists_surjective_residue_map_1 f))) = R.exists_surjective_residue_map_1 (d f) :=
    fun f hf => ht.residue_derivation_congr_1 d hd (h_arg_4850 _) hf (hlift _)
  let φ : ArithmeticCompatibility →ₗ[analytic_growth_bound_of_local_estimates] ArithmeticCompatibility :=
    { toFun := fun b => R.exists_surjective_residue_map_1 (d (lift b))
      map_add' := fun b c => by
        have e : b + c = R.exists_surjective_residue_map_1 (lift b + lift c) := by
          rw [residue_factorization_add (h_arg_4850 b) (h_arg_4850 c), hlift, hlift]
        rw [e, hφ _ (add_mem (h_arg_4850 b) (h_arg_4850 c)), map_add,
          residue_factorization_add (hd _ (h_arg_4850 b)) (hd _ (h_arg_4850 c))]
      map_smul' := fun a b => by
        obtain ⟨α, hα, rfl⟩ := R.exists_base_valuation_lift a
        have hs := residue_map_mul_constant hα (h_arg_4850 b)
        have e : R.constant_growth_data α • b = R.exists_surjective_residue_map_1 (α • lift b) := by rw [hs.2, hlift]
        rw [RingHom.id_apply, e, hφ _ hs.1, d.map_smul, (residue_map_mul_constant hα (hd _ (h_arg_4850 b))).2] }
  refine ⟨Derivation.mk' φ fun b c => ?_, fun f hf => ?_⟩
  · have e : b * c = R.exists_surjective_residue_map_1 (lift b * lift c) := by
      rw [reduction_mul_of_le_one (h_arg_4850 b) (h_arg_4850 c), hlift, hlift]
    have hb := hd _ (h_arg_4850 b)
    have hc := hd _ (h_arg_4850 c)
    show R.exists_surjective_residue_map_1 (d (lift (b * c))) = b • R.exists_surjective_residue_map_1 (d (lift c)) + c • R.exists_surjective_residue_map_1 (d (lift b))
    rw [e, hφ _ (mul_mem (h_arg_4850 b) (h_arg_4850 c)), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      residue_factorization_add (mul_mem (h_arg_4850 b) hc) (mul_mem (h_arg_4850 c) hb), reduction_mul_of_le_one (h_arg_4850 b) hc,
      reduction_mul_of_le_one (h_arg_4850 c) hb, hlift, hlift, smul_eq_mul, smul_eq_mul]
  · exact (hφ f hf).symm

theorem DegreePreservingParameter.separating_integral_element {x : L} (hx : R.DegreePreservingParameter x) (hs : valuation_tuple_condition k x)
    (hs' : valuation_tuple_condition analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) : R.SeparatingIntegralElement x := by
  obtain ⟨y, hy, hfr⟩ := hx.exists_lifted_power_basis hs'
  have hmem : ∀ f ∈ R.W, rat_func_derivation k x f ∈ R.W := fun f hf =>
    hfr.derivation_mem_of_parameter hy hs' (rat_func_derivation k x) (by rw [rat_func_derivation_self_1 hs]; exact one_mem _) hf
  obtain ⟨pulled_back_operator_condition, hdb⟩ := hx.residue_derivation_apply (rat_func_derivation k x) hmem
  have h1 : pulled_back_operator_condition (R.exists_surjective_residue_map_1 x) = 1 := by rw [← hdb x hx.mem, rat_func_derivation_self_1 hs, prime_local_projector_one]
  refine ⟨hx.mem, hs, hs', hmem, fun f hf => ?_⟩
  rw [hdb f hf, derivation_eq_smul_rat_func hs' pulled_back_operator_condition, Derivation.smul_apply, h1, one_smul]

private theorem degree_mono_1 {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) : D.degree ≤ E.degree := by
  have h0 : 0 ≤ (E - D).degree := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_nonneg fun P _ => sub_nonneg.2 (h P)
  rw [map_sub] at h0
  linarith

theorem PointTransferHypotheses.residue_parameter_growth (h : R.PointTransferHypotheses) :
    ∃ x, R.DegreePreservingParameter x ∧ valuation_tuple_condition analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x) := by
  classical
  obtain ⟨t, ht⟩ := h.exists_dedekind_data
  obtain ⟨Q, hQ⟩ := specialization_comparison ht.transcendental (0 : analytic_growth_bound_of_local_estimates)
  have h_loc_18107 : Q.1 (R.exists_surjective_residue_map_1 t) ≤ 1 := by simpa using hQ.le
  obtain ⟨m₀, hm₀⟩ := exists_prescribed_valuation_exponents ht.transcendental h_loc_18107
  obtain ⟨m₁, hm₁⟩ := ht.exists_residue_lift_mem h.integral_basis_comparison
  set m := max m₀ m₁
  obtain ⟨b, hbL, analytic_polynomial_condition_of_special_linear, h_loc_24222, h_le_3715⟩ := hm₀ m (le_max_left _ _) (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t))⁻.support
  obtain ⟨a, h_ne_zero_72, h_loc_11090, hab⟩ := hm₁ m (le_max_right _ _) b hbL
  have h_loc_21238 : Transcendental analytic_growth_bound_of_local_estimates b := by
    rw [transcendental_iff_not_mem_range]
    rintro ⟨c, rfl⟩
    rw [PadicComplexValuation.order_constant_eq_zero] at h_loc_24222
    exact zero_ne_one h_loc_24222
  have hle : m • (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t))⁻ ≤ (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates b)⁻ := by
    intro P
    by_cases hP : P ∈ (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t))⁻.support
    · have hPQ : P ≠ Q := by
        rintro rfl
        exact (Finsupp.mem_support_iff.1 hP) ((negative_part_eq_zero_iff_valuation_le_one).2 h_loc_18107)
      have h_loc_11950 := h_le_3715 P hP hPQ
      rw [← local_order_eq_valuation_exponent] at h_loc_11950
      rw [negPart_def (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates b), Finsupp.sup_apply, Finsupp.neg_apply, h_loc_11950, neg_neg]
      exact le_sup_left
    · rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.1 hP, smul_zero]
      exact (negPart_nonneg (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates b)) P
  refine ⟨a, degree_preserving_of_pole_degree (hab ▸ h_loc_21238) (nsmul_nonneg (negPart_nonneg _) m) h_ne_zero_72 ?_, ?_⟩
  · rw [hab, map_nsmul, ← ht.degree_residue_factorization, ← map_nsmul]
    exact degree_mono_1 hle
  · rw [hab]
    exact ⟨h_loc_21238, separable_of_uniformizer Q h_loc_24222⟩

theorem PointTransferHypotheses.exists_separating_integral_element [CharZero k] (h : R.PointTransferHypotheses) : ∃ x, R.SeparatingIntegralElement x := by
  obtain ⟨x, hx, hs'⟩ := h.residue_parameter_growth
  have trace_bound_of_entry_bounds := transcendental_of_growth hx.transcendental
  have := finite_dimensional_adjoin_transcendental trace_bound_of_entry_bounds
  exact ⟨x, hx.separating_integral_element ⟨trace_bound_of_entry_bounds, inferInstance⟩ hs'⟩

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1
