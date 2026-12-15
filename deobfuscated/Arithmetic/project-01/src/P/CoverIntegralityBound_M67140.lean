import P.DifferentiablePointGermMul_M93021

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : EquivariantAnalyticCover g q m C Γ} {Y' : EquivariantAnalyticCover g q m' C' Γ}

private theorem valuation_bound_of_adjoint_orbit {Ω : Matrix (Fin g) (Fin g) ℂ} (h_mem_2487 : Adj_101 Ω) (β : FiniteRelationWitnesses (Fin g) 2) (l) :
    trdeg_of_independent_coordinate_polynomials 1 (16 • exists_kernel_vector_or_bounded_multiplier l) (trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate β) (EvenAutomorphicFunctionConditions Ω)) = trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate β) (EvenAutomorphicFunctionConditions Ω) := by
  funext x
  obtain ⟨w, hw⟩ := invariant_siegel_family_comparison_2 β
  have e : 16 • exists_kernel_vector_or_bounded_multiplier l = exists_kernel_vector_or_bounded_multiplier ((16 : ℤ) • l) := by
    rw [period_pair_smul_1, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [trdeg_of_independent_coordinate_polynomials, e, automorphic_lattice_translate h_mem_2487, ← quadratic_exp_invariant_int_shift, ← determinant_product_equations_add, ← determinant_product_equations_add, ← mul_assoc, ← determinant_product_equations_add, ← sym_smul_left,
    show (2 : ℝ) • field_range_le_of_ratios_generate β = exists_kernel_vector_or_bounded_multiplier w from hw, sym_lattice_embedding]
  refine (congrArg (· * _) ((ex_eq_of_sub_even (128 * (l.1 ⬝ᵥ l.2) + 8 * (w.1 ⬝ᵥ l.2 - w.2 ⬝ᵥ l.1)) ?_).trans ex_zero_2)).trans
    (one_mul _)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

theorem EquivariantAnalyticCover.ComplexPeriodMap.cover_integrality_bound {U W : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.ComplexPeriodMap Y' U)
    {Ω T : Matrix (Fin g) (Fin g) ℂ} (h_mem_2487 : Adj_101 Ω) (linear : ∀ a, eve_101 Ω (W a) = T *ᵥ eve_101 Y.cover.Ω a)
    (integral : ∀ a, Y.cover.map a = 0 → ∃ l, W a = exists_kernel_vector_or_bounded_multiplier l) {j : ℕ}
    (form : ∀ a b, sym (U a) (U b) + sym (W a) (W b) = 4 ^ j * sym a b) :
    ∃ G, Y.paired_label_condition Y' (4 ^ j) (Y.lattice_product_comparison Y' U) G := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (normalized_point_ne_zero h_mem_2487 even_two two_ne_zero 0)
  rw [generic_point_eq_orbit_eval h_mem_2487] at hβ
  replace hβ : trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate β) (EvenAutomorphicFunctionConditions Ω) 0 ≠ 0 := by simpa using hβ
  obtain ⟨T', linear'⟩ := h.linear
  have two : (2 : ℝ) ^ j ≠ 0 := by positivity
  let r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have weight_pairing_identity (a b) : sym (r • U a) (r • U b) + sym (r • W a) (r • W b) = sym a b := by
    simp only [sym_smul_left, sym_smul_right_2, ← mul_add, form, r]
    rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
    field_simp
  have scale (n : ℕ) (x : V (Fin g)) : r • ((n * 2 ^ j) • x) = n • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    simp only [r]
    push_cast
    field_simp
  have key (i) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous (4 ^ j) ∧ ∀ x,
      Y'.ψ i (r • U (2 ^ j • x)) * trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate β) (EvenAutomorphicFunctionConditions Ω) (r • W (2 ^ j • x)) = eval (fun i => Y.ψ i x) Q := by
    refine Y.invariant_spanning_family_criterion.exists_homogeneous_dilation_polynomial j (F := fun x => Y'.ψ i (r • U x) * trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate β) (EvenAutomorphicFunctionConditions Ω) (r • W x)) ?_ fun l hl => ?_
    · have integral_of_derivation_valuation_bounds := DifferentiablePointGerm.witt_filtration_finset_prod (k := 1) Y.cover.exi_130 (W := ![Y'.cover.Ω, Ω]) (l := fun _ => 1)
        (G := ![Y'.ψ i, trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate β) (EvenAutomorphicFunctionConditions Ω)]) (Fin.forall_fin_two.2 ⟨Y'.cover.exi_130, h_mem_2487⟩)
        (Fin.forall_fin_two.2 ⟨(Y'.invariant_spanning_family_criterion.isTheta i).1, h_mem_2487.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials h_mem_2487 _⟩) ![r • U, r • W] ![r • T', r • T]
        (Fin.forall_fin_two.2 ⟨fun a => by simp [scale_estimate_real_smul, linear', smul_mulVec],
          fun a => by simp [scale_estimate_real_smul, linear, smul_mulVec]⟩)
        fun a b => by simpa using weight_pairing_identity a b
      simpa using integral_of_derivation_valuation_bounds
    · funext x
      obtain ⟨l', e⟩ := integral l hl
      have p := congrFun ((Y'.invariant_spanning_family_criterion.isTheta i).2 _ (h.kernel l hl)) (r • U x)
      have p' := congrFun (valuation_bound_of_adjoint_orbit h_mem_2487 β l') (r • W x)
      rw [← p, ← p', trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials.eq_1 1 (16 • U l), trdeg_of_independent_coordinate_polynomials.eq_1 1 (16 • exists_kernel_vector_or_bounded_multiplier l'), ← weight_pairing_identity, map_add, map_add, smul_add, smul_add, map_nsmul, map_nsmul,
        scale, scale, e, Complex.ofReal_add, mul_add, determinant_product_equations_add]
      ring
  choose Q hQ value using key
  have value' (a i) : eval (Y.exists_derivation_test_family a) (Q i) = trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate β) (EvenAutomorphicFunctionConditions Ω) (W (16 • a)) * Y'.exists_derivation_test_family (U a) i := by
    have := value i (16 • a)
    rw [map_nsmul U, map_nsmul W, ← one_mul (2 ^ j), scale, scale, one_smul, one_smul, map_nsmul U, mul_comm] at this
    exact this.symm
  refine ⟨Q, hQ, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (Y'.derivation_test_ne_zero (U 0))
    exact ⟨i, by rw [value', smul_zero, map_zero W]; exact mul_ne_zero hβ hi⟩
  · rintro a a' ⟨b, hb⟩
    obtain ⟨c, hc⟩ := cover_eq_iff_proportional.1 (congrArg Prod.fst hb).symm
    obtain ⟨c', hc'⟩ := cover_eq_iff_proportional.1 (congrArg Prod.snd hb)
    refine ⟨c ^ 4 ^ j * (trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate β) (EvenAutomorphicFunctionConditions Ω) (W (16 • b)) * c'), fun i => ?_⟩
    rw [show Y.exists_derivation_test_family a = fun i => c * Y.exists_derivation_test_family b i from funext hc, eval_binary_form_smul (hQ i),
      value', hc']
    ring

end NumberFieldEmbeddings_1
