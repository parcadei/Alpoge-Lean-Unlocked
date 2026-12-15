module
public import P.ExistsIntegralPolynomialRelation_M44658

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1.IntermediateFieldArithmetic_2
open MvPolynomial w_arith.V.SchemeSetting_1

theorem plane_coordinate_independence {L K : Type} [Field L] {_ : Algebra ℚ L} [Field K] [CharZero K] (P : GaloisEquivariantPlaneData K)
    (e : L ≃+* K) (t : Fin 2 → L) (het : ∀ l, e (t l) = ![P.x, P.y] l) (m : ℕ) (φ : Fin 3 → K)
    (hind : AlgebraicIndependent ℚ ![φ 1 / φ 0, φ 2 / φ 0])
    (hreg : ∀ i (O : ValuationSubring K), polynomial_submodule_integrality_condition O → P.chart_fiber_condition O m (φ i)) :
    BigDivisorial_1 ℚ m t fun i => e.symm (φ i) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have ht : t = ![t 0, t 1] := funext fun l => by fin_cases l <;> rfl
  have h_loc_1529 : IsTranscendenceBasis ℚ t := by
    have := transcendence_basis_map_equiv e.symm (plane_coords_is_transcendence_basis P)
    convert this using 1
    funext l
    simp [← het l]
  have h_loc_22898 : ∀ z : L, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range ![t 0, t 1])) z := fun z => by
    rw [← ht]
    exact h_loc_1529.isAlgebraic_field.isAlgebraic z
  let D₁ := conjugate_derivation_3 e P.D₁
  let D₂ := conjugate_derivation_3 e P.D₂
  have hd : D₁ (t 0) = 1 ∧ D₁ (t 1) = 0 ∧ D₂ (t 0) = 0 ∧ D₂ (t 1) = 1 := by
    simp only [D₁, D₂, conjugate_derivation_apply_1, het, Matrix.cons_val_zero, Matrix.cons_val_one, P.dual.1, P.dual.2.1,
      P.dual.2.2.1, P.dual.2.2.2, map_one, map_zero, and_self]
  set f : Fin 3 → L := fun i => e.symm (φ i) with hf
  have h_le_170 : φ 0 ≠ 0 := fun h => by
    have := hind.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    simp [h] at this
  have eq_zero_of_rat_mul_integral : f 0 ≠ 0 := by simpa [f] using h_le_170
  have hW : wedgeD_1 ℚ 2 t = wedgeD_1 ℚ 2 ![t 0, t 1] := congrArg _ ht
  refine ⟨⟨?_, fun i => f i.succ / f 0, ?_, fun i => ?_⟩, fun i O hO => ?_⟩
  · beta_reduce
    rw [hW]
    exact tensor_power_wedge_ne_zero (t 0) (t 1) D₁ D₂ hd m (f 0) eq_zero_of_rat_mul_integral
  · refine algebraic_independent_of_equiv_comp e ?_
    convert hind using 1
    funext i
    fin_cases i <;> simp [f, map_div₀]
  · beta_reduce
    rw [smul_smul, div_mul_cancel₀ _ eq_zero_of_rat_mul_integral]
  · obtain ⟨-, eva_108, z, -, hz⟩ := hO
    have height_ratio_le : polynomial_submodule_integrality_condition (O.comap (e.symm : K →+* L)) := by
      refine ⟨fun h_mem_1482 => eva_108 (ValuationSubring.ext O ⊤ fun l => ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩),
        e (z 0), fun p hp => ?_⟩
      · have : e l ∈ O.comap (e.symm : K →+* L) := h_mem_1482 ▸ ValuationSubring.mem_top _
        simpa using ValuationSubring.mem_comap.1 this
      · rw [comap_valuation_eq_one_iff]
        have hP : p.toMvPolynomial (0 : Fin (2 - 1)) ≠ 0 := fun h =>
          hp (Polynomial.toMvPolynomial_injective _ (h.trans (map_zero _).symm))
        convert hz _ hP using 2
        rw [map_aeval_rat_1, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, Polynomial.toMvPolynomial,
          ← Polynomial.aeval_algHom_apply, aeval_X]
    obtain ⟨u, hu, v, wed_100, c, hc, hφc⟩ := hreg i _ height_ratio_le
    rw [ValuationSubring.mem_comap] at hu wed_100 hc
    refine ⟨1, fun _ => e.symm c, fun _ _ => ![e.symm u, e.symm v], fun _ => hc, fun _ _ j => ?_, ?_⟩
    · fin_cases j
      exacts [hu, wed_100]
    · rw [Fin.sum_univ_one]
      beta_reduce
      rw [wedge_differential_pair_eq_det (t 0) (t 1) D₁ D₂ hd h_loc_22898 (e.symm u) (e.symm v), tprod_const_smul, hW, smul_smul]
      congr 1
      simp only [f, hφc, map_mul, map_pow, GaloisEquivariantPlaneData.exists_section_derivative_matrix, map_sub, D₁, D₂, conjugate_derivation_apply_1, RingEquiv.apply_symm_apply]

end w_arith.Deduction_1.RationalValues_1.IntermediateFieldArithmetic_2
