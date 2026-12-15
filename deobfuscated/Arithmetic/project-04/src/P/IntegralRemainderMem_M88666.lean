import Mathlib
import P.SubgroupInvariantMapInjective_M45081
import P.ValEqHom_M81309
import P.WeierstrassArithmeticLaw_M59705
import P.ValuationNatEqPrimeZpow_M92771
import P.SmoothHomogeneousPresentation_M60137
import P.IsTermConditionalProd_M93007
import P.WeierstrassDerivationSubstitution_M04305
import P.PolynomialJacobianCondition_M28102

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.L.WeierstrassReduction_3

open Polynomial IntermediateField WeierstrassCurve.Affine

noncomputable section

section PolynomialGrowthFiltration

theorem nat_degree_partial_eval_le_total_degree (G : MvPolynomial (Fin 2) ℚ) {K : Type} [Field K] [CharZero K] (c : K) :
    (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G).natDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (natDegree_mul_le).trans ?_
  have h1 : (algebraMap ℚ K[X] (G.coeff s)).natDegree = 0 := by
    rw [Polynomial.algebraMap_apply]; exact natDegree_C _
  have h2 : (Polynomial.C c ^ s 0 * X ^ s 1).natDegree ≤ s 1 := by
    rw [← C_pow]; exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  have h3 := MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h3
  omega

theorem aeval_transcendental_var_ne_zero (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0) {K : Type} [Field K] [CharZero K] (c : K)
    (hc : Transcendental ℚ c) : MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G ≠ 0 := by
  intro h
  apply hG
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  set g : ℚ[X] := MvPolynomial.aeval ![Polynomial.X, Polynomial.C (x 1)] G
  have e1 : Polynomial.aeval c g = MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G := by
    rw [show Polynomial.aeval c g = (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) g from rfl,
      MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have e2 : MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G =
      ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G) := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (![Polynomial.C c, Polynomial.X] i)) = ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have hg : Polynomial.aeval c g = 0 := by rw [e1, e2, h, map_zero]
  have hg0 : g = 0 := (transcendental_iff_injective.1 hc) (hg.trans (map_zero _).symm)
  have spe_100 : MvPolynomial.eval x G = (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) g := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        x := by
      funext i; fin_cases i <;> simp
    rw [hf]; rfl
  rw [spe_100, hg0, map_zero]

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [Algebra F E]

theorem transcendental_adjoin_gen_rat {l : E} (hl : Transcendental F l) : Transcendental ℚ (AdjoinSimple.gen F l) := by
  intro h
  apply hl
  have h1 : IsAlgebraic ℚ l := by
    have := h.algHom (IsScalarTower.toAlgHom ℚ F⟮l⟯ E)
    simpa [AdjoinSimple.coe_gen] using this
  exact h1.tower_top F

theorem integral_and_finrank_le_total_degree {l : E} (hl : Transcendental F l) (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0)
    (v : E) (wed_100 : MvPolynomial.aeval ![l, v] G = 0) :
    IsIntegral F⟮l⟯ v ∧ Module.finrank F⟮l⟯ F⟮l⟯⟮v⟯ ≤ G.totalDegree := by
  set H : F⟮l⟯[X] := MvPolynomial.aeval ![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] G
  have h_ne_zero_173 : H ≠ 0 := aeval_transcendental_var_ne_zero G hG _ (transcendental_adjoin_gen_rat hl)
  have h_loc_22190 : Polynomial.aeval v H = 0 := by
    have := MvPolynomial.comp_aeval_apply (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X])
      ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ) G
    have hf : (fun i => ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ)
        (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] i)) = ![l, v] := by
      funext i; fin_cases i <;> simp [AdjoinSimple.coe_gen]
    rw [hf] at this
    rw [← wed_100, ← this]; rfl
  have hint : IsIntegral F⟮l⟯ v := (show IsAlgebraic F⟮l⟯ v from ⟨H, h_ne_zero_173, h_loc_22190⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact (natDegree_le_of_dvd (minpoly.dvd _ _ h_loc_22190) h_ne_zero_173).trans (nat_degree_partial_eval_le_total_degree G _)

end PolynomialGrowthFiltration

section Int

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem valuation_algebra_map_eq_one_2 (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) (c : F) (hc : c ≠ 0) :
    V.valuation (algebraMap F E c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 (hF c)
  have h2 := (V.valuation_le_one_iff _).2 (hF c⁻¹)
  have hm : V.valuation (algebraMap F E c) * V.valuation (algebraMap F E c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  exact le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)

theorem torsion_valuation_bound (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) {l : E} (hlo_200 : l ≠ 0)
    (level_ne_one : l ≠ 1) (T : (MarkedLabel l).toAffine.Point) (n : ℕ) (hn : 0 < n) (h_le_4595 : n • T = 0) (hT : T ≠ 0) :
    V.valuation (definable_exists_of_reindexing T) ≤ max 1 (V.valuation l) := by
  have h := residue_matrix_condition_6.C.valuation_group_criterion E V.ValueGroup V.valuation l hlo_200 level_ne_one T n hn h_le_4595 hT
  have hn1 : V.valuation (n : E) = 1 := by
    have := valuation_algebra_map_eq_one_2 V hF (n : F) (by exact_mod_cast hn.ne')
    simpa using this
  rwa [hn1, one_pow, mul_one] at h

theorem integral_remainder_mem (V : ValuationSubring E) {l : E} (h_le_8551 : l ∈ V) (T : (MarkedLabel l).toAffine.Point)
    (hx : definable_exists_of_reindexing T ∈ V) : residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder T ∈ V := by
  cases T with
  | zero => exact V.zero_mem
  | some x y h =>
    have heq := h.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [MarkedLabel, exists_adjoin_generator_smul_sq, zero_mul, add_zero] at heq
    have hxV : x ∈ V := hx
    have hy2 : y ^ 2 ∈ V := by
      rw [heq]
      exact add_mem (add_mem (pow_mem hxV 3) (mul_mem (neg_mem (add_mem (one_mem V) h_le_8551))
        (pow_mem hxV 2))) (mul_mem h_le_8551 hxV)
    have wed_100 := (V.valuation_le_one_iff _).2 hy2
    rw [map_pow] at wed_100
    exact (V.valuation_le_one_iff _).1 (pow_le_one_iff_of_nonneg zero_le (by norm_num) |>.1 wed_100)

end Int

section Main

theorem finite_map {G H : Type} [AddGroup G] [AddGroup H] (C : AddSubgroup G) [Finite C] (m : G →+ H) :
    Finite (C.map m) :=
  Finite.of_surjective (fun x : C => (⟨m x, AddSubgroup.mem_map_of_mem m x.2⟩ : C.map m))
    (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)

theorem weierstrass_points_transport {Ω : Type} [Field Ω] [CharZero Ω] [DecidableEq Ω] {l1 exists_square_decomposition_of_quartic : Ω} (h : l1 = exists_square_decomposition_of_quartic)
    (hlo_200 : exists_square_decomposition_of_quartic ≠ 0) (level_ne_one : exists_square_decomposition_of_quartic ≠ 1) (C1 h_arg_2262 : AddSubgroup (MarkedLabel l1).toAffine.Point) [Finite C1]
    (hei_103 : h_arg_2262 ≤ C1) (adjoint_translation_formula : (MarkedLabel exists_square_decomposition_of_quartic).toAffine.Point) [Finite (AddSubgroup.zmultiples adjoint_translation_formula)]
    (h_arg_8000 : AddSubgroup (MarkedLabel exists_square_decomposition_of_quartic).toAffine.Point) (h_ne_143 : h_arg_8000 ≤ AddSubgroup.zmultiples adjoint_translation_formula)
    (h_loc_11950 : valuation_pow_degree_le_of_total_degree_le l1 C1 = valuation_pow_degree_le_of_total_degree_le exists_square_decomposition_of_quartic (AddSubgroup.zmultiples adjoint_translation_formula))
    (h_loc_21805 : has_deriv_at_matrix_subst l1 C1 = has_deriv_at_matrix_subst exists_square_decomposition_of_quartic (AddSubgroup.zmultiples adjoint_translation_formula))
    (hc : Nat.card h_arg_2262 = Nat.card h_arg_8000) :
    polynomial_ideal_point_set_condition l1 C1 = polynomial_ideal_point_set_condition exists_square_decomposition_of_quartic (AddSubgroup.zmultiples adjoint_translation_formula) ∧ polynomial_ideal_point_set_condition l1 h_arg_2262 = polynomial_ideal_point_set_condition exists_square_decomposition_of_quartic h_arg_8000 := by
  subst h
  have hC := residue_matrix_condition_6.V.polynomial_differential_condition_23 Ω l1 hlo_200 level_ne_one C1 (AddSubgroup.zmultiples adjoint_translation_formula) h_loc_11950 h_loc_21805
  subst hC
  exact ⟨rfl, by rw [cyclic_subgroups_eq_of_card_eq adjoint_translation_formula h_arg_2262 h_arg_8000 hei_103 h_ne_143 hc]⟩

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem two_smul_paired_data {l : E} (hlo_200 : l ≠ 0) : 2 • paired_compatibility_data l hlo_200 = 0 := by
  have hneg : -paired_compatibility_data l hlo_200 = paired_compatibility_data l hlo_200 := by
    rw [paired_compatibility_data, Point.neg_some]
    congr 1
    simp [negY, MarkedLabel]
  rw [two_nsmul]
  nth_rewrite 1 [← hneg]
  exact neg_add_cancel _

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem transcendental_parameter_expansion {l : E} (hl : Transcendental F l) (T : (MarkedLabel l).toAffine.Point) (N M : ℕ)
    (hN : addOrderOf T = N) (lie_103 : 0 < N) (adj_101 : T ≠ 0)
    (hgen : IntermediateField.adjoin F {l, definable_exists_of_reindexing T, residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder T} = ⊤)
    (hG : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧
      G.totalDegree ≤ M ∧ MvPolynomial.aeval ![l, has_deriv_at_matrix_subst l (AddSubgroup.zmultiples T) i] G = 0) :
    N ≤ 16 * M ^ 9 := by
  classical
  have hlo_200 := transcendental_ne_zero hl
  have level_ne_one := transcendental_ne_one hl
  set C := AddSubgroup.zmultiples T with h_loc_13171
  have h_loc_17465 : N • T = 0 := hN ▸ addOrderOf_nsmul_eq_zero T
  haveI : Finite C :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, lie_103, h_loc_17465⟩).finite_zmultiples
  have h_loc_12316 : valuation_pow_degree_le_of_total_degree_le l C = N := by rw [valuation_pow_degree_le_of_total_degree_le, Nat.card_zmultiples, hN]
  obtain ⟨G2, differential_eq, has_deriv_at_linear_mul_difference, polynomial_span_condition_holds⟩ := hG 2 (by decide)
  obtain ⟨assemble_complex_blocks, lift_compatibility_1, hlo_173, h_le_6051⟩ := hG 3 (by decide)
  obtain ⟨level_subgroup, integral_extension_eq, h_loc_19758, h_le_755⟩ := hG 4 (by decide)
  obtain ⟨-, hf2⟩ := integral_and_finrank_le_total_degree hl G2 differential_eq _ polynomial_span_condition_holds
  obtain ⟨-, h_loc_17662⟩ := integral_and_finrank_le_total_degree hl assemble_complex_blocks lift_compatibility_1 _ h_le_6051
  obtain ⟨-, h_arg_14818⟩ := integral_and_finrank_le_total_degree hl level_subgroup integral_extension_eq _ h_le_755
  set complex_line_coefficient : IntermediateField F⟮l⟯ E := F⟮l⟯⟮has_deriv_at_matrix_subst l C 2⟯ ⊔ F⟮l⟯⟮has_deriv_at_matrix_subst l C 3⟯ ⊔ F⟮l⟯⟮has_deriv_at_matrix_subst l C 4⟯ with h_loc_4150
  have hδ : Module.finrank F⟮l⟯ complex_line_coefficient ≤ M ^ 3 := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    refine (Nat.mul_le_mul_right _ (IntermediateField.finrank_sup_le _ _)).trans ?_
    calc _ ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul (hf2.trans has_deriv_at_linear_mul_difference) (h_loc_17662.trans hlo_173)) (h_arg_14818.trans h_loc_19758)
      _ = M ^ 3 := by ring
  have h_mem_297 : l ∈ complex_line_coefficient := by
    have := complex_line_coefficient.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have h_mem_2108 : ∀ i, has_deriv_at_matrix_subst l C i ∈ complex_line_coefficient := by
    intro i
    fin_cases i
    · simpa [has_deriv_at_matrix_subst] using h_mem_297
    · simp only [has_deriv_at_matrix_subst, a, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact div_mem (one_mem _) (mul_mem (mul_mem (ofNat_mem _ 2) h_mem_297) (sub_mem h_mem_297 (one_mem _)))
    · exact (le_sup_left.trans le_sup_left : F⟮l⟯⟮has_deriv_at_matrix_subst l C 2⟯ ≤ complex_line_coefficient) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right.trans le_sup_left : F⟮l⟯⟮has_deriv_at_matrix_subst l C 3⟯ ≤ complex_line_coefficient) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right : F⟮l⟯⟮has_deriv_at_matrix_subst l C 4⟯ ≤ complex_line_coefficient) (mem_adjoin_simple_self _ _)
  have hxV : ∀ V : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ V) → l ∈ V → definable_exists_of_reindexing T ∈ V := by
    intro V hF h_le_8551
    have h := torsion_valuation_bound V hF hlo_200 level_ne_one T N lie_103 h_loc_17465 adj_101
    rw [max_eq_left ((V.valuation_le_one_iff l).2 h_le_8551)] at h
    exact (V.valuation_le_one_iff _).1 h
  have hxI : IsIntegral F⟮l⟯ (definable_exists_of_reindexing T) := (is_integral_of_mem_all_valuation_subrings_1 hxV).tower_top
  have hyI : IsIntegral F⟮l⟯ (residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder T) :=
    (is_integral_of_mem_all_valuation_subrings_1 fun V hF h_le_8551 => integral_remainder_mem V h_le_8551 T (hxV V hF h_le_8551)).tower_top
  haveI hfin : FiniteDimensional F⟮l⟯ E := by
    have h1 : FiniteDimensional F⟮l⟯ (IntermediateField.adjoin F⟮l⟯ ({definable_exists_of_reindexing T, residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder T} : Set E)) :=
      IntermediateField.finiteDimensional_adjoin (by
        intro x hx
        rcases hx with rfl | rfl
        · exact hxI
        · exact hyI)
    have h2 : IntermediateField.adjoin F⟮l⟯ ({definable_exists_of_reindexing T, residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder T} : Set E) = ⊤ := by
      apply IntermediateField.restrictScalars_injective F
      rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, Set.singleton_union]
      exact hgen
    rw [h2] at h1
    exact (IntermediateField.topEquiv (F := F⟮l⟯) (E := E)).toLinearEquiv.finiteDimensional
  obtain ⟨w, h_loc_21154, hw, h_loc_10126⟩ := exists_nonzero_algebraic_specialization hl hfin
  obtain ⟨z, hz⟩ := val_eq_hom (w := w) hlo_200
  have h_loc_8439 : 0 < z := by rw [hz] at h_loc_10126; exact_mod_cast h_loc_10126
  set wl := z.toNat
  have hwl : w l = ((wl : ℤ) : WithTop ℤ) := by rw [hz, Int.toNat_of_nonneg h_loc_8439.le]
  have h_lt_1295 : 0 < wl := by omega
  obtain ⟨e, he0, com_102, π, h_loc_12275, uniformizer_ne_zero_1, hπ⟩ := exists_mul_prime_pow_le_of_minimal hw hwl h_lt_1295 complex_line_coefficient
  have hdesc : ∀ C0 : AddSubgroup (MarkedLabel l).toAffine.Point, C0 ≤ C →
      ∀ i, (polynomial_ideal_point_set_condition l C).coeff i ∈ complex_line_coefficient ∧ (polynomial_ideal_point_set_condition l C0).coeff i ∈ complex_line_coefficient := by
    intro C0 analytic_geometry i
    haveI : Algebra.IsAlgebraic F⟮l⟯ E := Algebra.IsAlgebraic.of_finite F⟮l⟯ E
    haveI : Algebra.IsAlgebraic F⟮l⟯ (AlgebraicClosure E) :=
      Algebra.IsAlgebraic.trans F⟮l⟯ E (AlgebraicClosure E)
    haveI : IsAlgClosure F⟮l⟯ (AlgebraicClosure E) := ⟨inferInstance, inferInstance⟩
    haveI : IsGalois F⟮l⟯ (AlgebraicClosure E) := IsAlgClosure.isGalois F⟮l⟯ (AlgebraicClosure E)
    let ι : E →+* AlgebraicClosure E := algebraMap E (AlgebraicClosure E)
    let h_loc_22323 : IntermediateField F⟮l⟯ (AlgebraicClosure E) :=
      complex_line_coefficient.map (IsScalarTower.toAlgHom F⟮l⟯ E (AlgebraicClosure E))
    obtain ⟨h_loc_6479, h_inj_60, h_arg_11461⟩ := residue_matrix_condition_6.C.weierstrass_arithmetic_law E (AlgebraicClosure E) ι l
    haveI : Finite C0 := Finite.Set.subset (C : Set _) analytic_geometry
    have key : ∀ p : E[X], (∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E,
        σ ∈ h_loc_22323.fixingSubgroup → (p.map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) =
          p.map ι) → ∀ j, p.coeff j ∈ complex_line_coefficient := by
      intro p hp j
      have hmem : ι (p.coeff j) ∈ h_loc_22323 := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup h_loc_22323, IntermediateField.mem_fixedField_iff]
        intro σ hσ
        have := congrArg (fun q => q.coeff j) (hp σ hσ)
        simpa [Polynomial.coeff_map] using this
      obtain ⟨y, hy, h_loc_19086⟩ := (IntermediateField.mem_map complex_line_coefficient).1 hmem
      have : y = p.coeff j := ι.injective (by simpa using h_loc_19086)
      exact this ▸ hy
    have hσ : ∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E, σ ∈ h_loc_22323.fixingSubgroup →
        ((polynomial_ideal_point_set_condition l C).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (polynomial_ideal_point_set_condition l C).map ι ∧
        ((polynomial_ideal_point_set_condition l C0).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (polynomial_ideal_point_set_condition l C0).map ι := by
      intro σ hσ
      have hfix : ∀ z ∈ complex_line_coefficient, σ (ι z) = ι z := fun z hz =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ ((IntermediateField.mem_map complex_line_coefficient).2 ⟨z, hz, rfl⟩)
      obtain ⟨h_arg_7422, h_inj_80, h_loc_7872⟩ := residue_matrix_condition_6.C.weierstrass_arithmetic_law (AlgebraicClosure E) (AlgebraicClosure E)
        (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)
      have h_loc_16296 : (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l) = ι l := hfix l h_mem_297
      have h_ne_zero_941 : ι l ≠ 0 := (map_ne_zero ι).2 hlo_200
      have h_ne_130 : ι l ≠ 1 := fun h => level_ne_one (ι.injective (by rw [h, map_one]))
      haveI : Finite (C.map h_loc_6479) := finite_map C h_loc_6479
      haveI : Finite ((C.map h_loc_6479).map h_arg_7422) := finite_map _ h_arg_7422
      haveI : Finite (C0.map h_loc_6479) := finite_map C0 h_loc_6479
      haveI : Finite ((C0.map h_loc_6479).map h_arg_7422) := finite_map _ h_arg_7422
      have h_loc_4189 : C.map h_loc_6479 = AddSubgroup.zmultiples (h_loc_6479 T) := AddMonoidHom.map_zmultiples h_loc_6479 T
      haveI : Finite (AddSubgroup.zmultiples (h_loc_6479 T)) := h_loc_4189 ▸ finite_map C h_loc_6479
      have h_loc_11950 : valuation_pow_degree_le_of_total_degree_le ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map h_loc_6479).map h_arg_7422) =
          valuation_pow_degree_le_of_total_degree_le (ι l) (AddSubgroup.zmultiples (h_loc_6479 T)) := by
        rw [subgroup_invariant_map_injective _ _ h_arg_7422 h_inj_80, h_loc_4189]
      have h_loc_21805 : has_deriv_at_matrix_subst ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map h_loc_6479).map h_arg_7422) =
          has_deriv_at_matrix_subst (ι l) (AddSubgroup.zmultiples (h_loc_6479 T)) := by
        funext i
        rw [map_matrix_subst_deriv _ _ h_arg_7422 h_loc_7872 h_inj_80, ← h_loc_4189, map_matrix_subst_deriv _ _ h_loc_6479 h_arg_11461 h_inj_60]
        exact hfix _ (h_mem_2108 i)
      have hcard : Nat.card ((C0.map h_loc_6479).map h_arg_7422) = Nat.card (C0.map h_loc_6479) :=
        AddSubgroup.card_map_of_injective h_inj_80
      obtain ⟨h1, h2⟩ := weierstrass_points_transport h_loc_16296 h_ne_zero_941 h_ne_130 ((C.map h_loc_6479).map h_arg_7422) ((C0.map h_loc_6479).map h_arg_7422)
        (AddSubgroup.map_mono (AddSubgroup.map_mono analytic_geometry)) (h_loc_6479 T) (C0.map h_loc_6479)
        (h_loc_4189 ▸ AddSubgroup.map_mono analytic_geometry) h_loc_11950 h_loc_21805 hcard
      rw [← h_loc_4189, ideal_point_condition_map _ _ h_arg_7422 h_loc_7872 h_inj_80, ideal_point_condition_map _ _ h_loc_6479 h_arg_11461 h_inj_60] at h1
      rw [ideal_point_condition_map _ _ h_arg_7422 h_loc_7872 h_inj_80, ideal_point_condition_map _ _ h_loc_6479 h_arg_11461 h_inj_60] at h2
      exact ⟨h1, h2⟩
    exact ⟨key _ (fun σ hσ' => (hσ σ hσ').1) i, key _ (fun σ hσ' => (hσ σ hσ').2) i⟩
  have h_loc_3403 : w (2 * (valuation_pow_degree_le_of_total_degree_le l C : E)) = 0 := by
    have := hw.1 (2 * (N : F)) (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 lie_103.ne'))
    rw [map_mul, map_ofNat, map_natCast] at this
    rw [h_loc_12316]; exact this
  obtain ⟨C0, analytic_geometry, h_arg_4106, hNe⟩ := residue_matrix_condition_6.C.curve_point_bound_1 E w l hlo_200 level_ne_one C complex_line_coefficient.toSubfield e wl h_loc_3403 hwl
    h_lt_1295 h_mem_297 (fun i => (hdesc ⊥ bot_le i).1) com_102
  have h_le_6879 : C0 ≤ C := fun T' hT' => ((analytic_geometry T').1 hT').1
  haveI : Finite C0 := Finite.Set.subset (C : Set _) h_le_6879
  set γ := residue_matrix_condition_6.V.recursive_weight_bound l C0
  have h_mem_88 : γ ∈ complex_line_coefficient := residue_matrix_condition_6.C.weierstrass_valuation_condition_holds_1 E l hlo_200 level_ne_one C0 h_arg_4106 complex_line_coefficient.toSubfield h_mem_297
    (fun i => (hdesc C0 h_le_6879 i).2)
  have h_loc_14456 : w γ = valuation_pow_degree_le_of_total_degree_le l C0 • w l := residue_matrix_condition_6.C.valued_field_criterion_2 E w l hlo_200 level_ne_one C0
    (fun T' hT' => ((analytic_geometry T').1 hT'.1).2.resolve_left hT'.2)
  have h_loc_23960 : w γ = (((valuation_pow_degree_le_of_total_degree_le l C0 * wl : ℕ) : ℤ) : WithTop ℤ) := by
    rw [h_loc_14456, hwl, ← WithTop.coe_nsmul, nsmul_eq_mul]; norm_cast
  have h_ne_zero_669 : γ ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at h_loc_23960; exact WithTop.top_ne_coe h_loc_23960
  have h_loc_11626 : γ = _ := residue_matrix_condition_6.C.field_structure_theorem E l hlo_200 level_ne_one C0 h_arg_4106
  have h_loc_6437 : ∀ T' ∈ marked_points l C0, T' + paired_compatibility_data l hlo_200 ≠ 0 ∧ (2 * N) • (T' + paired_compatibility_data l hlo_200) = 0 := by
    intro T' hT'
    have h_loc_6503 : N • T' = 0 := by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (h_le_6879 hT'.1)
      rw [smul_comm, h_loc_17465, smul_zero]
    refine ⟨fun h => h_arg_4106 ?_, ?_⟩
    · rw [eq_neg_of_add_eq_zero_right h]; exact neg_mem hT'.1
    · rw [smul_add, ← smul_smul, h_loc_6503, smul_zero, zero_add, mul_comm, ← smul_smul, two_smul_paired_data, smul_zero]
  have hN2 : 0 < 2 * N := by omega
  have hint : IsIntegral (Algebra.adjoin F {l}) γ := by
    refine is_integral_of_mem_all_valuation_subrings_1 fun V hF h_le_8551 => ?_
    have hxs : ∀ T' ∈ marked_points l C0, definable_exists_of_reindexing (T' + paired_compatibility_data l hlo_200) ∈ V := by
      intro T' hT'
      have h := torsion_valuation_bound V hF hlo_200 level_ne_one _ (2 * N) hN2 (h_loc_6437 T' hT').2 (h_loc_6437 T' hT').1
      rw [max_eq_left ((V.valuation_le_one_iff l).2 h_le_8551)] at h
      exact (V.valuation_le_one_iff _).1 h
    rw [h_loc_11626]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) h_le_8551) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    have polynomial_differentiation : exists_adjoin_generator_smul_sq l ∈ V := by simpa [exists_adjoin_generator_smul_sq] using neg_mem (add_mem (one_mem V) h_le_8551)
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) polynomial_differentiation) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hint' : IsIntegral (Algebra.adjoin F {l⁻¹}) (l⁻¹ ^ 2 * γ) := by
    refine is_integral_of_mem_all_valuation_subrings_1 fun V hF h_arg_1197 => ?_
    have h_linIndep_66 := (V.valuation_le_one_iff _).2 h_arg_1197
    have height_bound_prod : V.valuation l * V.valuation l⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hlo_200, map_one]
    have hxs : ∀ T' ∈ marked_points l C0, definable_exists_of_reindexing (T' + paired_compatibility_data l hlo_200) * l⁻¹ ∈ V := by
      intro T' hT'
      have h := torsion_valuation_bound V hF hlo_200 level_ne_one _ (2 * N) hN2 (h_loc_6437 T' hT').2 (h_loc_6437 T' hT').1
      refine (V.valuation_le_one_iff _).1 ?_
      rw [map_mul]
      calc V.valuation (definable_exists_of_reindexing (T' + paired_compatibility_data l hlo_200)) * V.valuation l⁻¹
          ≤ max 1 (V.valuation l) * V.valuation l⁻¹ := by gcongr
        _ ≤ 1 := by
          rcases le_total 1 (V.valuation l) with h' | h'
          · rw [max_eq_right h', height_bound_prod]
          · rw [max_eq_left h', one_mul]; exact h_linIndep_66
    have polynomial_differentiation : exists_adjoin_generator_smul_sq l * l⁻¹ ∈ V := by
      have : exists_adjoin_generator_smul_sq l * l⁻¹ = -(l⁻¹ + 1) := by rw [exists_adjoin_generator_smul_sq]; field_simp
      rw [this]; exact neg_mem (add_mem h_arg_1197 (one_mem V))
    have h_loc_12523 := finite_marked_points_1 l C0
    have e2 : l⁻¹ ^ 2 * γ = (valuation_pow_degree_le_of_total_degree_le l C0 : E) * l⁻¹ + ∑ᶠ T' ∈ marked_points l C0,
        (2 * (exists_adjoin_generator_smul_sq l * l⁻¹) * (definable_exists_of_reindexing (T' + paired_compatibility_data l hlo_200) * l⁻¹) + 3 * (definable_exists_of_reindexing (T' + paired_compatibility_data l hlo_200) * l⁻¹) ^ 2) := by
      rw [h_loc_11626, mul_add, mul_finsum_mem]
      congr 1
      · field_simp
      · refine finsum_mem_congr rfl fun T' _ => ?_
        field_simp
    rw [e2]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) h_arg_1197) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) polynomial_differentiation) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hα := weight_le_of_valuation_le hl hw hwl h_lt_1295 γ h_ne_zero_669 hint hint' (valuation_pow_degree_le_of_total_degree_le l C0) h_loc_23960
  have stable_subspace_of_commuting_span : (minpoly F⟮l⟯ γ).natDegree ≤ Module.finrank F⟮l⟯ complex_line_coefficient := by
    have := minpoly.natDegree_le (A := F⟮l⟯) (B := complex_line_coefficient) ⟨γ, h_mem_88⟩
    rwa [IntermediateField.minpoly_eq] at this
  have h_le_4465 := uniformizer_factorization hw hwl h_lt_1295 complex_line_coefficient e he0 com_102 π h_loc_12275 uniformizer_ne_zero_1 hπ
  set δ := Module.finrank F⟮l⟯ complex_line_coefficient
  have hα' : valuation_pow_degree_le_of_total_degree_le l C0 ≤ 2 * δ := hα.trans (by omega)
  have h1 : N * e ≤ 16 * δ ^ 3 * e := by
    calc N * e = valuation_pow_degree_le_of_total_degree_le l C * e := by rw [h_loc_12316]
      _ ≤ 4 * wl * Nat.card C0 ^ 2 :=   hNe
      _ ≤ 4 * (e * δ) * (2 * δ) ^ 2     := by
        gcongr
        exact hα'
      _ = 16 * δ ^ 3 * e := by ring
  have h2 : N ≤ 16 * δ ^ 3 := Nat.le_of_mul_le_mul_right h1 he0
  calc N ≤ 16 * δ ^ 3 := h2
    _ ≤ 16 * (M ^ 3) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδ 3)
    _ = 16 * M ^ 9 := by ring

end Main

end

end residue_matrix_condition_6.L.WeierstrassReduction_3
