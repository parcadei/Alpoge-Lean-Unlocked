import P.ExistsBoundedLocalIdealExpansion_M64586

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N M k m : ℕ} {F G G' : V ν → ℂ}

structure PeriodFunctionConditions (m : ℕ) (Ω : Matrix ν ν ℂ) (G : V ν → ℂ) : Prop where
  integral_of_derivation_valuation_bounds : DifferentiablePointGerm Ω 1 G
  period : ∀ l, trdeg_of_independent_coordinate_polynomials 1 ((m : ℝ) • exists_kernel_vector_or_bounded_multiplier l) G = G
  zero_component_fixes : ∀ u, trdeg_of_independent_coordinate_polynomials 1 (exists_kernel_vector_or_bounded_multiplier (u, 0)) G = G

theorem lattice_translations_commute (l l' : (ν → ℤ) × (ν → ℤ)) (G : V ν → ℂ) :
    trdeg_of_independent_coordinate_polynomials 1 (exists_kernel_vector_or_bounded_multiplier l) (trdeg_of_independent_coordinate_polynomials 1 (exists_kernel_vector_or_bounded_multiplier l') G) = trdeg_of_independent_coordinate_polynomials 1 (exists_kernel_vector_or_bounded_multiplier l') (trdeg_of_independent_coordinate_polynomials 1 (exists_kernel_vector_or_bounded_multiplier l) G) := by
  rw [period_uniformization_comp, period_uniformization_comp, add_comm, sym_skew (exists_kernel_vector_or_bounded_multiplier l), sym_lattice_embedding, ex_eq_of_sub_even (l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1)]
  push_cast
  ring

theorem PeriodFunctionConditions.residue_snd_eq_zero [NeZero m] (hG : PeriodFunctionConditions m Ω G) (h : Adj_101 Ω) (hm : Even m) {b : FiniteRelationWitnesses ν m}
    (hb : P b G ≠ 0) : b.2 = 0 := by
  obtain ⟨c, hc⟩ := exists_smul_translate_of_periodic h hm hG.integral_of_derivation_valuation_bounds hG.period b
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hb
  funext i
  have e : trdeg_of_independent_coordinate_polynomials 1 (exists_kernel_vector_or_bounded_multiplier (Pi.single i 1, 0)) (P b G) = P b G := by
    rw [P, theta_series_translation]
    exact Finset.sum_congr rfl fun c _ => by rw [S, valuation_polynomial_smul, valuation_polynomial_smul, lattice_translations_commute, hG.zero_component_fixes]
  have e₁ := congrFun e w
  rw [hc] at hw e₁
  rw [trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, automorphic_lattice_translate h, smul_eq_mul, Pi.smul_apply, smul_eq_mul] at e₁
  have e₂ : ex ((1 : ℝ) * sym (exists_kernel_vector_or_bounded_multiplier (Pi.single i 1, 0)) w) * ex (-(sym (exists_kernel_vector_or_bounded_multiplier (Pi.single i 1, 0)) w : ℝ)) = 1 := by
    rw [← determinant_product_equations_add, Complex.ofReal_one, one_mul, add_neg_cancel, ex_zero_2]
  obtain ⟨z, hz⟩ := exists_int_of_ex_two_mul_eq_one (r := sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier (Pi.single i 1, 0))) (mul_right_cancel₀ hw (by
    simp only [dotProduct_zero, zpow_zero, one_mul, Pi.smul_apply, smul_eq_mul] at e₁ ⊢
    linear_combination e₁ - ex ((2 * sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier (Pi.single i 1, 0)) : ℝ) : ℂ) * c * trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) w * e₂))
  rw [lattice_embedding_basis] at hz
  simp only [sym, dotProduct_zero, dotProduct_single, mul_one, zero_sub, field_range_le_of_ratios_generate] at hz
  have m₀ : (m : ℝ) ≠ 0 := NeZero.ne _
  have e₃ : ((b.2 i : ℕ) : ℝ) = m * -z := by
    field_simp at hz
    linear_combination -hz
  have e₄ : ((b.2 i : ℕ) : ℤ) = m * -z := by exact_mod_cast e₃
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e₄⟩) (b.2 i).2)

theorem PeriodFunctionConditions.period_derivative_zero (hG : PeriodFunctionConditions m Ω G) (hG' : PeriodFunctionConditions m Ω G') (h : Adj_101 Ω) (hm : Even m)
    (m₀ : m ≠ 0) (G₀ : G ≠ 0) (hz : ∀ u v : ν → ℤ, G (fun i => u i / m, fun i => v i) = 0) : G' 0 = 0 := by
  have := NeZero.mk m₀
  have m₁ : (m : ℝ) ≠ 0 := NeZero.ne _
  have card : (Fintype.card (FiniteRelationWitnesses ν m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_relation_operators (m := m) (F := G)).trans_ne (smul_ne_zero card G₀))
  obtain ⟨c, hc⟩ := exists_smul_translate_of_periodic h hm hG.integral_of_derivation_valuation_bounds hG.period b
  have hP : ∀ u : ν → ℤ, P b G (fun i => u i / m, 0) = 0 := fun u => by
    rw [P, Finset.sum_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    have e : ((fun i => u i / m, 0) : V ν) + exists_kernel_vector_or_bounded_multiplier (up d) =
        (fun i => (((u + (m : ℤ) • (up d).1) i : ℤ) : ℝ) / m, fun i => ((up d).2 i : ℝ)) := by
      ext i
      · simp only [exists_kernel_vector_or_bounded_multiplier, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
      · simp [exists_kernel_vector_or_bounded_multiplier]
    simp only [S, trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, e, hz, mul_zero, smul_zero]
  refine (smul_eq_zero.1 ((congrFun (sum_relation_operators (m := m) (F := G')) 0).symm.trans ?_)).resolve_left card
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun b' _ => by_contra fun hb' => hb' ?_
  obtain ⟨c', hc'⟩ := exists_smul_translate_of_periodic h hm hG'.integral_of_derivation_valuation_bounds hG'.period b'
  have e : ((fun i => ((up b').1 - (up b).1) i / m, 0) : V ν) + field_range_le_of_ratios_generate b = 0 + field_range_le_of_ratios_generate b' := by
    ext i
    · simp [field_range_le_of_ratios_generate, up, sub_div]
    · simp [field_range_le_of_ratios_generate, hG.residue_snd_eq_zero h hm hb, hG'.residue_snd_eq_zero h hm (Function.ne_iff.2 ⟨0, hb'⟩)]
  have e' := hP ((up b').1 - (up b).1)
  rw [hc] at hb e'
  rw [Pi.smul_apply, trdeg_of_independent_coordinate_polynomials, e, smul_eq_zero_iff_right (left_ne_zero_of_smul hb), mul_eq_zero_iff_left (ex_pow_succ_ne_zero _)] at e'
  rw [hc', Pi.smul_apply, trdeg_of_independent_coordinate_polynomials, e', mul_zero, smul_zero]

omit [DecidableEq ν] in
theorem Wei_100.period_conditions_rescale (hF : Wei_100 N Ω k F) (N₀ : N ≠ 0) (k₀ : k ≠ 0) :
    PeriodFunctionConditions (k * N ^ 2) ((k * N ^ 2 : ℂ) • Ω) fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) := by
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₁ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have key : ∀ (y : V ν) l, ((N : ℝ) • y.1, (k * N : ℝ)⁻¹ • y.2) = (N : ℝ) • exists_kernel_vector_or_bounded_multiplier l →
      (trdeg_of_independent_coordinate_polynomials 1 y fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2)) = fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) :=
    fun y l e => funext fun a => by
      rw [← congrFun (hF.period l) _, ← e]
      simp only [trdeg_of_independent_coordinate_polynomials, sym, Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      push_cast
      congr 2
      field_simp
  obtain ⟨f, f₁, f₂⟩ := hF.integral_of_derivation_valuation_bounds
  refine ⟨⟨fun z => f ((k * N : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩,
    fun l => key _ (((k * N ^ 2 : ℕ) : ℤ) • l.1, l.2) ?_, fun u => key _ (u, 0) ?_⟩
  · have e : eve_101 Ω ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) = (k * N : ℂ)⁻¹ • eve_101 ((k * N ^ 2 : ℂ) • Ω) a := by
      simp only [eve_101, valuation_estimate_smul, mulVec_smul, smul_mulVec, smul_add, smul_smul]
      push_cast
      congr 2
      field_simp
    simp only [f₂, e, valuation_estimate_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · ext i
    · simp [exists_kernel_vector_or_bounded_multiplier]
    · simp only [exists_kernel_vector_or_bounded_multiplier, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
  · ext i <;> simp [exists_kernel_vector_or_bounded_multiplier]

theorem Wei_100.adjoint_orbit_denominator_bound (hF : Wei_100 N Ω k F) (h : Adj_101 Ω) (hN : Even N) (M₀ : M ≠ 0) (hM : N * k ∣ M)
    (F₀ : F ≠ 0) : ∃ l, F (torsion_card_le_degree_pow M l) ≠ 0 := by
  obtain ⟨j, rfl⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have k₀ : k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have j₂ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have h' : Adj_101 ((k * N ^ 2 : ℂ) • Ω) := ⟨h.1.smul _, by
    convert h.2.smul (a := (k * N ^ 2 : ℝ)) (by positivity) using 1
    ext u v
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, ← Complex.im_ofReal_mul]
    push_cast
    rfl⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (normalized_point_ne_zero h hN N₀ 0)
  have hF' := (weighted_frame_generic_point h hN b).pow k
  rw [mul_one] at hF'
  by_contra! hz
  have e := (hF.period_conditions_rescale N₀ k₀).period_derivative_zero (hF'.period_conditions_rescale N₀ k₀) h'
    ((hN.pow_of_ne_zero two_ne_zero).mul_left _) (by positivity)
    (fun e => F₀ (funext fun a => by
      simpa only [smul_inv_smul₀ N₂, inv_smul_smul₀ (mul_ne_zero k₂ N₂), Pi.zero_apply] using
        congrFun e ((N : ℝ)⁻¹ • a.1, (k * N : ℝ) • a.2)))
    fun u v => (congrArg F (by
      ext i <;> simp only [torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] <;> push_cast <;>
        field_simp)).trans (hz ((j : ℤ) • (u, v)))
  simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, Pi.pow_apply] at e
  exact pow_ne_zero k hb e

theorem Wei_100.exists_nonzero_torsion_evaluation (hF : Wei_100 N Ω k F) (h : Adj_101 Ω) (hN : Even N) (M₀ : M ≠ 0) {K : ℕ}
    (hM : N * K.factorial ∣ M) (hk : k ≤ K) (F₀ : F ≠ 0) : ∃ l, F (torsion_card_le_degree_pow M l) ≠ 0 := by
  obtain rfl | k₀ := k.eq_zero_or_pos
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 (normalized_point_ne_zero h hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) 0)
    have hb' := weighted_frame_generic_point h hN b
    exact ((hF.mul hb').adjoint_orbit_denominator_bound h hN M₀ ((mul_dvd_mul_left N (one_dvd _)).trans hM)
      (hF.integral_of_derivation_valuation_bounds.mul_ne_zero_of_regular h hb'.integral_of_derivation_valuation_bounds F₀ (Function.ne_iff.2 ⟨0, hb⟩))).imp fun l => left_ne_zero_of_mul
  · exact hF.adjoint_orbit_denominator_bound h hN M₀ ((mul_dvd_mul_left N (Nat.dvd_factorial k₀ hk)).trans hM) F₀

end NumberFieldEmbeddings_1
