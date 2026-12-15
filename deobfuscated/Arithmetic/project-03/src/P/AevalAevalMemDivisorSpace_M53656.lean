module
public import P.PlaneInterpolationBound_M82382
public import P.FgAdjoinAndIsTranscendenceBasis_M25435
public import P.ValuationLeOneOfIsIntegral_M71587

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Mie_100 k L]
variable {x y : L} {G : k[X][Y]}

omit [IsAlgClosed k] [Mie_100 k L] in
private theorem valuation_aeval_eq_pow_nat_degree_2 {P : PadicComplexValuation k L} (hx : 1 < P.1 x) {q : k[X]} (hq : q ≠ 0) :
    P.1 (aeval x q) = P.1 x ^ q.natDegree := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hc : ∀ i, P.1 (algebraMap k L (q.coeff i)) ≤ 1 := fun i => by
    rcases eq_or_ne (q.coeff i) 0 with h | h
    · simp [h]
    · rw [P.2.2 _ h]
  have htop :
      P.1 (aeval x (monomial q.natDegree (q.coeff q.natDegree))) = P.1 x ^ q.natDegree := by
    rw [aeval_monomial, map_mul, map_pow, ← leadingCoeff, P.2.2 _ (leadingCoeff_ne_zero.2 hq),
      one_mul]
  rw [P.valuation_eq_exp_neg_valuation_exponent hx0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
  conv_lhs => rw [q.as_sum_range' (q.natDegree + 1) (Nat.lt_succ_self _)]
  rw [map_sum, Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right, htop]
  rw [htop]
  refine Valuation.map_sum_lt _ (by simp [hx0]) fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [aeval_monomial, map_mul, map_pow]
  calc _ ≤ 1 * P.1 x ^ i := by gcongr; exact hc i
    _ < _ := by
      rw [one_mul, P.valuation_eq_exp_neg_valuation_exponent hx0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp,
        nsmul_eq_mul, nsmul_eq_mul]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) hx

theorem exists_plane_function_field_presentation_1 (hx : valuation_tuple_condition k x) (htop : adjoin k {x, y} = ⊤)
    (hy : y ∈ galois_double_theta_translate (exists_monic_division_degree_bound k x)⁻) : ∃ G : k[X][Y], PlaneFunctionFieldPresentation x y G ∧ bivariate_total_degree_le_1 G.natDegree G := by
  have hxt := hx.1
  have hx0 : x ≠ 0 := by rintro rfl; exact hxt isAlgebraic_zero
  have := finite_dimensional_adjoin_transcendental hxt
  have hneg : ∀ P : PadicComplexValuation k L, (exists_monic_division_degree_bound k x)⁻ P = max (-P.valuation_pow_degree_le_of_total_degree_le x) 0 := fun P => by
    rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, local_order_eq_valuation_exponent]
  have h_loc_11950 : ∀ P : PadicComplexValuation k L, min (P.valuation_pow_degree_le_of_total_degree_le x) 0 ≤ P.valuation_pow_degree_le_of_total_degree_le y := fun P => by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
    · have := (mem_divisor_space_iff_2 hy0).1 hy P
      rw [hneg] at this
      omega
  have hinv : ∀ P : PadicComplexValuation k L, P.valuation_pow_degree_le_of_total_degree_le x⁻¹ = -P.valuation_pow_degree_le_of_total_degree_le x := fun P => by
    simpa using P.valuation_exponent_zpow_1 x (-1)
  have hyi : IsIntegral k⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  choose q hq using henselian_comap_finite_extension hx y fun P h => by have := h_loc_11950 P; omega
  obtain ⟨G, hGf, h_le_7775, h_measurable_43⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨q i, (hq i).symm⟩) (minpoly.monic hyi)
  have h_loc_4297 : k⟮x⟯⟮y⟯ = ⊤ := restrictScalars_injective k (by
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]; exact htop)
  have hP : PlaneFunctionFieldPresentation x y G :=
    ⟨hxt, h_measurable_43, by rw [← aeval_adjoin_generator, hGf]; exact minpoly.aeval k⟮x⟯ y, htop,
      by rw [h_le_7775, ← IntermediateField.adjoin.finrank hyi, h_loc_4297, finrank_top']⟩
  refine ⟨G, hP, ?_⟩
  have hK : k⟮x⁻¹⟯ = k⟮x⟯ :=
    le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k x⁻¹)))
  have polynomial_criterion_of_level_bounds : valuation_tuple_condition k x⁻¹ := ⟨fun h => hxt (IsAlgebraic.inv_iff.1 h), by rw [hK]; exact hx.2⟩
  choose r hr using henselian_comap_finite_extension polynomial_criterion_of_level_bounds (y / x) fun P h => by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
    · rw [div_eq_mul_inv, P.valuation_exponent_mul hy0 (inv_ne_zero hx0)]
      have := h_loc_11950 P; have := hinv P; omega
  have h_le_8158 : ∀ i, algebraMap k⟮x⟯ L ((minpoly k⟮x⟯ (y / x)).coeff i) = aeval x⁻¹ (r i) :=
      fun i => by
    have e := congrArg
      (fun E : IntermediateField k L => ((minpoly E (y / x)).map (algebraMap E L)).coeff i) hK
    simp only [coeff_map] at e
    rw [← e, hr, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hzi : IsIntegral k⟮x⟯ (y / x) := Algebra.IsIntegral.isIntegral _
  have hg : algebraMap k⟮x⟯ L (AdjoinSimple.gen k x) = x := AdjoinSimple.algebraMap_gen k x
  have aev_102 : (minpoly k⟮x⟯ (y / x)).scaleRoots (AdjoinSimple.gen k x) = minpoly k⟮x⟯ y := by
    refine minpoly.unique k⟮x⟯ y ((monic_scaleRoots_iff _).2 (minpoly.monic hzi)) ?_
      fun p hp hp0 => ?_
    · have := scaleRoots_aeval_eq_zero (r := AdjoinSimple.gen k x) (minpoly.aeval k⟮x⟯ (y / x))
      rwa [hg, mul_div_cancel₀ y hx0] at this
    · rw [degree_scaleRoots]
      refine (minpoly.min k⟮x⟯ (y / x)
        ((monic_scaleRoots_iff (AdjoinSimple.gen k x)⁻¹).2 hp) ?_).trans (degree_scaleRoots p).le
      have := scaleRoots_aeval_eq_zero (r := (AdjoinSimple.gen k x)⁻¹) hp0
      rwa [map_inv₀, hg, inv_mul_eq_div] at this
  have hcoeff : ∀ j, aeval x (G.coeff j) = aeval x⁻¹ (r j) * x ^ (G.natDegree - j) := fun j => by
    have e := congrArg (fun p => algebraMap k⟮x⟯ L (p.coeff j)) aev_102
    simp only [coeff_scaleRoots, map_mul, map_pow, h_le_8158, hg] at e
    have hn : G.natDegree = (minpoly k⟮x⟯ (y / x)).natDegree := by
      rw [h_le_7775, ← aev_102, natDegree_scaleRoots]
    rw [hn, e, ← hGf, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
      hg]
  obtain ⟨P, hP1⟩ : ∃ P : PadicComplexValuation k L, 1 < P.1 x := by
    by_contra! h
    have h0 : (exists_monic_division_degree_bound k x)⁻ = 0 := Finsupp.ext fun P => by
      have := (P.valuation_exponent_nonneg x).2 (h P)
      rw [hneg]; simp; omega
    have := degree_eq_finrank hxt
    rw [h0] at this
    simp at this
    exact (Module.finrank_pos (R := k⟮x⟯) (M := L)).ne' (by exact_mod_cast this.symm)
  intro i j hij
  have hj0 : G.coeff j ≠ 0 := fun h => hij (by simp [h])
  have hjn : j ≤ G.natDegree := le_natDegree_of_ne_zero hj0
  have hi := le_natDegree_of_ne_zero hij
  have mem_base_of_mem_dvr_localizations : P.1 x⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hP1.le
  have wed_100 := valuation_aeval_eq_pow_nat_degree_2 hP1 hj0
  rw [hcoeff, map_mul, map_pow] at wed_100
  have hle : P.1 x ^ (G.coeff j).natDegree ≤ P.1 x ^ (G.natDegree - j) := by
    rw [← wed_100]
    calc _ ≤ 1 * P.1 x ^ (G.natDegree - j) := by
          gcongr
          simpa using bivariate_evaluation_valuation_le_one P mem_base_of_mem_dvr_localizations mem_base_of_mem_dvr_localizations (C (r j))
      _ = _ := one_mul _
  rw [P.valuation_eq_exp_neg_valuation_exponent hx0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_le_exp,
    nsmul_eq_mul, nsmul_eq_mul] at hle
  rw [P.valuation_eq_exp_neg_valuation_exponent hx0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hP1
  have := le_of_mul_le_mul_right hle hP1
  omega

theorem aeval_aeval_mem_divisor_space (hx : x ≠ 0) (hy : y ∈ galois_double_theta_translate (exists_monic_division_degree_bound k x)⁻) {m : ℕ} {q : k[X][Y]}
    (hq : bivariate_total_degree_le_1 m q) : aevalAeval x y q ∈ galois_double_theta_translate ((m : ℤ) • (exists_monic_division_degree_bound k x)⁻) := by
  have hD : 0 ≤ (exists_monic_division_degree_bound k x)⁻ := negPart_nonneg _
  have h1 : x ∈ galois_double_theta_translate (exists_monic_division_degree_bound k x)⁻ := (mem_divisor_space_iff_1 hx).2 (by
    rw [← sub_eq_iff_eq_add.1 (posPart_sub_negPart (exists_monic_division_degree_bound k x))]; exact posPart_nonneg _)
  rw [hq.binary_eval_eq_map_eval, polynomial_map_of_coefficients]
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rw [one_pow, mul_one, mul_assoc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (theta_translate_mono ?_ (mul_mem_divisor_space_add (pow_mem_multiple_divisor h1 i) (pow_mem_multiple_divisor hy j)))
  rw [← add_nsmul, natCast_zsmul]
  exact nsmul_le_nsmul_left hD (by omega)

theorem mem_closure_double_theta_translate (hx : x ≠ 0) (hG : G.Monic) (hd : bivariate_total_degree_le_1 G.natDegree G)
    (h0 : aevalAeval x y G = 0) : y ∈ galois_double_theta_translate (exists_monic_division_degree_bound k x)⁻ := by
  refine mem_divisor_space_iff.2 fun P => ?_
  by_contra hlt
  rw [not_le] at hlt
  set n := G.natDegree
  have hy0 : y ≠ 0 := by rintro rfl; simp at hlt
  rw [P.valuation_eq_exp_neg_valuation_exponent hy0] at hlt
  have key : ∀ j < n, P.1 (aeval x (G.coeff j) * y ^ j) < P.1 (y ^ n) := by
    intro j hj
    have hc := mem_divisor_space_iff.1 (aeval_aeval_mem_divisor_space (y := 0) hx (zero_mem _)
      (bivariate_degree_constant (hd.coeff_degree_le_of_order j))) P
    rw [aevalAeval_C, Finsupp.smul_apply, smul_eq_mul] at hc
    rw [WithZero.exp_lt_exp] at hlt
    rw [map_mul, map_pow, map_pow, P.valuation_eq_exp_neg_valuation_exponent hy0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul]
    calc _ ≤ WithZero.exp (((n - j : ℕ) : ℤ) * (exists_monic_division_degree_bound k x)⁻ P) * WithZero.exp (j • -P.valuation_pow_degree_le_of_total_degree_le y) := by
          gcongr
      _ < _ := ?_
    rw [← WithZero.exp_add, WithZero.exp_lt_exp, nsmul_eq_mul, nsmul_eq_mul]
    have : (0 : ℤ) < ((n - j : ℕ) : ℤ) := by omega
    push_cast [hj.le] at this ⊢
    nlinarith
  have hsum : aevalAeval x y G = (∑ j ∈ Finset.range n, aeval x (G.coeff j) * y ^ j) + y ^ n := by
    conv_lhs => rw [G.as_sum_range' (n + 1) (Nat.lt_succ_self n)]
    simp only [map_sum, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    rw [Finset.sum_range_succ, hG.coeff_natDegree, map_one, one_mul]
  have eva_108 : P.1 (y ^ n) ≠ 0 := by simp [hy0]
  rw [hsum] at h0
  have := Valuation.map_add_eq_of_lt_left P.1
    (Valuation.map_sum_lt P.1 eva_108 fun j hj => key j (Finset.mem_range.1 hj))
  rw [add_comm, h0, map_zero] at this
  exact eva_108 this.symm

end w_arith.scalar_extension_condition_1

