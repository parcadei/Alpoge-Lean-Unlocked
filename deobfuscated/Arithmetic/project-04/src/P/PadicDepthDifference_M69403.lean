module
public import P.BombieriLangConjecture_M17540

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open Polynomial

private noncomputable def rational_function_polynomial : (RatFunc ℚ)[X] := X ^ 2 - C (RatFunc.X ^ 5 + 1)

private lemma quadratic_nat_degree : rational_function_polynomial.natDegree = 2 := by
  unfold rational_function_polynomial; compute_degree!

private lemma hyperelliptic_polynomial_monic : rational_function_polynomial.Monic := by
  unfold rational_function_polynomial; monicity!

private lemma rat_func_sq_ne_quintic_add_one (r : RatFunc ℚ) : r ^ 2 ≠ RatFunc.X ^ 5 + 1 := by
  intro h
  have h5 : (RatFunc.X ^ 5 + 1 : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (X ^ 5 + 1) := by
    simp [RatFunc.algebraMap_X]
  have hd : (RatFunc.X ^ 5 + 1 : RatFunc ℚ).intDegree = 5 := by
    rw [h5, RatFunc.intDegree_polynomial]
    norm_num [natDegree_X_pow_add_C]
  have eva_108 : (RatFunc.X ^ 5 + 1 : RatFunc ℚ) ≠ 0 := by
    intro h0; rw [h0] at hd; simp at hd
  have hr : r ≠ 0 := by rintro rfl; exact eva_108 (by simpa using h.symm)
  rw [← h, pow_two, RatFunc.intDegree_mul hr hr] at hd
  omega

private lemma quadratic_irreducible : Irreducible rational_function_polynomial := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [quadratic_nat_degree])
    (by rw [quadratic_nat_degree]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  rw [mem_roots hyperelliptic_polynomial_monic.ne_zero, IsRoot, rational_function_polynomial] at hr
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hr
  exact rat_func_sq_ne_quintic_add_one r (sub_eq_zero.mp hr)

private theorem hyperelliptic_polynomial_irreducible : Fact (Irreducible rational_function_polynomial) :=
  ⟨quadratic_irreducible⟩

attribute [local instance] hyperelliptic_polynomial_irreducible

private abbrev continuous_subfield_condition_1 : Type := AdjoinRoot rational_function_polynomial

private theorem function_field_char_zero : CharZero continuous_subfield_condition_1 :=
  charZero_of_injective_algebraMap (algebraMap ℚ continuous_subfield_condition_1).injective

attribute [local instance] function_field_char_zero

private noncomputable def intermediate_field_data_1 : continuous_subfield_condition_1 := algebraMap (RatFunc ℚ) continuous_subfield_condition_1 RatFunc.X

private noncomputable def intermediate_field_data_2 : continuous_subfield_condition_1 := AdjoinRoot.root rational_function_polynomial

private lemma padic_depth_difference : intermediate_field_data_2 ^ 2 = intermediate_field_data_1 ^ 5 + 1 := by
  have h : AdjoinRoot.mk rational_function_polynomial (X ^ 2 - C (RatFunc.X ^ 5 + 1)) = 0 := AdjoinRoot.mk_self
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_add, map_one] at h
  rw [intermediate_field_data_2, intermediate_field_data_1, AdjoinRoot.algebraMap_eq]
  linear_combination h

private theorem rat_func_algebraic_over_polynomials : Algebra.IsAlgebraic ℚ[X] (RatFunc ℚ) :=
  IsLocalization.isAlgebraic (RatFunc ℚ) (nonZeroDivisors ℚ[X])

attribute [local instance] rat_func_algebraic_over_polynomials

private theorem function_field_finite_over_rat_func : Module.Finite (RatFunc ℚ) continuous_subfield_condition_1 :=
  (AdjoinRoot.powerBasis quadratic_irreducible.ne_zero).finite

attribute [local instance] function_field_finite_over_rat_func

private theorem function_field_algebraic_over_polynomials : Algebra.IsAlgebraic ℚ[X] continuous_subfield_condition_1 :=
  Algebra.IsAlgebraic.trans ℚ[X] (RatFunc ℚ) continuous_subfield_condition_1

attribute [local instance] function_field_algebraic_over_polynomials

private theorem polynomial_action_faithful : FaithfulSMul ℚ[X] continuous_subfield_condition_1 := by
  rw [faithfulSMul_iff_algebraMap_injective,
    IsScalarTower.algebraMap_eq ℚ[X] (RatFunc ℚ) continuous_subfield_condition_1]
  exact (algebraMap (RatFunc ℚ) continuous_subfield_condition_1).injective.comp
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ))

attribute [local instance] polynomial_action_faithful

private lemma generator_eq_map_indeterminate : intermediate_field_data_1 = algebraMap ℚ[X] continuous_subfield_condition_1 X := by
  rw [intermediate_field_data_1, IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) continuous_subfield_condition_1, RatFunc.algebraMap_X]

private lemma generator_transcendence_basis : IsTranscendenceBasis ℚ fun _ : Fin 1 => intermediate_field_data_1 := by
  have h := (IsTranscendenceBasis.polynomial (Fin 1) ℚ).algebraMap_comp (A := continuous_subfield_condition_1)
  convert h using 1
  funext i
  simp [generator_eq_map_indeterminate]

private lemma frame_coordinate_transcendental : Transcendental ℚ intermediate_field_data_1 :=
  (algebraicIndependent_unique_type_iff.mp generator_transcendence_basis.1 :)

private theorem function_field_formally_etale : Algebra.FormallyEtale ℚ[X] continuous_subfield_condition_1 :=
  have : Algebra.FormallyEtale ℚ[X] (RatFunc ℚ) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors ℚ[X])
  have : Algebra.FormallyEtale (RatFunc ℚ) continuous_subfield_condition_1 :=
    Algebra.FormallyEtale.of_isSeparable _ _
  Algebra.FormallyEtale.comp ℚ[X] (RatFunc ℚ) continuous_subfield_condition_1

attribute [local instance] function_field_formally_etale

private noncomputable def rat_func_derivation : Ω[continuous_subfield_condition_1⁄ℚ] →ₗ[continuous_subfield_condition_1] continuous_subfield_condition_1 :=
  LinearMap.liftBaseChange continuous_subfield_condition_1
      ((Algebra.linearMap ℚ[X] continuous_subfield_condition_1) ∘ₗ
        (Polynomial.derivative' (R := ℚ)).liftKaehlerDifferential) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ ℚ[X] continuous_subfield_condition_1).symm.toLinearMap

private lemma coordinate_differential_maps_to_one : rat_func_derivation (KaehlerDifferential.D ℚ continuous_subfield_condition_1 intermediate_field_data_1) = 1 := by
  rw [rat_func_derivation, LinearMap.comp_apply, LinearEquiv.coe_coe, generator_eq_map_indeterminate,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul]
  simp


private noncomputable abbrev transform_generated_degree (z : continuous_subfield_condition_1) : Ω[continuous_subfield_condition_1⁄ℚ] :=
  KaehlerDifferential.D ℚ continuous_subfield_condition_1 z

private noncomputable def point_pluriform (z : continuous_subfield_condition_1) : PluriForm_1 ℚ continuous_subfield_condition_1 1 1 :=
  PiTensorProduct.tprod continuous_subfield_condition_1 fun _ => wedgeD_1 ℚ 1 fun _ => z

private lemma map_const_smul {M N : Type} [AddCommGroup M] [Module continuous_subfield_condition_1 M]
    [AddCommGroup N] [Module continuous_subfield_condition_1 N] (f : MultilinearMap continuous_subfield_condition_1 (fun _ : Fin 1 => M) N)
    (a : continuous_subfield_condition_1) (v : M) : f (fun _ => a • v) = a • f fun _ => v := by
  simpa using f.map_smul_univ (fun _ => a) fun _ => v

private lemma scaled_coordinate_eq {a b z₁ z₂ : continuous_subfield_condition_1} (h : a • transform_generated_degree z₁ = b • transform_generated_degree z₂) :
    a • point_pluriform z₁ = b • point_pluriform z₂ := by
  have key : ∀ (c : continuous_subfield_condition_1) (z : continuous_subfield_condition_1), c • point_pluriform z =
      PiTensorProduct.tprod continuous_subfield_condition_1 fun _ : Fin 1 =>
        exteriorPower.ιMulti continuous_subfield_condition_1 1 fun _ : Fin 1 => c • transform_generated_degree z := by
    intro c z
    have e1 := map_const_smul
      (exteriorPower.ιMulti continuous_subfield_condition_1 1 (M := Ω[continuous_subfield_condition_1⁄ℚ])).toMultilinearMap c (transform_generated_degree z)
    rw [AlternatingMap.coe_multilinearMap] at e1
    rw [e1, map_const_smul (PiTensorProduct.tprod continuous_subfield_condition_1)]
    rfl
  rw [key, key, h]

private noncomputable def pluriform_evaluation : PluriForm_1 ℚ continuous_subfield_condition_1 1 1 →ₗ[continuous_subfield_condition_1] continuous_subfield_condition_1 :=
  rat_func_derivation ∘ₗ exteriorPower.alternatingMapLinearEquiv
      (AlternatingMap.ofSubsingleton continuous_subfield_condition_1 Ω[continuous_subfield_condition_1⁄ℚ] Ω[continuous_subfield_condition_1⁄ℚ] (0 : Fin 1)
        LinearMap.id) ∘ₗ
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap

private lemma differential_map_eq_rat_func_derivation (z : continuous_subfield_condition_1) : pluriform_evaluation (point_pluriform z) = rat_func_derivation (transform_generated_degree z) := by
  simp [pluriform_evaluation, point_pluriform, wedgeD_1, PiTensorProduct.subsingletonEquiv_apply_tprod,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

private lemma aeval_generator_ne_zero {p : ℚ[X]} (hp : p ≠ 0) : aeval intermediate_field_data_1 p ≠ 0 :=
  fun h => frame_coordinate_transcendental ⟨p, hp, h⟩

private lemma field_element_ne_zero : intermediate_field_data_1 ≠ 0 := by
  simpa using aeval_generator_ne_zero (X_ne_zero (R := ℚ))

private lemma field_parameter_ne_zero : intermediate_field_data_2 ≠ 0 := by
  intro h
  have h' := padic_depth_difference
  rw [h] at h'
  exact aeval_generator_ne_zero (X_pow_add_C_ne_zero (by norm_num : 0 < 5) (1 : ℚ))
    (by simp; linear_combination -h')

private lemma generator_sq_sub_five_ne_zero : intermediate_field_data_2 ^ 2 - 5 ≠ 0 := by
  intro h
  exact aeval_generator_ne_zero (X_pow_sub_C_ne_zero (by norm_num : 0 < 5) (4 : ℚ))
    (by simp; linear_combination h - padic_depth_difference)

private lemma hyperelliptic_derivation_relation : (2 * intermediate_field_data_2) • transform_generated_degree intermediate_field_data_2 = (5 * intermediate_field_data_1 ^ 4) • transform_generated_degree intermediate_field_data_1 := by
  have h := congrArg (KaehlerDifferential.D ℚ continuous_subfield_condition_1) padic_depth_difference
  simp only [Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero, add_zero] at h
  simpa [mul_smul, ← Nat.cast_smul_eq_nsmul continuous_subfield_condition_1] using h

private lemma transform_generator_eq : transform_generated_degree intermediate_field_data_2 = (5 * intermediate_field_data_1 ^ 4 / (2 * intermediate_field_data_2)) • transform_generated_degree intermediate_field_data_1 := by
  have h2 : (2 * intermediate_field_data_2) ≠ 0 := mul_ne_zero two_ne_zero field_parameter_ne_zero
  calc transform_generated_degree intermediate_field_data_2 = (2 * intermediate_field_data_2)⁻¹ • ((2 * intermediate_field_data_2) • transform_generated_degree intermediate_field_data_2) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    _ = _ := by rw [hyperelliptic_derivation_relation, smul_smul, div_eq_mul_inv,                             mul_comm]

private noncomputable def conjugate_field_at : continuous_subfield_condition_1 := intermediate_field_data_1 ^ 2 * intermediate_field_data_2⁻¹

private lemma conjugate_differential_formula : transform_generated_degree conjugate_field_at = (intermediate_field_data_1 * (4 - intermediate_field_data_1 ^ 5) / (2 * intermediate_field_data_2 ^ 3)) • transform_generated_degree intermediate_field_data_1 := by
  have h_loc_18247 : conjugate_field_at * intermediate_field_data_2 = intermediate_field_data_1 ^ 2 := by rw [conjugate_field_at, mul_assoc, inv_mul_cancel₀ field_parameter_ne_zero, mul_one]
  have h := congrArg (KaehlerDifferential.D ℚ continuous_subfield_condition_1) h_loc_18247
  rw [Derivation.leibniz, Derivation.leibniz_pow] at h
  calc transform_generated_degree conjugate_field_at = intermediate_field_data_2⁻¹ • (intermediate_field_data_2 • transform_generated_degree conjugate_field_at) := by rw [smul_smul, inv_mul_cancel₀ field_parameter_ne_zero, one_smul]
    _ = intermediate_field_data_2⁻¹ • ((2 * intermediate_field_data_1) • transform_generated_degree intermediate_field_data_1 - conjugate_field_at • transform_generated_degree intermediate_field_data_2) := by
        congr 1
        rw [eq_sub_iff_add_eq, add_comm, h]
        norm_num [mul_smul, ← Nat.cast_smul_eq_nsmul                    continuous_subfield_condition_1]
    _ = _ := by
        rw [transform_generator_eq, smul_smul, ← sub_smul, smul_smul]
        congr 1
        rw [conjugate_field_at]
        field_simp [field_parameter_ne_zero]
        linear_combination (4 * intermediate_field_data_1) * padic_depth_difference

private noncomputable def coordinate_pluriform : Fin 2 → PluriForm_1 ℚ continuous_subfield_condition_1 1 1 :=
  ![intermediate_field_data_2⁻¹ • point_pluriform intermediate_field_data_1, (intermediate_field_data_1 * intermediate_field_data_2⁻¹) • point_pluriform intermediate_field_data_1]

private lemma regular_of_smul_coordinate {S : Set continuous_subfield_condition_1} {ω : PluriForm_1 ℚ continuous_subfield_condition_1 1 1}
    (c z : continuous_subfield_condition_1) (hc : c ∈ S) (hz : z ∈ S) (h : ω = c • point_pluriform z) :
    IsRegularOn_1 ℚ 1 1 S ω :=
  ⟨1, fun _ => c, fun _ _ _ => z, fun _ => hc, fun _ _ _ => hz, by rw [h, Fin.sum_univ_one]; rfl⟩

private lemma regular_on_affine_chart (S : Subalgebra ℚ continuous_subfield_condition_1) (hx : intermediate_field_data_1 ∈ S) (wed_100 : intermediate_field_data_2⁻¹ ∈ S)
    (i : Fin 2) : IsRegularOn_1 ℚ 1 1 (S : Set continuous_subfield_condition_1) (coordinate_pluriform i) := by
  fin_cases i
  · exact regular_of_smul_coordinate _ _ wed_100 hx rfl
  · exact regular_of_smul_coordinate _ _ (S.mul_mem hx wed_100) hx rfl

private lemma regular_on_y_chart (S : Subalgebra ℚ continuous_subfield_condition_1) (hy : intermediate_field_data_2 ∈ S) (hu : intermediate_field_data_1⁻¹ ∈ S)
    (i : Fin 2) : IsRegularOn_1 ℚ 1 1 (S : Set continuous_subfield_condition_1) (coordinate_pluriform i) := by
  fin_cases i
  · refine regular_of_smul_coordinate ((2 / 5 : ℚ) • intermediate_field_data_1⁻¹ ^ 4) intermediate_field_data_2 (S.smul_mem (pow_mem hu 4) _) hy ?_
    apply scaled_coordinate_eq
    rw [transform_generator_eq, smul_smul]
    congr 1
    rw [Algebra.smul_def]
    simp only [map_div₀, map_ofNat]
    field_simp [field_element_ne_zero, field_parameter_ne_zero]
  · refine regular_of_smul_coordinate ((2 / 5 : ℚ) • intermediate_field_data_1⁻¹ ^ 3) intermediate_field_data_2 (S.smul_mem (pow_mem hu 3) _) hy ?_
    apply scaled_coordinate_eq
    rw [transform_generator_eq, smul_smul]
    congr 1
    rw [Algebra.smul_def]
    simp only [map_div₀, map_ofNat]
    field_simp [field_element_ne_zero, field_parameter_ne_zero]

private lemma coordinate_ratio_eq_sub_one_div_sq : (1 + -intermediate_field_data_2⁻¹ * intermediate_field_data_2⁻¹ : continuous_subfield_condition_1) = (intermediate_field_data_2 ^ 2 - 1) / intermediate_field_data_2 ^ 2 := by
  field_simp [field_parameter_ne_zero]
  ring

private lemma subfield_ratio_formula :
    (1 + ((-5 : ℚ) • intermediate_field_data_2⁻¹) * intermediate_field_data_2⁻¹ : continuous_subfield_condition_1) = (intermediate_field_data_2 ^ 2 - 5) / intermediate_field_data_2 ^ 2 := by
  rw [Algebra.smul_def]
  simp only [map_neg, map_ofNat]
  field_simp [field_parameter_ne_zero]
  ring

private lemma y_sq_sub_one_ne_zero : intermediate_field_data_2 ^ 2 - 1 ≠ 0 := by
  rw [padic_depth_difference, add_sub_cancel_right]
  exact pow_ne_zero _ field_element_ne_zero

private lemma regular_on_infinity_chart (S : Subalgebra ℚ continuous_subfield_condition_1) (ht : conjugate_field_at ∈ S)
    (ha : (1 + -intermediate_field_data_2⁻¹ * intermediate_field_data_2⁻¹)⁻¹ ∈ S) (hb : (1 + ((-5 : ℚ) • intermediate_field_data_2⁻¹) * intermediate_field_data_2⁻¹)⁻¹ ∈ S)
    (i : Fin 2) : IsRegularOn_1 ℚ 1 1 (S : Set continuous_subfield_condition_1) (coordinate_pluriform i) := by
  fin_cases i
  · refine regular_of_smul_coordinate
      ((-2 : ℚ) • (conjugate_field_at ^ 2 * (1 + -intermediate_field_data_2⁻¹ * intermediate_field_data_2⁻¹)⁻¹ * (1 + ((-5 : ℚ) • intermediate_field_data_2⁻¹) * intermediate_field_data_2⁻¹)⁻¹)) conjugate_field_at
      (S.smul_mem (S.mul_mem (S.mul_mem (pow_mem ht 2) ha) hb) _) ht ?_
    apply scaled_coordinate_eq
    rw [conjugate_differential_formula, smul_smul]
    congr 1
    rw [coordinate_ratio_eq_sub_one_div_sq, subfield_ratio_formula, inv_div, inv_div, Algebra.smul_def, conjugate_field_at]
    simp only [map_neg, map_ofNat]
    field_simp [field_element_ne_zero, field_parameter_ne_zero, y_sq_sub_one_ne_zero, generator_sq_sub_five_ne_zero]
    linear_combination (intermediate_field_data_2 ^ 2 + intermediate_field_data_1 ^ 5 - 5) * padic_depth_difference
  · refine regular_of_smul_coordinate ((-2 : ℚ) • (1 + ((-5 : ℚ) • intermediate_field_data_2⁻¹) * intermediate_field_data_2⁻¹)⁻¹) conjugate_field_at
      (S.smul_mem hb _) ht ?_
    apply scaled_coordinate_eq
    rw [conjugate_differential_formula, smul_smul]
    congr 1
    rw [subfield_ratio_formula, inv_div, Algebra.smul_def]
    simp only [map_neg, map_ofNat]
    field_simp [field_element_ne_zero, field_parameter_ne_zero, generator_sq_sub_five_ne_zero]
    linear_combination padic_depth_difference

private lemma coordinate_mem_subalgebra (S : Subalgebra ℚ continuous_subfield_condition_1)
    (hloc : ∀ a ∈ S, a⁻¹ ∈ S ∨ ∀ c ∈ S, (1 + c * a)⁻¹ ∈ S) (hx : intermediate_field_data_1 ∈ S) (hy : intermediate_field_data_2 ∈ S)
    (i : Fin 2) : IsRegularOn_1 ℚ 1 1 (S : Set continuous_subfield_condition_1) (coordinate_pluriform i) := by
  rcases hloc intermediate_field_data_2 hy with h | h
  · exact regular_on_affine_chart S hx h i
  · refine regular_on_y_chart S hy ?_ i
    have e : intermediate_field_data_1⁻¹ = -intermediate_field_data_1 ^ 4 * (1 + -intermediate_field_data_2 * intermediate_field_data_2)⁻¹ := by
      rw [show (1 + -intermediate_field_data_2 * intermediate_field_data_2) = -intermediate_field_data_1 ^ 5 by linear_combination -padic_depth_difference]
      field_simp [field_element_ne_zero]
    rw [e]
    exact S.mul_mem (S.neg_mem (pow_mem hx 4)) (h _ (S.neg_mem hy))

section LocalRing

variable {K : Type} [Field K] [Algebra ℚ K] (Y : ProjectiveImageCriterion ℚ K)

private def chart_prime_subalgebra (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)) :
    Subalgebra ℚ K where
  carrier := Y.localRing_1 b q
  mul_mem' := by
    rintro a₁ a₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := (Y.exists_chart_for_parameter_fiber b).mul_mem h₁ h₂
    convert this using 1
    push_cast
    ring
  add_mem' := by
    rintro a₁ a₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := (Y.exists_chart_for_parameter_fiber b).add_mem ((Y.exists_chart_for_parameter_fiber b).mul_mem s₂.2 h₁) ((Y.exists_chart_for_parameter_fiber b).mul_mem s₁.2 h₂)
    convert this using 1
    push_cast
    ring
  algebraMap_mem' := by
    intro r
    refine ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
    simpa using (Y.exists_chart_for_parameter_fiber b).algebraMap_mem r

private lemma chart_mem_local_ring {b : Fin (Y.M + 1)}
    {q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)} {z : K} (hz : z ∈ Y.exists_chart_for_parameter_fiber b) : z ∈ chart_prime_subalgebra Y b q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hz⟩

private lemma coordinate_ratio_mem_local_ring (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b))
    (i : Fin (Y.M + 1)) :
    Y.x i / Y.x b ∈ chart_prime_subalgebra Y b q :=
  chart_mem_local_ring Y (Algebra.subset_adjoin ⟨i, rfl⟩)

private lemma mem_local_ring_or_inverse_mem {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)} {a : K}
    (ha : a ∈ chart_prime_subalgebra Y b q) : a⁻¹ ∈ chart_prime_subalgebra Y b q ∨
      ∀ c ∈ chart_prime_subalgebra Y b q, (1 + c * a)⁻¹ ∈ chart_prime_subalgebra Y b q := by
  obtain ⟨s, hs, hsa⟩ := ha
  by_cases hα : (⟨_, hsa⟩ : Y.exists_chart_for_parameter_fiber b) ∈ q.asIdeal
  · right
    rintro c ⟨s', hs', aev_102⟩
    by_cases h0 : 1 + c * a = 0
    · rw [h0, inv_zero]
      exact zero_mem _
    refine ⟨s * s' + ⟨_, aev_102⟩ * ⟨_, hsa⟩, fun h => ?_, ?_⟩
    · have := q.asIdeal.sub_mem h (q.asIdeal.mul_mem_left ⟨_, aev_102⟩ hα)
      rw [add_sub_cancel_right] at this
      exact (q.isPrime.mem_or_mem this).elim hs hs'
    · show ((s : K) * s' + (s' * c) * (s * a)) * (1 + c * a)⁻¹ ∈ Y.exists_chart_for_parameter_fiber b
      rw [show ((s : K) * s' + (s' * c) * (s * a)) = s * s' * (1 + c * a) by ring, mul_assoc,
        mul_inv_cancel₀ h0, mul_one]
      exact (Y.exists_chart_for_parameter_fiber b).mul_mem s.2 s'.2
  · left
    by_cases h0 : a = 0
    · rw [h0, inv_zero]
      exact zero_mem _
    refine ⟨⟨_, hsa⟩, hα, ?_⟩
    show (s : K) * a * a⁻¹ ∈ Y.exists_chart_for_parameter_fiber b
    rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]
    exact s.2

end LocalRing

private lemma rat_func_image_mem_intermediate_field (E : IntermediateField ℚ continuous_subfield_condition_1) (hx : intermediate_field_data_1 ∈ E)
    (r : RatFunc ℚ) : algebraMap (RatFunc ℚ) continuous_subfield_condition_1 r ∈ E := by
  have exists_mvpolynomial_of_bivariate : ∀ p : ℚ[X],
      algebraMap (RatFunc ℚ) continuous_subfield_condition_1 (algebraMap ℚ[X] (RatFunc ℚ) p) ∈ E := by
    intro p
    rw [← IsScalarTower.algebraMap_apply]
    induction p using Polynomial.induction_on with
    | C a =>
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℚ ℚ[X] continuous_subfield_condition_1]
      exact E.algebraMap_mem a
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact E.add_mem h₁ h₂
    | monomial n a _ =>
      rw [map_mul, map_pow, ← generator_eq_map_indeterminate, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply ℚ ℚ[X] continuous_subfield_condition_1]
      exact E.mul_mem (E.algebraMap_mem a) (pow_mem hx _)
  rw [← RatFunc.num_div_denom r, map_div₀]
  exact E.div_mem (exists_mvpolynomial_of_bivariate _) (exists_mvpolynomial_of_bivariate _)

private lemma adjoin_generators_eq_top :
    IntermediateField.adjoin ℚ (Set.range ![(1 : continuous_subfield_condition_1), intermediate_field_data_1, intermediate_field_data_1 ^ 2, intermediate_field_data_2]) = ⊤ := by
  set E := IntermediateField.adjoin ℚ (Set.range ![(1 : continuous_subfield_condition_1), intermediate_field_data_1, intermediate_field_data_1 ^ 2, intermediate_field_data_2])
  have hx : intermediate_field_data_1 ∈ E := IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hy : intermediate_field_data_2 ∈ E := IntermediateField.subset_adjoin _ _ ⟨3, rfl⟩
  suffices h : ∀ z, z ∈ E from eq_top_iff.mpr fun z _ => h z
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a =>
      rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
      exact rat_func_image_mem_intermediate_field E hx a
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact E.add_mem h₁ h₂
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, AdjoinRoot.mk_X]
      exact E.mul_mem h hy

private noncomputable def rational_projective_image_criterion : ProjectiveImageCriterion ℚ continuous_subfield_condition_1 where
  M := 3
  x := ![1, intermediate_field_data_1, intermediate_field_data_1 ^ 2, intermediate_field_data_2]
  x_zero := rfl
  x_ne := by
    intro b
    fin_cases b <;> simp [field_element_ne_zero, field_parameter_ne_zero]
  integral_comparison_eq := adjoin_generators_eq_top

private lemma regular_on_chart_local_ring (i : Fin 2) (b : Fin (rational_projective_image_criterion.M + 1))
    (q : PrimeSpectrum (rational_projective_image_criterion.exists_chart_for_parameter_fiber b)) :
    IsRegularOn_1 ℚ 1 1 (rational_projective_image_criterion.localRing_1 b q) (coordinate_pluriform i) := by
  have hloc : ∀ a ∈ chart_prime_subalgebra rational_projective_image_criterion b q, a⁻¹ ∈ chart_prime_subalgebra rational_projective_image_criterion b q ∨
      ∀ c ∈ chart_prime_subalgebra rational_projective_image_criterion b q, (1 + c * a)⁻¹ ∈ chart_prime_subalgebra rational_projective_image_criterion b q :=
    fun a ha => mem_local_ring_or_inverse_mem rational_projective_image_criterion ha
  have hg := coordinate_ratio_mem_local_ring rational_projective_image_criterion b q
  show IsRegularOn_1 ℚ 1 1 (chart_prime_subalgebra rational_projective_image_criterion b q : Set continuous_subfield_condition_1) _
  set S := chart_prime_subalgebra rational_projective_image_criterion b q
  fin_cases b
  · have h1 : intermediate_field_data_1 / 1 ∈ S := hg 1
    have h3 : intermediate_field_data_2 / 1 ∈ S := hg 3
    rw [div_one] at h1 h3
    exact coordinate_mem_subalgebra S hloc h1 h3 i
  · have h2 : intermediate_field_data_1 ^ 2 / intermediate_field_data_1 ∈ S := hg 2
    have h3 : intermediate_field_data_2 / intermediate_field_data_1 ∈ S := hg 3
    have hx : intermediate_field_data_1 ∈ S := by rwa [pow_two, mul_div_cancel_right₀ _ field_element_ne_zero] at h2
    have hy : intermediate_field_data_2 ∈ S := by
      have := S.mul_mem h3 hx
      rwa [div_mul_cancel₀ _ field_element_ne_zero] at this
    exact coordinate_mem_subalgebra S hloc hx hy i
  · have h0 : 1 / intermediate_field_data_1 ^ 2 ∈ S := hg 0
    have h3 : intermediate_field_data_2 / intermediate_field_data_1 ^ 2 ∈ S := hg 3
    have hx : intermediate_field_data_1 ∈ S := by
      have := S.sub_mem (pow_mem h3 2) (pow_mem h0 2)
      convert this using 1
      field_simp [field_element_ne_zero]
      linear_combination -padic_depth_difference
    have hy : intermediate_field_data_2 ∈ S := by
      have := S.mul_mem h3 (pow_mem hx 2)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 field_element_ne_zero)] at this
    exact coordinate_mem_subalgebra S hloc hx hy i
  · have h0 : 1 / intermediate_field_data_2 ∈ S := hg 0
    have h1 : intermediate_field_data_1 / intermediate_field_data_2 ∈ S := hg 1
    have h2 : intermediate_field_data_1 ^ 2 / intermediate_field_data_2 ∈ S := hg 2
    rw [one_div] at h0
    rcases hloc _ h0 with h | h
    · rw [inv_inv] at h
      have hx : intermediate_field_data_1 ∈ S := by
        have := S.mul_mem h1 h
        rwa [div_mul_cancel₀ _ field_parameter_ne_zero] at this
      exact coordinate_mem_subalgebra S hloc hx h i
    · refine regular_on_infinity_chart S (by rwa [conjugate_field_at, ← div_eq_mul_inv]) (h _ (S.neg_mem h0))
        (h _ (S.smul_mem h0 _)) i

public theorem field_polynomial_criterion : bombieri_lang_density_condition := by
  refine ⟨continuous_subfield_condition_1, inferInstance, inferInstance, rational_projective_image_criterion,
    ⟨fun _ => intermediate_field_data_1, generator_transcendence_basis⟩, 1, coordinate_pluriform, ⟨?_, fun _ => intermediate_field_data_1,
      generator_transcendence_basis.1, ?_⟩, fun i b q => regular_on_chart_local_ring i b q⟩
  · intro h
    have h' := congrArg pluriform_evaluation h
    rw [map_zero] at h'
    change pluriform_evaluation (intermediate_field_data_2⁻¹ • point_pluriform intermediate_field_data_1) = 0 at h'
    rw [LinearMap.map_smul, differential_map_eq_rat_func_derivation, coordinate_differential_maps_to_one, smul_eq_mul, mul_one] at h'
    exact inv_ne_zero field_parameter_ne_zero h'
  · intro i
    fin_cases i
    show (intermediate_field_data_1 * intermediate_field_data_2⁻¹) • point_pluriform intermediate_field_data_1 = intermediate_field_data_1 • intermediate_field_data_2⁻¹ • point_pluriform intermediate_field_data_1
    rw [smul_smul]

end w_arith.V.SchemeSetting_1
