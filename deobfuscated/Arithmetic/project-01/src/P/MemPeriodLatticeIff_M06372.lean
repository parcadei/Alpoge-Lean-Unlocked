import P.ProjectiveTorusEmbedding_M12102
import P.EvalSmulOfHomogeneousTernary_M82021
import P.ExIntMul_M55249
import P.ArithmeticHeightConditionHolds_M90061

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem mem_period_lattice_iff {z : Fin g → ℂ} : z ∈ period_subgroup_locus Ω ↔ ∃ l, eve_101 Ω (exists_kernel_vector_or_bounded_multiplier l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      eve_101 Ω (exists_kernel_vector_or_bounded_multiplier (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [eve_101, exists_kernel_vector_or_bounded_multiplier, complex_of_rooted_direction_system, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, wed_100⟩ => ⟨_, (e v).symm.trans wed_100⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem differentiable_weierstrass_parameters (h : Adj_101 Ω) : Differentiable ℂ (weierstrass_root_parameters 2 Ω) :=
  differentiableOn_univ.1 (differentiable_period_family (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn

theorem torus_embedding_of_approximation (h : Adj_101 Ω) : Pro_100 (weierstrass_root_parameters 2 Ω) (period_subgroup_locus Ω) := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  have e : ∀ a, weierstrass_root_parameters 2 Ω (P a) = ex (-((2 : ℕ) ^ 2 * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a))) • exi_110 2 Ω a := fun a => by
    rw [h.four_tuple_congr, smul_smul, ← ex_add, neg_add_cancel, ex_zero_3, one_smul, hP]
  refine ⟨differentiable_weierstrass_parameters h, fun z => ?_, fun _ _ _ => h.translation_eq_zero_of_root_scaling, fun z w => ?_,
    P '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image P.continuous, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (ex_ne_zero_2 _) (h.reduction_ne_zero_of_even even_two two_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [mem_period_lattice_iff, e, e]
    constructor
    · rintro ⟨c, hc⟩
      rw [← eq_inv_smul_iff₀ (ex_ne_zero_2 _), smul_smul, smul_smul] at hc
      obtain ⟨l, rfl⟩ := h.has_lattice_difference_of_proportional hc
      exact ⟨l, by rw [map_add, add_sub_cancel_left, hP]⟩
    · rintro ⟨l, hl⟩
      rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
      rw [← hl, h.even_theta_lattice_translate even_two, smul_smul]
      exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (ex_ne_zero_2 _)]⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    refine ⟨P (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ⟨_, ?_, rfl⟩,
      mem_period_lattice_iff.2 ⟨(fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      exact mem_closedBall_zero_iff.2 (max_le (hx _) (hx _))
    · rw [← hP, ← map_sub]
      congr 1
      ext i <;> simp [exists_kernel_vector_or_bounded_multiplier]

theorem weierstrass_root_parameters_double (h : Adj_101 Ω) (a : V (Fin g)) :
    ∃ c : ℂ, c ≠ 0 ∧ exi_109 2 Ω ((2 : ℝ) • a) = c • weierstrass_root_parameters 2 Ω (eve_101 Ω a) := by
  refine ⟨_, ex_ne_zero_2 _, Eq.trans (funext fun b => ?_) (h.four_tuple_congr 2 a)⟩
  rw [generic_point_eq_orbit_eval h, ComplexArithmetic.K.exi_110, Nat.cast_ofNat]

private theorem exists_kernel_of_minors_zero {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {A : Matrix α β ℂ}
    (h : ∀ I : β → α, (A.submatrix I id).det = 0) : ∃ v ≠ 0, A *ᵥ v = 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v wed_100 => by_contra fun v0 => hn v v0 wed_100)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (h I)

private theorem weierstrass_derivative_formula (h : Adj_101 Ω) (a : V (Fin g)) (b : FiniteRelationWitnesses (Fin g) 2) (i : Fin g) :
    2 * Real.pi * Complex.I * valuation_comparison_of_linear_forms 2 Ω a b (some i) = ex (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a) *
      (2 * Real.pi * Complex.I * a.1 i * weierstrass_root_parameters 2 Ω ((2 : ℂ)⁻¹ • eve_101 Ω a) b +
        fderiv ℂ (weierstrass_root_parameters 2 Ω) ((2 : ℂ)⁻¹ • eve_101 Ω a) (Pi.single i 2⁻¹) b) := by
  have d₁ := (adjoint_orbit_dot_product_identity h (a + field_range_le_of_ratios_generate b) i).const_mul (ex (sym (field_range_le_of_ratios_generate b) a))
  have d₂ := (AnalyticDifferentials.has_deriv_at_phase_comp ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * (a.1 i : ℂ))).const_add
    (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)))).fun_mul
      (hasDerivAt_pi.1 (has_deriv_at_translated_line_1 (differentiable_weierstrass_parameters h) ((2 : ℂ)⁻¹ • eve_101 Ω a) 0 (Pi.single i 2⁻¹)) b)
  have e := HasDerivAt.unique (d₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)) d₂
  · simp only [id, mul_zero, add_zero, zero_smul, mul_one] at e
    simp only [valuation_comparison_of_linear_forms, of_apply]
    linear_combination e
  · have e₁ : ((2 : ℕ) : ℂ) • ((2 : ℂ)⁻¹ • eve_101 Ω a + s • (Pi.single i 2⁻¹ : Fin g → ℂ) + 0) =
        eve_101 Ω a + Pi.single i s := by
      funext j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have e₂ := pairing_eq_dot_product_add h.1 a (field_range_le_of_ratios_generate b)
    simp only [weierstrass_root_parameters, exists_aeval_compatible_specialization, id, mul_smul, e₁, ← tsum_mul_left, ← ex_add]
    refine tsum_congr fun l => congrArg ex ?_
    rw [period_quadratic_expansion h.1 (a + field_range_le_of_ratios_generate b) fun i => l i, sym_swap a (field_range_le_of_ratios_generate b)]
    simp only [scale_estimate_add, Prod.fst_add, transcendence_estimate_add, two_smul, dotProduct_add, add_dotProduct, dotProduct_single,
      Pi.add_apply, e₂, complex_of_rooted_direction_system]
    push_cast
    ring

theorem matrix_condition_at_two (g : ℕ) : level_dimension_condition g 2 := by
  intro Ω h a h0
  obtain ⟨v, v0, wed_100⟩ := exists_kernel_of_minors_zero (A := valuation_comparison_of_linear_forms 2 Ω a) (congrFun h0)
  set z : Fin g → ℂ := (2 : ℂ)⁻¹ • eve_101 Ω a with hz
  set E : ℂ := ex (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a) with hE
  have inverse_matrix_relations : E ≠ 0 := ex_ne_zero_2 _
  have hn : ∀ b, valuation_comparison_of_linear_forms 2 Ω a b none = E * weierstrass_root_parameters 2 Ω z b := fun b => by
    have e := congrFun (h.four_tuple_congr 2 ((2 : ℝ)⁻¹ • a)) b
    rw [ComplexArithmetic.K.exi_110, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero, ← generic_point_eq_orbit_eval h, scale_estimate_real_smul, Prod.smul_fst,
      valuation_estimate_smul] at e
    rw [hz, hE]
    refine e.trans ?_
    push_cast
    rw [Pi.smul_apply, smul_eq_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 2
    ring
  have hb : ∀ b, v none * (E * weierstrass_root_parameters 2 Ω z b) + ∑ i, valuation_comparison_of_linear_forms 2 Ω a b (some i) * v (some i) = 0 := fun b => by
    have e := congrFun wed_100 b
    rwa [mulVec, dotProduct, Fintype.sum_option, hn, mul_comm] at e
  have ht : (fun i => v (some i) * 2⁻¹) = ∑ i, v (some i) • (Pi.single i 2⁻¹ : Fin g → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : (fun i => v (some i) * 2⁻¹) = 0 := by
    refine h.translation_eq_zero_of_root_scaling (z := z) (c := -(2 * Real.pi * Complex.I * (v none + ∑ i, v (some i) * a.1 i))) ?_
    funext b
    refine mul_left_cancel₀ inverse_matrix_relations ?_
    have e : E * ∑ i, v (some i) * fderiv ℂ (weierstrass_root_parameters 2 Ω) z (Pi.single i 2⁻¹) b =
        2 * Real.pi * Complex.I * ∑ i, valuation_comparison_of_linear_forms 2 Ω a b (some i) * v (some i) -
          2 * Real.pi * Complex.I * (E * weierstrass_root_parameters 2 Ω z b) * ∑ i, v (some i) * a.1 i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination -v (some i) * weierstrass_derivative_formula h a b i
    rw [ht, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e + 2 * Real.pi * Complex.I * hb b
  have h2 : ∀ i, v (some i) = 0 := fun i => by simpa using congrFun h1 i
  obtain ⟨b, exi_122⟩ := Function.ne_iff.1 ((torus_embedding_of_approximation h).ne_zero z)
  refine v0 (funext fun j => ?_)
  obtain _ | i := j
  · simpa [h2, inverse_matrix_relations, show weierstrass_root_parameters 2 Ω z b ≠ 0 from exi_122] using hb b
  · exact h2 i

end NumberFieldEmbeddings_1
