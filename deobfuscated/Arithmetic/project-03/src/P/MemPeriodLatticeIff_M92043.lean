import P.CompatibleSelfAdjointProjection_M42869
import P.MemPeriodLatticeIff_M06372

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)} {Λ : AddSubgroup (V (Fin g))}

private theorem mem_period_lattice_iff {z : Fin g → ℂ} : z ∈ period_subgroup_locus Ω ↔ ∃ l, eve_101 Ω (exists_kernel_vector_or_bounded_multiplier l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      eve_101 Ω (exists_kernel_vector_or_bounded_multiplier (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [eve_101, exists_kernel_vector_or_bounded_multiplier, complex_of_rooted_direction_system, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, wed_100⟩ => ⟨_, (e v).symm.trans wed_100⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem differentiable_weierstrass_parameters (h : Adj_101 Ω) (N : ℕ) : Differentiable ℂ (weierstrass_root_parameters N Ω) :=
  differentiableOn_univ.1 (differentiable_period_family (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) N).differentiableOn

private theorem exponential_mul_pow (t x y : ℂ) (m : ℕ) : ex t * x * (ex t * y) ^ m = ex ((m + 1) * t) * (x * y ^ m) := by
  rw [mul_pow, add_mul, AdjointGeneratingTriple.determinant_product_equations_add, one_mul, ex, ex, ← Complex.exp_nat_mul, mul_left_comm (m : ℂ)]
  ring

private theorem root_parameter_pow_expansion (h : Adj_101 Ω) (hN : Even N) (N₀ : N ≠ 0) : ∃ m : ℕ, ∀ b b', ∃ u : FiniteRelationWitnesses (Fin g) N → ℂ,
    ∀ z, weierstrass_root_parameters 2 Ω z b * weierstrass_root_parameters 2 Ω z b' ^ m = ∑ i, u i * weierstrass_root_parameters N Ω z i := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m : ℂ) + 1) * 2 ^ 2 = N ^ 2 := by
    obtain ⟨k, rfl⟩ := hN
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (show k ≠ 0 by omega))
    refine ⟨m, ?_⟩
    rw [← Nat.cast_succ, ← hm]
    push_cast
    ring
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have N₂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have e (a b b') : exi_110 2 Ω a b * exi_110 2 Ω a b' ^ m =
      ex (N ^ 2 * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)) * (weierstrass_root_parameters 2 Ω (eve_101 Ω a) b * weierstrass_root_parameters 2 Ω (eve_101 Ω a) b' ^ m) := by
    simp only [h.four_tuple_congr, Pi.smul_apply, smul_eq_mul, exponential_mul_pow]
    rw [← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm]
  refine ⟨m, fun b b' => ?_⟩
  have d (b) : Differentiable ℂ fun z => weierstrass_root_parameters 2 Ω ((N : ℂ)⁻¹ • z) b :=
    differentiable_pi.1 ((differentiable_weierstrass_parameters h 2).comp (by fun_prop)) b
  obtain ⟨u, hu⟩ := h.is_unit_of_specialized_block_matrix (F := fun x => exi_110 2 Ω ((N : ℝ)⁻¹ • x) b * exi_110 2 Ω ((N : ℝ)⁻¹ • x) b' ^ m) hN N₀
    ⟨_, (d b).mul ((d b').pow m), fun a => by
      simp only [e, scale_estimate_real_smul, Prod.smul_fst, valuation_estimate_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        Pi.mul_apply, Pi.pow_apply]
      push_cast
      congr 2
      field_simp⟩ fun l => funext fun a => by
      simp only [trdeg_of_independent_coordinate_polynomials, smul_add, inv_smul_smul₀ N₁, h.even_theta_lattice_translate even_two, Pi.smul_apply, smul_eq_mul, exponential_mul_pow]
      rw [← mul_assoc, ← AdjointGeneratingTriple.determinant_product_equations_add, ← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_left,
        AdjointGeneratingTriple.sym_skew]
      convert one_mul _
      convert AdjointGeneratingTriple.ex_zero_2
      push_cast
      field_simp
      ring
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  refine ⟨u, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k := congrFun hu ((N : ℝ) • a)
  simp only [inv_smul_smul₀ N₁, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at k
  refine mul_left_cancel₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _) (hP ▸ k.trans ?_)
  rw [Finset.mul_sum, hP]
  exact Finset.sum_congr rfl fun i _ => (congrArg _ (congrFun (h.four_tuple_congr N a) i)).trans (mul_left_comm _ _ _)

theorem exists_projective_torus_embedding (h : Adj_101 Ω) (hN : Even N) (N₀ : N ≠ 0) : Pro_100 (weierstrass_root_parameters N Ω) (period_subgroup_locus Ω) := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  have e : ∀ a, weierstrass_root_parameters N Ω (P a) = ex (-((N : ℂ) ^ 2 * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a))) • exi_110 N Ω a := fun a => by
    rw [h.four_tuple_congr, smul_smul, ← AdjointGeneratingTriple.determinant_product_equations_add, neg_add_cancel, AdjointGeneratingTriple.ex_zero_2, one_smul, hP]
  have ne : ∀ z, weierstrass_root_parameters N Ω z ≠ 0 := fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (AdjointGeneratingTriple.ex_pow_succ_ne_zero _) (h.reduction_ne_zero_of_even hN N₀ a)
  obtain ⟨m, hm⟩ := root_parameter_pow_expansion h hN N₀
  refine ⟨differentiable_weierstrass_parameters h N, ne, fun z t κ k => ?_, fun z w => ⟨fun ⟨κ, k⟩ => ?_, fun k => ?_⟩,
    (torus_embedding_of_approximation h).compact⟩
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((torus_embedding_of_approximation h).ne_zero z)
    have b₁ : weierstrass_root_parameters 2 Ω z b' ^ m ≠ 0 := pow_ne_zero _ b₀
    refine h.translation_eq_zero_of_root_scaling (z := z) (c := κ - m * weierstrass_root_parameters 2 Ω z b' ^ (m - 1) * fderiv ℂ (weierstrass_root_parameters 2 Ω) z t b' / weierstrass_root_parameters 2 Ω z b' ^ m)
      (funext fun b => ?_)
    obtain ⟨u, hu⟩ := hm b b'
    have d₁ := hasDerivAt_pi.1 (has_deriv_at_translated_line_1 (differentiable_weierstrass_parameters h 2) z 0 t)
    have d₂ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.1 (has_deriv_at_translated_line_1 (differentiable_weierstrass_parameters h N) z 0 t) i).const_mul (u i)
    simp only [← hu] at d₂
    have d₃ := d₂.unique ((d₁ b).fun_mul ((d₁ b').fun_pow m))
    simp only [add_zero, zero_smul, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ, ← Finset.mul_sum, ← hu] at d₃
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -d₃
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((torus_embedding_of_approximation h).ne_zero w)
    have key (b) : weierstrass_root_parameters 2 Ω z b * weierstrass_root_parameters 2 Ω z b' ^ m = κ * (weierstrass_root_parameters 2 Ω w b * weierstrass_root_parameters 2 Ω w b' ^ m) := by
      obtain ⟨u, hu⟩ := hm b b'
      simp only [hu, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ, Finset.mul_sum]
    have b₁ : weierstrass_root_parameters 2 Ω z b' ^ m ≠ 0 := right_ne_zero_of_mul (key b' ▸ mul_ne_zero
      (fun o => ne z (by rw [k, o, zero_smul])) (mul_ne_zero b₀ (pow_ne_zero _ b₀)))
    refine ((torus_embedding_of_approximation h).fibre z w).1 ⟨κ * weierstrass_root_parameters 2 Ω w b' ^ m / weierstrass_root_parameters 2 Ω z b' ^ m, funext fun b => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff b₁, key]
    ring
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨l, hl⟩ := mem_period_lattice_iff.1 k
    rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
    rw [e, e, ← hl, h.even_theta_lattice_translate hN, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _)]⟩

theorem PeriodMapCompatibility.exists_lattice_embedding_with_scale (h_mem_2487 : Adj_101 Ω) (h : PeriodMapCompatibility Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, ∃ l', T (δ • exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier l') : ∃ f L, Pro_100 f L ∧
      (∀ a, eve_101 Ω' a ∈ L ↔ ∃ l, T a = (N : ℝ) • exists_kernel_vector_or_bounded_multiplier l) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ f (eve_101 Ω' a) = κ • exi_109 N Ω (T a) := by
  obtain ⟨P, hP⟩ := h_mem_2487.exists_continuous_linear_equiv_uniformization
  obtain ⟨Q, hQ⟩ := h.exi_130.exists_continuous_linear_equiv_uniformization
  obtain ⟨A, hA⟩ := h.linear
  have E := exists_projective_torus_embedding h_mem_2487 hN N₀
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := (N : ℂ)⁻¹ • A.mulVecLin.toContinuousLinearMap
  have hB (a) : B (eve_101 Ω' a) = eve_101 Ω ((N : ℝ)⁻¹ • T a) := by
    rw [scale_estimate_real_smul, hA]
    simp [B]
  have mem (a) : B (eve_101 Ω' a) ∈ period_subgroup_locus Ω ↔ ∃ l, T a = (N : ℝ) • exists_kernel_vector_or_bounded_multiplier l := by
    rw [hB, mem_period_lattice_iff, ← hP]
    exact exists_congr fun l => by rw [P.injective.eq_iff, eq_inv_smul_iff₀ N₁, eq_comm]
  refine ⟨weierstrass_root_parameters N Ω ∘ B, (period_subgroup_locus Ω).comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ k => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (N * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩, mem,
    fun a => ⟨(ex ((N : ℂ) ^ 2 * (complex_of_rooted_direction_system ((N : ℝ)⁻¹ • T a).1 ⬝ᵥ eve_101 Ω ((N : ℝ)⁻¹ • T a))))⁻¹,
      inv_ne_zero (AdjointGeneratingTriple.ex_pow_succ_ne_zero _), ?_⟩⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at k
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.projective_derivative_injective _ _ _ k
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, smul_eq_zero_iff_right (inv_ne_zero N₁)] at e
    have e' := h.form a (-a.2, a.1)
    rw [e] at e'
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add, sub_zero] at e'
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Q.map_eq_zero_iff.2 (Prod.ext (dotProduct_self_eq_zero.1 (by linarith))
      (dotProduct_self_eq_zero.1 (by linarith)))
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < N * δ := by positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((N : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((N : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin c → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · obtain ⟨l, hl⟩ := exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋)
      rw [← map_sub, hQ]
      refine (mem _).2 ⟨l, ?_⟩
      rw [← hl, ← map_smul, ← smul_sub, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ]
      refine congrArg (fun y => T ((N : ℝ) • δ • y)) ?_
      ext i <;> simp [exists_kernel_vector_or_bounded_multiplier]
  · rw [Function.comp_apply, hB, eq_inv_smul_iff₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _), ← h_mem_2487.four_tuple_congr]
    funext b
    rw [generic_point_eq_orbit_eval h_mem_2487, ComplexArithmetic.K.exi_110, smul_inv_smul₀ N₁]

end NumberFieldEmbeddings_1
