import P.SeparatingFormFamily_M56965
import P.IntegralConditionOfDvd_M96529
import P.MemPeriodLatticeIff_M06372

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : SeparatingFormFamily g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem SeparatingFormFamily.TranslationInvariantForms.weight_eq_mul_theta_coefficient [Fintype ι] (h : X.TranslationInvariantForms ψ) {t : V (Fin g)}
    (ht : derivation_coordinate_condition X.map.ker ((16 : ℝ) • t)) : ∃ c : ι → ℂ, ∀ y, trdeg_of_independent_coordinate_polynomials 1 t (EvenAutomorphicFunctionConditions X.Ω) y = c ⬝ᵥ fun i => ψ i y := by
  have k₀ : 16 * k ≠ 0 := mul_ne_zero (by decide) X.ne_zero
  obtain ⟨l, hl⟩ := exists_lattice_preimage_of_integral_pairings (x := ((16 * k : ℕ) : ℝ) • t) fun l => by
    obtain ⟨n, hn⟩ := ht _ (X.exponent l)
    rw [← Nat.cast_smul_eq_nsmul ℝ, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_right_2] at hn
    exact ⟨-n, by rw [AdjointGeneratingTriple.sym_smul_right_2, AdjointGeneratingTriple.sym_skew]; push_cast; linarith⟩
  obtain ⟨b, l', e⟩ := (level_zero_iff_exists_torsion.2 ⟨l, (eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 k₀)).2 hl⟩).projective_sequence_ultrafilter_bound k₀
  obtain rfl : t = field_range_le_of_ratios_generate b + exists_kernel_vector_or_bounded_multiplier l' := by simpa [torsion_card_le_degree_pow, sub_eq_iff_eq_add'] using e
  have hb : derivation_coordinate_condition X.map.ker ((16 : ℝ) • field_range_le_of_ratios_generate b) := fun y hy => by
    obtain ⟨n, hn⟩ := ht y hy
    obtain ⟨m, rfl⟩ := X.integral y hy
    rw [AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_add_left_2, AdjointGeneratingTriple.sym_lattice_embedding] at hn
    generalize l'.1 ⬝ᵥ m.2 - l'.2 ⬝ᵥ m.1 = z at hn
    exact ⟨n - 16 * z, by rw [AdjointGeneratingTriple.sym_smul_left]; push_cast; linarith⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h.integral_solution_of_inverse_matrices b)
  have e' := period_uniformization_comp 1 (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier l') (EvenAutomorphicFunctionConditions X.Ω)
  rw [X.exi_130.lattice_action_eq_sign_smul, AdjointGeneratingTriple.valuation_polynomial_smul, ← inv_smul_eq_iff₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _), smul_smul] at e'
  rw [SeparatingFormFamily.base_estimate_of_norm_transform, ite_eq_left hb] at hc
  exact ⟨(_ : ℂ) • c, fun y => by rw [← e', ← hc, smul_dotProduct, Pi.smul_apply, Finset.sum_apply]; rfl⟩

theorem SeparatingFormFamily.TranslationInvariantForms.exists_integral_projective_family [Fintype ι] (h : X.TranslationInvariantForms ψ) : ∃ f Λ, X.IntegralProjectiveFamily ψ f Λ := by
  obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  choose φ hφ val using fun i => (h.isTheta i).1
  have e (a : V (Fin g)) : (16 : ℝ) • a = 16 • a := by rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
  let f (z : Fin g → ℂ) (i : ι) := φ i (16 • z)
  let E (a : V (Fin g)) := ex ((1 : ℝ) * (complex_of_rooted_direction_system (16 • a).1 ⬝ᵥ eve_101 X.Ω (16 • a)))
  have value (a) : (fun i => ψ i (16 • a)) = E a • f (P a) := funext fun i =>
    (val i _).trans (congrArg (E a * φ i ·) (by rw [← hP, map_nsmul]))
  have value' (a) : f (P a) = (E a)⁻¹ • fun i => ψ i (16 • a) := by rw [value, inv_smul_smul₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _)]
  have diff : Differentiable ℂ f := differentiable_pi.2 fun i => (hφ i).comp (differentiable_id.const_smul 16)
  choose L hL using fun b : FiniteRelationWitnesses (Fin g) 2 => h.weight_eq_mul_theta_coefficient (derivation_coordinate_scaled_bound (Λ := X.map.ker) X.integral b)
  have two (z) : weierstrass_root_parameters 2 X.Ω ((8 : ℂ) • z) = (of L).mulVecLin.toContinuousLinearMap (f z) := by
    obtain ⟨a, rfl⟩ := P.surjective z
    have h₁ := X.exi_130.four_tuple_congr 2 ((8 : ℝ) • a)
    have h₂ : ex ((2 : ℕ) ^ 2 * (complex_of_rooted_direction_system ((8 : ℝ) • a).1 ⬝ᵥ eve_101 X.Ω ((8 : ℝ) • a))) = E a := by
      simp only [E, ← e, Prod.smul_fst, valuation_estimate_smul, scale_estimate_real_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      congr 1
      push_cast
      ring
    rw [h₂, scale_estimate_real_smul, ← inv_smul_eq_iff₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _), Complex.ofReal_ofNat] at h₁
    rw [value', ContinuousLinearMap.map_smul, hP, ← h₁]
    refine congrArg _ (funext fun b => ?_)
    rw [ComplexArithmetic.K.exi_110, hL, smul_smul, ← e]
    norm_num [mulVec, dotProduct]
  have mem (a) : P a ∈ X.map.ker.map (P : _ →+ _) ↔ X.map a = 0 := AddSubgroup.mem_map_iff_mem P.injective
  refine ⟨f, X.map.ker.map (P : _ →+ _), ⟨diff, fun z o => ?_, fun z t c o => ?_, fun z w => ?_,
    P '' Metric.closedBall 0 k, (isCompact_closedBall _ _).image P.continuous, fun z => ?_⟩, hP ▸ mem,
    fun a => ⟨_, inv_ne_zero (AdjointGeneratingTriple.ex_pow_succ_ne_zero _), hP ▸ value' a⟩⟩
  · exact (torus_embedding_of_approximation X.exi_130).ne_zero _ ((two z).trans (by rw [o, map_zero]))
  · have h₁ := (((torus_embedding_of_approximation X.exi_130).differentiable _).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul (8 : ℂ))).unique
        (((of L).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp z (diff z).hasFDerivAt).congr_of_eventuallyEq
          (.of_forall two))
    have h₂ := DFunLike.congr_fun h₁ t
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, o, map_smul, ← two] at h₂
    simpa using (torus_embedding_of_approximation X.exi_130).projective_derivative_injective _ _ _ h₂
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [← map_sub, mem]
    refine ⟨fun ⟨c, hc⟩ => automorphic_value_proportionality (Λ := X.map.ker) (c := E a * c * (E a')⁻¹) X.exi_130 X.integral
      fun t ht => ?_, fun o => ⟨(E a)⁻¹ * (ex ((1 : ℝ) * sym (16 • (a - a')) (16 • a')))⁻¹ * E a', ?_⟩⟩
    · obtain ⟨u, hu⟩ := h.weight_eq_mul_theta_coefficient ht
      rw [hu, hu, e, e, value, hc, value', smul_smul, smul_smul, dotProduct_smul, smul_eq_mul]
    · rw [mul_smul, ← value, mul_smul, value']
      refine congrArg _ ((eq_inv_smul_iff₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _)).2 (funext fun i => ?_))
      rw [← congrFun ((h.isTheta i).2 _ o) (16 • a'), trdeg_of_independent_coordinate_polynomials, ← smul_add, add_sub_cancel]
      rfl
  · obtain ⟨a, rfl⟩ := P.surjective z
    have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero X.ne_zero)
    refine ⟨P (a - k • exists_kernel_vector_or_bounded_multiplier (fun i => ⌊a.1 i / k⌋, fun i => ⌊a.2 i / k⌋)), ⟨_, ?_, rfl⟩, ?_⟩
    · have hx (x : ℝ) : ‖x - k * ⌊x / k⌋‖ ≤ k := by
        rw [mul_comm, Real.norm_of_nonneg (Int.sub_floor_div_mul_nonneg x k₀)]
        exact (Int.sub_floor_div_mul_lt x k₀).le
      exact mem_closedBall_zero_iff.2 (max_le ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by simpa [exists_kernel_vector_or_bounded_multiplier] using hx _)
        ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by simpa [exists_kernel_vector_or_bounded_multiplier] using hx _))
    · rw [← map_sub, sub_sub_cancel, mem, X.exponent]

end NumberFieldEmbeddings_1
