module
public import P.LatticePolynomialCombination_M24037

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.IntegralIntermediateField_2
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι]

theorem differential_basis_condition.minimal_basis_of_degree_sum_le {t : K} {ω ω' : ι → K} (stable_subspace_of_commuting_span : differential_basis_condition k t ω)
    (h_loc_10146 : IntegralThetaFamily k t ω')
    (hle : ∑ l, relative_function_degree k t (ω' l) ≤ ∑ l, relative_function_degree k t (ω l)) : differential_basis_condition k t ω' :=
  ⟨h_loc_10146, fun h_loc_8995 h'' => hle.trans (stable_subspace_of_commuting_span.2 h_loc_8995 h'')⟩

theorem constant_of_relative_degree_zero
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t w : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hw : IsIntegral (Algebra.adjoin k {t}) w) (h0 : relative_function_degree k t w = 0) :
    ∃ a : k, algebraMap k K a = w := by
  have hB := is_integral_mul_inv_pow_relative_degree (derivation_ne_zero_of_transcendental_1 ht) hw
  rw [h0, pow_zero, mul_one] at hB
  exact hK w (algebraic_of_integral_both_charts ht hw hB)

theorem exists_modified_integral_basis
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (stable_subspace_of_commuting_span : differential_basis_condition k t ω)
    (i0 : ι) : ∃ ω' : ι → K, differential_basis_condition k t ω' ∧ ω' i0 = 1 := by
  classical
  obtain ⟨c, hc⟩ := stable_subspace_of_commuting_span.1.integral_solution_of_inverse_matrices 1 isIntegral_one
  obtain ⟨analytic_at_of_local_condition, hlo_200⟩ : ∃ analytic_at_of_local_condition, c analytic_at_of_local_condition ≠ 0 := by
    by_contra szp_100
    push Not at szp_100
    simp [szp_100] at hc
  have exists_weighted_homogeneous_monic_relation := stable_subspace_of_commuting_span.lattice_polynomial_combination hK ht hcard c (D := 0) (by simpa [← hc] using isIntegral_one)
    analytic_at_of_local_condition hlo_200
  obtain ⟨a, ha⟩ := constant_of_relative_degree_zero hK ht (stable_subspace_of_commuting_span.1.integral analytic_at_of_local_condition)
    (by omega)
  have hli := stable_subspace_of_commuting_span.1.integral_extension_map hcard
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hli.ne_zero analytic_at_of_local_condition (by rw [← ha, map_zero])
  have h_loc_12675 : IntegralThetaFamily k t (Function.update ω analytic_at_of_local_condition 1) := by
    convert stable_subspace_of_commuting_span.1.differential_sum_erase analytic_at_of_local_condition (inv_ne_zero ha0) 0 using 2
    simp only [← ha, Pi.zero_apply, map_zero, zero_mul, sum_const_zero, add_zero, map_inv₀]
    exact (inv_mul_cancel₀ ((map_ne_zero_iff _ (algebraMap k K).injective).2 ha0)).symm
  have h_loc_21585 : differential_basis_condition k t (Function.update ω analytic_at_of_local_condition 1) := by
    refine stable_subspace_of_commuting_span.hei_100 h_loc_12675 fun l => ?_
    rcases eq_or_ne l analytic_at_of_local_condition with rfl | hl
    · rw [Function.update_self, relative_degree_one_1]
      exact Nat.zero_le _
    · rw [Function.update_of_ne hl]
  refine ⟨Function.update ω analytic_at_of_local_condition 1 ∘ Equiv.swap i0 analytic_at_of_local_condition,
    h_loc_21585.minimal_basis_of_degree_sum_le (h_loc_12675.power_series_condition_reindex _) ?_, by simp⟩
  exact le_of_eq (Equiv.sum_comp (Equiv.swap i0 analytic_at_of_local_condition)
    fun l => relative_function_degree k t (Function.update ω analytic_at_of_local_condition 1 l))

theorem exists_trace_normalized_basis [CharZero k] {t : K} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ K] {ω : ι → K} (stable_subspace_of_commuting_span : differential_basis_condition k t ω) (i0 : ι)
    (h1 : ω i0 = 1) : ∃ ω' : ι → K, differential_basis_condition k t ω' ∧ ω' i0 = 1 ∧
      ∀ l, l ≠ i0 → Algebra.trace k⟮t⟯ K (ω' l) = 0 := by
  classical
  have exc_101 := derivation_ne_zero_of_transcendental_1 ht
  have hp : ∀ l, ∃ p : k[X], ((Algebra.trace k⟮t⟯ K (ω l) : k⟮t⟯) : K) = aeval t p :=
    fun l => trace_eq_aeval_of_integral ht k⟮t⟯ rfl (stable_subspace_of_commuting_span.1.integral l)
  choose p hp using hp
  have exists_weighted_homogeneous_monic_relation : ∀ l, (p l).natDegree ≤ relative_function_degree k t (ω l) := by
    intro l
    have hB := is_integral_mul_inv_pow_relative_degree exc_101 (stable_subspace_of_commuting_span.1.integral l)
    obtain ⟨q, hq⟩ := trace_eq_aeval_of_integral (transcendental_inv ht) k⟮t⟯ (adjoin_inv_eq t).symm hB
    have hmem : t⁻¹ ^ relative_function_degree k t (ω l) ∈ k⟮t⟯ :=
      pow_mem (inv_mem (mem_adjoin_simple_self k t)) _
    have eval2_smul_of_is_homogeneous : ω l * t⁻¹ ^ relative_function_degree k t (ω l) =
        (⟨t⁻¹ ^ relative_function_degree k t (ω l), hmem⟩ : k⟮t⟯) • ω l := by
      rw [adjoin_smul_eq_mul_1, mul_comm]
    rw [eval2_smul_of_is_homogeneous, LinearMap.map_smul, smul_eq_mul, MulMemClass.coe_mul, hp l] at hq
    apply nat_degree_le_of_inverse_eval ht (q := q)
    rw [← hq, mul_comm _ (aeval t (p l)), mul_assoc, ← mul_pow, inv_mul_cancel₀ exc_101, one_pow,
      mul_one]
  have form_nonneg_of_mem : (finrank k⟮t⟯ K : k) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  let r : ι → k[X] := fun l => if l = i0 then 0 else -(C ((finrank k⟮t⟯ K : k)⁻¹) * p l)
  have hr0 : r i0 = 0 := by simp [r]
  have h_loc_10146 := stable_subspace_of_commuting_span.1.finite_polynomial_system_estimate i0 r hr0
  have h_loc_21585 := stable_subspace_of_commuting_span.hei_100 h_loc_10146 fun l => by
    apply relative_degree_le_of_integral
    rw [add_mul]
    refine (is_integral_mul_inv_pow_relative_degree exc_101 (stable_subspace_of_commuting_span.1.integral l)).add ?_
    refine scaled_product_integral_at_infinity exc_101 (stable_subspace_of_commuting_span.1.integral i0) ?_
    rw [h1, relative_degree_one_1, add_zero]
    by_cases hl : l = i0
    · simp [r, hl]
    · simp only [r, hl, ↓reduceIte, natDegree_neg]
      exact (natDegree_C_mul_le _ _).trans (exists_weighted_homogeneous_monic_relation l)
  refine ⟨_, h_loc_21585, by simp [hr0, h1], fun l hl => ?_⟩
  apply Subtype.ext
  have hρ : aeval t (r l) * ω i0 =
      algebraMap k⟮t⟯ K ⟨aeval t (r l), aeval_mem_adjoin_1 t _⟩ := by
    rw [h1, mul_one]
    rfl
  rw [hρ, map_add, Algebra.trace_algebraMap, AddMemClass.coe_add, hp l]
  have hlo_169 : (finrank k⟮t⟯ K : K) ≠ 0 := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    exact Nat.cast_ne_zero.2 finrank_pos.ne'
  simp only [hl, ↓reduceIte, aeval_neg, map_mul, aeval_C, map_inv₀, map_natCast,
    SetLike.mk_smul_of_tower_mk, smul_neg, nsmul_eq_mul, ZeroMemClass.coe_zero, r]
  rw [← mul_assoc, mul_inv_cancel₀ hlo_169, one_mul, add_neg_cancel]

theorem differential_basis_condition.normalized_basis_degree_property
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (stable_subspace_of_commuting_span : differential_basis_condition k t ω)
    {i0 : ι} (h1 : ω i0 = 1) {l : ι} (hl : l ≠ i0) : 0 < relative_function_degree k t (ω l) := by
  classical
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨a, ha⟩ := constant_of_relative_degree_zero hK ht (stable_subspace_of_commuting_span.1.integral l) h0
  have hli := stable_subspace_of_commuting_span.1.integral_extension_map hcard
  have key := Fintype.linearIndependent_iff.1 hli
    (Pi.single l 1 - Pi.single i0 (algebraMap k k⟮t⟯ a)) ?_ l
  · simp [hl] at key
  · simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1, ← ha, Algebra.smul_def, mul_one, sub_eq_zero]
    rfl

theorem differential_basis_condition.integral_element_basis_estimate
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (stable_subspace_of_commuting_span : differential_basis_condition k t ω)
    {f : K} (hf : IsIntegral (Algebra.adjoin k {t⁻¹}) f) :
    ∃ c : ι → k[X], f = ∑ l, aeval t⁻¹ (c l) * (ω l / t ^ relative_function_degree k t (ω l)) := by
  have exc_101 := derivation_ne_zero_of_transcendental_1 ht
  obtain ⟨N, hN⟩ : ∃ N, IsIntegral (Algebra.adjoin k {t}) (f * t ^ N) := by
    have h := exists_integral_scaling_at_infinity (inv_ne_zero exc_101) hf
    rwa [inv_inv] at h
  obtain ⟨c, hc⟩ := stable_subspace_of_commuting_span.1.integral_solution_of_inverse_matrices _ hN
  have hfe : (∑ l, aeval t (c l) * ω l) * t⁻¹ ^ N = f := by
    rw [← hc, mul_assoc, ← mul_pow, mul_inv_cancel₀ exc_101, one_pow, mul_one]
  have exists_weighted_homogeneous_monic_relation := stable_subspace_of_commuting_span.lattice_polynomial_combination hK ht hcard c (D := N) (by rw [hfe]; exact hf)
  refine ⟨fun l => reflect (N - relative_function_degree k t (ω l)) (c l), ?_⟩
  rw [← hfe, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases nonvanishing_on_closed_ball_of_frequently : c l = 0
  · simp [nonvanishing_on_closed_ball_of_frequently]
  have hl := exists_weighted_homogeneous_monic_relation l nonvanishing_on_closed_ball_of_frequently
  rw [← aeval_reflect_inv exc_101 (show (c l).natDegree ≤ N - relative_function_degree k t (ω l) by omega)]
  obtain ⟨E, hE⟩ : ∃ E, N = E + relative_function_degree k t (ω l) := ⟨N - relative_function_degree k t (ω l), by omega⟩
  rw [hE, Nat.add_sub_cancel, pow_add]
  field_simp
  rw [mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ exc_101, one_pow, mul_one]

end Corollaries_1.Curves_1.IntegralIntermediateField_2
