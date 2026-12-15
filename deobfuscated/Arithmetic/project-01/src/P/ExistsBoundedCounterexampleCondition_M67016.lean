import P.DerivationEmbeddingInvariance_M42459
set_option autoImplicit false

namespace CanonicalHeights_1.P.polynomial_order_condition
open ComplexArithmetic.K
open Matrix hiding vec
theorem integer_ring_criterion_of_saturation (x : Fin 4) : ∃ (y : Fin 4) (z : ℤ), -(((x : ℕ) : ℝ) / (4 : ℕ)) = ((y : ℕ) : ℝ) / (4 : ℕ) + z := by
  fin_cases x
  exacts [⟨0, 0, by norm_num⟩, ⟨3, -1, by norm_num⟩, ⟨2, -1, by norm_num⟩, ⟨1, -1, by norm_num⟩]
theorem exi_106 {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} (s : Adj_101 W) (b : FiniteRelationWitnesses (Fin h) 4) :
    ∃ (b' : FiniteRelationWitnesses (Fin h) 4) (t : ℚ), ∀ a, exi_110 4 W (-a) b = ex t * exi_110 4 W a b' := by
  choose y z c using integer_ring_criterion_of_saturation
  let b' : FiniteRelationWitnesses (Fin h) 4 := (y ∘ b.1, y ∘ b.2)
  let l : (Fin h → ℤ) × (Fin h → ℤ) := (z ∘ b.1, z ∘ b.2)
  have q : -field_range_le_of_ratios_generate b = field_range_le_of_ratios_generate b' + exists_kernel_vector_or_bounded_multiplier l := Prod.ext (funext fun i => c _) (funext fun i => c _)
  obtain ⟨t, ht⟩ : ∃ t : ℚ, sym (exists_kernel_vector_or_bounded_multiplier l) (field_range_le_of_ratios_generate b') = t :=
    ⟨(fun i => (l.1 i : ℚ)) ⬝ᵥ (is_dependent_over_set.exists_coordinate_slice_degree_lt_three b').2 - (fun i => (l.2 i : ℚ)) ⬝ᵥ (is_dependent_over_set.exists_coordinate_slice_degree_lt_three b').1, by simp [sym, exists_kernel_vector_or_bounded_multiplier, field_range_le_of_ratios_generate, is_dependent_over_set.exists_coordinate_slice_degree_lt_three, dotProduct]⟩
  refine ⟨b', (l.1 ⬝ᵥ l.2 : ℤ) - t, fun a => ?_⟩
  have k := congrFun (period_uniformization_comp 1 (field_range_le_of_ratios_generate b') (exists_kernel_vector_or_bounded_multiplier l) (ComplexArithmetic.K.EvenAutomorphicFunctionConditions W)) (((4 : ℕ) : ℝ) • a)
  rw [s.lattice_action_eq_sign_smul, ← q, ht] at k
  have e1 : exi_110 4 W (-a) b = trdeg_of_independent_coordinate_polynomials 1 (-field_range_le_of_ratios_generate b) (ComplexArithmetic.K.EvenAutomorphicFunctionConditions W) (((4 : ℕ) : ℝ) • a) := by
    have : sym (field_range_le_of_ratios_generate b) (-(((4 : ℕ) : ℝ) • a)) = sym (-field_range_le_of_ratios_generate b) (((4 : ℕ) : ℝ) • a) := by simp [sym]
    unfold exi_110 trdeg_of_independent_coordinate_polynomials
    rw [smul_neg, this, ← automorphic_norm_neg, neg_add, neg_neg]
  refine mul_left_cancel₀ (ex_ne_zero_2 ((1 : ℝ) * ((t : ℝ) : ℂ))) ?_
  rw [e1, ← mul_assoc, ← ex_add, show ((1 : ℝ) * ((t : ℝ) : ℂ) + (((l.1 ⬝ᵥ l.2 : ℤ) - t : ℚ) : ℂ)) = ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) by
    rw [Rat.cast_sub, Rat.cast_intCast, Complex.ofReal_ratCast, Complex.ofReal_one]; ring, ex_int_eq_neg_one_zpow]
  refine k.symm.trans ?_
  simp only [exi_110, trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, smul_eq_mul]
  ring
theorem exists_quartic_duplication_matrix : derivation_bound_principle fun x _ _ => ∃ J : Matrix _ _ Q, (∀ a, HomogeneousEliminationData (x (-a)) (J *ᵥ x a)) ∧ ∀ a, 2 • a = 0 → J *ᵥ x a = x a := by
  intro h e W c ε θ dyadic_quadratic_valuation_bound T _ x τ ρ P
  choose σ t ht using polynomial_order_condition.exi_106 dyadic_quadratic_valuation_bound.sg
  let J : Matrix (FiniteRelationWitnesses (Fin h) 4) (FiniteRelationWitnesses (Fin h) 4) Q := of fun b j => if j = σ b then ε (t b) else 0
  have blo_104 : ∀ y b, (J *ᵥ y) b = ε (t b) * y (σ b) := fun y b => by simp [J, mulVec, dotProduct]
  have ne : ∀ {v} {s : ℂ} {y}, exi_110 4 W v = s • y → s ≠ 0 := fun {v s y} k z =>
    dyadic_quadratic_valuation_bound.sg.reduction_ne_zero_of_even (m := 4) (by decide) (by norm_num) v (by rw [k, z, zero_smul])
  have key : ∀ a v (s : ℂ), exi_110 4 W v = s • (e ∘ x a) → ∀ b, exi_110 4 W (-v) b = s * e ((J *ᵥ x a) b) := fun a v s k b => by
    rw [ht, k, blo_104, map_mul, dyadic_quadratic_valuation_bound.ex]
    simp only [Pi.smul_apply, Function.comp, smul_eq_mul]
    ring
  refine ⟨J, fun a => ?_, fun a a2 => ?_⟩ <;> obtain ⟨v, wed_100⟩ := QuotientAddGroup.mk_surjective (ρ a) <;>
    obtain ⟨s, k⟩ := P.val a v wed_100.symm
  · obtain ⟨s', k'⟩ := P.val (-a) (-v) (by rw [map_neg, ← wed_100]; rfl)
    have w : ∀ b, s' * e (x (-a) b) = s * e ((J *ᵥ x a) b) := fun b => (congrFun k' b).symm.trans (key a v s k b)
    obtain ⟨b, exi_122⟩ := Function.ne_iff.1 (dyadic_quadratic_valuation_bound.sg.reduction_ne_zero_of_even (m := 4) (by decide) (by norm_num) (-v))
    have evr_100 : s' * e (x (-a) b) ≠ 0 := fun z => exi_122 ((congrFun k' b).trans z)
    have blm_100 : (J *ᵥ x a) b ≠ 0 := fun z => evr_100 (by rw [w, z, map_zero, mul_zero])
    refine ⟨x (-a) b / (J *ᵥ x a) b, div_ne_zero (fun z => evr_100 (by rw [z, map_zero, mul_zero])) blm_100, funext fun i => e.injective
      (mul_left_cancel₀ (ne k') ?_)⟩
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, ← mul_assoc, ← mul_div_assoc, w, w, mul_div_cancel_right₀ _ ((map_ne_zero e).2 blm_100)]
  · have m : v + v ∈ DualLieFrames.T.BranchedFiberData h := (QuotientAddGroup.eq_zero_iff _).1 (by
      rw [QuotientAddGroup.mk_add, wed_100, ← map_add, ← two_nsmul, a2, map_zero])
    obtain ⟨l, hl⟩ : ∃ l, exists_kernel_vector_or_bounded_multiplier l = v + v := AddSubgroup.closure_induction (fun _ m => m) ⟨0, by ext <;> simp [exists_kernel_vector_or_bounded_multiplier]⟩
      (by rintro _ _ - - ⟨l, rfl⟩ ⟨l', rfl⟩; exact ⟨l + l', by ext <;> simp [exists_kernel_vector_or_bounded_multiplier]⟩)
      (by rintro _ - ⟨l, rfl⟩; exact ⟨-l, by ext <;> simp [exists_kernel_vector_or_bounded_multiplier]⟩) m
    have w := dyadic_quadratic_valuation_bound.sg.even_theta_lattice_translate (m := 4) (by decide) (-v) l
    have z : sym (-v) (v + v) = 0 := by simp [sym, dotProduct_comm v.1 v.2]
    rw [hl, neg_add_cancel_left, z, Complex.ofReal_zero, mul_zero, ex_zero_3, one_smul] at w
    exact funext fun b => e.injective (mul_left_cancel₀ (ne k) ((key a v s k b).symm.trans (congrFun (w.symm.trans k) b)))
end CanonicalHeights_1.P.polynomial_order_condition
