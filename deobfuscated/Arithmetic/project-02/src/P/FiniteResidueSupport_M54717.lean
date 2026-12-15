module
public import P.SimpleExtensionValuationAtConstant_M41523
public import P.ResidueZpowParameter_M03688

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField Polynomial
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

private theorem residue_support_subset_union {x : F} (hx : valuation_tuple_condition k x) (h : F) :
    {P : PadicComplexValuation k F | exists_surjective_residue_map_1 k x P h ≠ 0} ⊆
      Function.support (exists_monic_division_degree_bound k h) ∪ Function.support (relative_derivation_at k x) := by
  intro P hP
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
  apply hP
  apply residue_eq_zero_of_derivative_bound hx
  rw [map_mul]
  refine mul_le_one' ?_ ?_
  · rw [← PadicComplexValuation.valuation_exponent_nonneg, ← local_order_eq_valuation_exponent, hnot.1]
  · rw [← PadicComplexValuation.valuation_exponent_nonneg]
    have e := valuation_expansion_eq hx P
    rw [hnot.2] at e
    exact le_of_eq e

theorem finite_residue_support {x : F} (hx : valuation_tuple_condition k x) (h : F) :
    {P : PadicComplexValuation k F | exists_surjective_residue_map_1 k x P h ≠ 0}.Finite :=
  (Set.Finite.union (exists_monic_division_degree_bound k h).hasFiniteSupport (relative_derivation_at k x).hasFiniteSupport).subset
    (residue_support_subset_union hx h)

private theorem residue_sum_add {x : F} (hx : valuation_tuple_condition k x) (g h : F) :
    ∑ᶠ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k x P (g + h) =
      ∑ᶠ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k x P g + ∑ᶠ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k x P h := by
  simp_rw [residue_factorization_add hx]
  exact finsum_add_distrib (finite_residue_support hx g) (finite_residue_support hx h)

private theorem residue_sum_const_mul {x : F} (hx : valuation_tuple_condition k x) (a : k) (h : F) :
    ∑ᶠ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k x P (algebraMap k F a * h) =
      a * ∑ᶠ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k x P h := by
  simp_rw [residue_map_mul_constant hx]
  exact (mul_finsum _ _).symm

private theorem sum_residues_pow_eq_zero {t : F} (ht : valuation_tuple_condition k t) (n : ℤ) :
    ∑ᶠ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k t P (t ^ n) = 0 := by
  have exc_101 : t ≠ 0 := fun e => ht.1 (e ▸ isAlgebraic_zero)
  by_cases hn : n = -1
  · subst hn
    have e : ∀ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k t P (t ^ (-1 : ℤ)) = ((exists_monic_division_degree_bound k t P : ℤ) : k) := by
      intro P
      rw [local_order_eq_valuation_exponent, ← residue_log_derivative_eq_order ht P exc_101, rat_func_derivation_self_1 ht, zpow_neg_one, one_div]
    simp_rw [e]
    rw [finsum_eq_sum_of_support_subset _ (s := (exists_monic_division_degree_bound k t).support), ← Int.cast_sum]
    · have := total_degree_pderiv_le_4 (k := k) t
      rw [Finsupp.degree_apply] at this
      rw [this, Int.cast_zero]
    · intro P hP
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      exact hP (by simp [h0])
  refine finsum_eq_zero_of_forall_eq_zero fun P => ?_
  rcases lt_or_ge (P.valuation_pow_degree_le_of_total_degree_le t) 0 with hlt | has_independent_restrictions
  · rw [residue_zpow ht n P hlt]
    simp [hn]
  by_cases hreg : 0 ≤ n * P.valuation_pow_degree_le_of_total_degree_le t
  · apply residue_eq_zero_of_derivative_bound ht
    rw [map_mul]
    refine mul_le_one' ?_ (valuation_derivation_le_one P ((PadicComplexValuation.valuation_exponent_nonneg P t).1 has_independent_restrictions))
    rw [← PadicComplexValuation.valuation_exponent_nonneg, PadicComplexValuation.valuation_exponent_zpow_1]
    exact hreg
  have hpos : 0 < P.valuation_pow_degree_le_of_total_degree_le t := by
    rcases has_independent_restrictions.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hreg
      exact absurd le_rfl hreg
  have hneg : n < 0 := by
    by_contra hn'
    exact hreg (mul_nonneg (not_lt.1 hn') has_independent_restrictions)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
  have hm : m ≠ 1 := by omega
  have e : t ^ (-(m : ℤ)) = ((t - algebraMap k F 0) ^ m)⁻¹ := by
    rw [map_zero, sub_zero, zpow_neg, zpow_natCast]
  rw [e, residue_shifted_pole ht 0 m P (by rwa [map_zero, sub_zero])]
  simp [hm]

private theorem finsum_residue_shift_pow_eq_zero {x : F} (hx : valuation_tuple_condition k x) (c : k) (n : ℤ) :
    ∑ᶠ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k x P ((x - algebraMap k F c) ^ n) = 0 := by
  set t := x - algebraMap k F c with h_arg_6956
  have hdt : rat_func_derivation k x t = 1 := by
    rw [h_arg_6956, map_sub, rat_func_derivation_self_1 hx, Derivation.map_algebraMap, sub_zero]
  have ht : valuation_tuple_condition k t := (parameter_iff_derivation_ne_zero hx).2 (by rw [hdt]; exact one_ne_zero)
  have hdx : rat_func_derivation k t x = 1 := by
    have : x = t + algebraMap k F c := by rw [h_arg_6956, sub_add_cancel]
    rw [this, map_add, rat_func_derivation_self_1 ht, Derivation.map_algebraMap, add_zero]
  have e : ∀ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k x P (t ^ n) = exists_surjective_residue_map_1 k t P (t ^ n) := fun P => by
    rw [residue_change_of_variable ht hx P, hdx, mul_one]
  simp_rw [e]
  exact sum_residues_pow_eq_zero ht n

omit [IsAlgClosed k] [Mie_100 k F] in
private theorem transcendental_sub_ne_zero {x : F} (hx : valuation_tuple_condition k x) (c : k) :
    x - algebraMap k F c ≠ 0 :=
  sub_ne_zero.2 fun e => hx.1 (by rw [e]; exact isAlgebraic_algebraMap c)

private theorem finsum_residue_aeval_eq_zero {x : F} (hx : valuation_tuple_condition k x) (B : k[X]) :
    ∑ᶠ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k x P (aeval x B) = 0 := by
  induction B using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, residue_sum_add hx, hp, hq, add_zero]
  | monomial j a =>
    have e : aeval x (monomial j a) = algebraMap k F a * (x - algebraMap k F 0) ^ (j : ℤ) := by
      rw [aeval_monomial, map_zero, sub_zero, zpow_natCast]
    rw [e, residue_sum_const_mul hx, finsum_residue_shift_pow_eq_zero hx, mul_zero]

private theorem sum_residues_linear_fraction_eq_zero {x : F} (hx : valuation_tuple_condition k x) (c : k) (m : ℕ) :
    ∀ B : k[X],
      ∑ᶠ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k x P (aeval x B / (x - algebraMap k F c) ^ m) = 0 := by
  induction m with
  | zero =>
    intro B
    rw [pow_zero, div_one]
    exact finsum_residue_aeval_eq_zero hx B
  | succ m ih =>
    intro B
    have hB := modByMonic_add_div B (X - C c)
    rw [modByMonic_X_sub_C_eq_C_eval] at hB
    have eva_108 := transcendental_sub_ne_zero hx c
    have e : aeval x B / (x - algebraMap k F c) ^ (m + 1) =
        aeval x (B /ₘ (X - C c)) / (x - algebraMap k F c) ^ m +
          algebraMap k F (B.eval c) * (x - algebraMap k F c) ^ (-((m + 1 : ℕ) : ℤ)) := by
      conv_lhs => rw [← hB]
      rw [map_add, map_mul, aeval_C, map_sub, aeval_X, aeval_C, zpow_neg, zpow_natCast]
      field_simp
      ring
    rw [e, residue_sum_add hx, ih, residue_sum_const_mul hx, finsum_residue_shift_pow_eq_zero hx,
      mul_zero, add_zero]

private theorem sum_residues_rational_function_eq_zero {x : F} (hx : valuation_tuple_condition k x) (n : ℕ) :
    ∀ q : k[X], q.natDegree ≤ n → ∀ p : k[X],
      ∑ᶠ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k x P (aeval x p / aeval x q) = 0 := by
  induction n with
  | zero =>
    intro q hq p
    rw [eq_C_of_natDegree_le_zero hq, aeval_C, div_eq_mul_inv, ← map_inv₀, mul_comm,
      residue_sum_const_mul hx, finsum_residue_aeval_eq_zero hx, mul_zero]
  | succ n ih =>
    intro q hq p
    by_cases tan_101 : q.natDegree = 0
    · exact ih q (by omega) p
    have h_ne_zero_449 : q ≠ 0 := by
      rintro rfl
      exact tan_101 natDegree_zero
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q fun h => tan_101 (natDegree_eq_of_degree_eq_some h)
    obtain ⟨R, h_monic_15, h_loc_9963⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q h_ne_zero_449 c
    have hm : 0 < rootMultiplicity c q := (rootMultiplicity_pos h_ne_zero_449).2 hc
    have hlo_118 : R ≠ 0 := by
      rintro rfl
      rw [mul_zero] at h_monic_15
      exact h_ne_zero_449 h_monic_15
    have h_loc_23105 : R.natDegree ≤ n := by
      have exists_weighted_homogeneous_monic_relation := congrArg natDegree h_monic_15
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hlo_118, natDegree_pow,
        natDegree_X_sub_C] at exists_weighted_homogeneous_monic_relation
      omega
    obtain ⟨A, B, hAB⟩ :=
      ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 h_loc_9963).pow_left (m := rootMultiplicity c q)
    have hAB' := congrArg (aeval x) hAB
    rw [map_add, map_mul, map_mul, map_one, map_pow, map_sub, aeval_X, aeval_C] at hAB'
    have eva_108 := pow_ne_zero (rootMultiplicity c q) (transcendental_sub_ne_zero hx c)
    have h_ne_zero_1222 : aeval x R ≠ 0 := fun e => hx.1 ⟨R, hlo_118, e⟩
    have e : aeval x p / aeval x q = aeval x (p * A) / aeval x R +
        aeval x (p * B) / (x - algebraMap k F c) ^ rootMultiplicity c q := by
      conv_lhs => rw [h_monic_15]
      rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_mul,
        div_add_div _ _ h_ne_zero_1222 eva_108, div_eq_div_iff (mul_ne_zero eva_108 h_ne_zero_1222) (mul_ne_zero h_ne_zero_1222 eva_108)]
      linear_combination
        (-(aeval x p * aeval x R * (x - algebraMap k F c) ^ rootMultiplicity c q)) * hAB'
    rw [e, residue_sum_add hx, ih R h_loc_23105, sum_residues_linear_fraction_eq_zero hx, add_zero]

private theorem residue_formula_simple_extension {x : F} (hx : valuation_tuple_condition k x) (g : k⟮x⟯) :
    let _ : Mie_100 k k⟮x⟯ := lie_word_functional_of_finite_extension (k := k) hx
    ∑ᶠ b : PadicComplexValuation k k⟮x⟯, exists_surjective_residue_map_1 k (AdjoinSimple.gen k x) b g = 0 := by
  let _ : Mie_100 k k⟮x⟯ := lie_word_functional_of_finite_extension (k := k) hx
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) g.1).1 g.2
  have e : g = aeval (AdjoinSimple.gen k x) r / aeval (AdjoinSimple.gen k x) s := by
    apply Subtype.ext
    rw [hrs]
    simp
  rw [e]
  exact sum_residues_rational_function_eq_zero (valuation_condition_gen hx) _ s le_rfl r

private theorem finsum_eq_finsum_fibers_1 {α β M : Type} [AddCommMonoid M] (f : α → M)
    (g : α → β) (hf : (Function.support f).Finite) :
    ∑ᶠ a, f a = ∑ᶠ (b : β), ∑ᶠ (a : α) (_ : g a = b), f a := by
  classical
  have hs : Function.support f ⊆ hf.toFinset := by simp
  have fib : ∀ b, ∑ᶠ (a : α) (_ : g a = b), f a = ∑ a ∈ hf.toFinset with g a = b, f a :=
    fun b => finsum_cond_eq_sum_of_cond_iff f fun {a} ha => by simp [ha]
  simp_rw [fib]
  rw [finsum_eq_sum_of_support_subset _ hs,
    finsum_eq_sum_of_support_subset _ (hf.toFinset.support_of_fiberwise_sum_subset_image f g),
    Finset.sum_fiberwise_of_maps_to fun a ha => Finset.mem_image_of_mem g ha]

theorem compositum_valuation_compatibility {x : F} (hx : valuation_tuple_condition k x) (h : F) :
    ∑ᶠ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k x P h = 0 := by
  let _ : Mie_100 k k⟮x⟯ := lie_word_functional_of_finite_extension (k := k) hx
  rw [finsum_eq_finsum_fibers_1 _ (adjoin_differential_lie_comparison x).exists_residue_specialization (finite_residue_support hx h)]
  refine (finsum_congr fun b => adjoin_element_property hx h b).trans ?_
  exact residue_formula_simple_extension hx _

end IntermediateFieldArithmetic
