import P.FinrankAdjoinLeCardOfGaloisLabels_M55669
import P.FinrankNormalClosureLePow_M35401

namespace ind_102

open NumberField Module Height
open scoped IntermediateField nonZeroDivisors

theorem expression_bound_of_mul_height : ∃ Φ, valuation_two_family_condition Φ ∧ ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x : F),
    finrank ℚ F ≤ n → mulHeight₁ x ≤ n → PolynomialExpressionBound (Φ n) x := by
  obtain ⟨Φ, a, b⟩ := exists_majorant_of_computable (Φ := fun n => n + (n * n * 2 * (n * n)) ^ n) (by fun_prop)
  refine ⟨Φ, a, fun F _ _ n x d h => ?_⟩
  obtain ⟨P, p, q, r, s⟩ := IntegralExtension_3.exists_annihilator_of_bounded_height d h
  exact PolynomialExpressionBound.mono (m := n + (n * n * 2 * (n * n)) ^ n)
    ⟨P, p, by omega, fun i => (r i).trans (by omega), s⟩ (b n n le_rfl)

theorem exists_expression_bound_of_height : ∃ Φ, valuation_two_family_condition Φ ∧ ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x : F),
    finrank ℚ F ≤ n → logHeight₁ x ≤ n → PolynomialExpressionBound (Φ n) x := by
  obtain ⟨Φ, a, b⟩ := expression_bound_of_mul_height
  obtain ⟨Ψ, a', b'⟩ := exists_majorant_of_computable (Φ := fun n => Φ (n + 3 ^ n)) (a.1.comp (by fun_prop))
  refine ⟨Ψ, a', fun F _ _ n x d h => (b F _ x (d.trans (Nat.le_add_right ..)) ?_).mono (b' n n le_rfl)⟩
  rw [logHeight₁_eq_log_mulHeight₁, Real.log_le_iff_le_exp (mulHeight₁_pos x), ← Real.exp_one_pow] at h
  refine h.trans ((pow_le_pow_left₀ (Real.exp_pos 1).le
    (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ))) n).trans ?_)
  exact_mod_cast Nat.le_add_left ..

theorem expression_bound_of_normalized_height : ∃ Φ, valuation_two_family_condition Φ ∧ ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x : F),
    finrank ℚ F ≤ n → logHeight₁ x / finrank ℚ F ≤ n → PolynomialExpressionBound (Φ n) x := by
  obtain ⟨Φ, a, b⟩ := exists_expression_bound_of_height
  obtain ⟨Ψ, a', b'⟩ := exists_majorant_of_computable (Φ := fun n => Φ (n * n)) (a.1.comp (by fun_prop))
  refine ⟨Ψ, a', fun F _ _ n x d h => (b F _ x (d.trans (Nat.le_mul_self n)) ?_).mono (b' n n le_rfl)⟩
  rw [div_le_iff₀ (by exact_mod_cast finrank_pos)] at h
  refine h.trans ?_
  exact_mod_cast Nat.mul_le_mul_left n d

theorem PolynomialExpressionBound.height_1 {F : Type} [Field F] [NumberField F] {n : ℕ} {x : F} (h : PolynomialExpressionBound n x) :
    mulHeight₁ x ≤ (n + 1) ^ (3 * finrank ℚ F) := by
  obtain ⟨P, a, -, c, d⟩ := h
  obtain ⟨m, h1, h2, h3, h4⟩ := IntegralExtension_3.exists_bounded_denominator_of_root a c d
  have h5 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  exact_mod_cast mul_height_le_of_house h1 h5 (by exact_mod_cast h2.trans n.le_succ) h3 h4

theorem PolynomialExpressionBound.ht {F : Type} [Field F] [NumberField F] {n : ℕ} {x : F} (h : PolynomialExpressionBound n x) :
    logHeight₁ x / finrank ℚ F ≤ 3 * n := by
  rw [div_le_iff₀ (by exact_mod_cast finrank_pos), logHeight₁_eq_log_mulHeight₁]
  refine (Real.log_le_log (mulHeight₁_pos x) h.height_1).trans ?_
  rw [Real.log_pow]
  have := Real.log_le_sub_one_of_pos (x := n + 1) (by positivity)
  have : (0 : ℝ) ≤ finrank ℚ F := by positivity
  push_cast
  nlinarith

theorem height_bound_of_expression_bound : ∃ Φ, valuation_two_family_condition Φ ∧ ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x : F),
    finrank ℚ F ≤ n → PolynomialExpressionBound n x → mulHeight₁ x ≤ Φ n ∧ logHeight₁ x ≤ Φ n := by
  obtain ⟨Φ, a, b⟩ := exists_majorant_of_computable (Φ := fun n => (n + 1) ^ (3 * n)) (by fun_prop)
  refine ⟨Φ, a, fun F _ _ n x d h => ?_⟩
  have k : mulHeight₁ x ≤ Φ n := by
    refine h.height_1.trans ?_
    exact_mod_cast (Nat.pow_le_pow_right n.succ_pos (Nat.mul_le_mul_left 3 d)).trans (b n n le_rfl)
  refine ⟨k, le_trans ?_ k⟩
  rw [logHeight₁_eq_log_mulHeight₁]
  exact Real.log_le_self (mulHeight₁_nonneg x)

theorem finite_bounded_expressions_char_zero (K : Type) [Field K] (n : ℕ) :
    {x : K | PolynomialExpressionBound n x ∧ CharZero K}.Finite ∧ {x : K | PolynomialExpressionBound n x ∧ CharZero K}.ncard ≤ (2 * n + 1) ^ (n + 1) * n := by
  classical
  have e : {a : ℤ | a.natAbs ≤ n} = ((IntegralFieldRealization.computable_realization_comp n).toFinset : Set ℤ) := Set.ext fun a => by simp [IntegralFieldRealization.mem_realization_iff_nat_abs_le]
  obtain ⟨f, c⟩ := X.finite_generated_degree_bound (P := fun n => {a : ℤ | a.natAbs ≤ n}) (n := n) (N := 2 * n + 1)
    (by rw [e]; exact Finset.finite_toSet _) (by
      rw [e, Set.ncard_coe_finset]
      exact (List.toFinset_card_le _).trans (by simp [IntegralFieldRealization.computable_realization_comp]))
  have s : {x : K | PolynomialExpressionBound n x ∧ CharZero K} ⊆ (f.toFinset.biUnion fun P => (P.aroots K).toFinset : Finset K) := by
    rintro x ⟨⟨P, a, b, g, d⟩, _⟩
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
    exact ⟨P, f.mem_toFinset.2 ⟨b, g⟩, Polynomial.mem_aroots.2 ⟨a, d⟩⟩
  refine ⟨(Finset.finite_toSet _).subset s, (Set.ncard_le_ncard s (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine (Finset.card_biUnion_le_card_mul _ _ n fun P m => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans (f.mem_toFinset.1 m).1))
  · rwa [Set.ncard_eq_toFinset_card _ f] at c

theorem finite_bounded_polynomial_expressions : ∃ Φ, valuation_two_family_condition Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ),
    {x : K | PolynomialExpressionBound n x}.Finite ∧ {x : K | PolynomialExpressionBound n x}.ncard ≤ Φ n := by
  obtain ⟨Φ, a, b⟩ := exists_majorant_of_computable (Φ := fun n => (2 * n + 1) ^ (n + 1) * n) (by fun_prop)
  refine ⟨Φ, a, fun K _ h n => ?_⟩
  have := finite_bounded_expressions_char_zero K n
  simp only [h, and_true] at this
  exact ⟨this.1, this.2.trans (b n n le_rfl)⟩

theorem finite_bounded_log_height : ∃ Φ, valuation_two_family_condition Φ ∧ ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), finrank ℚ F ≤ n →
    {x : F | logHeight₁ x ≤ n}.Finite ∧ {x : F | logHeight₁ x ≤ n}.ncard ≤ Φ n := by
  obtain ⟨Φ, a, b⟩ := finite_bounded_polynomial_expressions
  obtain ⟨Ψ, a', b'⟩ := exists_expression_bound_of_height
  exact ⟨_, (a.comp a').1, fun F _ _ n d => ⟨(b F _).1.subset fun x h => b' F n x d h,
    (Set.ncard_le_ncard (fun x h => b' F n x d h) (b F _).1).trans (b F _).2⟩⟩

theorem zero_or_torsion_or_height_lower_bound : ∃ Φ, valuation_two_family_condition Φ ∧ ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x : F),
    finrank ℚ F ≤ n → x = 0 ∨ x ^ (Φ n).factorial = 1 ∨ 1 ≤ Φ n * logHeight₁ x := by
  obtain ⟨Φ, a, b⟩ := finite_bounded_log_height
  refine ⟨Φ, a, fun F _ _ n x d => ?_⟩
  by_contra! o
  obtain ⟨f, c⟩ := b F n d
  have h0 := zero_le_logHeight₁ x
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast finrank_pos.trans_le d
  obtain ⟨i, hi, j, hj, l, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (Φ n + 1)) (t := f.toFinset) (f := fun k => x ^ k)
    (by rw [Finset.card_range, ← Set.ncard_eq_toFinset_card _ f]; omega) fun k m => by
      have : (k : ℝ) ≤ Φ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 m)
      rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq, logHeight₁_pow]
      nlinarith [o.2.2]
  wlog g : i < j generalizing i j
  · exact this j hj i hi l.symm e.symm (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le g.le
  rw [pow_add, eq_comm, mul_eq_left₀ (pow_ne_zero _ o.1)] at e
  obtain ⟨r, hr⟩ := Nat.dvd_factorial (m := k) (n := Φ n) (by omega)
    (by have := Finset.mem_range.1 hj; omega)
  exact o.2.1 (by rw [hr, pow_mul, e, one_pow])

theorem exists_bounded_integral_primitive_element_1 : ∃ Φ, valuation_two_family_condition Φ ∧ ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), finrank ℚ F ≤ n →
    (discr F).natAbs ≤ n → ∃ a : F, IsIntegral ℤ a ∧ ℚ⟮a⟯ = ⊤ ∧ PolynomialExpressionBound (Φ n) a := by
  obtain ⟨Φ, a, b⟩ := expression_bound_of_integral_multiple
  obtain ⟨Ψ, a', b'⟩ := exists_majorant_of_computable (Φ := fun n => Φ (n + (n * 2 ^ n + 2))) (a.1.comp (by fun_prop))
  refine ⟨Ψ, a', fun F _ _ n d h => ?_⟩
  obtain ⟨x, i, g, c⟩ := IntegralExtension_3.prime_ideal_of_principal_kernel d h
  refine ⟨x, i, g, (b F _ 1 x (by omega) one_ne_zero (by omega) (by simpa using i)
    fun φ => (c φ).trans ?_).mono (b' n n le_rfl)⟩
  exact_mod_cast Nat.le_add_left ..

theorem degree_discriminant_bound_of_expression : ∃ Φ, valuation_two_family_condition Φ ∧ ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (a : F),
    ℚ⟮a⟯ = ⊤ → PolynomialExpressionBound n a → finrank ℚ F ≤ n ∧ (discr F).natAbs ≤ Φ n := by
  obtain ⟨Φ, c, b⟩ := exists_majorant_of_computable (Φ := fun n =>
    (((n + 1) * (((n + 1) * (n + 1) * 2) ^ n * (n + 1) * ((n + 1) * (n + 1)) ^ n)) ^ n) ^ n) (by fun_prop)
  refine ⟨Φ, c, fun F _ _ n a g h => ?_⟩
  have hn : finrank ℚ F ≤ n := by
    rw [← IntermediateField.finrank_top', ← g, IntermediateField.adjoin.finrank h.finrank_adjoin_le_card_of_galois_labels.1]
    exact h.finrank_adjoin_le_card_of_galois_labels.2
  refine ⟨hn, le_trans ?_ (b n n le_rfl)⟩
  obtain ⟨P, h0, -, h2, h3⟩ := h
  obtain ⟨d, h4, h5, abv_100, h7⟩ := IntegralExtension_3.exists_bounded_denominator_of_root h0 h2 h3
  refine IntegralExtension_3.nat_abs_discr_le_of_generator abv_100 ?_ hn (Nat.pos_of_ne_zero (by positivity)) fun φ => ?_
  · rw [eq_top_iff, ← g, IntermediateField.adjoin_simple_le_iff]
    have h_loc_9582 : (d : F) ≠ 0 := by exact_mod_cast h4
    have h_loc_102 := mul_mem (inv_mem (_root_.natCast_mem ℚ⟮(d : F) * a⟯ d))
      (IntermediateField.mem_adjoin_simple_self ℚ ((d : F) * a))
    rwa [inv_mul_cancel_left₀ h_loc_9582] at h_loc_102
  · rw [map_mul, norm_mul, Nat.cast_mul]
    exact mul_le_mul (by simpa using (by exact_mod_cast h5.trans n.le_succ : (d : ℝ) ≤ n + 1))
      (h7 φ) (norm_nonneg _) (by positivity)

theorem finite_ideals_containing_integer {K : Type} [Field K] [NumberField K] {m : ℕ} (h : m ≠ 0) :
    Finite {I : Ideal (𝓞 K) // (m : 𝓞 K) ∈ I} ∧
      Nat.card {I : Ideal (𝓞 K) // (m : 𝓞 K) ∈ I} ≤ 2 ^ m ^ finrank ℚ K := by
  classical
  let J : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K)}
  have c : Nat.card (𝓞 K ⧸ J) = m ^ finrank ℚ K := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have : Finite (𝓞 K ⧸ J) := Nat.finite_of_card_ne_zero (by rw [c]; positivity)
  have := Fintype.ofFinite (𝓞 K ⧸ J)
  let f (I : {I : Ideal (𝓞 K) // (m : 𝓞 K) ∈ I}) : Set (𝓞 K ⧸ J) := I.1.map (Ideal.Quotient.mk J)
  have k (I : {I : Ideal (𝓞 K) // (m : 𝓞 K) ∈ I}) :
      (I.1.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) = I.1 := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left]
    exact (Ideal.span_singleton_le_iff_mem _).2 I.2
  have i : Function.Injective f := fun I I' e =>
    Subtype.ext (by rw [← k I, ← k I', SetLike.coe_injective e])
  refine ⟨.of_injective f i, (Nat.card_le_card_of_injective f i).trans_eq ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_set, ← c, Nat.card_eq_fintype_card]

theorem finite_ideals_bounded_norm : ∃ Φ, valuation_two_family_condition Φ ∧ ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), finrank ℚ F ≤ n →
    Finite {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm (I : Ideal (𝓞 F)) ≤ n} ∧
      Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm (I : Ideal (𝓞 F)) ≤ n} ≤ Φ n := by
  obtain ⟨Φ, c, b⟩ := exists_majorant_of_computable (Φ := fun n => 2 ^ n.factorial ^ n) (by fun_prop)
  refine ⟨Φ, c, fun F _ _ n d => ?_⟩
  obtain ⟨f, k⟩ := finite_ideals_containing_integer (K := F) n.factorial_ne_zero
  let g (I : {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm (I : Ideal (𝓞 F)) ≤ n}) :
      {I : Ideal (𝓞 F) // (n.factorial : 𝓞 F) ∈ I} := ⟨I.1, by
    obtain ⟨r, e⟩ := Nat.dvd_factorial
      (Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors I.1)) I.2
    rw [e, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)⟩
  have i : Function.Injective g := fun I I' e =>
    Subtype.ext (Subtype.ext (congrArg Subtype.val e : (g I).1 = (g I').1))
  exact ⟨.of_injective g i, (Nat.card_le_card_of_injective g i).trans (k.trans
    ((Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right n.factorial_pos d)).trans (b n n le_rfl)))⟩

theorem exists_class_representative_norm_le_1 : ∃ Φ, valuation_two_family_condition Φ ∧ ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), finrank ℚ F ≤ n →
    (discr F).natAbs ≤ n → classNumber F ≤ Φ n ∧ ∀ C : ClassGroup (𝓞 F), ∃ I : (Ideal (𝓞 F))⁰,
      ClassGroup.mk0 I = C ∧ Ideal.absNorm (I : Ideal (𝓞 F)) ≤ Φ n := by
  obtain ⟨Φ, c, b⟩ := finite_ideals_bounded_norm
  obtain ⟨Ψ, c', b'⟩ := exists_majorant_of_computable (Φ := fun n => Φ (2 ^ n * n)) (c.1.comp (by fun_prop))
  refine ⟨Ψ, c', fun F _ _ n d h => ?_⟩
  choose I p q using fun C => Int_102.exists_class_representative_norm_le (k := F) C d h
  have l := b' n n le_rfl
  refine ⟨?_, fun C => ⟨I C, p C, (q C).trans ((c.2.2 _).le.trans l)⟩⟩
  obtain ⟨f, k⟩ := b F (2 ^ n * n) (d.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  rw [classNumber, ← Nat.card_eq_fintype_card]
  refine (Nat.card_le_card_of_injective (fun C => ⟨I C, q C⟩) fun C C' e => ?_).trans (k.trans l)
  rw [← p C, ← p C', Subtype.mk.inj e]

end ind_102
