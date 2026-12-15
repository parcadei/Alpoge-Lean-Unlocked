import P.BivariateToIterated_M20549

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module w_arith.D
open scoped WithZero

section Helpers

variable {Ω : Type} [Field Ω] [Algebra Alg_100 Ω]

private lemma place_algebra_map_le_one_2 (v : Place_1 Ω) (c : Alg_100) : v.1 (algebraMap Alg_100 Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (v.2.2 c hc).le

private lemma valuation_aeval_map_le_one (v : Place_1 Ω) {z : Ω} (hz : v.1 z ≤ 1) (q : Alg_100[X]) :
    v.1 (aeval z q) ≤ 1 := by
  refine Polynomial.induction_on q (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · simpa using place_algebra_map_le_one_2 v a
  · rw [map_add]; exact v.1.map_add_le hp hq
  · rw [pow_succ, ← mul_assoc, map_mul, map_mul, aeval_X]
    exact mul_le_one' h hz

private lemma aeval_sub_eval_factor (q : Alg_100[X]) (e : Alg_100) (z : Ω) :
    ∃ q' : Alg_100[X], aeval z q - algebraMap Alg_100 Ω (q.eval e) =
        (z - algebraMap Alg_100 Ω e) * aeval z q' := by
  refine ⟨(q - C (q.eval e)) /ₘ (X - C e), ?_⟩
  have h := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr
      (show IsRoot (q - C (q.eval e)) e by simp))
  simp only [map_mul, map_sub, aeval_X, aeval_C] at h
  exact h.symm

private lemma aeval_eq_iterated_eval (F : MvPolynomial (Fin 2) Alg_100) (x y : Ω) :
    MvPolynomial.aeval ![x, y] F = (bivariate_to_iterated_2 F).eval₂ (aeval x).toRingHom y := by
  rw [bivariate_to_iterated_2, ← Polynomial.coe_eval₂RingHom, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  congr 1
  · ext c; simp
  · funext i; fin_cases i <;> simp

private lemma aeval_eq_leading_mul_prod (p : Alg_100[X]) (z : Ω) :
    aeval z p = algebraMap Alg_100 Ω p.leadingCoeff * (p.roots.map fun r =>
        z - algebraMap Alg_100 Ω r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := p) IsAlgClosed.card_roots_eq_natDegree]
  simp [map_multiset_prod, Multiset.map_map]

private lemma exists_specialization_difference_factor (P : Alg_100[X][X]) (e : Alg_100) (x y : Ω) :
    ∃ h ∈ Algebra.adjoin Alg_100 ({x, y} : Set Ω), P.eval₂ (aeval x).toRingHom y -
      aeval y (P.map (evalRingHom e)) = (x - algebraMap Alg_100 Ω e) * h := by
  choose q hq using fun j => aeval_sub_eval_factor (P.coeff j) e x
  have hx : x ∈ Algebra.adjoin Alg_100 ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
  have hy : y ∈ Algebra.adjoin Alg_100 ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), aeval x (q j) * y ^ j,
    Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ hy _), ?_⟩
  · rw [← Polynomial.aeval_subalgebra_coe (q j) _ ⟨x, hx⟩]; exact Subtype.property _
  · rw [aeval_def, eval₂_map, eval₂_eq_sum_range, eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
        coe_evalRingHom]
    rw [← sub_mul, hq j, mul_assoc]

private lemma exists_negative_exponent_of_le_one {t : ℤᵐ⁰} (ht : t ≠ 0) (h1 : t ≤ 1) : ∃ n : ℕ, t =
    WithZero.exp (-(n : ℤ)) := by
  have hl : WithZero.log t ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log ht]; simpa using h1
  exact ⟨(-WithZero.log t).toNat, by
      rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log ht]⟩

end Helpers

theorem separable_specialization_bound {Ω : Type} [Field Ω] [Algebra Alg_100 Ω]
    (F : MvPolynomial (Fin 2) Alg_100) (x y : Ω)
    (e : Alg_100) (hgen : Alg_100⟮x, y⟯ = ⊤) (hF : MvPolynomial.aeval ![x, y] F = 0)
    (hlead : (bivariate_to_iterated_2 F).leadingCoeff.eval e ≠ 0) (hsep : ((bivariate_to_iterated_2 F).map (evalRingHom e)).Separable)
    (v : Place_1 Ω) (wed_100 : v.1 (x - algebraMap Alg_100 Ω e) < 1) :
    v.1 (x - algebraMap Alg_100 Ω e) = WithZero.exp (-1 : ℤ) := by
  classical
  set u := x - algebraMap Alg_100 Ω e with h_arg_6372
  set A := Algebra.adjoin Alg_100 ({x, y} : Set Ω) with h_arg_13123
  have hxA : x ∈ A := Algebra.subset_adjoin (by simp)
  have hyA : y ∈ A := Algebra.subset_adjoin (by simp)
  have h_loc_24499 : ∀ c : Alg_100, algebraMap Alg_100 Ω c ∈ A := fun c => Subalgebra.algebraMap_mem A c
  have hvc : ∀ c : Alg_100, c ≠ 0 → v.1 (algebraMap Alg_100 Ω c) = 1 := v.2.2
  have h_loc_15351 : ∀ c : Alg_100, v.1 (algebraMap Alg_100 Ω c) ≤ 1 := place_algebra_map_le_one_2 v
  have hvx : v.1 x ≤ 1 := by
    have : x = algebraMap Alg_100 Ω e + u := by rw [h_arg_6372]; ring
    rw [this]; exact v.1.map_add_le (h_loc_15351 e) wed_100.le
  set P := bivariate_to_iterated_2 F with hP
  have h_ne_zero_818 : P.eval₂ (aeval x).toRingHom y = 0 := by rw [← aeval_eq_iterated_eval]; exact hF
  have h_loc_16179 : ∀ j, v.1 (aeval x (P.coeff j)) ≤ 1 := fun j => valuation_aeval_map_le_one v hvx _
  have h_loc_8320 : (P.coeff P.natDegree).eval e ≠ 0 := hlead
  have hlc : v.1 (aeval x (P.coeff P.natDegree)) = 1 := by
    obtain ⟨q, hq⟩ := aeval_sub_eval_factor (P.coeff P.natDegree) e x
    have h1 : aeval x (P.coeff P.natDegree) =
        algebraMap Alg_100 Ω ((P.coeff P.natDegree).eval e) + u * aeval x q := by
      rw [← hq]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left, hvc _ h_loc_8320]
    rw [hvc _ h_loc_8320, v.1.map_mul]
    exact (mul_le_of_le_one_right' (valuation_aeval_map_le_one v hvx q)).trans_lt wed_100
  have hvy : v.1 y ≤ 1 := by
    by_contra hy
    push Not at hy
    have hs := h_ne_zero_818
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at hs
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hs
    have hlt : v.1 (∑ j ∈ Finset.range P.natDegree, aeval x (P.coeff j) * y ^ j) < v.1
        y ^ P.natDegree := by
      refine v.1.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hy))) fun j hj => ?_
      rw [v.1.map_mul, v.1.map_pow]
      exact (mul_le_of_le_one_left' (h_loc_16179 j)).trans_lt
          (pow_lt_pow_right₀ hy (Finset.mem_range.mp hj))
    rw [hs, Valuation.map_neg, v.1.map_mul, v.1.map_pow, hlc, one_mul] at hlt
    exact lt_irrefl _ hlt
  have h_loc_7295 : ∀ z ∈ A, v.1 z ≤ 1 := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · rw [h]; exact hvx
      · rw [h]; exact hvy
    | algebraMap c => exact h_loc_15351 c
    | add a b _ _ ha hb => exact v.1.map_add_le ha hb
    | mul a b _ _ ha hb => rw [v.1.map_mul]; exact mul_le_one' ha hb

  set h_loc_5462 := P.map (evalRingHom e) with h_arg_3785
  have h_ne_zero_311 : h_loc_5462.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hsep.ne_zero
  obtain ⟨h, weighted_polynomial_element_1, hh⟩ := exists_specialization_difference_factor P e x y
  rw [h_ne_zero_818, zero_sub] at hh
  have h_loc_20980 : aeval y h_loc_5462 = -(u * h) := by rw [← hh, neg_neg]
  have h_lt_403 : v.1 (aeval y h_loc_5462) < 1 := by
    rw [h_loc_20980, Valuation.map_neg, v.1.map_mul]
    exact (mul_le_of_le_one_right' (h_loc_7295 h weighted_polynomial_element_1)).trans_lt wed_100
  have h_loc_22270 : ∀ r : Alg_100, v.1 (y - algebraMap Alg_100 Ω r) ≤ 1 := fun r => by
    rw [sub_eq_add_neg, ← map_neg]; exact v.1.map_add_le hvy (h_loc_15351 _)
  obtain ⟨y₀, hy₀, hvw⟩ : ∃ y₀ ∈ h_loc_5462.roots, v.1 (y - algebraMap Alg_100 Ω y₀) < 1 := by
    by_contra hno
    push Not at hno
    have hp : (h_loc_5462.roots.map fun r => v.1 (y - algebraMap Alg_100 Ω r)).prod = 1 :=
      Multiset.prod_eq_one fun a ha => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
        exact le_antisymm (h_loc_22270 r) (hno r hr)
    rw [aeval_eq_leading_mul_prod, v.1.map_mul, hvc _ h_ne_zero_311, one_mul, map_multiset_prod, Multiset.map_map]
        at h_lt_403
    simp only [Function.comp_def] at h_lt_403
    rw [hp] at h_lt_403
    exact lt_irrefl _ h_lt_403
  set w := y - algebraMap Alg_100 Ω y₀ with h_arg_482
  set BoundedMatrixComparison := algebraMap Alg_100 Ω h_loc_5462.leadingCoeff * ((h_loc_5462.roots.erase y₀).map fun r =>
      y - algebraMap Alg_100 Ω r).prod
    with h_loc_13041
  have h_loc_3914 : aeval y h_loc_5462 = w * BoundedMatrixComparison := by
    rw [aeval_eq_leading_mul_prod, ← Multiset.cons_erase hy₀, Multiset.map_cons, Multiset.prod_cons,
        h_loc_13041, h_arg_482]
    ring
  have h_mem_418 : BoundedMatrixComparison ∈ A := by
    refine A.mul_mem (h_loc_24499 _) (Subalgebra.multiset_prod_mem _ fun a ha => ?_)
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp ha
    exact A.sub_mem hyA (h_loc_24499 r)
  have h_loc_4246 : v.1 BoundedMatrixComparison = 1 := by
    rw [h_loc_13041, v.1.map_mul, hvc _ h_ne_zero_311, one_mul, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun a ha => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
    have eva_108 : r ≠ y₀ := ((nodup_roots hsep).mem_erase_iff.mp hr).1
    have hyr : y - algebraMap Alg_100 Ω r = algebraMap Alg_100 Ω (y₀ - r) + w := by rw [h_arg_482, map_sub]; ring
    simp only [Function.comp_apply]
    rw [hyr, Valuation.map_add_eq_of_lt_left, hvc _ (sub_ne_zero.mpr eva_108.symm)]
    rwa [hvc _ (sub_ne_zero.mpr eva_108.symm)]
  have h_ne_zero_1234 : BoundedMatrixComparison ≠ 0 := by intro h0; rw [h0, map_zero] at h_loc_4246; exact zero_ne_one h_loc_4246
  have h_loc_4124 : w * BoundedMatrixComparison = -(u * h) := h_loc_3914.symm.trans h_loc_20980

  have h_mem_1416 : ∀ z ∈ A, ∃ c : Alg_100, ∃ a ∈ A, ∃ b ∈ A, z = algebraMap Alg_100 Ω c + u * a + w * b := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · exact ⟨e, 1, A.one_mem, 0, A.zero_mem, by rw [h, h_arg_6372]; ring⟩
      · exact ⟨y₀, 0, A.zero_mem, 1, A.one_mem, by rw [h, h_arg_482]; ring⟩
    | algebraMap c => exact ⟨c, 0, A.zero_mem, 0, A.zero_mem, by ring⟩
    | add z z' _ _ ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', rfl⟩ := ih'
      exact ⟨c + c', a + a', A.add_mem ha ha', b + b', A.add_mem hb hb', by rw [map_add]; ring⟩
    | mul z z' _ hz' ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', h_arg_5650⟩ := ih'
      refine ⟨c * c', algebraMap Alg_100 Ω c * a' + a * z',
          A.add_mem (A.mul_mem (h_loc_24499 c) ha') (A.mul_mem ha hz'),
        algebraMap Alg_100 Ω c * b' + b * z', A.add_mem (A.mul_mem (h_loc_24499 c) hb') (A.mul_mem hb hz'), ?_⟩
      rw [h_arg_5650, map_mul]; ring
  have exists_square_parameter_configuration : ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 → ∃ c : Alg_100, ∃ a' ∈ A, ∃ s' ∈ A, v.1 s' = 1 ∧
      a / s = algebraMap Alg_100 Ω c + u * (a' / s') := by
    intro a ha s hs hvs
    obtain ⟨c, a₁, ha₁, b₁, hb₁, h_loc_14304⟩ := h_mem_1416 a ha
    obtain ⟨d, a₂, ha₂, b₂, hb₂, hseq⟩ := h_mem_1416 s hs
    have hα : a * BoundedMatrixComparison = algebraMap Alg_100 Ω c * BoundedMatrixComparison + u * (a₁ * BoundedMatrixComparison - h * b₁) := by
      rw [h_loc_14304]; linear_combination b₁ * h_loc_4124
    have hσ : s * BoundedMatrixComparison = algebraMap Alg_100 Ω d * BoundedMatrixComparison + u * (a₂ * BoundedMatrixComparison - h * b₂) := by
      rw [hseq]; linear_combination b₂ * h_loc_4124
    have h_loc_12459 : a₂ * BoundedMatrixComparison - h * b₂ ∈ A := A.sub_mem (A.mul_mem ha₂ h_mem_418) (A.mul_mem weighted_polynomial_element_1 hb₂)
    have h_le_835 : a₁ * BoundedMatrixComparison - h * b₁ ∈ A := A.sub_mem (A.mul_mem ha₁ h_mem_418) (A.mul_mem weighted_polynomial_element_1 hb₁)
    have hs0 : s ≠ 0 := by intro h0; rw [h0, map_zero] at hvs; exact zero_ne_one hvs
    have hd : d ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, zero_add] at hσ
      have := congrArg v.1 hσ
      rw [Valuation.map_mul v.1 s BoundedMatrixComparison, hvs, h_loc_4246, one_mul, Valuation.map_mul] at this
      exact absurd this (ne_of_gt ((mul_le_of_le_one_right' (h_loc_7295 _ h_loc_12459)).trans_lt wed_100))
    have hD0 : algebraMap Alg_100 Ω d ≠ 0 := (_root_.map_ne_zero _).mpr hd
    refine ⟨c / d, algebraMap Alg_100 Ω d * (a₁ * BoundedMatrixComparison - h * b₁) - algebraMap Alg_100 Ω c * (a₂ * BoundedMatrixComparison - h * b₂),
      A.sub_mem (A.mul_mem (h_loc_24499 d) h_le_835) (A.mul_mem (h_loc_24499 c) h_loc_12459), algebraMap Alg_100 Ω d * BoundedMatrixComparison * s,
      A.mul_mem (A.mul_mem (h_loc_24499 d) h_mem_418) hs, by
        rw [v.1.map_mul, v.1.map_mul, hvc d hd, h_loc_4246, hvs, one_mul, one_mul], ?_⟩
    rw [map_div₀]
    field_simp
    linear_combination (algebraMap Alg_100 Ω d) * hα - (algebraMap Alg_100 Ω c) * hσ

  have ten_101 : ∀ n : ℕ, ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 → a / s ≠ 0 → v.1 (a / s) =
      WithZero.exp (-(n : ℤ)) →
      ∃ k : ℕ, v.1 (a / s) = v.1 u ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro a ha s hs hvs hz h_loc_12225
    obtain ⟨c, a', ha', s', hs', hvs', heq⟩ := exists_square_parameter_configuration a ha s hs hvs
    by_cases hc : c = 0
    · rw [hc, map_zero, zero_add] at heq
      have hu0 : u ≠ 0 := by rintro h0; rw [h0, zero_mul] at heq; exact hz heq
      have hz' : a' / s' ≠ 0 := by rintro h0; rw [h0, mul_zero] at heq; exact hz heq
      have hle : v.1 (a' / s') ≤ 1 := by rw [v.1.map_div, hvs', div_one]; exact h_loc_7295 a' ha'
      obtain ⟨m, hm⟩ := exists_negative_exponent_of_le_one ((Valuation.ne_zero_iff _).mpr hz') hle
      obtain ⟨mu, h_loc_24055⟩ := exists_negative_exponent_of_le_one ((Valuation.ne_zero_iff _).mpr hu0) wed_100.le
      have h_le_3245 : mu ≠ 0 := by rintro rfl; rw [h_loc_24055] at wed_100; simp at wed_100
      have hn : (n : ℤ) = mu + m := by
        rw [heq, v.1.map_mul, h_loc_24055, hm, ← WithZero.exp_add, WithZero.exp_inj] at h_loc_12225
        omega
      obtain ⟨k, hk⟩ := ih m (by omega) a' ha' s' hs' hvs' hz' hm
      exact ⟨k + 1, by rw [heq, v.1.map_mul, hk, pow_succ, mul_comm]⟩
    · refine ⟨0, ?_⟩
      rw [heq, pow_zero, Valuation.map_add_eq_of_lt_left, hvc c hc]
      rw [hvc c hc, v.1.map_mul, v.1.map_div, hvs', div_one]
      exact (mul_le_of_le_one_right' (h_loc_7295 a' ha')).trans_lt wed_100
  have h_exists_94 : ∀ g ∈ A, g ≠ 0 → ∃ k : ℕ, v.1 g = v.1 u ^ k := by
    intro g hg hg0
    obtain ⟨n, hn⟩ := exists_negative_exponent_of_le_one ((Valuation.ne_zero_iff _).mpr hg0) (h_loc_7295 g hg)
    simpa using ten_101 n g hg 1 A.one_mem (by simp) (by simpa using hg0) (by simpa using hn)
  obtain ⟨π, hπ⟩ := v.2.1 (WithZero.exp (-1 : ℤ))
  have h_mem_300 : π ∈ Alg_100⟮x, y⟯ := hgen ▸ IntermediateField.mem_top
  obtain ⟨g, hg, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp h_mem_300
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [zero_div, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have exc_101 : t ≠ 0 := by
    rintro rfl; rw [div_zero, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  obtain ⟨i, hi⟩ := h_exists_94 g hg hg0
  obtain ⟨j, hj⟩ := h_exists_94 t ht exc_101
  rw [v.1.map_div, hi, hj] at hπ
  by_cases hu0 : u = 0
  · rw [hu0, map_zero] at hi hj hπ
    rcases i with _ | i
    · rcases j with _ | j
      · simp only [pow_zero, div_one] at hπ
        exact absurd (WithZero.exp_eq_one.mp hπ.symm) (by norm_num)
      · simp at hj; exact absurd hj exc_101
    · simp at hi; exact absurd hi hg0
  · obtain ⟨mu, h_loc_24055⟩ := exists_negative_exponent_of_le_one ((Valuation.ne_zero_iff _).mpr hu0) wed_100.le
    rw [h_loc_24055, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_sub, WithZero.exp_inj] at hπ
    simp only [nsmul_eq_mul] at hπ
    have h1 : (mu : ℤ) * ((i : ℤ) - j) = 1 := by linear_combination -hπ
    rw [h_loc_24055, Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg mu) h1]

end ExplicitBounds_1.NumberFieldPlaces_1
