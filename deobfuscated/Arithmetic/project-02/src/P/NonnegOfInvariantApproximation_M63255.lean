import P.PairedIntegralsEqDiagonal_M73269

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace has_discrete_valuation

variable {k : Type} [Field k]

theorem order_eq_of_first_nonzero {s : k⸨X⸩} {m : ℤ} (hm : s.coeff m ≠ 0) (hlt : ∀ n < m, s.coeff n = 0) :
    s.order = m := by
  have hs : s ≠ 0 := by rintro rfl; simp at hm
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hm) ?_
  by_contra h
  rw [not_le] at h
  exact hs (HahnSeries.coeff_order_eq_zero.1 (hlt _ h))

theorem zero_or_positive_order {s : k⸨X⸩} (hs : ∀ n ≤ 0, s.coeff n = 0) : s = 0 ∨ 1 ≤ s.order := by
  by_cases h : s = 0
  · exact Or.inl h
  · right
    by_contra h'
    rw [not_le] at h'
    exact h (HahnSeries.coeff_order_eq_zero.1 (hs _ (by omega)))

theorem coeff_aeval_inverse_monomial (q : k[X]) (n : ℤ) :
    (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).coeff n =
      if n ≤ 0 then q.coeff (-n).toNat else 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial i r =>
    rw [aeval_monomial, HahnSeries.single_pow, LaurentSeries.algebraMap_apply,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single, coeff_monomial]
    simp only [smul_neg, nsmul_eq_mul, mul_one, one_pow, smul_eq_mul]
    by_cases h1 : n = -(i : ℤ)
    · subst h1
      simp
    · simp only [h1, ↓reduceIte, mul_zero]
      by_cases h2 : n ≤ 0
      · have h3 : i ≠ (-n).toNat := by omega
        simp [h2, h3]
      · simp [h2]

theorem order_aeval_inverse_monomial {q : k[X]} (hq : q ≠ 0) :
    aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q ≠ 0 ∧
      (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).order = -(q.natDegree : ℤ) := by
  have hc : (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).coeff (-(q.natDegree : ℤ)) ≠ 0 := by
    have h0 : -(q.natDegree : ℤ) ≤ 0 := by omega
    simp only [coeff_aeval_inverse_monomial, h0, ↓reduceIte]
    simpa using hq
  refine ⟨fun h => by rw [h] at hc; simp at hc, order_eq_of_first_nonzero hc fun n hn => ?_⟩
  rw [coeff_aeval_inverse_monomial]
  split_ifs with h
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rfl

theorem exists_convergent_approximating_family (s : k⸨X⸩) (M : ℕ) (hs : ∀ n < -(M : ℤ), s.coeff n = 0) :
    ∃ P : k[X], ∀ n ≤ 0, (s - aeval (HahnSeries.single (-1 : ℤ) (1 : k)) P).coeff n = 0 := by
  refine ⟨∑ i ∈ Finset.range (M + 1), monomial i (s.coeff (-(i : ℤ))), fun n hn => ?_⟩
  rw [HahnSeries.coeff_sub, coeff_aeval_inverse_monomial, finsetSum_coeff]
  simp only [hn, ↓reduceIte, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · have : -(((-n).toNat : ℕ) : ℤ) = n := by omega
    rw [this, sub_self]
  · rw [Finset.mem_range] at h
    rw [hs n (by omega), sub_zero]

theorem order_add_eq_of_negative_order {a b : k⸨X⸩} (ha : ∀ n < 0, a.coeff n = 0) (hb : b ≠ 0) (hbo : b.order < 0) :
    (a + b).order = b.order := by
  refine order_eq_of_first_nonzero ?_ fun n hn => ?_
  · rw [HahnSeries.coeff_add, ha _ hbo, zero_add]
    exact mt HahnSeries.coeff_order_eq_zero.1 hb
  · rw [HahnSeries.coeff_add, ha _ (by omega), HahnSeries.coeff_eq_zero_of_lt_order hn, add_zero]

def nonneg_of_invariant_approximation : Subring k⸨X⸩ where
  carrier := {s | 0 ≤ s.order}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    by_cases h : a + b = 0
    · simp [h]
    · exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  mul_mem' := by
    intro a b ha hb
    by_cases h1 : a = 0
    · simp [h1]
    by_cases h2 : b = 0
    · simp [h2]
    show 0 ≤ (a * b).order
    rw [HahnSeries.order_mul h1 h2]
    exact add_nonneg ha hb
  neg_mem' := by
    intro a ha
    show 0 ≤ (-a).order
    rw [HahnSeries.order_neg]
    exact ha

def transported_valuation_subring {K : Type} [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) : ValuationSubring K where
  toSubring := (nonneg_of_invariant_approximation (k := k)).comap j.toRingHom
  mem_or_inv_mem' := by
    intro f
    by_cases h : 0 ≤ (j f).order
    · exact Or.inl h
    · right
      rw [not_le] at h
      have hf : j f ≠ 0 := by
        intro h0
        rw [h0, HahnSeries.order_zero] at h
        exact lt_irrefl _ h
      show 0 ≤ (j.toRingHom f⁻¹).order
      change 0 ≤ (j f⁻¹).order
      rw [map_inv₀]
      have := HahnSeries.order_mul hf (inv_ne_zero hf)
      rw [mul_inv_cancel₀ hf, HahnSeries.order_one] at this
      omega

theorem mem_valuation_submodule_iff_order_nonneg {K : Type} [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (f : K) :
    f ∈ transported_valuation_subring j ↔ 0 ≤ (j f).order := Iff.rfl

end has_discrete_valuation

theorem number_field_valuation_bound_5 : valuation_exception_condition := by
  intro E exists_spanning_field_generators homogeneous_system_of_integral_extension rev k K _ _ _ _ g G x y hG hH
  classical
  obtain ⟨h2, hsep, exists_weighted_homogeneous_monic_relation, c, hc⟩ := id hG
  have hne_106 : G ≠ 0 := by
    rintro rfl
    simp at exists_weighted_homogeneous_monic_relation
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero, leadingCoeff_eq_zero] at hc
    exact hne_106 hc
  have h_loc_9470 : 0 < G.natDegree := by omega
  obtain ⟨h_arg_5773, h_loc_21288, h_mem_2352⟩ := rev k K g G hG
  have h_le_7456 := h_mem_2352 x y hH
  have exi_115 : (reflect (2 * g + 2) G).eval 0 = c * c := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (by omega), Nat.sub_zero, ← exists_weighted_homogeneous_monic_relation, ← hc]
    rfl
  obtain ⟨jp, h_arg_1909, h_arg_7357, h_arg_11245, -⟩ :=
    homogeneous_system_of_integral_extension k K _ _ _ h2 h_arg_5773 h_loc_21288 h_le_7456 0 c hc0 (by rw [exi_115]; ring)
  obtain ⟨wei_130, h_lt_1037, h_arg_5243, h_arg_12455, -⟩ :=
    homogeneous_system_of_integral_extension k K _ _ _ h2 h_arg_5773 h_loc_21288 h_le_7456 0 (-c) (neg_ne_zero.mpr hc0) (by rw [exi_115]; ring)
  set T : k⸨X⸩ := HahnSeries.single (-1 : ℤ) 1 with hT
  have hx0 : x ≠ 0 := fun h => hH.1 (h ▸ isAlgebraic_zero)
  have h_loc_21124 : (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) * T = 1 := by
    rw [hT, HahnSeries.single_mul_single]
    simp
  have jx : ∀ j : K →ₐ[k] k⸨X⸩, j x⁻¹ = algebraMap k _ 0 + HahnSeries.single 1 1 → j x = T := by
    intro j hj
    rw [map_zero, zero_add] at hj
    have h1 : j x * j x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    rw [hj] at h1
    calc j x = j x * (HahnSeries.single 1 1 * T) := by rw [h_loc_21124, mul_one]
      _ = T := by rw [← mul_assoc, h1, one_mul]
  have h_loc_19432 := jx jp h_arg_1909
  have h_loc_23817 := jx wei_130 h_lt_1037
  have h_loc_15918 : ∀ j : K →ₐ[k] k⸨X⸩, j x = T → ∀ p : k[X], j (aeval x p) = aeval T p := by
    intro j h p
    rw [← Polynomial.aeval_algHom_apply, h]
  set y' := y / x ^ (g + 1) with hy'
  have h_loc_7969 : y = x ^ (g + 1) * y' := by
    rw [hy']
    field_simp
  have hsq : ∀ j : K →ₐ[k] k⸨X⸩, j x⁻¹ = algebraMap k _ 0 + HahnSeries.single 1 1 →
      j y' ^ 2 = aeval (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) (reflect (2 * g + 2) G) := by
    intro j hj
    rw [← map_pow, h_le_7456.2.1, ← Polynomial.aeval_algHom_apply, hj, map_zero, zero_add]
  have projection_intertwines_matrix : jp y' = -wei_130 y' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hsq jp h_arg_1909).trans (hsq wei_130 h_lt_1037).symm) with h | h
    · exfalso
      have h' := congrArg (fun s : k⸨X⸩ => s.coeff 0) h
      simp only [h_arg_11245, h_arg_12455] at h'
      have h_lt_1297 : (2 : k) * c = 0 := by linear_combination h'
      rcases mul_eq_zero.mp h_lt_1297 with h3 | h3
      · exact h2 h3
      · exact hc0 h3
    · exact h
  have h_loc_14892 : wei_130 y = T ^ (g + 1) * wei_130 y' := by rw [h_loc_7969, map_mul, map_pow, h_loc_23817]
  have invariant_eval_translate : jp y = -wei_130 y := by rw [h_loc_14892, h_loc_7969, map_mul, map_pow, h_loc_19432, projection_intertwines_matrix, mul_neg]
  have h_ne_zero_1040 : wei_130 y' ≠ 0 := by
    intro h
    rw [h] at h_arg_12455
    simp only [HahnSeries.coeff_zero] at h_arg_12455
    exact hc0 (neg_eq_zero.mp h_arg_12455.symm)
  have adj_101 : T ≠ 0 := by simp [hT]
  have h_loc_3358 : T.order = -1 := HahnSeries.order_single one_ne_zero
  have h_le_6533 : wei_130 y ≠ 0 := by
    rw [h_loc_14892]
    exact mul_ne_zero (pow_ne_zero _ adj_101) h_ne_zero_1040
  have h_loc_3320 : (wei_130 y).order = -((g : ℤ) + 1) := by
    rw [h_loc_14892, HahnSeries.order_mul (pow_ne_zero _ adj_101) h_ne_zero_1040, HahnSeries.order_pow, h_loc_3358, h_arg_5243]
    simp
  have h_inj_174 : Function.Injective wei_130 := wei_130.toRingHom.injective
  have h_inj_49 : Function.Injective jp := jp.toRingHom.injective
  obtain ⟨-, -, hrep⟩ := exists_spanning_field_generators k K G x y h2 hsep h_loc_9470 hH
  let S := Algebra.adjoin k {x}
  let IC := integralClosure S K
  let V := has_discrete_valuation.transported_valuation_subring wei_130
  let ideal_zero_locus : Subalgebra k K :=
    { toSubsemiring := V.toSubring.toSubsemiring
      algebraMap_mem' := fun a => by
        show 0 ≤ (wei_130 (algebraMap k K a)).order
        rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C] }
  let R : Subalgebra k K := IC.restrictScalars k ⊓ ideal_zero_locus
  have field_algebra_condition_4 : ∀ f, f ∈ R ↔ IsIntegral S f ∧ 0 ≤ (wei_130 f).order := fun f => Iff.rfl
  have h_loc_7028 : ∀ p q : k[X], wei_130 (aeval x p + aeval x q * y) = aeval T p + aeval T q * wei_130 y := by
    intro p q
    rw [map_add, map_mul, h_loc_15918 wei_130 h_loc_23817, h_loc_15918 wei_130 h_loc_23817]
  have h_loc_6155 : ∀ p q : k[X], jp (aeval x p + aeval x q * y) =
      wei_130 (aeval x p + aeval x q * y) + HahnSeries.C (-2 : k) * (aeval T q * wei_130 y) := by
    intro p q
    rw [h_loc_7028, map_add, map_mul, h_loc_15918 jp h_loc_19432, h_loc_15918 jp h_loc_19432, invariant_eval_translate]
    simp only [map_neg, map_ofNat]
    ring
  have hC : (HahnSeries.C (-2 : k) : k⸨X⸩) ≠ 0 := by
    intro h
    rw [map_eq_zero_iff _ HahnSeries.C_injective, neg_eq_zero] at h
    exact h2 h
  have h_loc_24593 : ∀ p q : k[X], q ≠ 0 → 0 ≤ (wei_130 (aeval x p + aeval x q * y)).order →
      (jp (aeval x p + aeval x q * y)).order = -((q.natDegree : ℤ) + g + 1) := by
    intro p q hq hV
    obtain ⟨h_ne_zero_368, hQ⟩ := has_discrete_valuation.order_aeval_inverse_monomial hq
    have hB0 : HahnSeries.C (-2 : k) * (aeval T q * wei_130 y) ≠ 0 :=
      mul_ne_zero hC (mul_ne_zero h_ne_zero_368 h_le_6533)
    have h_loc_490 : (HahnSeries.C (-2 : k) * (aeval T q * wei_130 y)).order =
        -((q.natDegree : ℤ) + g + 1) := by
      rw [HahnSeries.order_mul hC (mul_ne_zero h_ne_zero_368 h_le_6533), HahnSeries.order_mul h_ne_zero_368 h_le_6533,
        HahnSeries.order_C, hQ, h_loc_3320]
      ring
    rw [h_loc_6155, has_discrete_valuation.order_add_eq_of_negative_order (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order
      (by omega)) hB0 (by rw [h_loc_490]; omega), h_loc_490]
  have h_loc_9146 : ∀ f ∈ R, (jp f).order = 0 ∨ (jp f).order ≤ -((g : ℤ) + 1) := by
    intro f hf
    obtain ⟨hI, hV⟩ := (field_algebra_condition_4 f).1 hf
    obtain ⟨p, q, rfl⟩ := ((hrep f).2).1 hI
    by_cases hq : q = 0
    · left
      subst hq
      rw [h_loc_6155, h_loc_7028] at *
      simp only [map_zero, zero_mul, mul_zero, add_zero] at hV ⊢
      refine le_antisymm ?_ hV
      by_cases hp : p = 0
      · simp [hp]
      · rw [(has_discrete_valuation.order_aeval_inverse_monomial hp).2]
        omega
    · right
      rw [h_loc_24593 p q hq hV]
      omega
  have hu : ∀ i : ℕ, ∃ u ∈ R, (jp u).order = -((i : ℤ) + g + 1) ∧ u ≠ 0 ∧
      ∀ n ≤ 0, (wei_130 u).coeff n = 0 := by
    intro i
    have h_loc_15161 : (X ^ i : k[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    obtain ⟨h_ne_zero_368, hQ⟩ := has_discrete_valuation.order_aeval_inverse_monomial h_loc_15161
    have hs : ∀ n < -((i + g + 1 : ℕ) : ℤ), (aeval T (X ^ i : k[X]) * wei_130 y).coeff n = 0 := by
      intro n hn
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [HahnSeries.order_mul h_ne_zero_368 h_le_6533, hQ, natDegree_X_pow, h_loc_3320]
      push_cast at hn
      omega
    obtain ⟨P, hP⟩ := has_discrete_valuation.exists_convergent_approximating_family _ _ hs
    have h_loc_8962 : wei_130 (aeval x (-P) + aeval x (X ^ i : k[X]) * y) =
        aeval T (X ^ i : k[X]) * wei_130 y - aeval T P := by
      rw [h_loc_7028, map_neg]
      ring
    have h_loc_16179 : ∀ n ≤ 0, (wei_130 (aeval x (-P) + aeval x (X ^ i : k[X]) * y)).coeff n = 0 := by
      rw [h_loc_8962]
      exact hP
    have hV : 0 ≤ (wei_130 (aeval x (-P) + aeval x (X ^ i : k[X]) * y)).order := by
      rcases has_discrete_valuation.zero_or_positive_order h_loc_16179 with h | h
      · rw [h, HahnSeries.order_zero]
      · omega
    have ho := h_loc_24593 (-P) (X ^ i) h_loc_15161 hV
    rw [natDegree_X_pow] at ho
    refine ⟨_, (field_algebra_condition_4 _).2 ⟨(hrep _).2.2 ⟨-P, X ^ i, rfl⟩, hV⟩, ho, ?_, h_loc_16179⟩
    intro h0
    rw [h0, map_zero, HahnSeries.order_zero] at ho
    omega
  obtain ⟨u, h_mem_55, -, hu0, h_arg_10925⟩ := hu 0
  have h_ne_zero_1127 : wei_130 u ≠ 0 := fun h => hu0 (h_inj_174 (h.trans (map_zero wei_130).symm))
  have hu1 : 1 ≤ (wei_130 u).order := (has_discrete_valuation.zero_or_positive_order h_arg_10925).resolve_left h_ne_zero_1127
  have h_loc_12400 : ∀ z : K, IsIntegral S z → ∃ N : ℕ, u ^ N * z ∈ R := by
    intro z hz
    refine ⟨(-(wei_130 z).order).toNat, (field_algebra_condition_4 _).2 ⟨(((field_algebra_condition_4 u).1 h_mem_55).1.pow _).mul hz, ?_⟩⟩
    by_cases h_loc_8439 : z = 0
    · simp [h_loc_8439]
    have h_loc_6635 : wei_130 z ≠ 0 := fun h => h_loc_8439 (h_inj_174 (h.trans (map_zero wei_130).symm))
    rw [map_mul, map_pow, HahnSeries.order_mul (pow_ne_zero _ h_ne_zero_1127) h_loc_6635, HahnSeries.order_pow,
      nsmul_eq_mul]
    have hN := Int.self_le_toNat (-(wei_130 z).order)
    nlinarith
  have h_loc_19293 : ∀ f : K, ∃ c ∈ R, c ≠ 0 ∧ c * f ∈ R := by
    intro f
    obtain ⟨p, q, s, hs0, pairing_sub_left⟩ := (hrep f).1
    have h_mem_2399 : IsIntegral S (aeval x s) := (hrep _).2.2 ⟨s, 0, by simp⟩
    have hfI : IsIntegral S (f * aeval x s) := (hrep _).2.2 ⟨p, q, pairing_sub_left⟩
    obtain ⟨exists_symplectic_action_with_shift, h1⟩ := h_loc_12400 _ h_mem_2399
    obtain ⟨N2, h2'⟩ := h_loc_12400 _ hfI
    have h_ne_zero_1215 : aeval x s ≠ 0 := fun h => hH.1 ⟨s, hs0, h⟩
    refine ⟨u ^ (exists_symplectic_action_with_shift + N2) * aeval x s, ?_, ?_, ?_⟩
    · have : u ^ (exists_symplectic_action_with_shift + N2) * aeval x s = u ^ N2 * (u ^ exists_symplectic_action_with_shift * aeval x s) := by ring
      rw [this]
      exact R.mul_mem (R.pow_mem h_mem_55 _) h1
    · exact mul_ne_zero (pow_ne_zero _ hu0) h_ne_zero_1215
    · have : u ^ (exists_symplectic_action_with_shift + N2) * aeval x s * f = u ^ exists_symplectic_action_with_shift * (u ^ N2 * (f * aeval x s)) := by ring
      rw [this]
      exact R.mul_mem (R.pow_mem h_mem_55 _) h2'
  have : IsFractionRing R K := IsFractionRing.of_field R K fun z => by
    obtain ⟨c, hc, hc0, hcz⟩ := h_loc_19293 z
    refine ⟨⟨c * z, hcz⟩, ⟨c, hc⟩, ?_⟩
    change z = c * z / c
    field_simp
  have h_loc_21806 : IsIntegrallyClosed R := by
    rw [isIntegrallyClosed_iff K]
    intro z hz
    have hzV : IsIntegral V z :=
      IsIntegral.map_of_comp_eq (RingHom.codRestrict (R.val : R →ₐ[k] K).toRingHom V
        fun r => ((field_algebra_condition_4 r.1).1 r.2).2) (RingHom.id K) (by ext; rfl) hz
    have hzI : IsIntegral IC z :=
      IsIntegral.map_of_comp_eq (RingHom.codRestrict (R.val : R →ₐ[k] K).toRingHom IC
        fun r => ((field_algebra_condition_4 r.1).1 r.2).1) (RingHom.id K) (by ext; rfl) hz
    have h_mem_158 : IsIntegral S z := isIntegral_trans (A := IC) z hzI
    obtain ⟨w, hw⟩ := (isIntegrallyClosed_iff K).1 (inferInstance : IsIntegrallyClosed V) hzV
    have h_le_1302 : 0 ≤ (wei_130 z).order := by
      rw [← hw]
      exact w.2
    exact ⟨⟨z, (field_algebra_condition_4 z).2 ⟨h_mem_158, h_le_1302⟩⟩, rfl⟩
  let A : Subalgebra k k⸨X⸩ := R.map jp
  have hA : ∀ f ∈ A, f.order = 0 ∨ f.order ≤ -((g : ℤ) + 1) := by
    rintro f ⟨r, hr, rfl⟩
    exact h_loc_9146 r hr
  refine (E.local_section_differential k K g jp A ⟨fun f hf => ?_, ?_⟩
    (IsIntegrallyClosed.of_equiv (Subalgebra.equivMapOfInjective R jp h_inj_49).toRingEquiv)
    ⟨?_, fun f => ?_⟩).1
  · rcases hA f hf with h | h <;> omega
  · have h_loc_4613 : {n : ℕ | ∀ f ∈ A, f.order ≠ -n} = (Finset.Icc 1 g : Set ℕ) := by
      ext n
      simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc]
      constructor
      · intro h
        constructor
        · by_contra h0
          have hn : n = 0 := by omega
          apply h 1 A.one_mem
          simp [hn]
        · by_contra hn
          obtain ⟨v, h_mem_2323, hvo, -⟩ := hu (n - (g + 1))
          apply h (jp v) ⟨v, h_mem_2323, rfl⟩
          rw [hvo]
          omega
      · rintro ⟨h1, h2⟩ f hf
        rcases hA f hf with h | h <;> omega
    rw [h_loc_4613, Set.encard_coe_eq_coe_finsetCard]
    simp
  · rintro _ ⟨r, -, rfl⟩
    exact ⟨r, rfl⟩
  · obtain ⟨c, hc, hc0, hcf⟩ := h_loc_19293 f
    refine ⟨jp c, ⟨c, hc, rfl⟩, fun h => hc0 (h_inj_49 (h.trans (map_zero jp).symm)), ?_⟩
    rw [← map_mul]
    exact ⟨c * f, hcf, rfl⟩

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
