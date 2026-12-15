import P.MemWeightedTriangleIff_M20763

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.AdjoinedPolynomialGenerators

open w_arith.IntermediateFieldIndependence_2 w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle Polynomial Module

section MarkedSubalgebraFamily

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

theorem order_X_nonneg_of_ne_infty (h : Bou_101) (Q Pinf : Place_1 k (RatFunc k))
    (huniq : ∀ Q : Place_1 k (RatFunc k), Q.valuation_pow_degree_le_of_total_degree_le RatFunc.X = -1 → Q = Pinf) (hQ : Q ≠ Pinf) :
    0 ≤ Q.valuation_pow_degree_le_of_total_degree_le RatFunc.X := by
  have : IsCurveFunctionField k (RatFunc k) := (h.rational_field_condition_5 k).1
  rcases (h.rational_field_condition k).1 Q with ⟨c, hc⟩ | hX
  · have has_independent_restrictions : Q.finrank_le_sum_local_contributions 0 (RatFunc.X - algebraMap k (RatFunc k) c + algebraMap k (RatFunc k) c) :=
      h.to_add_valuation_1 k _ Q 0 _ _ (Or.inr (by rw [hc]; omega)) (Q.constant_regular_at_place h.field_algebra_condition c)
    rw [sub_add_cancel] at has_independent_restrictions
    exact (Q.filtration_iff_le_valuation RatFunc.X_ne_zero).mp has_independent_restrictions
  · exact absurd (huniq Q hX) hQ

variable {F : Type} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsCurveFunctionField k F]
  {a b : ℕ} {c : ℕ × ℕ → k}

theorem coprime_curve_degree_criterion (h : Bou_101) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : c (b, 0) ≠ 0) (hle : finrank (RatFunc k) F ≤ a) {y : F}
    (heq : y ^ a + ∑ p ∈ rank_preserving_evaluation_bound a b,
      algebraMap k F (c p) * algebraMap (RatFunc k) F RatFunc.X ^ p.1 * y ^ p.2 = 0) :
    ∃ P : Place_1 k F, P.valuation_pow_degree_le_of_total_degree_le (algebraMap (RatFunc k) F RatFunc.X) = -a ∧ P.valuation_pow_degree_le_of_total_degree_le y = -b ∧
      ∀ Q : Place_1 k F, Q ≠ P →
        Q.finrank_le_sum_local_contributions 0 (algebraMap (RatFunc k) F RatFunc.X) ∧ Q.finrank_le_sum_local_contributions 0 y := by
  classical
  have : IsCurveFunctionField k (RatFunc k) := (h.rational_field_condition_5 k).1
  set x := algebraMap (RatFunc k) F RatFunc.X with h_arg_1444
  have hx : x ≠ 0 := (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  obtain ⟨Pinf, h_le_1134, huniq⟩ := (h.rational_field_condition k).2.2
  obtain ⟨S, hS, hsum⟩ := h.finite_coefficient_condition k (RatFunc k) F Pinf
  have h_loc_11950 : ∀ Q : Place_1 k F,
      Q.valuation_pow_degree_le_of_total_degree_le x = (Q.exists_integral_tuple_nonvanishing (RatFunc k) : ℤ) * (Q.rank_preserving_evaluation_bound (RatFunc k)).valuation_pow_degree_le_of_total_degree_le RatFunc.X :=
    fun Q => h.algebra_extension_condition_1 k _ F Q _ RatFunc.X_ne_zero
  have hpos : 0 < finrank (RatFunc k) F := Module.finrank_pos
  obtain ⟨P, h_loc_14536, h_loc_2301⟩ : ∃ P ∈ S, 0 < P.exists_integral_tuple_nonvanishing (RatFunc k) := by
    by_contra hno
    have : ∑ Q ∈ S, Q.exists_integral_tuple_nonvanishing (RatFunc k) = 0 :=
      Finset.sum_eq_zero fun Q hQ => Nat.eq_zero_of_not_pos fun hp => hno ⟨Q, hQ, hp⟩
    omega
  set e := P.exists_integral_tuple_nonvanishing (RatFunc k) with h_arg_13085
  have hPx : P.valuation_pow_degree_le_of_total_degree_le x = -(e : ℤ) := by
    rw [h_loc_11950, (hS P).2 h_loc_14536, h_le_1134]
    ring
  have hrel := order_of_relation_at_pole h ha hb hab hc hx heq P (by omega)
  rw [hPx] at hrel
  have hdvd : a ∣ e := by
    have : (a : ℤ) ∣ ((b * e : ℕ) : ℤ) := ⟨-P.valuation_pow_degree_le_of_total_degree_le y, by push_cast; linarith⟩
    exact hab.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp this)
  have h_le_1115 : e ≤ finrank (RatFunc k) F :=
    hsum ▸ Finset.single_le_sum (f := fun Q : Place_1 k F => Q.exists_integral_tuple_nonvanishing (RatFunc k))
      (fun _ _ => Nat.zero_le _) h_loc_14536
  have he : e = a := le_antisymm (h_le_1115.trans hle) (Nat.le_of_dvd h_loc_2301 hdvd)
  refine ⟨P, by rw [hPx, he], ?_, fun Q hQ => ?_⟩
  · rw [he] at hrel
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    nlinarith
  · have hxQ : 0 ≤ Q.valuation_pow_degree_le_of_total_degree_le x := by
      rw [h_loc_11950]
      by_cases h_loc_24222 : Q.rank_preserving_evaluation_bound (RatFunc k) = Pinf
      · have h_lt_508 := (hS Q).1 h_loc_24222
        have h_loc_7251 : e + Q.exists_integral_tuple_nonvanishing (RatFunc k) ≤ finrank (RatFunc k) F := by
          rw [← hsum, h_arg_13085, ← Finset.sum_pair (Ne.symm hQ)]
          refine Finset.sum_le_sum_of_subset fun R hR => ?_
          rcases Finset.mem_insert.mp hR with rfl | hR
          · exact h_loc_14536
          · rw [Finset.mem_singleton.mp hR]
            exact h_lt_508
        have : Q.exists_integral_tuple_nonvanishing (RatFunc k) = 0 := by omega
        simp [this]
      · exact mul_nonneg (by positivity) (order_X_nonneg_of_ne_infty h _ Pinf huniq h_loc_24222)
    exact ⟨Or.inr hxQ, regular_of_order_nonneg h hx heq Q hxQ⟩

end MarkedSubalgebraFamily

section Generators

variable {k : Type} [Field k] {L : Type} [Field L] [Algebra (RatFunc k) L] [Algebra k L]
  [IsScalarTower k (RatFunc k) L]

theorem adjoin_eq_top_of_consecutive_orders (y : L) :
    IntermediateField.adjoin k {algebraMap (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y})
      RatFunc.X, IntermediateField.AdjoinSimple.gen (RatFunc k) y} = ⊤ := by
  set F := IntermediateField.adjoin (RatFunc k) {y}
  set x := algebraMap (RatFunc k) F RatFunc.X
  set A := IntermediateField.adjoin k {x, IntermediateField.AdjoinSimple.gen (RatFunc k) y}
  have hxA : Algebra.adjoin k {x} ≤ A.toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin k _ (by simp)))
  have exists_mvpolynomial_of_bivariate : ∀ q : k[X], algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) ∈ A := by
    intro q
    let φ : k[X] →ₐ[k] F :=
      (IsScalarTower.toAlgHom k (RatFunc k) F).comp (IsScalarTower.toAlgHom k k[X] (RatFunc k))
    have hφ : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) = aeval x q := by
      calc algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) = φ (aeval X q) := by
            rw [aeval_X_left_apply]
            rfl
        _ = aeval (φ X) q := (aeval_algHom_apply φ X q).symm
        _ = aeval x q := by simp [φ, x, RatFunc.algebraMap_X]
    rw [hφ]
    exact hxA (aeval_mem_adjoin_singleton k x)
  have hK : ∀ f : RatFunc k, algebraMap (RatFunc k) F f ∈ A := by
    intro f
    rw [← RatFunc.num_div_denom f, map_div₀]
    exact A.div_mem (exists_mvpolynomial_of_bivariate _) (exists_mvpolynomial_of_bivariate _)
  rw [eq_top_iff]
  rintro ⟨z, hz⟩ -
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact IntermediateField.subset_adjoin k _ (Or.inr rfl)
  | algebraMap f => exact hK f
  | add w₁ w₂ _ _ h₁ h₂ => exact A.add_mem h₁ h₂
  | inv w _ h₁ => exact A.inv_mem h₁
  | mul w₁ w₂ _ _ h₁ h₂ => exact A.mul_mem h₁ h₂

end Generators

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.AdjoinedPolynomialGenerators

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

open w_arith.IntermediateFieldIndependence_2 AdjoinedPolynomialGenerators Polynomial Module

theorem scheme_valuation_condition_1 : number_field_abs_growth_condition := by
  intro h k _ _ _ a b c ha hb hab hc
  have : IsCurveFunctionField k (RatFunc k) := (h.rational_field_condition_5 k).1
  set p : (RatFunc k)[X] := X ^ a + ∑ q ∈ rank_preserving_evaluation_bound a b,
    C (algebraMap k (RatFunc k) (c q) * RatFunc.X ^ q.1) * X ^ q.2 with hp
  have exists_weighted_homogeneous_monic_relation : (∑ q ∈ rank_preserving_evaluation_bound a b,
      C (algebraMap k (RatFunc k) (c q) * RatFunc.X ^ q.1) * (X : (RatFunc k)[X]) ^ q.2).degree
        < (a : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro q hq
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _)
      (by exact_mod_cast (mem_weighted_triangle_iff.mp hq).1.2)
  have hpdeg : p.degree = a := by
    rw [hp, degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, degree_zero] at hpdeg
    exact WithBot.bot_ne_coe hpdeg
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (RatFunc k)) p
    (by rw [hpdeg]; exact_mod_cast (by omega : a ≠ 0))
  have hint : IsIntegral (RatFunc k) y := Algebra.IsIntegral.isIntegral y
  have : FiniteDimensional (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : IsCurveFunctionField k (IntermediateField.adjoin (RatFunc k) {y}) :=
    h.coefficient_algebra_condition k (RatFunc k) _
  set y' := IntermediateField.AdjoinSimple.gen (RatFunc k) y
  have hpy : aeval y' p = 0 := by
    apply (algebraMap (IntermediateField.adjoin (RatFunc k) {y})
      (AlgebraicClosure (RatFunc k))).injective
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen, hy, map_zero]
  have heq : y' ^ a + ∑ q ∈ rank_preserving_evaluation_bound a b, algebraMap k _ (c q) *
      algebraMap (RatFunc k) _ RatFunc.X ^ q.1 * y' ^ q.2 = 0 := by
    rw [← hpy, hp]
    simp [map_sum, IsScalarTower.algebraMap_apply k (RatFunc k)
      (IntermediateField.adjoin (RatFunc k) {y})]
  have hle : finrank (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y}) ≤ a := by
    rw [IntermediateField.adjoin.finrank hint]
    exact natDegree_le_of_degree_le ((minpoly.degree_le_of_ne_zero _ y hp0 hy).trans hpdeg.le)
  obtain ⟨P, hPx, h_loc_15097, hreg⟩ := coprime_curve_degree_criterion h (by omega) (by omega) hab hc hle heq
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, y', P,
    ⟨by rw [bivariate_evaluation_expansion]; exact heq, adjoin_eq_top_of_consecutive_orders y, ⟨hPx, h_loc_15097⟩, hreg⟩⟩

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
