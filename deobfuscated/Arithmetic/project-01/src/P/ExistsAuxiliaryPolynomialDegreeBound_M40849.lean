import P.ExistsLipschitzRemainder_M43994

namespace E291425
variable {k Φ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [IsCurveFunctionField k Φ]

def exists_auxiliary_polynomial_degree_bound {r : ℕ} (D : Derivation k Φ Φ) (m : Fin r → Φ) : Φ :=
  (Matrix.of fun i j : Fin r => D^[i] (m j)).det

theorem wronskian_ne_zero_of_linear_independent {D : Derivation k Φ Φ} (hD : D ≠ 0) {r : ℕ} {m : Fin r → Φ}
    (hm : LinearIndependent k m) : exists_auxiliary_polynomial_degree_bound D m ≠ 0 := by
  have key : ∀ g : Fin r → Φ, (∀ i < r, ∑ j, D^[i] (m j) * g j = 0) → g = 0 := by
    induction r with
    | zero => exact fun g _ => Subsingleton.elim _ _
    | succ r ih =>
      have h0 : ∀ g : Fin (r + 1) → Φ, g 0 = 0 → (∀ i < r, ∑ j, D^[i] (m j) * g j = 0) → g = 0 :=
        fun g symmetric_shear_conjugation h => funext (Fin.cases symmetric_shear_conjugation (congrFun (ih (hm.comp _ (Fin.succ_injective r))
          (fun j => g j.succ) fun i hi => by simpa [Fin.sum_univ_succ, symmetric_shear_conjugation] using h i hi)))
      intro g h
      refine h0 g (by_contra fun symmetric_shear_conjugation => ?_) fun i hi => h i (by omega)
      have h1 : ∀ i < r + 1, ∑ j, D^[i] (m j) * (g j / g 0) = 0 := fun i hi => by
        simp [← mul_div_assoc, ← Finset.sum_div, h i hi]
      choose c hc using fun j => (derivation_eq_zero_iff_constant hD _).1 (congrFun (h0 (fun j => D (g j / g 0))
        (by simp [symmetric_shear_conjugation]) fun i hi => by
          have h2 := congrArg D (h1 i (by omega))
          have h3 := h1 (i + 1) (by omega)
          simp only [Function.iterate_succ_apply', mul_comm (D _)] at h3
          simpa only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, h3,
            add_zero, map_zero] using h2) j)
      have h2 := Fintype.linearIndependent_iff.1 hm c (by
        simpa [hc, Algebra.smul_def, mul_comm] using h1 0 (by omega)) 0
      simpa [h2, symmetric_shear_conjugation] using hc 0
  intro h
  obtain ⟨g, symmetric_shear_conjugation, hg⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  exact symmetric_shear_conjugation (key g fun i hi => congrFun hg ⟨i, hi⟩)

omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem trilinear_form_smul {r : ℕ} (D : Derivation k Φ Φ) (g a : Φ) (m : Fin r → Φ) :
    exists_auxiliary_polynomial_degree_bound (g • D) (a • m) = a ^ r * g ^ r.choose 2 * exists_auxiliary_polynomial_degree_bound D m := by
  have key : ∀ i : ℕ, ∃ c : ℕ → Φ, c i = a * g ^ i ∧ (∀ l, i < l → c l = 0) ∧
      ∀ u, (g • D)^[i] (a * u) = ∑ l ∈ Finset.range (i + 1), c l * D^[l] u := by
    intro i
    induction i with
    | zero => exact ⟨fun l => if l = 0 then a else 0, by simp, fun l hl => if_neg hl.ne', by simp⟩
    | succ i ih =>
      obtain ⟨c, h1, h2, h3⟩ := ih
      refine ⟨fun l => g * D (c l) + g * l.casesOn 0 c, by simp [h1, h2]; ring, ?_, fun u => ?_⟩
      · rintro (_ | l) hl
        · omega
        · simp [h2 (l + 1) (by omega), h2 l (by omega)]
      · simp only [add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_range_succ, Finset.sum_range_succ' _ (i + 1), h2 _ i.lt_succ_self,
          Function.iterate_succ_apply', h3, map_sum]
        simp only [map_zero, mul_zero, zero_mul, add_zero, Nat.rec_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Function.iterate_succ_apply', Derivation.smul_apply, Derivation.leibniz,
          smul_eq_mul]
        ring
  choose c h1 h2 h3 using key
  have h4 : (Matrix.of fun i j : Fin r => (g • D)^[i] ((a • m) j)) =
      (Matrix.of fun i l : Fin r => c i l) * Matrix.of fun i j : Fin r => D^[i] (m j) := by
    ext i j
    refine (h3 i (m j)).trans ((Finset.sum_subset (Finset.range_subset_range.2 i.2)
      fun l _ hl => ?_).trans (Finset.sum_range _))
    rw [h2 i l (by simpa using hl), zero_mul]
  rw [exists_auxiliary_polynomial_degree_bound, h4, Matrix.det_mul, Matrix.det_of_isLowerTriangular
    (Matrix.of fun i l : Fin r => c i l) fun i j h => h2 i j h]
  simp only [Matrix.of_apply, h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum, exists_auxiliary_polynomial_degree_bound]
  rw [← Finset.sum_range fun i => i, Finset.sum_range_id, Nat.choose_two_right]

omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem wronskian_order_bound {r : ℕ} (v : Place_1 k Φ) (D : Derivation k Φ Φ) (m : Fin r → Φ) (n : Fin r → ℤ)
    (hm : ∀ j, v.domain_vector_condition (m j) (n j)) (hD : ∀ j u, v.domain_vector_condition u (n j) → v.domain_vector_condition (D u) (n j)) :
    v.domain_vector_condition (exists_auxiliary_polynomial_degree_bound D m) (∑ j, n j) := by
  have h : ∀ (i : ℕ) j, v.domain_vector_condition (D^[i] (m j)) (n j) := fun i j => by
    induction i with
    | zero => exact hm j
    | succ i ih => exact Function.iterate_succ_apply' D i _ ▸ hD j _ ih
  rw [exists_auxiliary_polynomial_degree_bound, Matrix.det_apply']
  refine Place_1.domain_vector_condition.pol_100 fun σ _ => ?_
  simpa using (v.constant_regular_at_place ((Equiv.Perm.sign σ : ℤ) : k)).mul
    (Place_1.domain_vector_condition.witt_filtration_finset_prod (s := Finset.univ) fun j _ => h (σ j) j)

theorem auxiliary_degree_and_valuation_bound (v : Place_1 k Φ) {D : Derivation k Φ Φ} (hD : D ≠ 0) {r : ℕ} {m : Fin r → Φ}
    (hm : exists_auxiliary_polynomial_degree_bound D m ≠ 0) : (∀ n, (∀ j, v.domain_vector_condition (m j) n) → r * n + r.choose 2 * v.exists_derivation_prescribed_orders D ≤ v.valuation_pow_degree_le_of_total_degree_le (exists_auxiliary_polynomial_degree_bound D m)) ∧
      ∑ j, v.valuation_pow_degree_le_of_total_degree_le (m j) + r.choose 2 * (v.exists_derivation_prescribed_orders D - 1) ≤ v.valuation_pow_degree_le_of_total_degree_le (exists_auxiliary_polynomial_degree_bound D m) := by
  have t0 := v.valuation_gap_ne_zero
  have d0 := (v.pole_order_interpolation_bound hD (u := v.eventually_norm_sub_fderiv_le_second_variable) (by simp)).1
  have key : ∀ g a : Φ, g ≠ 0 → a ≠ 0 → ∀ n, v.domain_vector_condition (exists_auxiliary_polynomial_degree_bound (g • D) (a • m)) n →
      n ≤ r * v.valuation_pow_degree_le_of_total_degree_le a + r.choose 2 * v.valuation_pow_degree_le_of_total_degree_le g + v.valuation_pow_degree_le_of_total_degree_le (exists_auxiliary_polynomial_degree_bound D m) := fun g a hg ha n h => by
    have h1 := mul_ne_zero (pow_ne_zero r ha) (pow_ne_zero (r.choose 2) hg)
    rwa [trilinear_form_smul, v.domain_condition_iff_valuation_le (mul_ne_zero h1 hm), v.valuation_exponent_mul h1 hm,
      v.valuation_exponent_mul (pow_ne_zero r ha) (pow_ne_zero _ hg), v.valuation_exponent_pow, v.valuation_exponent_pow] at h
  refine ⟨fun n hn => ?_, ?_⟩
  · have := key _ _ (inv_ne_zero d0) (zpow_ne_zero (-n) t0) _ (wronskian_order_bound v _ _ (fun _ => 0)
      (fun j => by simpa using (v.valuation_exponent_spec_1 (v.eventually_norm_sub_fderiv_le_second_variable ^ (-n))).mul (hn j)) fun _ u hu => by
        simpa [Place_1.exists_derivation_prescribed_orders] using (v.valuation_exponent_spec_1 (D v.eventually_norm_sub_fderiv_le_second_variable)⁻¹).mul (v.derivative_valuation_lower_bound D hu))
    simp [Place_1.exists_derivation_prescribed_orders] at this ⊢
    linarith
  · have := key _ _ (div_ne_zero t0 d0) one_ne_zero _ (wronskian_order_bound v _ _ (fun j => v.valuation_pow_degree_le_of_total_degree_le (m j))
      (fun j => by simpa using v.valuation_exponent_spec_1 (m j)) fun _ u hu =>
        ((v.valuation_exponent_spec_1 (v.eventually_norm_sub_fderiv_le_second_variable / D v.eventually_norm_sub_fderiv_le_second_variable)).mul (v.derivative_order_bound D hu)).mono (by
          simp [v.ord_div t0 d0, Place_1.exists_derivation_prescribed_orders]))
    simp [v.ord_div t0 d0, Place_1.exists_derivation_prescribed_orders] at this ⊢
    linarith

theorem eliminant_bound_of_linear_independent {r : ℕ} (m : Fin r → Φ) (hm : LinearIndependent k m) :
    (r.choose 2 : ℤ) * exists_bounded_eliminant_of_invariant_family k Φ ≤ r * ht k m := by
  have hW := wronskian_ne_zero_of_linear_independent laurent_deriv_ne_zero hm
  have h1 : Function.HasFiniteSupport fun v : Place_1 k Φ => r * -v.valuation_pair_one_supported m :=
    (finite_support_valuation_pairing m).subset fun v wed_100 => neg_ne_zero.1 (right_ne_zero_of_mul wed_100)
  have h2 : Function.HasFiniteSupport fun v : Place_1 k Φ => v.valuation_pow_degree_le_of_total_degree_le (exists_auxiliary_polynomial_degree_bound (aev_100 k Φ) m) := finite_support_place_exponents _
  rw [← add_zero (r * ht k m), ← sum_place_orders_eq_zero (k := k) (exists_auxiliary_polynomial_degree_bound (aev_100 k Φ) m), exists_bounded_eliminant_of_invariant_family, ht, mul_finsum, mul_finsum,
    ← finsum_add_distrib h1 h2]
  refine finsum_le_finsum ((finite_derivation_support _).subset fun v wed_100 => right_ne_zero_of_mul wed_100) (h1.add h2)
    fun v => ?_
  linarith [(auxiliary_degree_and_valuation_bound v laurent_deriv_ne_zero hW).1 _ (v.domain_vector_at_coordinate m)]

theorem place_bound_of_minimal_relation {r : ℕ} (m : Fin (r + 1) → Φ) (c : Fin (r + 1) → k) (hr : 0 < r) (hc : ∀ j, c j ≠ 0)
    (hsum : ∑ j, c j • m j = 0) (hm : LinearIndependent k fun j : Fin r => m j.succ) (S : Finset (Place_1 k Φ))
    (hS : ∀ v : Place_1 k Φ, v ∉ S → ∀ i j, v.valuation_pow_degree_le_of_total_degree_le (m i) = v.valuation_pow_degree_le_of_total_degree_le (m j)) :
    ht k m ≤ (r.choose 2 : ℤ) * (S.card - exists_bounded_eliminant_of_invariant_family k Φ) := by
  classical
  have hW := wronskian_ne_zero_of_linear_independent laurent_deriv_ne_zero hm
  have m0 : m 0 = ∑ j : Fin r, (-c j.succ / c 0) • m j.succ := by
    rw [Fin.sum_univ_succ, add_eq_zero_iff_eq_neg, ← eq_inv_smul_iff₀ (hc 0)] at hsum
    simp [hsum, Finset.smul_sum, smul_smul, div_eq_inv_mul]
  have height_linear_forms_le : ∀ j : Fin r, exists_auxiliary_polynomial_degree_bound (aev_100 k Φ) (Function.update (fun j : Fin r => m j.succ) j (m 0)) =
      algebraMap k Φ (-c j.succ / c 0) * exists_auxiliary_polynomial_degree_bound (aev_100 k Φ) fun j : Fin r => m j.succ := fun j => by
    refine Eq.trans (congrArg Matrix.det (Matrix.ext fun a b => ?_))
      (Matrix.det_updateCol_sum _ j fun i => algebraMap k Φ (-c i.succ / c 0))
    rw [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs
    · have := Module.End.pow_apply (aev_100 k Φ).toLinearMap a
      simp only [Derivation.coeFn_coe] at this
      simp only [m0, Matrix.of_apply, ← this, map_sum, map_smul, algebraMap_smul]
    · rfl
  have key : ∀ v : Place_1 k Φ, -v.valuation_pair_one_supported m + ∑ j, v.valuation_pow_degree_le_of_total_degree_le (m j) ≤
      r.choose 2 * ((if v ∈ S then 1 else 0) - v.exists_derivation_prescribed_orders (aev_100 k Φ)) +
        v.valuation_pow_degree_le_of_total_degree_le (exists_auxiliary_polynomial_degree_bound (aev_100 k Φ) fun j : Fin r => m j.succ) := fun v => by
    obtain ⟨i, -, hi⟩ := v.exists_coordinate_attaining_valuation_1 (y := m) fun h => hm.ne_zero ⟨0, hr⟩ (congrFun h _)
    split_ifs with wed_100
    · rw [Fin.sum_univ_succ, ← hi]
      cases i using Fin.cases with
      | zero => linarith [(auxiliary_degree_and_valuation_bound v laurent_deriv_ne_zero hW).2]
      | succ j =>
        have c0 : algebraMap k Φ (-c j.succ / c 0) ≠ 0 := by simp [hc]
        have h1 := (auxiliary_degree_and_valuation_bound v laurent_deriv_ne_zero (height_linear_forms_le j ▸ mul_ne_zero c0 hW)).2
        rw [height_linear_forms_le, v.valuation_exponent_mul c0 hW, v.order_constant_eq_zero] at h1
        simp only [Function.apply_update fun _ => v.valuation_pow_degree_le_of_total_degree_le] at h1
        rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sum_sdiff_eq_sub (by simp),
          Finset.sum_singleton] at h1
        linarith
    · have h1 := (auxiliary_degree_and_valuation_bound v laurent_deriv_ne_zero hW).1 _ fun j => v.domain_vector_at_coordinate m j.succ
      simp only [fun j => (hS v wed_100 j i).trans hi, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
      linarith
  have f1 : Function.HasFiniteSupport fun v : Place_1 k Φ => -v.valuation_pair_one_supported m :=
    (finite_support_valuation_pairing m).subset fun v wed_100 => neg_ne_zero.1 wed_100
  have f2 : ∀ u, Function.HasFiniteSupport fun v : Place_1 k Φ => v.valuation_pow_degree_le_of_total_degree_le u := finite_support_place_exponents
  have map_ring_bifiltration_exp_mul_exp : Function.HasFiniteSupport fun v : Place_1 k Φ => ∑ j, v.valuation_pow_degree_le_of_total_degree_le (m j) :=
    (Set.finite_iUnion fun j => f2 (m j)).subset fun v wed_100 =>
      let ⟨j, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero wed_100; Set.mem_iUnion.2 ⟨j, h⟩
  have lie_bracket_matrix_intertwine : Function.HasFiniteSupport fun v : Place_1 k Φ => if v ∈ S then (1 : ℤ) else 0 :=
    S.finite_toSet.subset fun v wed_100 => by simpa using wed_100
  have bracket_eq_zero_of_fixed : Function.HasFiniteSupport fun v : Place_1 k Φ => v.exists_derivation_prescribed_orders (aev_100 k Φ) := finite_derivation_support _
  have bracket_map_of_fixed_vector : Function.HasFiniteSupport fun v : Place_1 k Φ =>
      (r.choose 2 : ℤ) * ((if v ∈ S then 1 else 0) - v.exists_derivation_prescribed_orders (aev_100 k Φ)) :=
    (lie_bracket_matrix_intertwine.union bracket_eq_zero_of_fixed).subset fun v wed_100 => Function.support_sub _ _ (right_ne_zero_of_mul wed_100)
  have h := finsum_le_finsum (f := fun v => _) (g := fun v => _) (f1.add map_ring_bifiltration_exp_mul_exp) (bracket_map_of_fixed_vector.add (f2 _)) key
  simp only [Pi.add_apply] at h
  rw [finsum_add_distrib f1 map_ring_bifiltration_exp_mul_exp, finsum_add_distrib bracket_map_of_fixed_vector (f2 _), ← mul_finsum, finsum_sub_distrib lie_bracket_matrix_intertwine bracket_eq_zero_of_fixed,
    finsum_sum_comm _ _ fun j _ => f2 (m j),
    finsum_eq_sum_of_support_subset (s := S) (fun v => if v ∈ S then (1 : ℤ) else 0)
      fun v wed_100 => by simpa using wed_100] at h
  simpa [sum_place_orders_eq_zero, ht, exists_bounded_eliminant_of_invariant_family] using h

end E291425
