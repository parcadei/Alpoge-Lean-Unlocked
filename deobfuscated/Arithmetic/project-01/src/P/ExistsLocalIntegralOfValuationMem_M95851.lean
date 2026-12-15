import P.ExistsCompatibleValuationFamily_M00544
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.K
open MvPolynomial Module Set
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}

theorem finite_place_sum.mul {z : ι → Ω} {D D' : ℕ} {a b : Ω} (h : finite_place_sum k z D a) (h' : finite_place_sum k z D' b) : finite_place_sum k z (D + D') (a * b) := fun O o => by
  rw [map_mul, pow_add]; exact mul_le_mul' (h O o) (h' O o)
theorem finite_place_sum.mono {z : ι → Ω} {D D' : ℕ} {a : Ω} (h : finite_place_sum k z D a) (e : D ≤ D') : finite_place_sum k z D' a := fun O o =>
  (h O o).trans (pow_le_pow_right' (le_max_left _ _) e)
theorem root_abs_le_of_coeff_bound {O : ValuationSubring Ω} {p : Polynomial Ω} {a : Ω} {M} (e : p.eval a = 0)
    (h : ∀ i, O.valuation (p.coeff i) ≤ M) : O.valuation (p.leadingCoeff * a) ≤ M := by
  rcases le_or_gt (O.valuation a) 1 with h1 | h1
  · rw [map_mul]; exact (mul_le_of_le_one_right' h1).trans (h _)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_neg_eq] at e
  refine le_of_mul_le_mul_right (a := O.valuation a ^ p.natDegree) ?_ (pow_pos (one_pos.trans h1) _)
  rw [← map_pow, ← map_mul, mul_right_comm, Polynomial.leadingCoeff, ← e, neg_mul, Valuation.map_neg, Finset.sum_mul]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [mul_assoc, ← pow_succ, map_mul, map_pow, map_pow]
  exact mul_le_mul' (h i) (pow_le_pow_right' h1.le (Finset.mem_range.1 hi))
theorem exists_local_integral_of_valuation_mem [CharZero k] [Fintype σ] (hT : 2 ≤ T) (hS : PolynomialGrowthFiltration S T) {z : ι → Ω} (hz : Top S z) (e : σ → ι)
    (ha : ∀ i, NaturalScalarFamilyCondition k (z ∘ e) (z i)) {g : MvPolynomial ι k} (hg : g.totalDegree ≤ T) {a : Ω}
    (h : a = aeval z g ∨ a = (aeval z g)⁻¹) : ∃ r : MvPolynomial σ k, r.totalDegree ≤ T ^ (2 * Fintype.card ι) ∧
      aeval (z ∘ e) r ≠ 0 ∧ finite_place_sum k (z ∘ e) (T ^ (2 * Fintype.card ι)) (aeval (z ∘ e) r * a) := by
  obtain ⟨J, -, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := exists_filtered_section_pair (k := k) (z ∘ e) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨R, r1, r2, add_le_mul_add_div⟩ := polynomial_growth_of_independent_eval (by omega) hS (fun o : Option J => o.elim g fun j => X (e j)) (by
    rintro (_ | j); exacts [hg, (totalDegree_X _).trans_le (by omega)]) hz (by simp only [Option.elim_some, aeval_X]; exact derivation_coordinate_eq_sum)
    fun i => by simp only [Option.elim_some, aeval_X]; exact (ha i).trans deriv_eq_sub_base_value
  obtain ⟨p, p0, p1, p2⟩ : ∃ p : Polynomial Ω, p ≠ 0 ∧ p.eval (aeval z g) = 0 ∧ ∀ i, ∃ r : MvPolynomial σ k,
      r.totalDegree ≤ T ^ (2 * Fintype.card ι) ∧ aeval (z ∘ e) r = p.coeff i := by
    refine ⟨(optionEquivLeft k J R).map (aeval fun j : J => (z ∘ e) j : _ →ₐ[k] Ω).toRingHom,
      (Polynomial.map_ne_zero_iff derivation_coordinate_eq_sum).2 ((map_ne_zero_iff _ (AlgEquiv.injective _)).2 r1.ne_zero), Eq.trans ?_ ((add_le_mul_add_div R).2 dvd_rfl),
      fun i => ⟨rename (↑) ((optionEquivLeft k J R).coeff i), (totalDegree_rename_le _ _).trans
        ((totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans (r2.trans (pow_le_span_bounded_monomials hT _))), by
          rw [aeval_rename, Polynomial.coeff_map]; rfl⟩⟩
    clear r1 r2 add_le_mul_add_div
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q a b => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, a, b]
    | mul_X p o a =>
      simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, a]
      cases o <;> simp
  obtain ⟨p', q0, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : ∃ p' : Polynomial Ω, p' ≠ 0 ∧ p'.eval a = 0 ∧ ∀ i, ∃ j, p'.coeff i = p.coeff j := by
    by_cases h0 : a = aeval z g
    · exact ⟨p, p0, h0 ▸ p1, fun i => ⟨i, rfl⟩⟩
    · have h1 := h.resolve_left h0
      letI := invertibleOfNonzero (show aeval z g ≠ 0 from fun e => h0 (by rw [h1, e, inv_zero]))
      exact ⟨p.reverse, mt Polynomial.reverse_eq_zero.1 p0, h1 ▸ (Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id Ω) _ p).2 p1,
        fun i => ⟨_, p.coeff_reverse i⟩⟩
  choose r d1 d2 using p2
  obtain ⟨j, hj⟩ := definable_formula_exists_arrays p'.natDegree
  refine ⟨r j, d1 j, by rw [d2, ← hj]; exact Polynomial.leadingCoeff_ne_zero.2 q0, fun O o => ?_⟩
  rw [d2, ← hj]
  refine root_abs_le_of_coeff_bound bracket_quadratic_form_le fun i => ?_
  obtain ⟨l, hl⟩ := definable_formula_exists_arrays i
  rw [hl, ← d2]
  exact finite_place_sum_aeval _ (d1 l) O o
theorem intermediate_field_valuation_bound_4 : intermediate_field_valuation_bound_6 := fun ι κ _ _ => ⟨2 * (2 * (Fintype.card ι + 1)), fun T S Ω _ _ z e q hT hS hz ha hq _ => by
  classical
  choose r r1 r2 add_le_mul_add_div using fun o : Option ι => exists_local_integral_of_valuation_mem hT hS hz e ha (g := o.elim q X) (a := o.elim (aeval z q)⁻¹ z)
    (by cases o; exacts [hq, (totalDegree_X _).trans_le (by omega)]) (by cases o <;> simp)
  have d : ∀ s : Finset (Option ι), (∏ o ∈ s, r o).totalDegree + T ^ (2 * Fintype.card ι) ≤ T ^ (2 * (2 * (Fintype.card ι + 1))) :=
    fun s => (Nat.add_le_add_right ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun o _ => r1 o)) _).trans (by
      have := s.card_le_univ
      rw [Fintype.card_option] at this
      rw [smul_eq_mul, ← Nat.succ_mul]
      exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))).trans (pow_le_span_bounded_monomials hT _))
  have h : ∀ o : Option ι, finite_place_sum base_field (z ∘ e) _ (aeval (z ∘ e) (∏ o, r o) * o.elim (aeval z q)⁻¹ z) := fun o => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ o), map_mul, mul_assoc]
    exact ((finite_place_sum_aeval _ le_rfl).mul (add_le_mul_add_div o)).mono (d _)
  exact ⟨∏ o, r o, (Nat.le_add_right _ _).trans (d _), by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => r2 o,
    fun i => h (some i), by rw [div_eq_mul_inv]; exact h none⟩⟩
theorem valuation_extension_of_continuity : intermediate_field_valuation_extension_property := fun N => ⟨Fintype.card (Fin N ⊕ Fin N), fun T S Ω _ _ ξ hT hS _ => by
  refine le_trans (encard_le_encard_of_injOn (f := Sum.elim ξ) (fun _ h => ?_) fun _ _ _ _ h => funext fun l => congrFun h (.inr l))
    (symplectic_similitude_product_transport (by omega) hS (fun a => X (.inl a)) (fun a => (totalDegree_X _).trans_le (by omega)) ξ)
  exact ⟨h.1, by simp only [aeval_X, Sum.elim_inl], Sum.forall.2 ⟨parametric_polynomial_coordinate ξ, h.2⟩⟩⟩
theorem algebraic_field_property : valued_field_generation_condition := fun N => by
  obtain ⟨c, hc⟩ := weierstrass_series_ideal_1 (Fin N ⊕ Fin N) (Fin N)
  refine ⟨2 * Fintype.card (Fin N ⊕ Fin N) + c, fun T S hT hS => ?_⟩
  have key : ∀ e : Fin N → Fin N ⊕ Fin N, ∃ q : scaled_corrections_mem_valuation_subring N, q ≠ 0 ∧ q.totalDegree ≤ T ^ (2 * Fintype.card (Fin N ⊕ Fin N) + c) ∧
      ∀ Q ∈ (Ideal.span S).minimalPrimes, rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0 := fun e => by
    have : ∀ Q ∈ (Ideal.span S).minimalPrimes, ∃ q : scaled_corrections_mem_valuation_subring N, q ≠ 0 ∧ q.totalDegree ≤ T ^ c ∧
        (rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0) := fun Q hQ => by
      obtain ⟨L, _, _, _, z, rfl⟩ := ValuedFieldExtensions_6.D.exi_109 hQ.1.1
      simp only [mem_vanishing_ideal_iff_aeval_eq_zero, aeval_rename]
      by_cases i : compatible_level_coordinates (z ∘ e)
      · exact ⟨1, one_ne_zero, by simp, fun _ => algebraicIndependent_iff.1 i⟩
      · obtain ⟨q, a, b, d⟩ := hc T S L z (fun a => X (e a)) hT hS (top_iff_mem_minimal_primes.2 hQ)
          (fun a => (totalDegree_X _).trans_le (by omega)) (by simp only [aeval_X]; exact i)
        simp only [aeval_X] at d
        exact ⟨q, a, b, fun n => (n d).elim⟩
    choose! q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using this
    have f := (Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _
    refine ⟨∏ Q ∈ f.toFinset, q Q, Finset.prod_ne_zero_iff.2 fun Q hQ => bracket_quadratic_form_le Q (f.mem_toFinset.1 hQ), (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun Q hQ => definable_formula_exists_arrays Q (f.mem_toFinset.1 hQ)).trans ?_), fun Q hQ n => eva_104 Q hQ fun m => n ?_⟩
    · rw [pow_add]; exact Nat.mul_le_mul_right _ (card_minimal_primes_le hT hS _ (by simp))
    · rw [map_prod]; exact Ideal.prod_mem _ (f.mem_toFinset.2 hQ) m
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := key .inl
  obtain ⟨q', h_loc_6458, h_loc_8733, h_loc_21143⟩ := key .inr
  refine ⟨q, q', bracket_quadratic_form_le, h_loc_6458, definable_formula_exists_arrays, h_loc_8733, fun a b h ha hb => ?_⟩
  haveI : (eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b)) (Ideal.span_le.2 h)
  obtain ⟨L, _, _, _, z, rfl⟩ := ValuedFieldExtensions_6.D.exi_109 hQ.1.1
  refine ⟨L, _, _, ‹_›, z ∘ .inl, z ∘ .inr, algebraicIndependent_iff.2 fun P hP => eva_104 _ hQ (fun m => ha ?_) P ?_,
    algebraicIndependent_iff.2 fun P hP => h_loc_21143 _ hQ (fun m => hb ?_) P ?_, ?_⟩
  · have := mem_vanishing_ideal_iff_aeval_eq_zero.1 (le m)
    rwa [aeval_rename] at this
  · rwa [mem_vanishing_ideal_iff_aeval_eq_zero, aeval_rename]
  · have := mem_vanishing_ideal_iff_aeval_eq_zero.1 (le m)
    rwa [aeval_rename] at this
  · rwa [mem_vanishing_ideal_iff_aeval_eq_zero, aeval_rename]
  · rw [Sum.elim_comp_inl_inr]; exact ⟨(top_iff_mem_minimal_primes.2 hQ).1, le⟩
theorem valuation_extension_13 : valuation_extension_assumption := fun N Ω Ω' _ _ _ _ _ ξ coordinate_values η' i i' h => by
  obtain ⟨z, a, rfl, -⟩ := exists_realization_with_prescribed_basis (z := Sum.elim coordinate_values η') .inl i' (Sum.forall.2 ⟨parametric_polynomial_coordinate coordinate_values, h⟩) i
  exact ⟨z ∘ .inr, by rwa [Sum.elim_comp_inl_inr]⟩

end
end AlgebraicCoordinates_1.K
