module
public import P.ExistsAnalyticInverseAdd_M37694

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial IntermediateField

namespace prime_absolute_value_condition_15

section Cases
variable {f : BinaryPolynomial_1}

theorem eval_of_nested_relation (hd : 1 ≤ f.natDegree) : ι (derivative f) ≠ 0 := by
  rw [ι, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective BinaryPolynomial_1 E)]
  intro h
  have := derivative_eq_zero.1 h
  omega

theorem exists_binary_polynomial_multiple {z : E} (hz : IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) z) :
    ∃ c ∈ intermediate_subring_1 f, c ≠ 0 ∧ ∃ g : BinaryPolynomial_1, algebraMap BinaryPolynomial_1 E g = c * z := by
  obtain ⟨p, hp, hpz⟩ := hz
  set q : E[X] := p.map (algebraMap (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) E) with h_arg_8980
  have hq : q.Monic := hp.map _
  have hden : ∀ i ∈ Finset.range (q.natDegree + 1),
      relative_integrality_1 (intermediate_subring_1 f) integral_element_subring (q.coeff i) := by
    intro i _
    rw [h_arg_8980, coeff_map]
    exact relative_integrality_of_adjoin f (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (p.coeff i).2)
  obtain ⟨c, hc, hc0, h_loc_4405⟩ := relative_integrality_1.adjoin_descent (polynomial_ring_le_intermediate_field f) _ _ hden
  have hlift : q.scaleRoots c ∈ lifts (algebraMap BinaryPolynomial_1 E) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_scaleRoots]
    rcases lt_trichotomy n q.natDegree with h | h | h
    · obtain ⟨e, he⟩ : ∃ e, q.natDegree - n = e + 1 := ⟨q.natDegree - n - 1, by omega⟩
      have e2 : q.coeff n * c ^ (q.natDegree - n) = c ^ e * (c * q.coeff n) := by
        rw [he]
        ring
      rw [e2]
      exact RingHom.mem_range.1 (integral_element_subring.mul_mem
        (integral_element_subring.pow_mem (polynomial_ring_le_intermediate_field f hc) e)
        (h_loc_4405 n (Finset.mem_range.2 (by omega))))
    · rw [h, hq.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]
      exact ⟨1, map_one _⟩
    · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]
      exact ⟨0, map_zero _⟩
  obtain ⟨Q, hQ, -, h_monic_31⟩ := lifts_and_natDegree_eq_and_monic hlift ((monic_scaleRoots_iff c).2 hq)
  have hqz : eval₂ (RingHom.id E) z q = 0 := by
    rw [h_arg_8980, eval₂_map, RingHom.id_comp]
    exact hpz
  have hint : IsIntegral BinaryPolynomial_1 (c * z) := by
    refine ⟨Q, h_monic_31, ?_⟩
    rw [← eval_map, hQ]
    simpa using scaleRoots_eval₂_eq_zero (RingHom.id E) (s := c) hqz
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  exact ⟨c, hc, hc0, g, hg⟩

theorem mem_of_integral_over_inverse_adjoin (O : ValuationSubring E) (hk : ∀ c ∈ ℚ⟮ι f⟯, c ∈ O)
    (hx : ι (C X) ∉ O) {z : E} (hz : IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹}) z) :
    z ∈ O := by
  have hinv : (ι (C X))⁻¹ ∈ O := (O.mem_or_inv_mem _).resolve_left hx
  have h_mem_2040 : ∀ w ∈ Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹}, w ∈ O := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      rw [Set.mem_singleton_iff.1 hw]
      exact hinv
    | algebraMap c => exact hk _ c.2
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  let ρ : Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹} →+* O :=
    (algebraMap _ E).codRestrict O.toSubring (fun w => h_mem_2040 w w.2)
  obtain ⟨p, hp, hpz⟩ := hz
  have hint : IsIntegral O z := by
    refine ⟨p.map ρ, hp.map ρ, ?_⟩
    rw [eval₂_map]
    exact hpz
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hw]
  exact w.2

theorem exists_simultaneously_integral_family (n : ℕ) (hn : n = f.natDegree) (φ : Fin n → E)
    (hli : LinearIndependent (ℚ⟮ι f⟯) φ) (hx : ∃ i, φ i = ι (C X))
    (hint : ∀ i, IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) (φ i) ∧
      IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹}) (φ i / ι (C X))) :
    ∃ φ', binary_polynomial_decomposition f φ' := by
  subst hn
  have key : ∀ i, ∃ c : E, c ∈ intermediate_subring_1 f ∧ c ≠ 0 ∧ ∃ g : BinaryPolynomial_1, algebraMap BinaryPolynomial_1 E g = c * φ i ∧
      (φ i = ι (C X) → g = C X) := by
    intro i
    by_cases h : φ i = ι (C X)
    · exact ⟨1, (intermediate_subring_1 f).one_mem, one_ne_zero, C X, by rw [one_mul, h]; rfl, fun _ => rfl⟩
    · obtain ⟨c, hc, hc0, g, hg⟩ := exists_binary_polynomial_multiple (hint i).1
      exact ⟨c, hc, hc0, g, hg, fun h' => absurd h' h⟩
  choose c hc hc0 g hg hgx using key
  refine ⟨g, ?_, ?_, ?_⟩
  · let w : Fin f.natDegree → (ℚ⟮ι f⟯)ˣ := fun i =>
      Units.mk0 ⟨c i, mem_adjoin_of_mem_polynomial_ring f (hc i)⟩
        (fun h0 => hc0 i (congrArg Subtype.val h0))
    convert hli.units_smul w using 1
    funext i
    rw [Pi.smul_apply', Units.smul_def, Units.val_mk0, Algebra.smul_def,
      IntermediateField.algebraMap_apply]
    exact hg i
  · obtain ⟨i, hi⟩ := hx
    exact ⟨i, hgx i hi⟩
  · intro i O hO
    have e : ι (g i) / ι (C X) = c i * (φ i / ι (C X)) := by
      rw [← mul_div_assoc]
      exact congrArg (· / ι (C X)) (hg i)
    rw [e]
    exact mul_mem (hO.1 _ (mem_adjoin_of_mem_polynomial_ring f (hc i)))
      (mem_of_integral_over_inverse_adjoin O hO.1 hO.2 (hint i).2)

theorem poly_div_coeff_mem_adjoin (hf : f.Monic) (hd : 1 ≤ f.natDegree) (i : ℕ) :
    (minpolyDiv (binary_form_field f) (ι X)).coeff i ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
  have hy : ι X ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ j, algebraMap (binary_form_field f) E ((minpoly (binary_form_field f) (ι X)).coeff (j + 1)) ∈
      Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
    intro j
    rw [monic_relation_over_simple_extension hf hd, specialize_to_univariate, coeff_sub, coeff_C_succ, sub_zero, coeff_map]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) (map_const_mem_adjoin f _)
  by_contra H
  have : ∀ j, (minpolyDiv (binary_form_field f) (ι X)).coeff (i + j) ∉
      Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
    intro j
    induction j with
    | zero => exact H
    | succ j IH =>
      intro H'
      apply IH
      rw [coeff_minpolyDiv]
      exact add_mem (co_mul_vec_eq_map_of_real_mul_vec _) (mul_mem H' hy)
  apply this ((minpolyDiv (binary_form_field f) (ι X)).natDegree + 1)
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  exact zero_mem _

theorem clear_denominators_of_mul_mem_adjoin (hf : f.Monic) (hd : 1 ≤ f.natDegree) (α : E)
    (hα : ∀ g : E, IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) g →
      (Algebra.trace (binary_form_field f) E (α * g) : E) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) :
    ∃ c ∈ intermediate_subring_1 f, c ≠ 0 ∧ ∃ A : BinaryPolynomial_1, algebraMap BinaryPolynomial_1 E A = c * (α * ι (derivative f)) := by
  have : FiniteDimensional (binary_form_field f) E := (binary_form_power_basis hf hd).finite
  have hfy := eval_of_nested_relation hd
  have hF : aeval (ι X) (derivative (minpoly (binary_form_field f) (ι X))) = ι (derivative f) := by
    rw [monic_relation_over_simple_extension hf hd, specialize_to_univariate, derivative_sub, derivative_C, sub_zero, derivative_map,
      aeval_def,
      eval₂_map]
    exact eval_binary_polynomial_1 _
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : α * ι (derivative f) = ∑ i : Fin (binary_form_power_basis hf hd).dim,
      (Algebra.trace (binary_form_field f) E (α * ι X ^ (i : ℕ)) : E) *
        (minpolyDiv (binary_form_field f) (ι X)).coeff (i : ℕ) := by
    conv_lhs => rw [← (binary_form_power_basis hf hd).basis.traceDual.sum_repr α]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.Basis.traceDual_repr_apply, Module.Basis.traceDual_powerBasis_eq,
      Algebra.traceForm_apply, PowerBasis.coe_basis, adjoin_gen_eq_X, hF, Algebra.smul_def,
      IntermediateField.algebraMap_apply]
    field_simp
  have hmem : α * ι (derivative f) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    refine Subalgebra.sum_mem _ fun i _ => mul_mem ?_ (poly_div_coeff_mem_adjoin hf hd i)
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (hα _ ((is_integral_indeterminate_of_monic hf hd).pow _))
  obtain ⟨c, hc, hc0, commute_adjoin_of_commute_pow⟩ := relative_integrality_of_adjoin f hmem
  obtain ⟨A, hA⟩ := RingHom.mem_range.1 commute_adjoin_of_commute_pow
  exact ⟨c, hc, hc0, A, hA⟩

theorem trace_mul_mem_adjoin (hf : f.Monic) (hd : 1 ≤ f.natDegree) (α : Fin 2 → E)
    (hli : LinearIndependent (ℚ⟮ι f⟯) α)
    (h : ∀ i, (∀ g : E, IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) g →
      (Algebra.trace (binary_form_field f) E (α i * g) : E) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) ∧
      ∀ O : ValuationSubring E, (∀ c : ℚ⟮ι f⟯, algebraMap (ℚ⟮ι f⟯) E c ∈ O) → ι (C X) ∉ O →
        O.valuation (ι (C X) * α i) < 1) :
    ∃ A : Fin 2 → BinaryPolynomial_1, LinearIndependent (ℚ⟮ι f⟯) (fun i => ι (A i)) ∧
      ∀ i, binary_pairing_relation f (A i) := by
  choose c hc hc0 A hA using fun i => clear_denominators_of_mul_mem_adjoin hf hd (α i) (h i).1
  have hfy := eval_of_nested_relation hd
  refine ⟨A, ?_, fun i O hO => ?_⟩
  · let w : Fin 2 → (ℚ⟮ι f⟯)ˣ := fun i =>
      Units.mk0 ⟨c i, mem_adjoin_of_mem_polynomial_ring f (hc i)⟩
        (fun h0 => hc0 i (congrArg Subtype.val h0))
    have exists_det_difference_representation : LinearMap.ker (LinearMap.mulRight (ℚ⟮ι f⟯) (ι (derivative f))) = ⊥ :=
      LinearMap.ker_eq_bot.2 (mul_left_injective₀ hfy)
    convert (hli.units_smul w).map' _ exists_det_difference_representation using 1
    funext i
    rw [Function.comp_apply, LinearMap.mulRight_apply, Pi.smul_apply', Units.smul_def,
      Units.val_mk0, Algebra.smul_def, IntermediateField.algebraMap_apply]
    change algebraMap BinaryPolynomial_1 E (A i) = _
    rw [hA, mul_assoc]
  · have e : ι (C X) * ι (A i) / ι (derivative f) = c i * (ι (C X) * α i) := by
      change ι (C X) * algebraMap BinaryPolynomial_1 E (A i) / ι (derivative f) = _
      rw [hA]
      field_simp
    rw [e, map_mul]
    calc O.valuation (c i) * O.valuation (ι (C X) * α i)
        ≤ 1 * O.valuation (ι (C X) * α i) :=
          mul_le_mul_left (O.valuation_le_one ⟨_, hO.1 _ (mem_adjoin_of_mem_polynomial_ring f (hc i))⟩) _
      _ < 1 := by
          rw [one_mul]
          exact (h i).2 O (fun c => hO.1 _ c.2) hO.2

end Cases

end prime_absolute_value_condition_15

open prime_absolute_value_condition_15 in
theorem prime_absolute_value_condition_holds_1 : prime_absolute_value_condition_15 := by
  intro R f hf hd hc
  have hfin : FiniteDimensional (binary_form_field f) E := (binary_form_power_basis hf hd).finite
  have nonvanishing_on_closed_ball_of_frequently : ∀ z : E, IsAlgebraic (ℚ⟮ι f⟯) z → ∃ c : ℚ⟮ι f⟯, algebraMap (ℚ⟮ι f⟯) E c = z :=
    fun z hz => ⟨⟨z, hc z hz⟩, rfl⟩
  rcases R (ℚ⟮ι f⟯) E (ι (C X)) (coordinate_transcendental hd) hfin nonvanishing_on_closed_ball_of_frequently with ⟨φ, hli, hx, hint⟩ | ⟨α, hli, h⟩
  · exact Or.inl (exists_simultaneously_integral_family _ (linear_independent_smul_generator hf hd) φ hli hx hint)
  · exact Or.inr (trace_mul_mem_adjoin hf hd α hli h)

end w_arith.Deduction_1.RationalValues_1
