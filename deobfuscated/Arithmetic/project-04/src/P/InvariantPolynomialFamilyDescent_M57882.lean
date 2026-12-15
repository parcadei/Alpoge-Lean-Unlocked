import P.RationalEvalOfProjectiveValuation_M34125
import P.SumTmulNeZero_M95505
import P.FormallyEtaleDerivationExtension_M92032

noncomputable section

open MvPolynomial

namespace w_arith.Hyperbolic_1.PolynomialExtension_2

open w_arith.Hyperbolic_1

theorem invariant_polynomial_family_descent (hD : bombieri_lang_uniformity) {k K κ ι : Type} [Field k] [Algebra k ℂ]
    [Field K] [Algebra k K]
    [Fintype κ] [Fintype ι] {n : ℕ} {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k}
    {Z : SeparatingFormFamily n}
    {c : ι → ℂ} {F : ι → Polynomial (MvPolynomial (Fin n) k)}
    {G : κ → Polynomial (MvPolynomial (Fin n) k)}
    {B : ℝ}
    (h_loc_10644 : ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B],
      IsReduced (TensorProduct k ℂ B))
    (int_109 : invariant_specialization_condition ξ t Δ Z) (hc : LinearIndependent k c)
    (hB : ∀ p ∈ Z.homogeneous_system_of_integral_extension, ‖∑ a, c a * eval_nested_mv_polynomial (complexify_polynomial (F a)) p‖ ^ 2 ≤
      B * exists_bounded_radical_certificate fun j => eval_nested_mv_polynomial (complexify_polynomial (G j)) p)
    (O : ValuationSubring K) (hO : ∀ a : k, algebraMap k K a ∈ O) (a0 : ι)
    (eq_zero_of_rat_mul_integral : eval_section_at_point ξ t (F a0) ≠ 0)
    (hu : ∀ a, eval_section_at_point ξ t (F a) / eval_section_at_point ξ t (F a0) ∈ O)
    (hw : ∀ j, O.valuation (eval_section_at_point ξ t (G j) / eval_section_at_point ξ t (F a0)) < 1) : False := by
  classical
  set pair_eq_code_of_equality := eval_section_at_point ξ t (F a0) with h_arg_8858
  set u : ι → K := fun a => eval_section_at_point ξ t (F a) / pair_eq_code_of_equality with h_arg_9824
  set w : κ → K := fun j => eval_section_at_point ξ t (G j) / pair_eq_code_of_equality with h_arg_5646
  set coordinate_values : Fin n → K := fun i => if ξ i ∈ O then ξ i else (ξ i)⁻¹ with h_arg_6421
  set t' : K := if t ∈ O then t else t⁻¹ with h_arg_7996
  have h_mem_1353 : ∀ i, coordinate_values i ∈ O := fun i => by
    simp only [h_arg_6421]
    split_ifs with h
    exacts [h, (O.mem_or_inv_mem _).resolve_left h]
  have h_mem_392 : t' ∈ O := by
    simp only [h_arg_7996]
    split_ifs with h
    exacts [h, (O.mem_or_inv_mem _).resolve_left h]
  set exists_finite_bihomogeneous_relations : Set K := Set.range u ∪ Set.range w ∪ Set.range coordinate_values ∪ {t'} with h_mem_1227
  set A : Subalgebra k K := Algebra.adjoin k exists_finite_bihomogeneous_relations with h_arg_14139
  have hgf : exists_finite_bihomogeneous_relations.Finite :=
    (((Set.finite_range u).union (Set.finite_range w)).union (Set.finite_range coordinate_values)).union
      (Set.finite_singleton t')
  have : Algebra.FiniteType k A := by
    rw [← Subalgebra.fg_iff_finiteType, h_arg_14139, ← hgf.coe_toFinset]
    exact Subalgebra.fg_adjoin_finset _
  have h_loc_7295 : ∀ x ∈ A, x ∈ O := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨a, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | hx
      · exact hu a
      · exact (O.valuation_le_one_iff _).1 (hw j).le
      · exact h_mem_1353 i
      · rw [Set.mem_singleton_iff.1 hx]; exact h_mem_392
    | algebraMap r => exact hO r
    | add x y _ _ hx hy => exact O.add_mem _ _ hx hy
    | mul x y _ _ hx hy => exact O.mul_mem _ _ hx hy
  have h_le_5357 : ∀ a, u a ∈ A := fun a => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))
  have h_lt_62 : ∀ j, w j ∈ A := fun j => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have h_mem_2277 : ∀ i, ξ i ∈ A ∨ (ξ i)⁻¹ ∈ A := fun i => by
    have : coordinate_values i ∈ A := Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    simp only [h_arg_6421] at this
    split_ifs at this
    exacts [Or.inl this, Or.inr this]
  have htA : t ∈ A ∨ t⁻¹ ∈ A := by
    have : t' ∈ A := Algebra.subset_adjoin (Or.inr rfl)
    simp only [h_arg_7996] at this
    split_ifs at this
    exacts [Or.inl this, Or.inr this]
  obtain ⟨h, weighted_polynomial_element_1, log_height_linear_family, hhx⟩ := exists_common_denominator_in_algebra_adjoin A (exists_fraction_of_generators_or_inverses_mem int_109 A h_mem_2277 htA)
    (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, pair_eq_code_of_equality, pair_eq_code_of_equality⁻¹] : Fin n ⊕ Fin 4 → K)
  let ρ : A →+* O := (A.val.toRingHom).codRestrict O.toSubring (fun x => h_loc_7295 x x.2)
  let q : Ideal A := (IsLocalRing.maximalIdeal O).comap ρ
  have : q.IsPrime := Ideal.comap_isPrime _ _
  let φ : ι → A ⧸ q := fun a => Ideal.Quotient.mk q ⟨u a, h_le_5357 a⟩
  have hu0 : (⟨u a0, h_le_5357 a0⟩ : A) = 1 := Subtype.ext (show pair_eq_code_of_equality / pair_eq_code_of_equality = 1 from div_self eq_zero_of_rat_mul_integral)
  have hφ : φ ≠ 0 := by
    intro h0
    have := congrFun h0 a0
    simp only [φ, hu0, map_one, Pi.zero_apply] at this
    exact one_ne_zero this
  obtain ⟨analytic_action_of_algebraic_data, hzb⟩ := exists_nonvanishing_algebra_map (h_loc_10644 (A ⧸ q)) hc hφ
  let z : A →ₐ[k] ℂ := analytic_action_of_algebraic_data.comp (Ideal.Quotient.mkₐ k q)
  have hzw : ∀ j, z ⟨w j, h_lt_62 j⟩ = 0 := by
    intro j
    have : (⟨w j, h_lt_62 j⟩ : A) ∈ q := by
      change ρ _ ∈ IsLocalRing.maximalIdeal O
      rw [ValuationSubring.valuation_lt_one_iff]
      exact hw j
    simp [z, Ideal.Quotient.eq_zero_iff_mem.2 this]
  obtain ⟨ε, hε, h_le_5051⟩ := norm_sq_lower_bound_near (κ := κ) c (fun a => z ⟨u a, h_le_5357 a⟩) B hzb
  have h_ne_zero_782 : (⟨h, weighted_polynomial_element_1⟩ : A) ≠ 0 := fun h0 => log_height_linear_family (congrArg Subtype.val h0)
  obtain ⟨z', h_arg_6520, hz'⟩ := hD k A (ι ⊕ κ) ⟨h, weighted_polynomial_element_1⟩
    (Sum.elim (fun a => (⟨u a, h_le_5357 a⟩ : A)) (fun j => (⟨w j, h_lt_62 j⟩ : A))) z h_ne_zero_782 ε hε
  obtain ⟨R, h_le_1577, h_loc_24325, hR, h_loc_11357⟩ := formally_etale_derivation_extension A ⟨h, weighted_polynomial_element_1⟩ h_ne_zero_782 z' h_arg_6520
  have hxR : ∀ e, (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, pair_eq_code_of_equality, pair_eq_code_of_equality⁻¹] : Fin n ⊕ Fin 4 → K) e ∈ R :=
    fun e => hR _ (hhx e)
  have h_loc_11378 : ∀ i, ξ i ∈ R := fun i => hxR (Sum.inl i)
  have h_le_6537 : t ∈ R := hxR (Sum.inr 0)
  have h_ne_zero_1093 : (aeval ξ Δ)⁻¹ ∈ R := hxR (Sum.inr 1)
  have h_mem_458 : pair_eq_code_of_equality ∈ R := hxR (Sum.inr 2)
  have h_mem_80 : pair_eq_code_of_equality⁻¹ ∈ R := hxR (Sum.inr 3)
  obtain ⟨p, hp, hpS⟩ := cone_condition_of_prime_windows int_109 R h_loc_11378 h_le_6537 h_ne_zero_1093 h_loc_24325
  set eventually_zero_of_wronskian_eq_zero := h_loc_24325 ⟨pair_eq_code_of_equality, h_mem_458⟩ with h_arg_4217
  have h_ne_zero_699 : eventually_zero_of_wronskian_eq_zero ≠ 0 := by
    intro h0
    have h1 : (⟨pair_eq_code_of_equality, h_mem_458⟩ * ⟨pair_eq_code_of_equality⁻¹, h_mem_80⟩ : R) = 1 := Subtype.ext (mul_inv_cancel₀ eq_zero_of_rat_mul_integral)
    have := congrArg h_loc_24325 h1
    rw [map_mul, ← h_arg_4217, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have com_102 : ∀ (S : Polynomial (MvPolynomial (Fin n) k))
      (x : K) (hx : x ∈ A), eval_section_at_point ξ t S = x * pair_eq_code_of_equality →
      eval_nested_mv_polynomial (complexify_polynomial S) p = z' ⟨x, hx⟩ * eventually_zero_of_wronskian_eq_zero := by
    intro S x hx hS
    rw [← eval_eq_nested_eval_1, hpS, ← h_loc_11357, h_arg_4217, ← map_mul]
    congr 1
    apply Subtype.ext
    simp [nested_evaluation_coercion, hS]
  have hFa : ∀ a, eval_nested_mv_polynomial (complexify_polynomial (F a)) p = z' ⟨u a, h_le_5357 a⟩ * eventually_zero_of_wronskian_eq_zero := fun a =>
    com_102 _ _ _ (by simp [h_arg_9824, div_mul_cancel₀ _ eq_zero_of_rat_mul_integral])
  have h_le_4151 : ∀ j, eval_nested_mv_polynomial (complexify_polynomial (G j)) p = z' ⟨w j, h_lt_62 j⟩ * eventually_zero_of_wronskian_eq_zero := fun j =>
    com_102 _ _ _ (by simp [h_arg_5646, div_mul_cancel₀ _ eq_zero_of_rat_mul_integral])
  have hbound := hB p hp
  simp only [hFa, h_le_4151] at hbound
  have hsum : ∑ a, c a * (z' ⟨u a, h_le_5357 a⟩ * eventually_zero_of_wronskian_eq_zero) = (∑ a, c a * z' ⟨u a, h_le_5357 a⟩) * eventually_zero_of_wronskian_eq_zero := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h_loc_16538 : (exists_bounded_radical_certificate fun j => z' ⟨w j, h_lt_62 j⟩ * eventually_zero_of_wronskian_eq_zero) = (exists_bounded_radical_certificate fun j => z' ⟨w j, h_lt_62 j⟩) * ‖eventually_zero_of_wronskian_eq_zero‖ ^ 2 := by
    unfold exists_bounded_radical_certificate
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, mul_pow]
  rw [hsum, h_loc_16538, norm_mul, mul_pow] at hbound
  have hlt := h_le_5051 (fun a => z' ⟨u a, h_le_5357 a⟩) (fun j => z' ⟨w j, h_lt_62 j⟩)
    (fun a => by simpa using hz' (Sum.inl a)) (fun j => by simpa [hzw] using hz' (Sum.inr j))
  have hW : 0 < ‖eventually_zero_of_wronskian_eq_zero‖ ^ 2 := by positivity
  nlinarith

end w_arith.Hyperbolic_1.PolynomialExtension_2
