import P.MinpolyDerivativeOfSeparatedConjugates_M76043
import P.InterpolationOfSeparatedRoots_M81840

namespace w_arith.dyadic_derivation_condition.DyadicValuations

open Polynomial

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k E] [Algebra K E]

private theorem kaehler_differential_eq_smul_quotient (y : E) : KaehlerDifferential.D k E y = y • derivation_eval_quotient k y := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [derivation_eval_quotient, smul_smul, mul_inv_cancel₀ hy, one_smul]

private theorem kaehler_differential_eval (q : E[X]) (γ : E) :
    KaehlerDifferential.D k E (q.eval γ) = q.sum (fun j c => γ ^ j • KaehlerDifferential.D k E c) +
      (derivative q).eval γ • KaehlerDifferential.D k E γ := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, map_add, hp, hq, sum_add_index _ _ _ (fun j => by simp)
      (fun j a b => by rw [map_add, smul_add]), derivative_add, eval_add, add_smul]
    abel
  | monomial n c =>
    rw [eval_monomial, sum_monomial_index _ _ (by simp), derivative_monomial,
      eval_monomial, Derivation.leibniz,
      Derivation.leibniz_pow]
    module

theorem log_derivative_mem_valuation
    [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E)
    (hσ : ∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O)
    {γ : E} (hγ : γ ≠ 0) (hsep : ∀ σ : E ≃ₐ[K] E, σ γ = γ ∨ O.valuation (σ γ - γ) = O.valuation γ) :
    derivation_eval_quotient k γ ∈ dis_101 k O (Set.range (algebraMap K E)) := by
  classical
  obtain ⟨hcard, -, com_102, hdist⟩ := minpoly_derivative_of_separated_conjugates O hσ hsep
  set v := O.valuation
  set P := minpoly K γ
  set Q := P.map (algebraMap K E) with hQ
  have hint : IsIntegral K γ := Algebra.IsIntegral.isIntegral γ
  have h_monic_31 : Q.Monic := (minpoly.monic hint).map _
  have h_loc_7783 : Q.natDegree = P.natDegree := natDegree_map _
  have hd : 0 < P.natDegree := minpoly.natDegree_pos hint
  have h_ne_zero_368 : Q ≠ 0 := h_monic_31.ne_zero
  rw [aroots_def] at hcard com_102 hdist
  have h_loc_23755 : Multiset.card Q.roots = Q.natDegree :=
    le_antisymm (card_roots' Q) (by rw [h_loc_7783, ← hcard]; exact Multiset.toFinset_card_le _)
  have h_loc_15752 : Q.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (by rw [hcard, h_loc_23755, h_loc_7783])
  have h_loc_791 : Q.eval γ = 0 := by rw [hQ, eval_map_algebraMap, minpoly.aeval]
  have h_mem_386 : γ ∈ Q.roots := (mem_roots h_ne_zero_368).mpr h_loc_791
  have has_deriv_at_radial_eval : (derivative Q).eval γ = ((Q.roots.erase γ).map fun a => γ - a).prod := by
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_monic_31 h_loc_23755]
    exact eval_multiset_prod_X_sub_C_derivative h_mem_386
  have h_loc_7571 : v ((derivative Q).eval γ) = v γ ^ (P.natDegree - 1) := by
    rw [has_deriv_at_radial_eval, map_multiset_prod, Multiset.map_map, Multiset.map_congr rfl (g := fun _ => v γ) ?_,
      Multiset.map_const', Multiset.prod_replicate, Multiset.card_erase_of_mem h_mem_386, h_loc_23755, h_loc_7783,
      Nat.pred_eq_sub_one]
    intro a ha
    have ha' := h_loc_15752.mem_erase_iff.mp ha
    exact hdist γ (Multiset.mem_toFinset.mpr h_mem_386) a (Multiset.mem_toFinset.mpr ha'.2)
      (Ne.symm ha'.1)
  set g := γ * (derivative Q).eval γ with hg
  have h_loc_4404 : v g = v γ ^ P.natDegree := by
    rw [hg, map_mul, h_loc_7571, ← pow_succ', Nat.sub_add_cancel hd]
  have hg0 : g ≠ 0 := by
    intro h
    have h' := h_loc_4404
    rw [h, map_zero] at h'
    exact pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr hγ) h'.symm
  have hbound : ∀ j, v (Q.coeff j * γ ^ j) ≤ v γ ^ P.natDegree := by
    intro j
    by_cases hj : j = Q.natDegree
    · rw [hj, ← leadingCoeff, h_monic_31.leadingCoeff, one_mul, map_pow, h_loc_7783]
    · rw [← eraseLead_coeff_of_ne j hj]
      apply interpolation_of_separated_roots O Q.roots.toFinset hγ com_102 hdist
      · rw [hcard, ← h_loc_7783]
        rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero Q with h | h
        · exact h
        · rw [h, natDegree_zero, h_loc_7783]
          exact hd
      · intro r hr
        have hr0 : Q.eval r = 0 := ((mem_roots h_ne_zero_368).mp (Multiset.mem_toFinset.mp hr))
        have h := congrArg (eval r) (eraseLead_add_monomial_natDegree_leadingCoeff Q)
        rw [eval_add, eval_monomial, h_monic_31.leadingCoeff, one_mul, hr0, add_eq_zero_iff_eq_neg] at h
        rw [h, Valuation.map_neg, map_pow, com_102 r hr, h_loc_7783]
  have local_valuation_transfer_of_variable_family : derivation_eval_quotient k γ = Q.sum (fun j c => (-(c * γ ^ j) / g) • derivation_eval_quotient k c) := by
    have h0 := kaehler_differential_eval (k := k) Q γ
    rw [h_loc_791, map_zero] at h0
    have h1 : Q.sum (fun j c => (-(c * γ ^ j) / g) • derivation_eval_quotient k c) =
        (-g⁻¹) • Q.sum (fun j c => γ ^ j • KaehlerDifferential.D k E c) := by
      simp only [Polynomial.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [kaehler_differential_eq_smul_quotient, smul_smul, smul_smul]
      congr 1
      ring
    rw [h1, eq_neg_of_add_eq_zero_left h0.symm, smul_neg, neg_smul, neg_neg, smul_smul, derivation_eval_quotient]
    congr 1
    have hD : (derivative Q).eval γ ≠ 0 := right_ne_zero_of_mul hg0
    rw [hg]
    field_simp
  rw [local_valuation_transfer_of_variable_family]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hx : -(Q.coeff j * γ ^ j) / g ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀, Valuation.map_neg,
      div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg0)), h_loc_4404]
    exact hbound j
  have hmem : (⟨_, hx⟩ : O) • derivation_eval_quotient k (Q.coeff j) ∈ dis_101 k O (Set.range (algebraMap K E)) :=
    Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Q.coeff j, ⟨P.coeff j, (coeff_map _ _).symm⟩, rfl⟩)
  exact hmem

end w_arith.dyadic_derivation_condition.DyadicValuations
