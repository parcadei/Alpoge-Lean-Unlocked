module
public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial IntermediateField

namespace archimedean_estimate_reduction

theorem comp_aeval_1 (f : BinaryPolynomial_1) :
    (algebraMap BinaryPolynomial_1 E).comp (aeval (R := ℚ) f).toRingHom = (aeval (ι f)).toRingHom := by
  refine Polynomial.ringHom_ext (fun a => ?_) (by simp [ι])
  exact RingHom.congr_fun (Subsingleton.elim
    (((algebraMap BinaryPolynomial_1 E).comp (aeval (R := ℚ) f).toRingHom).comp C)
    ((aeval (ι f)).toRingHom.comp C)) a

theorem embed_aeval_rat (f : BinaryPolynomial_1) (q : ℚ[X]) : ι (aeval f q) = aeval (ι f) q :=
  RingHom.congr_fun (comp_aeval_1 f) q

theorem valuation_root_specialization {f g R : BinaryPolynomial_1} (h : R.eval₂ (aeval f).toRingHom g = 0) (z : ℚ × ℚ) :
    R.evalEval (ev f z) (ev g z) = 0 := by
  have key := congrArg (evalEvalRingHom z.1 z.2) h
  rw [hom_eval₂, map_zero] at key
  have hc : (evalEvalRingHom z.1 z.2).comp (aeval f).toRingHom = evalRingHom (ev f z) := by
    ext a
    · simp
    · simp [ev]
  rw [hc, eval₂_evalRingHom] at key
  exact key

theorem exists_integral_local_factor {f : BinaryPolynomial_1} {c : E} (hc : c ∈ ℚ⟮ι f⟯) :
    ∃ a b : ℚ[X], aeval (ι f) b ≠ 0 ∧ c = aeval (ι f) a / aeval (ι f) b := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff _ _).1 hc
  by_cases hs : aeval (ι f) s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  · exact ⟨r, s, hs, rfl⟩

theorem residue_specialization_of_core {f : BinaryPolynomial_1} {z : E} (hz : IsAlgebraic ℚ⟮ι f⟯ z) :
    ∃ p : ℚ[X], aeval (ι f) p ≠ 0 ∧ ∃ M : BinaryPolynomial_1, M.Monic ∧
      M.eval₂ (aeval (ι f)).toRingHom (aeval (ι f) p * z) = 0 := by
  classical
  set φ : ℚ[X] →+* E := (aeval (ι f)).toRingHom
  set Q := (minpoly ℚ⟮ι f⟯ z).map (algebraMap ℚ⟮ι f⟯ E) with h_loc_22225
  have hQ : Q.Monic := (minpoly.monic hz.isIntegral).map _
  have hQz : Q.eval₂ (RingHom.id E) z = 0 := by
    rw [h_loc_22225, eval₂_map, RingHom.id_comp]
    exact minpoly.aeval _ _
  have hmem (i : ℕ) : Q.coeff i ∈ ℚ⟮ι f⟯ := by
    rw [h_loc_22225, coeff_map]
    exact SetLike.coe_mem _
  choose a b hb hab using fun i => exists_integral_local_factor (hmem i)
  set n := Q.natDegree
  set p := ∏ i ∈ Finset.range n, b i
  have hp : φ p ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hb i
  have hei_109 (i : ℕ) (hi : i < n) :
      Q.coeff i * φ p = φ (a i * ∏ j ∈ (Finset.range n).erase i, b j) := by
    change _ * φ (∏ i ∈ Finset.range n, b i) = _
    rw [hab i, ← Finset.mul_prod_erase (Finset.range n) b (Finset.mem_range.2 hi)]
    simp only [map_mul, φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    field_simp [hb i]
  have hlifts : scaleRoots Q (φ p) ∈ lifts φ := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rw [coeff_scaleRoots]
    rcases lt_or_ge k n with hk | hk
    · obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
      rw [hm, pow_succ', ← mul_assoc, hei_109 k hk, ← map_pow, ← map_mul]
      exact Set.mem_range_self _
    · rw [Nat.sub_eq_zero_of_le hk, pow_zero, mul_one]
      rcases hk.eq_or_lt with rfl | hk
      · rw [hQ.coeff_natDegree]
        exact ⟨1, map_one φ⟩
      · rw [coeff_eq_zero_of_natDegree_lt hk]
        exact ⟨0, map_zero φ⟩
  obtain ⟨M, h_loc_2104, -, hM⟩ := lifts_and_natDegree_eq_and_monic hlifts ((monic_scaleRoots_iff _).2 hQ)
  refine ⟨p, hp, M, hM, ?_⟩
  rw [← eval_map, h_loc_2104]
  exact scaleRoots_eval₂_eq_zero (RingHom.id E) hQz

theorem polynomial_relation_of_independent_subfamily {f M : BinaryPolynomial_1} {w : E} (hM : M.Monic) (hw : M.eval₂ (aeval (ι f)).toRingHom w = 0) :
    ∃ g : BinaryPolynomial_1, ι g = w ∧ M.eval₂ (aeval f).toRingHom g = 0 := by
  have hφ := (comp_aeval_1 f).symm
  have hint : IsIntegral BinaryPolynomial_1 w :=
    ⟨M.map (aeval (R := ℚ) f).toRingHom, hM.map _, by rw [eval₂_map, ← hφ]; exact hw⟩
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨g, hg, IsFractionRing.injective BinaryPolynomial_1 E ?_⟩
  rw [hom_eval₂, ← hφ, map_zero, hg]
  exact hw

theorem exists_aeval_of_integral (h_loc_1282 : infinite_rootless_specializations) {f g : BinaryPolynomial_1} (hf : Function.Surjective (ev f))
    (h : ∃ M : BinaryPolynomial_1, M.Monic ∧ M.eval₂ (aeval f).toRingHom g = 0) : ∃ q : ℚ[X], g = aeval f q := by
  classical
  have hex : ∃ d, ∃ M : BinaryPolynomial_1, M.Monic ∧ M.eval₂ (aeval f).toRingHom g = 0 ∧ M.natDegree = d :=
    let ⟨M, h1, h2⟩ := h
    ⟨_, M, h1, h2, rfl⟩
  obtain ⟨R, hR, hlo_118, exists_weighted_homogeneous_monic_relation⟩ := Nat.find_spec hex
  have scaled_root_bound : ∃ q : ℚ[X], R.eval q = 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨s, hs⟩ := (h_loc_1282 R hR hno).nonempty
    obtain ⟨z, rfl⟩ := hf s
    exact hs (ev g z) (valuation_root_specialization hlo_118 z)
  obtain ⟨q, hq⟩ := scaled_root_bound
  have hfac : (X - C q) * (R /ₘ (X - C q)) = R := mul_divByMonic_eq_iff_isRoot.2 hq
  have hR' : (R /ₘ (X - C q)).Monic := (monic_X_sub_C q).of_mul_monic_left (by rw [hfac]; exact hR)
  have h_le_2070 : (R /ₘ (X - C q)).natDegree < R.natDegree := by
    conv_rhs => rw [← hfac]
    rw [(monic_X_sub_C q).natDegree_mul hR', natDegree_X_sub_C]
    omega
  rw [← hfac, eval₂_mul] at hlo_118
  rcases mul_eq_zero.1 hlo_118 with h1 | h1
  · refine ⟨q, sub_eq_zero.1 ?_⟩
    simpa using h1
  · exact absurd ⟨_, hR', h1, rfl⟩ (Nat.find_min hex (exists_weighted_homogeneous_monic_relation ▸ h_le_2070))

end archimedean_estimate_reduction

theorem integral_subfield_property : archimedean_estimate_reduction := by
  intro h_loc_1282 f hf z hz
  obtain ⟨p, hp, M, hM, first_period_eq⟩ := archimedean_estimate_reduction.residue_specialization_of_core hz
  obtain ⟨g, hg, hMg⟩ := archimedean_estimate_reduction.polynomial_relation_of_independent_subfamily hM first_period_eq
  obtain ⟨q, rfl⟩ := archimedean_estimate_reduction.exists_aeval_of_integral h_loc_1282 hf ⟨M, hM, hMg⟩
  rw [mem_adjoin_simple_iff]
  refine ⟨q, p, ?_⟩
  rw [eq_div_iff hp, mul_comm, ← hg]
  exact archimedean_estimate_reduction.embed_aeval_rat f q

end w_arith.Deduction_1.RationalValues_1
