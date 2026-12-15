import P.ThetaValueTable_M75688
import P.PrimeComputability_M12069
import P.ApproximateTranslationWeightBound_M81696
import P.PowMulMemOfSpanMulLe_M88735

namespace NumberFieldEmbeddings_1

open Eff_100 Polynomial ind_102 ind_102.val_166

theorem one_le_norm_embedding_of_mem {b p : ℕ} [Fact p.Prime] (ι : Eff_100.Alg_100 →+* PadicAlgCl p) {w : Eff_100.Alg_100} (h : w ∈ bounded_embedding_set b)
    (w₀ : w ≠ 0) (hp : b < p) : 1 ≤ ‖ι w‖ := by
  obtain ⟨g, g₀, -, hb, hg⟩ := h
  obtain ⟨q, e, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g g₀ 0
  rw [C_0, sub_zero] at e hq
  rw [X_dvd_iff] at hq
  have h₁ : (q.coeff 0).natAbs ≤ b := coeff_X_pow_mul q _ 0 ▸ e ▸ hb _
  rw [e, map_mul, map_pow, aeval_X, mul_eq_zero_iff_left (pow_ne_zero _ w₀), ← q.X_mul_divX_add, map_add, map_mul,
    aeval_X, aeval_C, add_eq_zero_iff_neg_eq] at hg
  by_contra! lt
  have h₂ (r : ℤ[X]) : ‖ι (aeval w r)‖ ≤ 1 := by
    induction r using Polynomial.induction_on' with
    | add r s hr hs => exact map_add (aeval w) r s ▸ map_add ι _ _ ▸
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hr hs)
    | monomial n a =>
      rw [aeval_monomial, map_mul, map_pow, norm_mul, norm_pow, eq_intCast, map_intCast]
      exact (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_intCast_le_one _ a)).trans
        (pow_le_one₀ (norm_nonneg _) lt.le)
  have h₃ : ‖((q.coeff 0 : ℤ) : ℚ_[p])‖ < 1 := by
    rw [← norm_algebraMap' (PadicAlgCl p), map_intCast, ← map_intCast ι, ← eq_intCast (algebraMap ℤ Eff_100.Alg_100), ← hg,
      map_neg, norm_neg, map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h₂ _)).trans_lt lt
  have h₄ := Nat.le_of_dvd (Int.natAbs_pos.2 hq) (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 h₃))
  omega

theorem valuation_compatible_iff_finite_tests {n b : ℕ} {u : Eff_100.Alg_100} {l : List Eff_100.Alg_100} (h : ∀ z ∈ l, z / u ∈ bounded_embedding_set b) :
    valuation_compatible_subalgebra n u {z | z ∈ l} ↔ (∃ z ∈ l, ¬ z = 0) ∧ (u = 0 ∨ ∀ p ∈ List.range (b + 1), n < p →
      ¬ ∃ (_ : Fact p.Prime) (ι : Eff_100.Alg_100 →+* PadicAlgCl p), ∀ z ∈ l, ‖ι (z / u)‖ < 1) := by
  have key {p} [Fact p.Prime] (ι : Eff_100.Alg_100 →+* PadicAlgCl p) (u₀ : u ≠ 0) (z) : 1 ≤ ‖ι (z / u)‖ ↔ ‖ι u‖ ≤ ‖ι z‖ := by
    rw [map_div₀, norm_div, one_le_div (norm_pos_iff.2 ((map_ne_zero ι).2 u₀))]
  refine ⟨fun d => ⟨?_, or_iff_not_imp_left.2 fun u₀ p _ hp ⟨_, ι, k⟩ => ?_⟩, fun ⟨⟨z, hz, z₀⟩, d⟩ p _ ι hp => ?_⟩
  · obtain ⟨p, hp, pr⟩ := Nat.exists_infinite_primes (n + 1)
    have := Fact.mk pr
    have := AlgebraicClosure.isAlgebraic ℚ
    exact (d p (IsAlgClosed.lift : Eff_100.Alg_100 →ₐ[ℚ] PadicAlgCl p) hp).imp fun z k => ⟨k.1, k.2.1⟩
  · obtain ⟨z, hz, -, le⟩ := d p ι hp
    exact (k z hz).not_ge ((key ι u₀ z).2 le)
  obtain rfl | u₀ := eq_or_ne u 0
  · exact ⟨z, hz, z₀, by simp⟩
  obtain lt | le := lt_or_ge b p
  · exact ⟨z, hz, z₀, (key ι u₀ z).1 (one_le_norm_embedding_of_mem ι (h z hz) (div_ne_zero z₀ u₀) lt)⟩
  by_contra! o
  refine d.resolve_left u₀ p (List.mem_range.2 (by omega)) hp ⟨_, ι, fun w hw => ?_⟩
  obtain rfl | w₀ := eq_or_ne w 0
  · simp
  · exact not_le.1 (mt (key ι u₀ w).1 (o w hw w₀).not_ge)

variable [Primcodable Eff_100.Alg_100] [ComputableAlgebraicArithmetic]

theorem computable_padic_small_embedding : ComputablePred fun x : ℕ × List Eff_100.Alg_100 =>
    ∃ (_ : Fact x.1.Prime) (ι : Eff_100.Alg_100 →+* PadicAlgCl x.1), ∀ z ∈ x.2, ‖ι z‖ < 1 := by
  obtain ⟨S, s₁, s₂⟩ := PolynomialExtensions.exists_measurable_bounded_enclosure
  refine (ComputablePrimePolynomials.exists_padic_embedding_test prime_computability_2 computable_ring_of_algebraic_arithmetic (uniform_padic_predicate.polynomial_relation_bounded_forall (n := List.length)
    (padic_degree_norm_locus.comp (g := fun y : List Eff_100.Alg_100 × ℕ => ((S y.1).2, 0)) (by fun_prop) (l := fun y => [y.2])
      (by fun_prop)) (by fun_prop)) Computable.id).of_eq fun x => exists₂_congr fun _ ι => ?_
  simp only [List.getD_cons_zero, pow_zero, id, List.forall_mem_iff_getElem]
  refine forall₂_congr fun i hi => ?_
  rw [List.getD_eq_getElem _ _ hi]
  exact and_iff_right (minpoly_degree_le_of_bounded_embedding ι (((s₂ _).2 _).1 ((s₂ _).1 _ (List.getElem_mem hi))))

theorem valuation_list_representation :
    ComputablePred fun x : ℕ × Eff_100.Alg_100 × List Eff_100.Alg_100 => valuation_compatible_subalgebra x.1 x.2.1 {z | z ∈ x.2.2} := by
  obtain ⟨S, s₁, s₂⟩ := PolynomialExtensions.exists_measurable_bounded_enclosure
  have r : Computable fun x : ℕ × Eff_100.Alg_100 × List Eff_100.Alg_100 => x.2.2.map (· / x.2.1) := by fun_prop
  refine ComputablePred.of_eq ?_ fun x => (valuation_compatible_iff_finite_tests (b := (S (x.2.2.map (· / x.2.1))).2) fun z hz =>
    ((s₂ _).2 _).1 ((s₂ _).1 _ (List.mem_map_of_mem hz))).symm
  refine eventually_mono (computable_pred_exists_mem_list (computable_pred_eq .snd (.const 0)).not (by fun_prop)) (computable_pred_or (computable_pred_eq (by fun_prop) (.const 0))
    (computable_pred_forall_mem_list (computable_pred_imp (prod_lt_prod_iff (by fun_prop) .snd) (ComputablePred.not ?_)) (exists_preimage_of_polynomial_relation (add (Computable.snd.comp (s₁.comp r)) (.const 1)))))
  exact (comp_pow_eq_pow_comp computable_padic_small_embedding (Computable.snd.pair (r.comp .fst))).of_eq fun x => by simp only [List.forall_mem_map]

end NumberFieldEmbeddings_1
