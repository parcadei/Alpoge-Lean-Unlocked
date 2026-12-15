import P.PolynomialExpressionBoundMapOfMonomial_M95568

namespace w_arith.UniformTestBounds.LocalIntegralBounds
open has_bounded_polynomial_representation.V IsLocalRing IntermediateField Module
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {x : L} {T : Finset K}
  {a t e e' : K}

theorem residue_mem_simple_adjoin (V : ValuationExtensionWithFrame L W) (h : TranslatedFrame K V.V (polynomial_expression_bound_map_of_monomials x a e)) (m : polynomial_expression_bound_map_of_monomials x t e' ∈ V.V) :
    V.dist_le_of_rare_residue_error (polynomial_expression_bound_map_of_monomials x t e') ∈ (ResidueField W)⟮V.dist_le_of_rare_residue_error (polynomial_expression_bound_map_of_monomials x a e)⟯ := by
  obtain ⟨g1, g2⟩ := pow_dvd_of_mem_sup_span V.above h m
  rw [expand_linear_polynomial_difference x a t (exponent_ne_zero_of_translated_frame h) e', V.residue_reduction_add (mul_mem h.1 ((V.above _).2 g1)) ((V.above _).2 g2),
    V.reduce_prime_pow_mul h.1 ((V.above _).2 g1), V.map_algebra_map_eq_algebra_map_residue ⟨_, g1⟩, V.map_algebra_map_eq_algebra_map_residue ⟨_, g2⟩]
  exact add_mem (mul_mem (mem_adjoin_simple_self _ _) (_root_.algebraMap_mem _ _)) (_root_.algebraMap_mem _ _)

theorem linear_generators_vec_mul (x : L) (a t e : K) : polynomial_expression_bound_map_of_monomials x t e = polynomial_expression_bound_map_of_monomials x a e - algebraMap K L ((t - a) / e) := by
  simp only [polynomial_expression_bound_map_of_monomials, map_div₀, map_sub]
  rw [← sub_div, sub_sub_sub_cancel_right]

theorem adjoin_linear_fraction_eq (he : e ≠ 0) : K⟮polynomial_expression_bound_map_of_monomials x a e⟯ = K⟮x⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
  · exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (_root_.algebraMap_mem _ _)) (_root_.algebraMap_mem _ _)
  · have : polynomial_expression_bound_map_of_monomials x a e * algebraMap K L e + algebraMap K L a ∈ K⟮polynomial_expression_bound_map_of_monomials x a e⟯ :=
      add_mem (mul_mem (mem_adjoin_simple_self _ _) (_root_.algebraMap_mem _ _)) (_root_.algebraMap_mem _ _)
    have n : polynomial_expression_bound_map_of_monomials x a e * algebraMap K L e + algebraMap K L a = x := by
      rw [polynomial_expression_bound_map_of_monomials, div_mul_cancel₀ _ ((map_ne_zero _).2 he), sub_add_cancel]
    rwa [n] at this

theorem valuation_aeval_le (h : e / e' ∈ W) (he : e' ≠ 0) : W.valuation e ≤ W.valuation e' := by
  rwa [← W.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 he))] at h

variable [IsAlgClosed K] [Mie_100 K L]

omit [Mie_100 K L] in
theorem transcendental_linear_fraction (hx : Transcendental K x) (he : e ≠ 0) : Transcendental K (polynomial_expression_bound_map_of_monomials x a e) := transcendental_of_not_mem_range fun c hc => by
  refine hx ?_
  have : x = algebraMap K L (c * e + a) := by
    rw [map_add, map_mul, hc, polynomial_expression_bound_map_of_monomials, div_mul_cancel₀ _ ((map_ne_zero _).2 he), sub_add_cancel]
  exact this ▸ isAlgebraic_algebraMap _

variable [CharZero K] (h : ValuedJoinHypotheses) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem translated_frame_valuation_bound (V : ValuationExtensionWithFrame L W) (ha : a ∈ T) (hm : TranslatedFrame K V.V (polynomial_expression_bound_map_of_monomials x a e)) (E : Finset K) (hE : E ⊆ T)
    (h1 : ∀ t ∈ E, (t - a) / e ∈ W) (h2 : ∀ t ∈ E, ∀ t' ∈ E, t ≠ t' → W.valuation e ≤ W.valuation (t - t'))
    (S : Finset (PadicComplexValuation (ResidueField W) V.extended_coordinate_values)) (hS : ∀ P, ¬ Flat x T (PolynomialIdentityWitness.ring ⟨V, P⟩).toSubring → P ∈ S) :
    (finrank (ResidueField W)⟮V.dist_le_of_rare_residue_error (polynomial_expression_bound_map_of_monomials x a e)⟯ V.extended_coordinate_values : ℤ) * (E.card - 1) ≤ 2 * V.g - 2 + S.card := by
  obtain ⟨ist_101, i0, ite_101, -⟩ := h.basic K L W hq
  have ite_102 := (ite_101 V).1
  have tr := ((ite_101 V).2.2.1 _).1 hm
  obtain ⟨_, H⟩ := h.sum_place_terms_sub_one_le _ _ _ tr
  let ρ : E → ResidueField W := fun t => residue W ⟨_, h1 t t.2⟩
  have inj : Function.Injective ρ := fun t t' c => by_contra fun n => by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, W.valuation_lt_one_iff] at c
    change W.valuation ((t - a) / e - (t' - a) / e) < 1 at c
    rw [← sub_div, sub_sub_sub_cancel_right, map_div₀,
      div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (exponent_ne_zero_of_translated_frame hm)))] at c
    exact c.not_ge (h2 t t.2 t' t'.2 fun z => n (Subtype.ext z))
  obtain ⟨A, hA⟩ := exists_eventual_measure_bound tr (Finset.univ.image ρ)
  have k := (H _ A hA).1
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe] at k
  have sub : A ⊆ S := fun P hP => hS P <| by
    rcases lt_or_ge 1 (P.1 (V.dist_le_of_rare_residue_error (polynomial_expression_bound_map_of_monomials x a e))) with c | c
    · exact not_flat_of_residue h hq ⟨V, P⟩ ha (translated_frame_one hm) c.ne'
    · obtain ⟨t, -, ht⟩ := Finset.mem_image.1 (((hA P).1 hP).resolve_left c.not_gt)
      have m := (V.above _).2 (h1 t t.2)
      refine not_flat_of_residue h hq ⟨V, P⟩ (hE t.2) (e := e) ?_ (ne_of_lt ?_)
      · rw [linear_generators_vec_mul x a]
        exact le_antisymm ((V.V.valuation_le_one_iff _).2 (sub_mem hm.1 m)) (hm.2 _)
      · change P.1 (V.dist_le_of_rare_residue_error _) < 1
        rw [linear_generators_vec_mul x a, V.red_sub hm.1 m, V.map_algebra_map_eq_algebra_map_residue ⟨_, h1 t t.2⟩]
        have := P.from_spec_eval_of_is_affine_open c
        rwa [← ht] at this
  have := Finset.card_le_card sub
  unfold ValuationExtensionWithFrame.g
  omega

theorem translated_frame_estimate_of_separation (V : ValuationExtensionWithFrame L W) (a : K → K) (D : Finset K) (hD : ∀ c ∈ D, c ∈ T ∧ a c ∈ T)
    (hm : ∀ c ∈ D, TranslatedFrame K V.V (polynomial_expression_bound_map_of_monomials x (a c) (c - a c))) (h1 : ∀ c ∈ D, ∀ c' ∈ D, c ≠ c' →
      W.valuation (c - a c) ≤ W.valuation (c - c') ∨ W.valuation (c' - a c') ≤ W.valuation (c' - c))
    {c₀ : K} (h0 : c₀ ∈ D) (h2 : a c₀ ∉ D) (h3 : ∀ c ∈ D, W.valuation (c - a c) ≤ W.valuation (c - a c₀))
    (S : Finset (PadicComplexValuation (ResidueField W) V.extended_coordinate_values)) (hS : ∀ P, ¬ Flat x T (PolynomialIdentityWitness.ring ⟨V, P⟩).toSubring → P ∈ S) :
    ∑ c ∈ D, (finrank (ResidueField W)⟮V.dist_le_of_rare_residue_error (polynomial_expression_bound_map_of_monomials x (a c) (c - a c))⟯ V.extended_coordinate_values : ℤ) ≤ 2 * V.g - 2 + S.card := by
  have r : ∀ c ∈ D, W.valuation (c₀ - a c₀) ≤ W.valuation (c - a c) := fun c hc =>
    valuation_aeval_le (pow_dvd_of_mem_sup_span V.above (hm c₀ h0) (hm c hc).1).1 (exponent_ne_zero_of_translated_frame (hm c hc))
  have k := translated_frame_valuation_bound h hq V (hD c₀ h0).2 (hm c₀ h0) (insert (a c₀) D)
    (Finset.insert_subset (hD c₀ h0).2 fun c hc => (hD c hc).1) (fun t ht => ?_) (fun t ht t' ht' n => ?_) S hS
  · rw [Finset.card_insert_of_notMem h2, Nat.cast_add_one, add_sub_cancel_right, mul_comm, ← nsmul_eq_mul,
      ← Finset.sum_const] at k
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun c hc => ?_)) k
    rw [le_antisymm (adjoin_simple_le_iff.2 (residue_mem_simple_adjoin V (hm c₀ h0) (hm c hc).1))
      (adjoin_simple_le_iff.2 (residue_mem_simple_adjoin V (hm c hc) (hm c₀ h0).1))]
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · simp
    · obtain ⟨g1, g2⟩ := pow_dvd_of_mem_sup_span V.above (hm t ht) (hm c₀ h0).1
      simpa only [← add_div, sub_add_sub_cancel] using add_mem g1 g2
  · rcases Finset.mem_insert.1 ht with rfl | ht <;> rcases Finset.mem_insert.1 ht' with rfl | ht'
    · exact (n rfl).elim
    · rw [W.valuation.map_sub_swap _ t']; exact (r _ ht').trans (h3 _ ht')
    · exact (r _ ht).trans (h3 _ ht)
    · rcases h1 t ht t' ht' n with c | c
      · exact (r _ ht).trans c
      · rw [W.valuation.map_sub_swap _ t']; exact (r _ ht').trans c

end w_arith.UniformTestBounds.LocalIntegralBounds
