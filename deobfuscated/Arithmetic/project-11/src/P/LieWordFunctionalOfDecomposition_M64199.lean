import P.Value_M39105
import P.ExistsRescaledParameterBounds_M09545

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

variable {Ω : Type} [Field Ω] [Algebra Alg_100 Ω]

private theorem lie_word_functional_of_decomposition (C : FixedPairDecomposition Ω) : has_bounded_polynomial_representation.V.Mie_100 Alg_100 Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩

private theorem mem_valuation_subring_of_mem_adjoin (C : FixedPairDecomposition Ω) (b : Alg_100) : Alg_100⟮C.t - algebraMap Alg_100 Ω b⟯ = Alg_100⟮C.t⟯ := by
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · exact sub_mem (mem_adjoin_simple_self Alg_100 C.t) (IntermediateField.algebraMap_mem _ b)
  · simpa using add_mem (mem_adjoin_simple_self Alg_100 (C.t - algebraMap Alg_100 Ω b))
      (IntermediateField.algebraMap_mem Alg_100⟮C.t - algebraMap Alg_100 Ω b⟯ b)

private theorem monic_relation_at_transcendental (C : FixedPairDecomposition Ω) (b : Alg_100) :
    Transcendental Alg_100 (C.t - algebraMap Alg_100 Ω b) := by
  have := lie_word_functional_of_decomposition C
  rw [has_bounded_polynomial_representation.V.transcendental_iff_not_mem_range]
  rintro ⟨a, h⟩
  exact (has_bounded_polynomial_representation.V.transcendental_iff_not_mem_range.1 C.transcendental) ⟨a + b, by rw [map_add, h, sub_add_cancel]⟩

private theorem positive_fiber_degree_eq (C : FixedPairDecomposition Ω) (b : Alg_100) :
    (has_bounded_polynomial_representation.V.exists_monic_division_degree_bound Alg_100 (C.t - algebraMap Alg_100 Ω b))⁺.degree = C.residue_degree_eq_finrank_of_surjective := by
  have := lie_word_functional_of_decomposition C
  rw [has_bounded_polynomial_representation.V.positive_divisor_degree_eq_finrank (monic_relation_at_transcendental C b)]
  exact_mod_cast congrArg (fun L : IntermediateField Alg_100 Ω => finrank L Ω) (mem_valuation_subring_of_mem_adjoin C b)

private theorem positive_part_eq_ramification (C : FixedPairDecomposition Ω) {v : has_bounded_polynomial_representation.V.PadicComplexValuation Alg_100 Ω} {b : Alg_100} {e : ℕ} (h : C.Over v b e) :
    (has_bounded_polynomial_representation.V.exists_monic_division_degree_bound Alg_100 (C.t - algebraMap Alg_100 Ω b))⁺ v = e := by
  have := lie_word_functional_of_decomposition C
  change (has_bounded_polynomial_representation.V.exists_monic_division_degree_bound Alg_100 (C.t - algebraMap Alg_100 Ω b) v)⁺ = e
  rw [has_bounded_polynomial_representation.V.local_order_eq_valuation_exponent, has_bounded_polynomial_representation.V.order_eq_neg_exponent h.2, neg_neg, posPart_eq_self.2 (Int.natCast_nonneg e)]

private theorem sum_le_degree_of_nonneg {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) (S : Finset X) :
    ∑ x ∈ S, D x ≤ D.degree := by
  rw [← Finset.sum_filter_ne_zero, Finsupp.degree]
  exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hx).2)
    fun x _ _ => hD x

theorem integral_integer_criterion_1 : number_field_subextension_condition_1 := by
  intro Ω _ _ C
  have := lie_word_functional_of_decomposition C
  change (∀ v : has_bounded_polynomial_representation.V.PadicComplexValuation Alg_100 Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧
    (∀ (v : has_bounded_polynomial_representation.V.PadicComplexValuation Alg_100 Ω) b e, C.Over v b e → e ≤ C.residue_degree_eq_finrank_of_surjective) ∧
    (∀ b, {v : has_bounded_polynomial_representation.V.PadicComplexValuation Alg_100 Ω | ∃ e, C.Over v b e}.encard ≤ C.residue_degree_eq_finrank_of_surjective) ∧
    ∀ w : Ω, (∀ v : has_bounded_polynomial_representation.V.PadicComplexValuation Alg_100 Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin Alg_100 {C.t}) w
  refine ⟨fun P wed_100 => ?_, fun v b e h => ?_, fun b => ?_, fun w hw => ?_⟩
  · have hb := P.from_spec_eval_of_is_affine_open (f := C.t) wed_100
    have h0 : C.t - algebraMap Alg_100 Ω (P.ev C.t) ≠ 0 := fun e =>
      monic_relation_at_transcendental C (P.ev C.t) (e ▸ isAlgebraic_zero)
    have hpos := (P.valuation_factor_pos_of_finite h0).2 hb
    refine ⟨P.ev C.t, (P.valuation_pow_degree_le_of_total_degree_le (C.t - algebraMap Alg_100 Ω (P.ev C.t))).toNat, by omega, ?_⟩
    rw [P.valuation_eq_exp_neg_valuation_exponent h0, Int.toNat_of_nonneg hpos.le]
  · have hle := sum_le_degree_of_nonneg (posPart_nonneg (has_bounded_polynomial_representation.V.exists_monic_division_degree_bound Alg_100 (C.t - algebraMap Alg_100 Ω b))) {v}
    rw [Finset.sum_singleton, positive_part_eq_ramification C h, positive_fiber_degree_eq] at hle
    exact_mod_cast hle
  · set D := (has_bounded_polynomial_representation.V.exists_monic_division_degree_bound Alg_100 (C.t - algebraMap Alg_100 Ω b))⁺ with hD
    have hsub : {v : has_bounded_polynomial_representation.V.PadicComplexValuation Alg_100 Ω | ∃ e, C.Over v b e} ⊆ (D.support : Set (has_bounded_polynomial_representation.V.PadicComplexValuation Alg_100 Ω)) := by
      rintro v ⟨e, h⟩
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hD, positive_part_eq_ramification C h]
      exact_mod_cast h.1.ne'
    have hfin := D.support.finite_toSet.subset hsub
    rw [hfin.encard_eq_coe_toFinset_card]
    have hle := sum_le_degree_of_nonneg (posPart_nonneg (has_bounded_polynomial_representation.V.exists_monic_division_degree_bound Alg_100 (C.t - algebraMap Alg_100 Ω b))) hfin.toFinset
    rw [positive_fiber_degree_eq] at hle
    have hcard : (hfin.toFinset.card : ℤ) ≤ ∑ v ∈ hfin.toFinset, D v := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Finset.sum_le_sum fun v wed_100 => ?_
      obtain ⟨e, h⟩ := hfin.mem_toFinset.1 wed_100
      rw [hD, positive_part_eq_ramification C h]
      exact_mod_cast h.1
    exact_mod_cast hcard.trans hle
  · exact has_bounded_polynomial_representation.V.integral_of_valuation_bounds _ (fun P hP =>
        hw P (hP _ (Algebra.self_mem_adjoin_singleton Alg_100 C.t)))
      ⟨C.t, Algebra.self_mem_adjoin_singleton Alg_100 C.t, C.transcendental⟩

end ExplicitBounds_1.NumberFieldPlaces_1
