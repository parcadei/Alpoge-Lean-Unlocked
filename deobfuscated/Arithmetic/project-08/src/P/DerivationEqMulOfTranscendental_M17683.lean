module
public import P.ExistsReciprocalRelation_M84773
public import P.ValuationEqOneOfOffBoundary_M85986
public import P.TranscendenceDegreeEqOne_M41288
public import P.ValuationMapEqOneOfEqOne_M93200

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
namespace intermediate_valuation_of_different_conditions

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem transcendental_of_derivation_eq_one_1 (hK : Corollaries_1.Curves_1.IsCurveFunctionField k K) {D : Derivation k K K} {t : K}
    (ht : D t = 1) : Transcendental k t := by
  intro halg
  obtain ⟨c, hc⟩ := hK.2 t halg
  rw [← hc, Derivation.map_algebraMap] at ht
  exact zero_ne_one ht

theorem derivation_eq_mul_of_transcendental [CharZero k] (hK : RegularFunctionField k K) {w : K} (hw : Transcendental k w)
    (D : Derivation k K K) (u : K) : D u = polynomial_pair_eval k K w u * D w := by
  have := has_unique_valuation_extension.function_field_finite_over_adjoin hK w hw
  obtain ⟨eva_108, -⟩ := dedekind_different_ideal_condition.differential_ne_zero_and_spans hw
  have h := congrArg D.liftKaehlerDifferential (dedekind_different_ideal_condition.kaehler_differential_eq_smul hw eva_108 u)
  simpa [Derivation.liftKaehlerDifferential_comp_D] using h

theorem inv_one_add_mem_valuation_subring {V : ValuationSubring K} {x : K} (hx : V.valuation x < 1) : (1 + x)⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, map_inv₀, Valuation.map_one_add_of_lt _ hx, inv_one]

end intermediate_valuation_of_different_conditions

open intermediate_valuation_of_different_conditions in
theorem valuation_restriction_4 : intermediate_valuation_of_different_conditions := by
  intro hU h_loc_11879 h_loc_16342 hCF k K _ _ _ _ hK D t h_loc_9617 A _ s hs V hV
  have hCK := hCF k K hK
  have ht : Transcendental k t := transcendental_of_derivation_eq_one_1 hK h_loc_9617
  have hfin := has_unique_valuation_extension.function_field_finite_over_adjoin hCK t ht
  by_cases hx : ∃ x : K, x ∉ V
  · obtain ⟨π, hπ⟩ := hU k K t ht hfin V hV hx
    have h_ne_zero_799 := different_ideal_condition_4.transcendental_of_uniformizer hV hπ
    have h_loc_9478 : D π ≠ 0 := by
      intro h0
      have h := derivation_eq_mul_of_transcendental hCK h_ne_zero_799 D t
      rw [h0, mul_zero, h_loc_9617] at h
      exact one_ne_zero h
    have hu : D (1 + π) = D π := by simp
    have hlt : V.valuation π < 1 := (hπ.2.2 π hπ.1).2 ⟨1, V.one_mem, (mul_one π).symm⟩
    have h_mem_256 : ∀ a, s a / D π ∈ V := by
      intro a
      have hreg : differential_regular_at k K V (s a • KaehlerDifferential.D k K t) :=
        (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (hs a) V) hV
      have h := (h_loc_16342 h_loc_11879 k K t ht hfin V π hV hπ (s a)).1 hreg
      rwa [derivation_eq_mul_of_transcendental hCK ht D π, h_loc_9617, mul_one]
    obtain ⟨c, h_mem_256, aev_102⟩ : ∃ c : A → K, (∀ a, c a ∈ V) ∧ ∀ a, s a = c a * D π :=
      ⟨fun a => s a / D π, h_mem_256, fun a => (div_mul_cancel₀ _ h_loc_9478).symm⟩
    refine ⟨1 + π, V.add_mem _ _ V.one_mem hπ.1, inv_one_add_mem_valuation_subring hlt, hu ▸ h_loc_9478, fun a => ?_, ?_⟩
    · rw [hu, aev_102 a, mul_div_cancel_right₀ _ h_loc_9478]
      exact h_mem_256 a
    · intro a b
      have he : ∀ a, polynomial_pair_eval k K π (c a) ∈ V := fun a => h_loc_11879 k K t ht hfin V π hV hπ (c a) (h_mem_256 a)
      have hW : s a * D (s b) - s b * D (s a) =
          D π ^ 3 * (c a * polynomial_pair_eval k K π (c b) - c b * polynomial_pair_eval k K π (c a)) := by
        simp only [aev_102, Derivation.leibniz, smul_eq_mul, derivation_eq_mul_of_transcendental hCK h_ne_zero_799 D (c a),
          derivation_eq_mul_of_transcendental hCK h_ne_zero_799 D (c b)]
        ring
      rw [hu, hW, mul_div_cancel_left₀ _ (pow_ne_zero 3 h_loc_9478)]
      exact V.sub_mem (V.mul_mem _ _ (h_mem_256 a) (he b)) (V.mul_mem _ _ (h_mem_256 b) (he a))
  · push Not at hx
    exact ⟨t, hx t, hx _, by rw [h_loc_9617]; exact one_ne_zero, fun _ => hx _, fun _ _ => hx _⟩

end w_arith.tower_pairing_criterion
