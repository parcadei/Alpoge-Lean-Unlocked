import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_field_extension_holds

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def admissible_scale_preimage_shear (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) (hV : PolynomialTraceRealization b V) :
    ValuationSubring F where
  carrier := {f | ∃ c : Ω, c ≠ 0 ∧ algebraMap Ω F c * f ∈ V}
  mul_mem' := by
    rintro f g ⟨c, hc, hf⟩ ⟨c', hc', hg⟩
    refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
    have e : algebraMap Ω F (c * c') * (f * g) =
        (algebraMap Ω F c * f) * (algebraMap Ω F c' * g) := by
      rw [map_mul]; ring
    rw [e]
    exact mul_mem hf hg
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    have key : ∀ (f g : F) (c c' : Ω), c ≠ 0 → c' ≠ 0 → b c ≤ b c' →
        algebraMap Ω F c * f ∈ V → algebraMap Ω F c' * g ∈ V →
          algebraMap Ω F c * (f + g) ∈ V := by
      intro f g c c' hc hc' hle hf hg
      have hq : algebraMap Ω F (c / c') ∈ V := hV _ (by
        rw [map_div₀]
        exact div_le_one_of_le₀ hle (by positivity))
      have e : algebraMap Ω F (c / c') * algebraMap Ω F c' = algebraMap Ω F c := by
        rw [← map_mul, div_mul_cancel₀ c hc']
      have hg' : algebraMap Ω F c * g ∈ V := by
        rw [← e, mul_assoc]
        exact mul_mem hq hg
      rw [mul_add]
      exact add_mem hf hg'
    rintro f g ⟨c, hc, hf⟩ ⟨c', hc', hg⟩
    rcases le_total (b c) (b c') with hle | hle
    · exact ⟨c, hc, key f g c c' hc hc' hle hf hg⟩
    · refine ⟨c', hc', ?_⟩
      rw [add_comm]
      exact key g f c' c hc' hc hle hg hf
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro f ⟨c, hc, hf⟩
    exact ⟨c, hc, by rw [mul_neg]; exact neg_mem hf⟩
  mem_or_inv_mem' := by
    intro f
    rcases V.mem_or_inv_mem f with h | h
    · exact Or.inl ⟨1, one_ne_zero, by simpa using h⟩
    · exact Or.inr ⟨1, one_ne_zero, by simpa using h⟩

def prime_degree_bounds_map_cast_int_matrix {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (i : S.ι) (b : Valuation Ω ℝ≥0)
    (hM : CompatibleValuationReductions b M.toResidueValuationFamily) (V : ValuationSubring F) (hle : ∀ f ∈ V, M.v i f ≤ 1) :
    ValuationSubring (S.K i) where
  carrier := M.red i '' (V : Set F)
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, mul_mem hf hg, hM.reduce_prime_pow_mul i f g (hle f hf) (hle g hg)⟩
  one_mem' := ⟨1, V.one_mem, hM.pow_succ_le_sup i⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, add_mem hf hg, hM.residue_reduction_add i f g (hle f hf) (hle g hg)⟩
  zero_mem' := ⟨0, V.zero_mem, hM.red_zero i⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, neg_mem hf, hM.reduction_neg (hle f hf)⟩
  mem_or_inv_mem' := by
    intro y
    obtain ⟨f, hf1, rfl⟩ := hM.exists_at_valuation i y
    by_cases h0 : M.red i f = 0
    · exact Or.inl ⟨0, V.zero_mem, by rw [hM.red_zero i, h0]⟩
    have wed_100 : M.v i f = 1 := (hM.valuation_eq_one_iff_red_ne_zero hf1).2 h0
    rcases V.mem_or_inv_mem f with h | h
    · exact Or.inl ⟨f, h, rfl⟩
    · exact Or.inr ⟨f⁻¹, h, hM.red_inv_of_valuation_one wed_100⟩

variable [IsCurveFunctionField Ω F] {t : Ω}

theorem trace_realization_at_place (k : NormalLevelSubgroup) (h : TrivialPolynomialReduction L t) (X : Frame Ω F) {b : AbsoluteValueExtensionPoint L t} {S : FiniteFieldFamily L}
    {M : AnalyticLocalSection Ω F S} (hM : LocalSectionSlopeCondition b.1 M) {V : ValuationSubring F} (hV : PolynomialTraceRealization b.1 V)
    (x : Place_1 Ω F) (hx : ∀ g, x.finrank_le_sum_local_contributions 1 g → g ∈ V) : ∀ a ∈ M.Pol_101 (M.sp x), a ∈ V := by
  intro a ha
  have hx0 : x.finrank_le_sum_local_contributions 0 a := ha.1 x (M.over_specialization x)
  have h1 := x.vanishing_order_sub_value k.has_100 hx0
  have wed_100 := ((k.relation_height_data h X hM).value (M.sp x) a ha).2 x (M.over_specialization x)
  have hb : b.1 (x.val a) ≤ 1 := (k.alg_closed_extension_of_trivial_reduction h b).dir_103 wed_100
  have e : a = (a - algebraMap Ω F (x.val a)) + algebraMap Ω F (x.val a) := by ring
  rw [e]
  exact add_mem (hx _ h1) (hV _ hb)

theorem trace_realization_valuation_bound (k : NormalLevelSubgroup) (h : TrivialPolynomialReduction L t) (X : Frame Ω F) {b : AbsoluteValueExtensionPoint L t} {S : FiniteFieldFamily L}
    {M : AnalyticLocalSection Ω F S} (hM : LocalSectionSlopeCondition b.1 M) {V : ValuationSubring F} (hV : PolynomialTraceRealization b.1 V) (i : S.ι)
    (hle : ∀ f ∈ V, M.v i f ≤ 1) (hlt : ∀ f, M.v i f < 1 → f ∈ V) :
    ∃ β, ∀ a ∈ M.Pol_101 β, a ∈ V := by
  have h_ne_131 := hM.toCompatibleValuationReductions
  have key : ∀ a, M.v i a ≤ 1 → M.red i a ∈ prime_degree_bounds_map_cast_int_matrix M i b.1 h_ne_131 V hle → a ∈ V := by
    rintro a ha ⟨f, hf, period_pairing_add_left_1⟩
    have hlt' : M.v i (a - f) < 1 := (h_ne_131.witt_reduction_eq_iff ha (hle f hf)).1 period_pairing_add_left_1.symm
    have := add_mem (hlt _ hlt') hf
    simpa using this
  by_cases hT : prime_degree_bounds_map_cast_int_matrix M i b.1 h_ne_131 V hle = ⊤
  · obtain ⟨P⟩ : Nonempty (Place_1 L (S.K i)) := by
      have := k.has_100.algebraic_field_condition_1 L (S.K i)
      exact inferInstance
    refine ⟨⟨i, P⟩, fun a ha => key a ha.2.1 ?_⟩
    rw [hT]
    exact ValuationSubring.mem_top _
  · let P : Place_1 L (S.K i) := ⟨prime_degree_bounds_map_cast_int_matrix M i b.1 h_ne_131 V hle,
      fun c => ⟨_, hV _ ((k.alg_closed_extension_of_trivial_reduction h b).pol_103 c), h_ne_131.map_algebra_map_eq_algebra_map_residue i c⟩, hT⟩
    refine ⟨⟨i, P⟩, fun a ha => key a ha.2.1 ?_⟩
    have h0 := ((k.relation_height_data h X hM).value ⟨i, P⟩ a ha).1
    exact (k.has_100.field_algebra_condition_4 L (S.K i) P _).2 h0

end valuation_field_extension_holds

theorem valuation_field_extension_holds : valuation_field_extension_1 := by
  intro k hU hR _ L Ω F _ _ _ _ _ _ t h X b S M hM V hV
  by_cases h_mem_2487 : ∀ a : Ω, algebraMap Ω F a ∈ V
  · by_cases hT : V = ⊤
    · obtain ⟨i⟩ := S.pos
      obtain ⟨P⟩ : Nonempty (Place_1 L (S.K i)) := by
        have := k.has_100.algebraic_field_condition_1 L (S.K i)
        exact inferInstance
      exact ⟨⟨i, P⟩, fun a _ => hT ▸ ValuationSubring.mem_top a⟩
    · let x : Place_1 Ω F := ⟨V, h_mem_2487, hT⟩
      refine ⟨M.sp x, valuation_field_extension_holds.trace_realization_at_place k h X hM hV x fun g hg => ?_⟩
      exact (k.has_100.field_algebra_condition_4 Ω F x g).2 (x.place_order_antitone (by norm_num) hg)
  have hiff : ∀ a, algebraMap Ω F a ∈ V ↔ b.1 a ≤ 1 :=
    ((hU L Ω t h F V).2 b hV).resolve_left h_mem_2487
  by_cases hW : valuation_field_extension_holds.admissible_scale_preimage_shear b.1 V hV = ⊤
  · have aev_102 : ∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V := fun f => by
      have hf : f ∈ valuation_field_extension_holds.admissible_scale_preimage_shear b.1 V hV := hW ▸ ValuationSubring.mem_top f
      obtain ⟨c, hc, hcf⟩ := hf
      exact ⟨c, hc, by rwa [Algebra.smul_def]⟩
    obtain ⟨w, hw1, hw⟩ := hR L Ω F b.1 (k.alg_closed_extension_of_trivial_reduction h b) V hiff aev_102
    obtain ⟨β, hβ⟩ := hM.centre w hw1
    rcases k.loc.inside L Ω F t h X b S M hM β w hw1 hβ with hw' | hw' | ⟨h1, h2⟩
    · rw [hw'] at hw
      exact valuation_field_extension_holds.trace_realization_valuation_bound k h X hM hV β.1 (fun f hf => (hw f).2 hf) (fun f hf => (hw f).1 hf)
    · rw [hw'] at hw
      exact valuation_field_extension_holds.trace_realization_valuation_bound k h X hM hV (S.adj_100 β).1 (fun f hf => (hw f).2 hf)
        (fun f hf => (hw f).1 hf)
    · refine ⟨β, fun a ha => ?_⟩
      obtain ⟨e, he, a', ha', a'', ha'', rfl⟩ := (k.loc.split L Ω F t h X b S M hM β).2 a ha
      refine add_mem (add_mem (hV e he) ?_) ?_
      · apply (hw _).1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hβ a' ha')) h1
      · apply (hw _).1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hβ a'' ha'')) h2
  · have h_loc_11204 : ∀ c : Ω, algebraMap Ω F c ∈ valuation_field_extension_holds.admissible_scale_preimage_shear b.1 V hV := by
      intro c
      by_cases hc : c = 0
      · rw [hc, map_zero]
        exact (valuation_field_extension_holds.admissible_scale_preimage_shear b.1 V hV).zero_mem
      · refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
        exact V.one_mem
    let x : Place_1 Ω F := ⟨valuation_field_extension_holds.admissible_scale_preimage_shear b.1 V hV, h_loc_11204, hW⟩
    refine ⟨M.sp x, valuation_field_extension_holds.trace_realization_at_place k h X hM hV x fun g hg => ?_⟩
    by_contra hg'
    have hg0 : g ≠ 0 := fun e => hg' (e ▸ V.zero_mem)
    have hinv : g⁻¹ ∈ V := (V.mem_or_inv_mem g).resolve_left hg'
    have hx : x.finrank_le_sum_local_contributions 0 g⁻¹ := (k.has_100.field_algebra_condition_4 Ω F x _).1 ⟨1, one_ne_zero, by simpa using hinv⟩
    rw [x.filtration_iff_le_valuation (inv_ne_zero hg0), x.valuation_exponent_inv_3 k.has_100.intermediate_field_polynomial_condition_holds_6 hg0] at hx
    rw [x.filtration_iff_le_valuation hg0] at hg
    omega

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
