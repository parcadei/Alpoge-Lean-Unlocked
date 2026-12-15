module
public import P.SimpleExtensionValuationAtConstant_M41523

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

omit [IsAlgClosed k] [Mie_100 k F] in
private theorem adjoin_gen_eq_top_1 (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

open Classical in
private theorem valuation_tuple_adjoin_property {x : F} (hx : valuation_tuple_condition k x) :
    have := lie_word_functional_of_finite_extension (k := k) hx
    ∃ e : Option k ≃ PadicComplexValuation k k⟮x⟯, ∀ (c : k) (b : PadicComplexValuation k k⟮x⟯),
      b.valuation_pow_degree_le_of_total_degree_le (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
        (if e (some c) = b then 1 else 0) - (if e none = b then 1 else 0) := by
  have := lie_word_functional_of_finite_extension (k := k) hx
  obtain ⟨e, -, he⟩ := exists_generator_ratio_family (adjoin_gen_eq_top_1 (k := k) x)
  refine ⟨e, fun c b => ?_⟩
  rw [← local_order_eq_valuation_exponent, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]

private theorem valuation_tuple_spec {x : F} (hx : valuation_tuple_condition k x) :
    have := lie_word_functional_of_finite_extension (k := k) hx
    ∃ e : Option k ≃ PadicComplexValuation k k⟮x⟯, ∀ (c : k) (b : PadicComplexValuation k k⟮x⟯),
      (b.valuation_pow_degree_le_of_total_degree_le (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) < 0 ↔ b = e none) ∧
      (0 < b.valuation_pow_degree_le_of_total_degree_le (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ↔ b = e (some c)) ∧
      (b = e none → b.valuation_pow_degree_le_of_total_degree_le (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = -1) ∧
      (b = e (some c) → b.valuation_pow_degree_le_of_total_degree_le (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1) := by
  have := lie_word_functional_of_finite_extension (k := k) hx
  obtain ⟨e, he⟩ := valuation_tuple_adjoin_property hx
  refine ⟨e, fun c b => ?_⟩
  have ne : e (some c) ≠ e none := fun h => by simpa using e.injective h
  rw [he c b]
  by_cases h1 : e none = b
  · subst h1
    simp [ne]
  · by_cases h2 : e (some c) = b
    · subst h2
      simp [ne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

variable {x : F} (hx : valuation_tuple_condition k x)
include hx

theorem adjoin_field_comparison :
    have := lie_word_functional_of_finite_extension (k := k) hx
    ∃! b : PadicComplexValuation k k⟮x⟯, b.valuation_pow_degree_le_of_total_degree_le (AdjoinSimple.gen k x) < 0 ∧ b.valuation_pow_degree_le_of_total_degree_le (AdjoinSimple.gen k x) = -1 := by
  have := lie_word_functional_of_finite_extension (k := k) hx
  obtain ⟨e, he⟩ := valuation_tuple_spec hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  refine ⟨e none, ⟨(h _).1.2 rfl, (h _).2.2.1 rfl⟩, fun b hb => (h b).1.1 hb.1⟩

theorem adjoin_valuation_comparison (Q : PadicComplexValuation k F) :
    have := lie_word_functional_of_finite_extension (k := k) hx
    haveI : Nonempty (PadicComplexValuation k k⟮x⟯) := inferInstance
    ∀ b : PadicComplexValuation k k⟮x⟯, b.valuation_pow_degree_le_of_total_degree_le (AdjoinSimple.gen k x) < 0 →
      ((adjoin_differential_lie_comparison x).exists_residue_specialization Q = b ↔ Q.valuation_pow_degree_le_of_total_degree_le x < 0) := by
  intro _ b hb
  obtain ⟨e, he⟩ := valuation_tuple_spec hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  have hm := (adjoin_differential_lie_comparison x).subgroup_invariant_map_injective Q (AdjoinSimple.gen k x)
  have hp := (adjoin_differential_lie_comparison x).ramification_index_pos Q
  change Q.valuation_pow_degree_le_of_total_degree_le x = _ at hm
  rw [(h b).1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.1 rfl]
    omega
  · intro hQ
    refine (h _).1.1 ?_
    rw [hm] at hQ
    nlinarith

theorem base_scalar_identity (c : k) :
    have := lie_word_functional_of_finite_extension (k := k) hx
    ∃! b : PadicComplexValuation k k⟮x⟯, 0 < b.valuation_pow_degree_le_of_total_degree_le (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.valuation_pow_degree_le_of_total_degree_le (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1 := by
  have := lie_word_functional_of_finite_extension (k := k) hx
  obtain ⟨e, he⟩ := valuation_tuple_spec hx
  have h := he c
  refine ⟨e (some c), ⟨(h _).2.1.2 rfl, (h _).2.2.2 rfl⟩, fun b hb => (h b).2.1.1 hb.1⟩

theorem residue_zero_iff_lt_one (c : k) (Q : PadicComplexValuation k F) :
    have := lie_word_functional_of_finite_extension (k := k) hx
    haveI : Nonempty (PadicComplexValuation k k⟮x⟯) := inferInstance
    ∀ b : PadicComplexValuation k k⟮x⟯, 0 < b.valuation_pow_degree_le_of_total_degree_le (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) →
      ((adjoin_differential_lie_comparison x).exists_residue_specialization Q = b ↔ 0 < Q.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k F c)) := by
  intro _ b hb
  obtain ⟨e, he⟩ := valuation_tuple_spec hx
  have h := he c
  have hm := (adjoin_differential_lie_comparison x).subgroup_invariant_map_injective Q (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c)
  have hp := (adjoin_differential_lie_comparison x).ramification_index_pos Q
  have hφ : (adjoin_differential_lie_comparison x).φ (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
      x - algebraMap k F c := by
    rw [map_sub]
    rfl
  rw [hφ] at hm
  rw [(h b).2.1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.2 rfl]
    omega
  · intro hQ
    refine (h _).2.1.1 ?_
    rw [hm] at hQ
    nlinarith

end IntermediateFieldArithmetic
