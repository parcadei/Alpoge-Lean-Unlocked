import P.ExistsFiniteEvalExpansion_M19701
import P.MemPairedSpanIff_M88217
import P.AdjointMemIff_M15230
import P.ValuationApproximationOfDedekind_M86172

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

open exists_admissible_degree (valuation_approximation_of_dedekind)

namespace FilteredValuationUnit

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S}
  {P : Finset S.monodromy_comparison_condition} {t : Ω} {b : AbsoluteValueExtensionPoint L t} {ε : F} {β : S.monodromy_comparison_condition} {V : ValuationSubring F}

theorem valuation_approximation_eq_one (hM : LocalSectionSlopeCondition b.1 M) (hP : P ⊆ S.filtration_data_of_injective_cast) (hε : ε = 1 ∨ ε = -1) (β : S.monodromy_comparison_condition) :
    M.v β.1 (valuation_approximation_of_dedekind M P ε β) = 1 := by
  unfold valuation_approximation_of_dedekind
  split_ifs with h
  exacts [valuation_extension_condition.valuation_parameter_sum_eq_one hM (valuation_extension_condition.mem_marked_fiber_of_mem_or_adjoint hP h) hε, map_one _]

theorem valuation_indexed_polynomial_eq_one (hM : LocalSectionSlopeCondition b.1 M) (β : S.monodromy_comparison_condition) : M.v β.1 (indexed_univariate_polynomial M P β) = 1 := by
  unfold indexed_univariate_polynomial
  split_ifs
  exacts [valuation_extension_condition.section_parameter_value_eq_one hM β, map_one _]

theorem indexed_polynomial_ne_zero (hM : LocalSectionSlopeCondition b.1 M) (β : S.monodromy_comparison_condition) : indexed_univariate_polynomial M P β ≠ 0 := fun h => by simpa [h] using valuation_indexed_polynomial_eq_one (P := P) hM β

theorem quotient_mem_valuation_ring (hM : LocalSectionSlopeCondition b.1 M) (hε : ε = 1 ∨ ε = -1) (h : EtaleSolution M P β V) : valuation_approximation_of_dedekind M P ε β / indexed_univariate_polynomial M P β ∈ V := by
  have h0 := indexed_polynomial_ne_zero (P := P) hM β
  have h1 := h.2
  simp only [valuation_approximation_of_dedekind, indexed_univariate_polynomial, valuation_extension_condition.adjoint_mem_or_iff] at h0 h1 ⊢
  split_ifs at h0 h1 ⊢
  · rw [add_div, div_self h0, mul_div_assoc]
    exact add_mem V.one_mem (mul_mem (h.1 _ (valuation_extension_condition.sign_mem_of_monodromy M β hε)) h1)
  · exact h1

omit [Algebra L Ω] in
theorem zero_bounded_and_mem_polar : 0 ∈ M.Pol_101 β := ⟨fun _ _ => .inl rfl, by simp, by simp⟩

variable [hF : IsCurveFunctionField Ω F]

theorem evaluation_at_injective_places (k : NormalLevelSubgroup) (a : F) : {x : Place_1 Ω F | ¬x.finrank_le_sum_local_contributions 0 a}.Finite := by
  by_cases h : a = 0
  · exact Set.finite_empty.subset fun x hx => hx (.inl h)
  · exact (k.has_100.algebraic_relation Ω F a h).subset fun x hx h0 => hx (.inr h0.ge)

theorem valuation_le_max_approximations (k : NormalLevelSubgroup) (hM : LocalSectionSlopeCondition b.1 M) (h : EtaleSolution M P β V) :
    V.valuation (indexed_univariate_polynomial M P β) ≤ max (V.valuation (valuation_approximation_of_dedekind M P 1 β)) (V.valuation (valuation_approximation_of_dedekind M P (-1) β)) := by
  have := hF.field_identity_eq
  have h0 : (2 : F) ≠ 0 := by simpa [map_ofNat] using (map_ne_zero (algebraMap Ω F)).2 two_ne_zero
  have h2 : (2 : F)⁻¹ ∈ V := by
    simpa [map_ofNat] using h.1 (algebraMap Ω F (algebraMap L Ω 2⁻¹)) ⟨fun x _ => x.constant_regular_at_place k.has_100.field_algebra_condition _,
      (hM.ext _ _).trans_le (b.valuation_algebra_map_le_one _), (hM.ext _ _).trans_le (b.valuation_algebra_map_le_one _)⟩
  have e : indexed_univariate_polynomial M P β = 2⁻¹ * (valuation_approximation_of_dedekind M P 1 β + valuation_approximation_of_dedekind M P (-1) β) := by
    unfold indexed_univariate_polynomial valuation_approximation_of_dedekind
    split_ifs <;> field_simp <;> ring
  rw [e, map_mul]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 h2)).trans (V.valuation.map_add _ _)

theorem exi_114 (o : ReductionAndAtlasHypotheses) (hB : TrivialPolynomialReduction L t) (hM : LocalSectionSlopeCondition b.1 M) (G : S.monodromy_comparison_condition → F) (k : S.monodromy_comparison_condition → ℕ)
    (h : ∀ ε : F, ε = 1 ∨ ε = -1 → CompatibleLocalFactors M (fun β => G β * valuation_approximation_of_dedekind M P ε β ^ k β) ∧
      ∀ i, S.d i + 2 < valuation_exponent M (fun β => G β * valuation_approximation_of_dedekind M P ε β ^ k β) i) : ∃ J : Finset F,
    (∀ a ∈ J, ∃ ε, (ε = 1 ∨ ε = -1) ∧ a ∈ valuation_admissible_set M fun β => G β * valuation_approximation_of_dedekind M P ε β ^ k β) ∧
      ∀ β V, EtaleSolution M P β V → J.sup V.valuation = V.valuation (G β * indexed_univariate_polynomial M P β ^ k β) := by
  obtain ⟨X⟩ := o.k.linear_independent_of_local_matrix (Ω := Ω) (F := F)
  choose s h1 h2 using fun ε hε => o.span L Ω F t hB X b S M hM _ (h ε hε).1 (h ε hε).2
  refine ⟨s 1 (.inl rfl) ∪ s (-1) (.inr rfl), fun a ha => (Finset.mem_union.1 ha).elim
    (fun ha => ⟨_, .inl rfl, h1 _ _ a ha⟩) fun ha => ⟨_, .inr rfl, h1 _ _ a ha⟩, fun β V hV => ?_⟩
  have e : ∀ ε hε, (s ε hε).sup V.valuation = V.valuation (G β) * V.valuation (valuation_approximation_of_dedekind M P ε β) ^ k β := fun ε hε => by
    obtain ⟨a, a1, a2, a3, -⟩ := h2 ε hε β
    rw [← map_pow, ← map_mul]
    exact le_antisymm (Finset.sup_le fun a ha => (valuation_aeval_le_pow V ((h ε hε).1.ne β)).2 (hV.1 _ (h1 ε hε a ha β)))
      (((valuation_aeval_le_pow V a2).2 (hV.1 _ a3)).trans (Finset.le_sup a1))
  have le := fun ε hε => (valuation_aeval_le_pow V (indexed_polynomial_ne_zero hM β)).2 (quotient_mem_valuation_ring (ε := ε) hM hε hV)
  rw [Finset.sup_union, e, e, map_mul, map_pow]
  refine le_antisymm (sup_le (mul_le_mul_right (pow_le_pow_left' (le _ (.inl rfl)) _) _)
    (mul_le_mul_right (pow_le_pow_left' (le _ (.inr rfl)) _) _)) (le_sup_iff.2 ((le_max_iff.1 (valuation_le_max_approximations o.k hM hV)).imp
      (fun h => mul_le_mul_right (pow_le_pow_left' h _) _) fun h => mul_le_mul_right (pow_le_pow_left' h _) _))

theorem monodromy_comparison_of_scale_bounds (o : ReductionAndAtlasHypotheses) (hB : TrivialPolynomialReduction L t) (hM : LocalSectionSlopeCondition b.1 M) (hP : P ⊆ S.filtration_data_of_injective_cast) {G : S.monodromy_comparison_condition → F} {k : S.monodromy_comparison_condition → ℕ}
    (hR : FiniteMeasureScaleBounds M P G k) (hε : ε = 1 ∨ ε = -1) (h : S.monodromy_comparison_condition → F) (a : F) (h1 : ∀ β, h (S.adj_100 β) = h β)
    (h2 : ∀ β, M.v β.1 (h β - a) ≤ M.v β.1 (G β)) (h3 : {x : Place_1 Ω F | ¬x.finrank_le_sum_local_contributions 0 (h (M.sp x))}.Finite) :
    ∃ φ, ∀ β V, EtaleSolution M P β V → (φ - h β) / (G β * indexed_univariate_polynomial M P β ^ k β) ∈ V := by
  obtain ⟨X⟩ := o.k.linear_independent_of_local_matrix (Ω := Ω) (F := F)
  obtain ⟨g1, g2⟩ := hR.2.2 ε hε (valuation_approximation_of_dedekind M P ε) fun _ => rfl
  have le := fun β => (h2 β).trans (le_of_eq_of_le (by simp [valuation_approximation_eq_one hM hP hε]) (frame_at_infinity_condition.valuation_le_coordinate_weight g1 β))
  obtain ⟨φ, hφ⟩ := o.transcendence_basis_specialization_step.monodromy_comparison_of_scale_bounds L Ω F t hB X b S M hM _ ∅ g1 ⟨fun β _ h => by simp at h, fun i hi => by simp at hi,
    fun i _ => by have := g2 i; omega⟩ h (fun β => by simpa [h1] using zero_bounded_and_mem_polar) (fun i Q Q' => by
      rw [← sub_sub_sub_cancel_right _ _ a]
      exact ((M.v i).map_sub _ _).trans (max_le (le ⟨i, Q⟩) (le ⟨i, Q'⟩))) h3
  refine ⟨φ, fun β V hV => ?_⟩
  have := mul_mem (hV.1 _ (hφ β)) (pow_mem (quotient_mem_valuation_ring hM hε hV) (k β))
  rwa [div_pow, div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ (right_ne_zero_of_mul (g1.ne β))] at this

end FilteredValuationUnit

theorem valued_extension_condition_holds_2 : valued_extension_condition_8 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP G k hR
  refine ⟨(FilteredValuationUnit.exi_114 o hB hM.pre G k fun ε hε => hR.2.2 ε hε _ fun _ => rfl).imp fun _ h => h.2, fun β₀ =>
    FilteredValuationUnit.monodromy_comparison_of_scale_bounds o hB hM.pre hP.sub hR (.inl rfl) _ 0 (fun β => by simp only [S.pointwise_refl_eq_1, or_comm]) (fun β => ?_)
      ((FilteredValuationUnit.evaluation_at_injective_places o.k (G β₀)).subset fun x hx h => hx ?_)⟩
  · rw [sub_zero]
    split_ifs with h
    · rcases h with rfl | rfl
      · rfl
      · have := (hR.1.adj_100 β).2.1
        rwa [map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using hR.1.ne β)] at this
    · simp
  · split_ifs
    exacts [h, .inl rfl]

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale
