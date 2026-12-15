import P.KroneckerBoundAddSingle_M49036
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K Y : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup Y] [Module Ω Y]
  {t : Ω} {Λ : ValuationSubring K → Set Y}

theorem Closed_1.pol_100 (h : Closed_1 Ω Λ) {V : ValuationSubring K} {b : Valuation Ω ℝ≥0} (hV : siegel_scale_bounds b V) {S : Finset Y}
    {c : Y → Ω} (hc : ∀ s ∈ S, b (c s) ≤ 1) (hS : ∀ s ∈ S, s ∈ Λ V) : ∑ s ∈ S, c s • s ∈ Λ V :=
  Finset.sum_induction _ (· ∈ Λ V) (fun a b ha hb => (h V).2.1 a ha b hb) (h V).1 fun s hs =>
    (h V).2.2 _ (hV _ (hc s hs)) _ (hS s hs)

theorem exists_polynomial_trace_realization_1 (hG : WeightedRingFiltration) (ht : TrivialPolynomialReduction L t) (h : Closed_1 Ω Λ) (S : Finset Y)
    (hS : ∀ V, Over L Ω V → ∀ s ∈ S, s ∈ Λ V) :
    sub_100 Λ (fun b : AbsoluteValueExtensionPoint L t => affine_relation_bifiltration_transfer b.1 (S : Set Y)) (.span Ω (S : Set Y)) ∧
      PolynomialTraceRealization (fun b : AbsoluteValueExtensionPoint L t => affine_relation_bifiltration_transfer b.1 (S : Set Y)) (.span Ω (S : Set Y)) S := by
  obtain ⟨g1, g2⟩ := hG L Ω t ht Y S
  refine ⟨⟨g1, fun b V hV φ hφ hn => ?_⟩, fun s hs => ⟨Submodule.subset_span hs, fun b => ?_⟩⟩
  · obtain ⟨c, hc, rfl⟩ := (g2 b φ hφ 1).mp hn
    exact h.pol_100 hV hc (hS V hV.over)
  · refine (g2 b s (Submodule.subset_span hs) 1).mpr ⟨fun z => if z = s then 1 else 0, fun z _ => ?_, ?_⟩
    · by_cases h : z = s <;> simp [h]
    · simp [ite_smul, Finset.mem_coe.mp hs]

theorem span_image_mem_of_generators (hG : WeightedRingFiltration) (ht : TrivialPolynomialReduction L t) (S : Finset Y) (f : Y →ₗ[Ω] Y) {ν : AbsoluteValueExtensionPoint L t → Y → ℝ≥0}
    {U : Submodule Ω Y} (hU : is_bounded_subspace ν U) (hS : ∀ s ∈ S, f s ∈ U ∧ ∀ b, ν b (f s) ≤ 1) :
    ∀ φ ∈ Submodule.span Ω (S : Set Y), f φ ∈ U ∧ ∀ b, ν b (f φ) ≤ affine_relation_bifiltration_transfer b.1 (S : Set Y) φ := fun φ hφ => by
  refine ⟨(Submodule.span_le (p := U.comap f)).mpr (fun s hs => (hS s hs).1) hφ, fun b => ?_⟩
  obtain ⟨c, hc, e⟩ := ((hG L Ω t ht Y S).2 b φ hφ _).mp le_rfl
  generalize affine_relation_bifiltration_transfer b.1 (S : Set Y) φ = r at hc
  rw [e, map_sum]
  refine valuation_sum_le_2 (hU.1 b) _ fun s hs => ?_
  rw [map_smul, period_pair_smul_1 (hU.1 b) _ (hS s hs).1]
  exact ⟨U.smul_mem _ (hS s hs).1, (mul_le_of_le_one_right' ((hS s hs).2 b)).trans (hc s hs)⟩

theorem pol_103 (b : AbsoluteValueExtensionPoint L t) (c : L) : b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

end

theorem valuation_restriction_theorem : valued_intermediate_field_independence := by
  intro ⟨hC, hA⟩ hG h_loc_10133 h_loc_10724 h_loc_4534 h_loc_1522 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ ⟨j₀⟩ S₀ S hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := h_loc_10724 L Ω K t x ht hx B hB F y hy
  have hD := h_loc_4534 L Ω K t x ht hx B hB F y hy E l hL
  have scale_cutoff_1 : ∀ j, polynomial_family_relation (S j) := fun j => (hW j).2.1
  have n0 := (hW j₀).1
  obtain ⟨C, h_le_1259⟩ := h_loc_1522 L Ω K t x ht hx B hB F y hy J S₀ S hW
  refine ⟨max C (dot_singleton_coordinate Ω y B (is_algebraic_of_mem_adjoin_1 K S₀) (is_algebraic_of_mem_adjoin_1 K S₀) / 2 -
    weighted_subspace_height (fun b : AbsoluteValueExtensionPoint L t => affine_relation_bifiltration_transfer b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F))), fun α => ?_⟩
  induction α using finsupp_single_induction with
  | h0 =>
    intro ν U hI hH
    have hP := algebraic_coordinate_data_norm h_loc_10133 hL hW j₀ 0
    have e0 : norm_kronecker_eq_mul K S₀ S 0 = is_algebraic_of_mem_adjoin_1 K S₀ := by simp [norm_kronecker_eq_mul, mono]
    have e1 : prods_1 S₀ S 0 = S₀ := by simp [prods_1]
    rw [e0] at hP hI ⊢
    rw [e1] at hH
    obtain ⟨d1, d2⟩ := hD _ hP
    rw [(hL.cl _ n0).1, ← (hW j₀).2.2.1] at d1 d2
    have k := span_image_mem_of_generators hG ht S₀ LinearMap.id hI.1 hH
    have log_104 : U = Submodule.span Ω (S₀ : Set F) := le_antisymm (d2 ν U hI).1 fun φ h => (k φ h).1
    have mul_106 := valuation_injective_comparison hA ht (ν' := ν) LinearMap.id (hG L Ω t ht F S₀).1 (by rw [Submodule.map_id, ← log_104]; exact hI.1)
      (fun b v wed_100 => (k v wed_100).2 b) fun _ _ h => h
    rw [Submodule.map_id] at mul_106
    refine ⟨log_104 ▸ d1, ?_⟩
    simp only [Finsupp.zero_apply, Nat.cast_zero, Finset.sum_const_zero, zero_add, mul_one]
    rw [log_104]
    linarith [le_max_right C (dot_singleton_coordinate Ω y B (is_algebraic_of_mem_adjoin_1 K S₀) (is_algebraic_of_mem_adjoin_1 K S₀) / 2 -
      weighted_subspace_height (fun b : AbsoluteValueExtensionPoint L t => affine_relation_bifiltration_transfer b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F)))]
  | h α j ih =>
    intro ν U hI hH
    obtain ⟨c, a, ha, h⟩ := h_le_1259 j
    obtain ⟨g1, g2⟩ := exists_polynomial_trace_realization_1 hG ht (closed_pullback (norm_kronecker_eq_mul K S₀ S α)) (prods_1 S₀ S α) fun V hV s hs =>
      mem_local_family_of_mem_products n0 scale_cutoff_1 α hV hs
    obtain ⟨ist_101, ite_101⟩ := ih _ _ g1 g2
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := h α _ rfl _ ν _ U g1 ist_101 hI (span_image_mem_of_generators hG ht _ (LinearMap.mulLeft Ω a) hI.1 fun s hs => by
      have q : ∀ r : S j, algebraMap L Ω (c r) • (s * r) ∈ U ∧ ∀ b, ν b (algebraMap L Ω (c r) • (s * r)) ≤ 1 := fun r => by
        obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := hH (s * r) (by rw [products_add_single]; exact Finset.mul_mem_mul hs r.2)
        exact ⟨U.smul_mem _ bracket_quadratic_form_le, fun b => by
          rw [period_pair_smul_1 (hI.1.1 b) _ bracket_quadratic_form_le]; exact mul_le_one' (pol_103 b _) (definable_formula_exists_arrays b)⟩
      have e : LinearMap.mulLeft Ω a s = ∑ r : S j, algebraMap L Ω (c r) • (s * r) := by
        rw [LinearMap.mulLeft_apply, ha, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by rw [Algebra.smul_def]; ring
      rw [e]
      exact ⟨sum_mem fun r _ => (q r).1, fun b => valuation_sum_le_2 (hI.1.1 b) _ fun r _ => ⟨(q r).1, (q r).2 b⟩⟩) hH
    refine ⟨shifted_commutator_sandwich_eq_zero, ?_⟩
    have e : ∑ i, ((α + Finsupp.single j 1 : J →₀ ℕ) i : ℝ) = ∑ i, (α i : ℝ) + 1 := by
      simp [Finset.sum_add_distrib, Finsupp.single_apply]
    rw [e]
    linarith [le_max_left C (dot_singleton_coordinate Ω y B (is_algebraic_of_mem_adjoin_1 K S₀) (is_algebraic_of_mem_adjoin_1 K S₀) / 2 -
      weighted_subspace_height (fun b : AbsoluteValueExtensionPoint L t => affine_relation_bifiltration_transfer b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F)))]

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
