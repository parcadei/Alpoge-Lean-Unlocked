import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace subfield_valuation_of_linear_independence

theorem lift_differential_sum_eq {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ}
    {D : Fin n → Derivation L K K} {z : Fin n → K} (hD : derivation_coordinate_condition D z) {w : K} {c : Fin n → K}
    (h : KaehlerDifferential.D L K w = ∑ j, c j • KaehlerDifferential.D L K (z j)) (i : Fin n) :
    D i w = c i := by
  classical
  have := congrArg (D i).liftKaehlerDifferential h
  simpa [Derivation.liftKaehlerDifferential_comp_D, hD.1] using this

theorem differential_span_criterion_1 {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ}
    {s z : Fin n → K} {D : Fin n → Derivation L K K}
    (hD : ∀ a i, D a (s i) = if a = i then 1 else 0)
    (hs : Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (s i)) = ⊤)
    (hz : Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i)) = ⊤) :
    ∃ D' : Fin n → Derivation L K K, derivation_coordinate_condition D' z := by
  classical
  have li : LinearIndependent K (fun i => KaehlerDifferential.D L K (s i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have := congrArg (D a).liftKaehlerDifferential hg
    simpa [Derivation.liftKaehlerDifferential_comp_D, hD] using this
  have hr : Module.finrank K (KaehlerDifferential L K) = n := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk li hs.ge), Fintype.card_fin]
  let exists_common_pullback_ring := basisOfTopLeSpanOfCardEqFinrank (fun i => KaehlerDifferential.D L K (z i)) hz.ge
    (by rw [hr, Fintype.card_fin])
  have hbz : ∀ i, exists_common_pullback_ring i = KaehlerDifferential.D L K (z i) := fun i => by simp [exists_common_pullback_ring]
  refine ⟨fun a => (exists_common_pullback_ring.coord a).compDer (KaehlerDifferential.D L K), fun a i => ?_, fun w => ?_⟩
  · simp [← hbz, Finsupp.single_apply, eq_comm]
  · conv_lhs => rw [← exists_common_pullback_ring.sum_repr (KaehlerDifferential.D L K w)]
    simp [hbz]

def field {L K : Type} [Field L] [Field K] [Algebra L K]
    (N : Submodule K (KaehlerDifferential L K)) : IntermediateField L K where
  carrier := {w | KaehlerDifferential.D L K w ∈ N}
  mul_mem' {a c} ha hc := by
    simp only [Set.mem_ofPred_eq, Derivation.leibniz] at *
    exact N.add_mem (N.smul_mem _ hc) (N.smul_mem _ ha)
  one_mem' := by simp
  add_mem' {a c} ha hc := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact N.add_mem ha hc
  zero_mem' := by simp
  algebraMap_mem' r := by simp
  inv_mem' a ha := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · have := (KaehlerDifferential.D L K).leibniz_of_mul_eq_one (inv_mul_cancel₀ h)
      simp only [Set.mem_ofPred_eq] at *
      rw [this]
      exact N.smul_mem _ ha

end subfield_valuation_of_linear_independence

theorem subfield_valuation_of_linear_independence : valuation_comparison_principle := by
  intro hdiff L K _ _ _ _ n z
  refine ⟨fun hz => ?_, fun X b q trace_bound_of_entry_bounds H => ?_⟩
  · obtain ⟨D, hD⟩ := (hdiff L K n).1 z hz.1
    exact subfield_valuation_of_linear_independence.differential_span_criterion_1 hD ((hdiff L K n).2.1 z hz).1 ((hdiff L K n).2.1 z hz).1
  · obtain ⟨s, hs⟩ := trace_bound_of_entry_bounds
    obtain ⟨D, hD⟩ := (hdiff L K n).1 s hs.1
    have hz : Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i)) = ⊤ := by
      set N := Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))
      have hloc : ∀ u ∈ X.localRing_1 b q, u ∈ subfield_valuation_of_linear_independence.field N := fun u hu => by
        obtain ⟨c, -, hdu⟩ := H u hu
        show KaehlerDifferential.D L K u ∈ N
        rw [hdu]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hx : ∀ i, X.x i ∈ subfield_valuation_of_linear_independence.field N := fun i => by
        have h1 := hloc _ (mem_local_ring_of_mem_ring q (coordinate_ratio_mem_field X b i))
        have h0 := hloc _ (mem_local_ring_of_mem_ring q (coordinate_ratio_mem_field X b 0))
        have : X.x i / X.x b * (X.x 0 / X.x b)⁻¹ = X.x i := by
          rw [X.x_zero, one_div, inv_inv, div_mul_cancel₀ _ (X.x_ne b)]
        rw [← this]
        exact mul_mem h1 (inv_mem h0)
      have htop : subfield_valuation_of_linear_independence.field N = ⊤ := by
        rw [eq_top_iff, ← X.integral_comparison_eq, IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact hx i
      rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      have hw : w ∈ subfield_valuation_of_linear_independence.field N := htop ▸ IntermediateField.mem_top
      exact hw
    obtain ⟨D', hD'⟩ := subfield_valuation_of_linear_independence.differential_span_criterion_1 hD ((hdiff L K n).2.1 s hs).1 hz
    refine ⟨D', hD', fun p hpq i w hw => ?_⟩
    have exists_chart_for_parameter_fiber : ∀ u ∈ X.exists_chart_for_parameter_fiber b, D' i u ∈ X.localRing_1 b p := fun u hu => by
      obtain ⟨c, hc, hdu⟩ := H u (mem_local_ring_of_mem_ring q hu)
      rw [subfield_valuation_of_linear_independence.lift_differential_sum_eq hD' hdu i]
      exact local_ring_antitone_1 hpq (hc i)
    obtain ⟨t, ht, hlo_166⟩ := id hw
    have key : D' i w = (t : K)⁻¹ * (D' i ((t : K) * w) - w * D' i (t : K)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp [coe_ne_zero_of_not_mem_prime_2 ht]
      ring
    rw [key]
    exact (exists_column_choice_for_det_product p).mul_mem (inv_mem_local_ring ht)
      ((exists_column_choice_for_det_product p).sub_mem (exists_chart_for_parameter_fiber _ hlo_166) ((exists_column_choice_for_det_product p).mul_mem hw (exists_chart_for_parameter_fiber _ t.2)))

end w_arith.uniform_bombieri_lang
