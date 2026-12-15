import P.ExistsFiniteIterateRepresentatives_M08185

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical NNReal

theorem integral_matrix_submodule_bound : integral_matrix_norm_bound := by
  intro cl scaled_det_eq_of_mem_span L ι _ S n z Y π D e r q hn hY hG ap hD he hq
  obtain ⟨-, eventually_one_le_weighted_norm_sq, ge, -, -, sec, -⟩ := scaled_det_eq_of_mem_span.skel L S
  have sh : ∀ β ∈ S.filtration_data_of_injective_cast, ∀ i f, Y.G β (i - n) f → β.2.finrank_le_sum_local_contributions i (f β.1 * S.gen β ^ n) := fun β hβ i f h => by
    refine β.2.place_order_antitone (le_of_eq ?_) (β.2.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 ((hG _ _ _).1 h) (Or.inr le_rfl))
    rw [β.2.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 (ge β).1, (ge β).2, eventually_one_le_weighted_norm_sq, if_pos hβ]
    ring
  have s0 : ∀ β ∈ S.filtration_data_of_injective_cast, ∀ f, Y.G β (-n) f → β.2.finrank_le_sum_local_contributions 0 (f β.1 * S.gen β ^ n) := fun β hβ f h =>
    sh β hβ 0 f (by simpa using h)
  let Γ : Submodule L (∀ i, S.K i) :=
    { carrier := {f | (∀ β ∈ S.filtration_data_of_injective_cast, Y.G β (-n) f) ∧ ∀ β ∈ S.filtration_data_of_injective_cast,
        β.2.val (f β.1 * S.gen β ^ n) = (-1) ^ n * (S.adj_100 β).2.val (f (S.adj_100 β).1 * S.gen (S.adj_100 β) ^ n)}
      zero_mem' := ⟨fun _ _ _ _ => map_zero _, fun β _ => by
        simp [(Place_1.place_val_eq_zero_iff _ cl (Place_1.local_contribution_bound_zero _ 0)).2 (Place_1.local_contribution_bound_zero _ 1)]⟩
      add_mem' := fun {f g} hf hg => ⟨fun β hβ l hl => by rw [map_add, hf.1 β hβ l hl, hg.1 β hβ l hl, add_zero],
        fun β hβ => by
          have a := fun γ hγ => Place_1.has_value_at_add _ cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31 (s0 γ hγ f (hf.1 γ hγ))
            (s0 γ hγ g (hg.1 γ hγ))
          rw [Pi.add_apply, Pi.add_apply, add_mul, add_mul, a β hβ, a _ (S.adjoint_mem_iff.2 hβ), hf.2 β hβ, hg.2 β hβ,
            mul_add]⟩
      smul_mem' := fun c f hf => ⟨fun β hβ l hl => by rw [map_smul, hf.1 β hβ l hl, smul_zero], fun β hβ => by
        have a := fun γ hγ => Place_1.exists_integral_fraction_of_valuation_le_one _ cl c (s0 γ hγ f (hf.1 γ hγ))
        rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, smul_mul_assoc, a β hβ, a _ (S.adjoint_mem_iff.2 hβ),
          hf.2 β hβ, mul_left_comm]⟩ }
  have mem : ∀ (E : ∀ i, CartierDivisor L (S.K i)) f, (∀ β ∈ S.filtration_data_of_injective_cast, E β.1 β.2 = 0) →
      (f ∈ S.FilteredRationalSection n E ↔ f ∈ Γ ∧ ∀ β ∉ S.filtration_data_of_injective_cast, Y.G β (-E β.1 β.2) f) := fun E f hE => by
    rw [sec n E f hE]
    simp only [mem_place_ring_iff cl, Finsupp.add_apply, Finsupp.smul_apply, eventually_one_le_weighted_norm_sq]
    refine ⟨fun h => ⟨⟨fun β hβ => (hG _ _ _).2 ?_, h.2⟩, fun β hβ => (hG _ _ _).2 ?_⟩, fun h => ⟨fun i P => ?_, h.1.2⟩⟩
    · simpa [hβ, hE β hβ] using h.1 β.1 β.2
    · simpa [hβ] using h.1 β.1 β.2
    · split_ifs with c
      · simpa [hE _ c] using (hG _ _ _).1 (h.1.1 _ c)
      · simpa using (hG _ _ _).1 (h.2 _ c)
  refine ⟨Γ, hn, hD.1, hD.2.1, fun f h => ⟨fun β hβ l hl => h β hβ l (by omega), fun β hβ => ?_⟩, fun f h => h.1, hq.1,
    fun f => by simpa [hq.2] using mem 0 f (by simp), fun x hx j => ?_, fun v => ?_⟩
  · have a := fun γ hγ => (Place_1.place_val_eq_zero_iff _ cl (Place_1.place_order_antitone _ zero_le_one (sh γ hγ 1 f (h γ hγ)))).2
      (sh γ hγ 1 f (h γ hγ))
    rw [a β hβ, a _ (S.adjoint_mem_iff.2 hβ), mul_zero]
  · obtain ⟨h1, h2⟩ := (mem _ _ fun β hβ => by
      rw [single_divisor_apply, if_neg fun c : π x = β => hD.2.1 x hx (c ▸ hβ)]).1 (he x hx j).1
    refine ⟨h1, fun β hβ i => ?_⟩
    by_cases h : β = π x
    · simp [h, hY, (he x hx j).2]
    · rw [if_neg fun c => h c.1]
      exact h2 β hβ _ (by rw [single_divisor_apply, if_neg (Ne.symm h), polynomial_family_relation_of_det_bound]; omega)
  · have : ∀ i, ∃ P, (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ D.image π := fun i => by
      obtain ⟨x, hx, rfl⟩ := hD.2.2 i
      exact ⟨(π x).2, Finset.mem_image_of_mem _ hx⟩
    choose Q hQ using this
    obtain ⟨g, hg⟩ := ap Q v
    exact ⟨g, fun y hy => hg y fun h => hy (by convert hQ y.1.1)⟩

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
