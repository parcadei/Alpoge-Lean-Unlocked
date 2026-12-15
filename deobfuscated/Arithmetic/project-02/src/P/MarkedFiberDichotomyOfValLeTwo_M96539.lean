import P.ExistsRealInvertibleIntertwiner_M04453
import P.ExistsPeriodEndomorphism_M49711

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem marked_fiber_dichotomy_of_val_le_two (hK : directional_valuation_condition_2) {L : Type} [Field L] {S : FiniteFieldFamily L} {β : S.monodromy_comparison_condition} (hβ : β ∈ S.filtration_data_of_injective_cast)
    (h : S.val (S.adj_100 β).1 ≤ 2) {γ : S.monodromy_comparison_condition} (hγ : γ ∈ S.filtration_data_of_injective_cast) (e : γ.1 = (S.adj_100 β).1) :
    γ = S.adj_100 β ∨ γ = S.adj_100 (S.nonproportional_of_distinct_unit_residues β) := by
  rcases h.eq_or_lt with h | h
  · exact (((hK L S).2.2.2.1 β hβ h).2.2.2 γ hγ).mp e
  · exact .inl (Finset.card_le_one.mp (Nat.le_of_lt_succ h) _ (Finset.mem_filter.mpr ⟨hγ, e⟩) _
      (Finset.mem_filter.mpr ⟨S.adjoint_mem_iff.mpr hβ, rfl⟩))

theorem finite_valuation_product_bound : induced_place_condition := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2
  have hC := G.has_100
  have hV := hM.toCompatibleValuationReductions
  have hM' := K.fill L Ω F t hB X b S M hM
  have A : ∀ a, (∀ x, M.DirectionalValuationData (S.adj_100 β).1 x → x.finrank_le_sum_local_contributions 0 a) → M.v β.1 a ≤ 1 → M.v (S.nonproportional_of_distinct_unit_residues β).1 a ≤ 1 →
      M.v (S.adj_100 β).1 a ≤ 1 → ∀ γ : S.monodromy_comparison_condition, γ.1 = (S.adj_100 β).1 → a ∈ M.Pol_101 γ := by
    intro a h1 h3 h4 h5 γ e
    refine ⟨fun x hx => h1 x ⟨γ, e, hx⟩, e ▸ h5, ?_⟩
    by_cases hγ : γ ∈ S.filtration_data_of_injective_cast
    · rcases marked_fiber_dichotomy_of_val_le_two K.skel hβ h2 hγ e with rfl | rfl <;> rwa [S.pointwise_refl_eq_1]
    · rwa [S.not_mem_iff_fixed.mp hγ, e]
  intro a h1 h3 h4
  refine A a h1 h3 h4 (not_lt.mp fun h => ?_)
  obtain ⟨c, -, hc⟩ := hM'.exists_smul_valuation_eq_one_1 (S.adj_100 β).1 (a := a) fun e => by simp [e] at h
  have c1 : b.1 c < 1 := not_le.mp fun h' => (one_lt_mul_of_le_of_lt h' h).ne' (hV.valuation_smul _ c a ▸ hc)
  have lt : ∀ i, M.v i a ≤ 1 → M.v i (c • a) < 1 := fun i h => hV.valuation_smul i c a ▸ mul_lt_one_of_lt_of_le c1 h
  have B := A (c • a) (fun x hx => Algebra.smul_def c a ▸ x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (x.constant_regular_at_place hC.field_algebra_condition c) (h1 x hx))
    (lt _ h3).le (lt _ h4).le hc.le
  obtain ⟨l, hl⟩ := hC.field_algebra_condition_20 L _ (M.red (S.adj_100 β).1 (c • a)) fun P => (hM'.value ⟨_, P⟩ _ (B _ rfl)).1
  have v := hM'.reduction_val_transport b.2.1 (M.atlas_invariant_under_adjoint β ▸ B _ rfl)
  rw [(hV.ad_mul_vec_eq_zero_map _ _ (lt _ h3).le).mpr (lt _ h3), (β.2.place_val_eq_zero_iff hC (.inl rfl)).mpr (.inl rfl), hl,
    Place_1.constant_mem_and_eval _ hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31] at v
  exact (hV.valuation_eq_one_iff_red_ne_zero hc.le).mp hc (by rw [hl, ← v, map_zero])

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
