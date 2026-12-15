import P.DetTransformEq_M70260
import P.ValuedFamilyLinearCombination_M59349

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair.ValuedExtension_1

open Module IntermediateField
open scoped NNReal

section Frames

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'}

theorem valued_family_condition.lem_100 (hf : valued_family_condition b ν f) (a : Fin r → Ω) (i : Fin r) : b (a i) ≤ ν (∑ l, a l • f l) := by
  rw [hf]
  exact Finset.le_sup (f := fun l => b (a l)) (Finset.mem_univ i)

theorem exists_bounded_splitting_coordinates (hf : valued_family_condition b ν f) (hf' : valued_family_condition b ν' f') {p : V × V'}
    (h1 : p.1 ∈ Submodule.span Ω (Set.range f)) (h2 : p.2 ∈ Submodule.span Ω (Set.range f')) {s : ℝ≥0}
    (hs : ν p.1 ⊔ ν' p.2 ≤ s) (hs1 : s ≤ 1) :
    ∃ a x : Fin r → Ω, p = (∑ i, a i • f i, ∑ i, x i • f' i) ∧ ∀ i, b (x i) ≤ 1 ∧ b (a i - x i) ≤ s := by
  obtain ⟨a, ha⟩ := valued_family_condition.mem_span_of_valuation_tests p.1 h1
  obtain ⟨x, hx⟩ := valued_family_condition.mem_span_of_valuation_tests p.2 h2
  refine ⟨a, x, Prod.ext ha hx, fun i => ?_⟩
  have hai : b (a i) ≤ s := by
    have := valued_family_condition.lem_100 hf a i
    rw [← ha] at this
    exact this.trans (le_sup_left.trans hs)
  have hxi : b (x i) ≤ s := by
    have := valued_family_condition.lem_100 hf' x i
    rw [← hx] at this
    exact this.trans (le_sup_right.trans hs)
  exact ⟨hxi.trans hs1, (b.map_sub _ _).trans (max_le hai hxi)⟩

end Frames

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : IterateUpperBound L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0} {e : Fin r → V}

theorem exists_bounded_span_pair {b : AbsoluteValueExtensionPoint L t} {p : V × V'} :
    p ∈ tag_map_of_disjoint_indices N σ j ν ν' e b ↔ (p.1 ∈ exists_intermediate_field_with_indep_generators N e ∧ p.2 = j p.1 ∧ ν b p.1 ≤ 1 ∧ ν' b p.2 ≤ 1) ∨
      (p.1 ∈ Submodule.span Ω (Set.range e) ∧ p.2 ∈ Submodule.span Ω (Set.range (j ∘ e)) ∧
        ((ν b p.1 ⊔ ν' b p.2 : ℝ≥0) : ℝ) ≤ Real.exp (-extension_weight_1 N σ b)) :=
  Iff.rfl

theorem frame_representatives_subset_span : exists_intermediate_field_with_indep_generators N e ⊆ Submodule.span Ω (Set.range e) := by
  rintro _ ⟨g, -, rfl⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem map_mem_span_range (hlo_166 : SemilinearNormComparison N σ j ν ν' e) {v : V} (wed_100 : v ∈ Submodule.span Ω (Set.range e)) :
    j v ∈ Submodule.span Ω (Set.range (j ∘ e)) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp wed_100
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [hlo_166.map_aeval_eq_aeval_map_of_compatible]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem tag_map_subset_both (hlo_166 : SemilinearNormComparison N σ j ν ν' e) (b : AbsoluteValueExtensionPoint L t) :
    tag_map_of_disjoint_indices N σ j ν ν' e b ⊆ both Ω j e := by
  intro p hp
  rcases exists_bounded_span_pair.mp hp with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -⟩
  · have wed_100 := frame_representatives_subset_span h1
    exact Submodule.mem_prod.mpr ⟨wed_100, h2 ▸ map_mem_span_range hlo_166 wed_100⟩
  · exact Submodule.mem_prod.mpr ⟨h1, h2⟩

theorem span_eq_of_change_of_basis {b : AbsoluteValueExtensionPoint L t} {f : Fin r → V} {f' : Fin r → V'} {w : Ω}
    (pairing_sub_left : Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e))
    (h_loc_24372 : Submodule.span Ω (Set.range f') = Submodule.span Ω (Set.range (j ∘ e)))
    (parabolic_lie_automorphism_exp_of_nilpotent_ad : ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-extension_weight_1 N σ b)) (hlg : eta_100 (b.1 w) = extension_weight_1 N σ b)
    (key : Submodule.span Ω (tag_map_of_disjoint_indices N σ j ν ν' e b) =
        (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) ∧
      PeriodPairCorrespondence b.1 (affine_relation_bifiltration_transfer b.1 (tag_map_of_disjoint_indices N σ j ν ν' e b))
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (affine_relation_bifiltration_transfer b.1 (tag_map_of_disjoint_indices N σ j ν ν' e b))
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) = r * eta_100 (b.1 w) ∧
      ∀ p ∈ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')),
        ν b p.1 ⊔ ν' b p.2 ≤ affine_relation_bifiltration_transfer b.1 (tag_map_of_disjoint_indices N σ j ν ν' e b) p ∧
          b.1 w * affine_relation_bifiltration_transfer b.1 (tag_map_of_disjoint_indices N σ j ν ν' e b) p ≤ ν b p.1 ⊔ ν' b p.2) :
    Submodule.span Ω (tag_map_of_disjoint_indices N σ j ν ν' e b) = both Ω j e ∧ PeriodPairCorrespondence b.1 (paired_coordinate_norm N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (paired_coordinate_norm N σ j ν ν' e b) (both Ω j e) = r * extension_weight_1 N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ paired_coordinate_norm N σ j ν ν' e b p ∧
        Real.exp (-extension_weight_1 N σ b) * paired_coordinate_norm N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  have h_loc_9098 : both Ω j e = (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) := by
    rw [pairing_sub_left, h_loc_24372]
    rfl
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := key
  rw [h_loc_9098]
  unfold paired_coordinate_norm
  refine ⟨shifted_commutator_sandwich_eq_zero, mul_106, ?_, fun p hp => ⟨(scaled_product_le_scaled_sq p hp).1, ?_⟩⟩
  · rw [← hlg]
    exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  · rw [← parabolic_lie_automorphism_exp_of_nilpotent_ad]
    exact_mod_cast (scaled_product_le_scaled_sq p hp).2

end w_arith.IntermediateFieldIndependence_2.Pair.ValuedExtension_1
