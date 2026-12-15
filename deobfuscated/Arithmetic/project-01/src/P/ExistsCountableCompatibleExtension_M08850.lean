module
public import P.ExistsComplexAutomorphismExtension_M56167

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace fractional_ideal_condition_7
open Cardinal Polynomial IntermediateField

variable [Algebra base_field ℂ]

def eval_range_equiv {X : Type} [Field X] [Algebra base_field X] (j : X →ₐ[base_field] ℂ) : X ≃ₐ[base_field] j.fieldRange :=
  AlgEquiv.ofBijective (j.codRestrict j.fieldRange.toSubalgebra fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
    ⟨fun _ _ h => j.toRingHom.injective (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩

theorem card_complex_transcendence_basis {A : IntermediateField base_field ℂ} [Countable A] {s : Set ℂ}
    (hs : IsTranscendenceBasis A ((↑) : s → ℂ)) : #s = #ℂ :=
  (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs Cardinal.mk_le_aleph0
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm

theorem exists_countable_compatible_extension (hX : integral_extension_hypothesis) (B : IntermediateField base_field ℂ) [Countable B] (j : B →ₐ[base_field] ℂ) :
    ∃ σ : ℂ ≃ₐ[base_field] ℂ, ∀ x : B, σ x = j x := by
  haveI : Countable j.fieldRange := Countable.of_equiv B (eval_range_equiv j).toEquiv
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis B ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis j.fieldRange ℂ
  obtain ⟨e⟩ := Cardinal.eq.1 ((card_complex_transcendence_basis hs).trans (card_complex_transcendence_basis ht).symm)
  obtain ⟨σ, hσ, -⟩ := hX B j.fieldRange (eval_range_equiv j) s t _ _ hs ht e
  exact ⟨σ, fun x => hσ x⟩

theorem equivariant_period_action (hX : integral_extension_hypothesis) (E : Type) [Field E] [Algebra base_field E] [Countable E] (i i' : E →ₐ[base_field] ℂ) :
    ∃ σ : ℂ ≃ₐ[base_field] ℂ, ∀ y, σ (i y) = i' y := by
  haveI : Countable i.fieldRange := Countable.of_equiv E (eval_range_equiv i).toEquiv
  obtain ⟨σ, hσ⟩ := exists_countable_compatible_extension hX i.fieldRange (i'.comp (eval_range_equiv i).symm.toAlgHom)
  refine ⟨σ, fun y => ?_⟩
  have h := hσ (eval_range_equiv i y)
  rw [show ((eval_range_equiv i y : i.fieldRange) : ℂ) = i y from rfl] at h
  simpa using h

theorem mem_range_of_fixed_by_aut_1 (hX : integral_extension_hypothesis) (E : Type) [Field E] [Algebra base_field E] [Countable E]
    (i : E →ₐ[base_field] ℂ) (a : ℂ) (ha : ∀ σ : ℂ ≃ₐ[base_field] ℂ, (∀ y, σ (i y) = i y) → σ a = a) : a ∈ Set.range i := by
  by_contra hna
  set A := i.fieldRange
  haveI : Countable A := Countable.of_equiv E (eval_range_equiv i).toEquiv
  have hA : ∀ x : ℂ, x ∈ A → x ∈ Set.range i := fun x hx => AlgHom.mem_fieldRange.1 hx
  have hmem : ∀ y, i y ∈ A := fun y => AlgHom.mem_fieldRange.2 ⟨y, rfl⟩
  by_cases halg : IsAlgebraic A a
  ·
    have hint : IsIntegral A a := halg.isIntegral
    have exists_weighted_homogeneous_monic_relation : 1 < (minpoly A a).natDegree := by
      refine lt_of_le_of_ne (minpoly.natDegree_pos hint) fun h => hna ?_
      obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 h.symm
      exact hA a (hy ▸ y.2)
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ (minpoly A a).aroots ℂ, b ≠ a := by
      by_contra h
      push_neg at h
      have hnd : ((minpoly A a).aroots ℂ).Nodup :=
        nodup_roots ((minpoly.irreducible hint).separable.map)
      have hcard : ((minpoly A a).aroots ℂ).card = (minpoly A a).natDegree := by
        rw [aroots_def, IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
      have h1 := Multiset.nodup_iff_count_le_one.1 hnd a
      rw [Multiset.count_eq_card.2 fun x hx => (h x hx).symm, hcard] at h1
      omega
    have h_loc_18314 : Countable (adjoin A {a}) := by
      have h := cardinalMk_adjoin_le A {a}
      refine Cardinal.mk_le_aleph0_iff.1 (h.trans ?_)
      simp [Cardinal.mk_le_aleph0]
    let j := (algHomAdjoinIntegralEquiv A hint).symm ⟨b, hb⟩
    obtain ⟨σ, hσ⟩ := equivariant_period_action hX (adjoin A {a}) ((adjoin A {a}).val.restrictScalars base_field) (j.restrictScalars base_field)
    have h_loc_16077 : σ a = b := by
      have h := hσ (AdjoinSimple.gen A a)
      simpa [j, algHomAdjoinIntegralEquiv_symm_apply_gen] using h
    refine hba (h_loc_16077 ▸ ha σ fun y => ?_)
    have h := hσ (algebraMap A (adjoin A {a}) ⟨i y, hmem y⟩)
    simpa using h
  ·
    obtain ⟨t, hat, denominator_mul_height_le_prod⟩ := exists_isTranscendenceBasis_superset (R := A) (s := {a})
      (algebraicIndependent_unique_type_iff.2 (by unfold Transcendental; simpa using halg))
    obtain ⟨a₂, ha₂, eva_108⟩ : ∃ a₂ ∈ t, a₂ ≠ a := by
      by_contra h
      push_neg at h
      have hc : t.Countable := (Set.countable_singleton a).mono fun x hx => h x hx
      haveI := hc.to_subtype
      have h1 : #t ≤ ℵ₀ := Cardinal.mk_le_aleph0
      rw [card_complex_transcendence_basis denominator_mul_height_le_prod, Cardinal.mk_complex] at h1
      exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)
    obtain ⟨σ, h_loc_12459, h_loc_8803⟩ := hX A A (AlgEquiv.refl) t t _ _ denominator_mul_height_le_prod denominator_mul_height_le_prod
      (Equiv.swap ⟨a, hat (Set.mem_singleton a)⟩ ⟨a₂, ha₂⟩)
    have h_loc_16077 : σ a = a₂ := by
      have h := h_loc_8803 ⟨a, hat (Set.mem_singleton a)⟩
      simpa using h
    refine eva_108 (h_loc_16077 ▸ ha σ fun y => ?_)
    exact h_loc_12459 ⟨i y, hmem y⟩

theorem adjoin_condition_of_integral_extension (hX : integral_extension_hypothesis) : finite_family_condition_9 := by
  unfold finite_family_condition_9 fractional_ideal_condition_7
  intro _ E _ _ _ i
  exact ⟨fun a ha => mem_range_of_fixed_by_aut_1 hX E i a ha, fun i' => equivariant_period_action hX E i i'⟩

end fractional_ideal_condition_7

public theorem intermediate_field_adjoin_condition : finite_family_condition_9 :=
  fractional_ideal_condition_7.adjoin_condition_of_integral_extension fractional_ideal_condition_7.exists_complex_automorphism_extension_2

end w_arith.AbelianHeights_1.Dual
