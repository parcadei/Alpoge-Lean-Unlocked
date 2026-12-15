import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace nat_field_of_finset

open w_arith.V.SchemeSetting_1

def lifted_constraint_subspace {L K : Type} [Field L] [Field K] [Algebra L K] (E : IntermediateField L K)
    (X : ProjectiveImageCriterion L K) : ProjectiveImageCriterion E K where
  M := X.M
  x := X.x
  x_zero := X.x_zero
  x_ne := X.x_ne
  integral_comparison_eq := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin L (Set.range X.x) := X.integral_comparison_eq ▸ trivial
    have hle : IntermediateField.adjoin L (Set.range X.x) ≤
        (IntermediateField.adjoin E (Set.range X.x)).restrictScalars L :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin E _)
    exact hle hz

theorem transcendence_basis_over_adjoin {L K : Type} [Field L] [Field K] [Algebra L K] {n p : ℕ} (τ : Fin n → K)
    (hτ : IsTranscendenceBasis L τ) (J : Fin p → Fin n) (blo_104 : Function.Injective J) :
    IsTranscendenceBasis (IntermediateField.adjoin L (τ '' (Set.range J)ᶜ)) (τ ∘ J) := by
  set E := IntermediateField.adjoin L (τ '' (Set.range J)ᶜ) with hE
  have hind : AlgebraicIndependent E (τ ∘ J) := by
    have h := ((AlgebraicIndependent.iff_adjoin_image_compl (Set.range J)).mp hτ.1).2
    have h' : AlgebraicIndependent E (fun i : Set.range J => τ i) :=
      IntermediateField.algebraicIndependent_adjoin_iff.mpr h
    have hc : (fun i : Set.range J => τ i) ∘ Equiv.ofInjective J blo_104 = τ ∘ J := by
      funext k
      simp
    exact (algebraicIndependent_equiv' (Equiv.ofInjective J blo_104) hc).mpr h'
  refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ⟨fun x => ?_⟩
  have hle : Algebra.adjoin L (Set.range τ) ≤
      (Algebra.adjoin E (Set.range (τ ∘ J))).restrictScalars L := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
    by_cases hi : i ∈ Set.range J
    · obtain ⟨k, rfl⟩ := hi
      have hk : τ (J k) = (τ ∘ J) k := rfl
      rw [hk]
      exact Algebra.subset_adjoin (Set.mem_range_self k)
    · have hmem : τ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, hi, rfl⟩
      have h2 : algebraMap E K ⟨τ i, hmem⟩ = τ i := rfl
      rw [← h2]
      exact Subalgebra.algebraMap_mem _ _
  exact (hτ.isAlgebraic.1 x).tower_top_of_subalgebra_le hle

end nat_field_of_finset

theorem nat_field_of_finset : field_generator_bound_1 := by
  intro trdeg matrix_submodule_structure dual transport extend embed complexify_polynomial closed L K _ _ _ _ t p c y hX exh_100
  have : CharZero L := (algebraMap L ℂ).charZero
  obtain ⟨n, τ, hτ⟩ := trdeg L K hX
  obtain ⟨D, hD⟩ := (dual L K n τ).1 hτ
  have key : ∀ J : Fin (p + 1) → Fin n, Function.Injective J →
      ∑ a, row_100 (D ∘ J) (Fin.cons (c a) (y a) : Fin (p + 1) → K) = 0 := by
    intro J blo_104
    classical
    set E : IntermediateField L K := IntermediateField.adjoin L (τ '' (Set.range J)ᶜ) with hE
    obtain ⟨X⟩ := hX
    obtain ⟨e⟩ := embed L K E ⟨X⟩
    let _ : Algebra E ℂ := e.toAlgebra
    obtain ⟨K', _, _, φ, hφ, hX', h_loc_1529⟩ :=
      complexify_polynomial E K (p + 1) (τ ∘ J) ⟨nat_field_of_finset.lifted_constraint_subspace E X⟩ (nat_field_of_finset.transcendence_basis_over_adjoin τ hτ J blo_104)
    obtain ⟨D', hD'⟩ := (dual ℂ K' (p + 1) (φ ∘ τ ∘ J)).1 h_loc_1529
    have hbase : ∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap ℂ K') := by
      intro a
      have h := hφ (algebraMap L E a)
      rw [← IsScalarTower.algebraMap_apply] at h
      exact ⟨_, h.symm⟩
    have h_loc_10335 : valuation_subring_derivation_condition (gram_form_eq_quadratic_of_sum ℂ (φ ∘ c) (fun a => φ ∘ y a)) := by
      intro O' h_loc_12522
      obtain ⟨t', c', y', hc', heq⟩ := exh_100 (O'.comap φ) (fun a => by
        obtain ⟨b, hb⟩ := hbase a
        show φ _ ∈ O'
        rw [← hb]
        exact h_loc_12522 b)
      refine ⟨t', φ ∘ c', fun a => φ ∘ y' a, fun a => hc' a, ?_⟩
      rw [transport L K ℂ K' φ p t t' c y _ y' hbase heq]
      congr 1
      funext a
      simp [map_div₀, map_prod]
    have hsrc := closed p K' t (φ ∘ c) (fun a => φ ∘ y a) D' (φ ∘ τ ∘ J) hX' ⟨_, h_loc_1529⟩ h_loc_10335 hD'
    have has_deriv_at_radial_eval : ∀ j w, D' j (φ w) = φ (D (J j) w) := by
      intro j w
      rw [extend L K ℂ K' φ n D τ (D' j) w hbase hD]
      rw [Finset.sum_eq_single (J j)]
      · rw [show φ (τ (J j)) = (φ ∘ τ ∘ J) j from rfl, hD'.1 j j]
        simp
      · intro i _ hi
        by_cases h_loc_702 : i ∈ Set.range J
        · obtain ⟨k, rfl⟩ := h_loc_702
          have hkj : j ≠ k := fun h => hi (h ▸ rfl)
          rw [show φ (τ (J k)) = (φ ∘ τ ∘ J) k from rfl, hD'.1 j k]
          simp [hkj]
        · have hmem : τ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, h_loc_702, rfl⟩
          have h := hφ ⟨τ i, hmem⟩
          have h2 : algebraMap E K ⟨τ i, hmem⟩ = τ i := rfl
          rw [h2] at h
          rw [h, Derivation.map_algebraMap, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have h_loc_8800 : ∀ v : Fin (p + 1) → K, φ (row_100 (D ∘ J) v) = row_100 D' (φ ∘ v) := by
      intro v
      unfold row_100
      rw [RingHom.map_det]
      congr 1
      ext a i
      simp [has_deriv_at_radial_eval]
    apply φ.injective
    rw [map_sum, map_zero]
    unfold exists_common_source_indices at hsrc
    rw [← hsrc]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h_loc_8800]
    congr 1
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp
  have h := ((matrix_submodule_structure L K (p + 1)).2 t 0 (fun _ => 1) (fun a => Fin.cons (c a) (y a))
    Fin.elim0 Fin.elim0).2 n D τ hD (fun J blo_104 => by simpa using key J blo_104)
  simpa [gram_form_eq_quadratic_of_sum] using h

end w_arith.uniform_bombieri_lang
