module

public import P.ArithmeticAction_M51426
public import P.PatchPermutationOfMem_M96439

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.DisjointReindexing

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_permutation_fixing_field_range {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L} (s : RationalShadowApproximation h p) (J₀ : Finset prime_measure_index)
    (hs : ∀ z ∈ s.bounded_complexity_polynomial_locus, supported_on_variables J₀ z) {I₀ J : Finset prime_measure_index} (hIJ : Disjoint I₀ J) :
    ∃ σ : configuration_permutation_subgroup prime_measure_index, (h.exists_universal_polynomial_system p).ordered_iso_apply_mem σ s.field_range_le_of_ratios_generate = s.field_range_le_of_ratios_generate ∧
      (∀ x : h.W.M.F, supported_on_variables I₀ x → σ • (sum_index_at h.toExt).φ x = (sum_index_at h.toExt).φ x) ∧
      ∃ invariant_pair_approx : Finset prime_measure_index, uniform_number_field_property_2 invariant_pair_approx ∧ Disjoint invariant_pair_approx J₀ ∧
        ∀ x : h.W.M.F, supported_on_variables J x → supported_on_variables invariant_pair_approx (σ • (sum_index_at h.toExt).φ x) := by
  classical
  let h_loc_7173 : h.W.M.F → Finset prime_measure_index := fun z => if hz : z ∈ s.bounded_complexity_polynomial_locus then (s.nonproportional_of_distinct_unit_residues z hz).choose else ∅
  have h_mem_762 : ∀ z ∈ s.bounded_complexity_polynomial_locus, uniform_number_field_property_2 (h_loc_7173 z) ∧ supported_on_variables (h_loc_7173 z) z := fun z hz => by
    simp only [h_loc_7173, dif_pos hz]
    exact (s.nonproportional_of_distinct_unit_residues z hz).choose_spec
  let D : Finset prime_measure_index := J.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0)
  let A : Finset prime_measure_index := J₀ ∪ (I₀ ∪ J).image (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0) ∪ s.bounded_complexity_polynomial_locus.toFinset.biUnion h_loc_7173
  let c : ℕ := A.sup Prod.snd + 1
  have hA : ∀ n ∈ A, n.2 < c := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hn)
  have hDA : D ⊆ A := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨m, Finset.mem_union_right _ hm, rfl⟩))
  have hc : ∀ n ∈ D, n.2 < c := fun n hn => hA n (hDA hn)
  have hoff : ∀ n, prime_measure_index.exists_map_of_aeval_eq_zero_iff c n ∉ A := fun n hn =>
    absurd (hA _ hn) (not_lt.2 (Nat.left_le_pair c n.2))
  obtain ⟨σ, hσ⟩ := prime_measure_image_compatible D hc
  have h_loc_25116 : Renaming σ.1 (D ∪ D.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) := (residue_index_sets_compatible.renaming hσ).1
  have hme_112 : Disjoint (D.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) A := by
    rw [Finset.disjoint_left]
    intro n hn hnA
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact hoff m hnA
  have hdisj : ∀ I : Finset prime_measure_index, I ⊆ A → Disjoint I D → Disjoint I (D ∪ D.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) :=
    fun I hI hID => Finset.disjoint_union_right.2 ⟨hID, (hme_112.mono_right hI).symm⟩
  have hz : ∀ z ∈ s.bounded_complexity_polynomial_locus, σ • z = z := fun z hz => by
    obtain ⟨hF, hL⟩ := h_mem_762 z hz
    refine hL σ _ h_loc_25116 (hdisj _ ?_ ?_)
    · intro n hn
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, List.mem_toFinset.2 hz, hn⟩)
    · rw [Finset.disjoint_left]
      intro n hn h_le_3980
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 h_le_3980
      exact hF _ hn m rfl
  have h_loc_10758 : ∀ (l : List h.W.M.F) (n : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X), (∀ z ∈ l, σ • z = z) →
      (h.exists_universal_polynomial_system p).ordered_iso_apply_mem σ n = n →
        (h.exists_universal_polynomial_system p).ordered_iso_apply_mem σ (l.foldl (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p)) n) = l.foldl (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p)) n := by
    intro l
    induction l with
    | nil => intro n _ hn; exact hn
    | cons z l ih =>
      intro n hl hn
      simp only [List.foldl_cons]
      apply ih _ (fun z' hz' => hl z' (List.mem_cons_of_mem _ hz'))
      rw [self_pairings_equivariant (h.eval_sum_elim_eq_algebra_map_mul p) (h.exists_universal_polynomial_system p) ⟨h.W.act, h.W.ratio_multiplier_eq⟩ (h.average_equivariant p), hn]
      congr 1
      exact hl z (by simp)
  refine ⟨σ, h_loc_10758 s.bounded_complexity_polynomial_locus ProjectiveKobayashiChain.o hz ((h.exists_universal_polynomial_system p).action_fixes_origin σ), ?_, D.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c), ?_, ?_, ?_⟩
  · intro x hx
    have hl := supported_on_initial_variables (hd := extension_finite_condition h.toExt) hx
    refine hl σ _ h_loc_25116 (hdisj _ ?_ ?_)
    · intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_union_left _ hm, rfl⟩))
    · rw [Finset.disjoint_left]
      intro n hn h_le_3980
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨m', hm', he⟩ := Finset.mem_image.1 h_le_3980
      obtain rfl := (prime_measure_index.initial_term_injective he).2
      exact Finset.disjoint_left.1 hIJ hm hm'
  · intro n hn m he
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hn
    exact Nat.succ_ne_zero _ (prime_measure_index.initial_term_injective he).1.symm
  · exact hme_112.mono_right (fun n hn => Finset.mem_union_left _ (Finset.mem_union_left _ hn))
  · intro x hx
    have hl := supported_on_initial_variables (hd := extension_finite_condition h.toExt) hx
    have h2 := supported_on_variables.exists_coordinate_basis_extension (I := ∅) (I₁ := D) (by rw [Finset.empty_union]; exact hl) hσ
      (Finset.disjoint_empty_left _)
    rw [Finset.empty_union] at h2
    exact h2

end ExtendedRiemannHypothesis_1.Sub_100.DisjointReindexing
