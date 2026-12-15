module
public import P.BoundedWeightedFamilyEstimate_M55329

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteIndexData.IsometricOrbits
open Ari_102 Ari_102.PrimeLocalAnalysis

structure PartialRenaming (g : residue_coordinate_space) (I I' : Finset prime_measure_index) : Prop where
  exists_polynomial_lift_with_support : Renaming g.1 (I ∪ I')
  keep : ∀ ω, ∀ n ∈ I, g.1 ω n = ω n

variable {g : residue_coordinate_space} {I I' : Finset prime_measure_index}

theorem PartialRenaming.partial_renaming_symm_fixes (h : PartialRenaming g I I') (ω : characteristic_locus) : ∀ n ∈ I, g.1.symm ω n = ω n := by
  intro n hn
  have e := h.keep (g.1.symm ω) n hn
  rw [Equiv.apply_symm_apply] at e
  exact e.symm

theorem PartialRenaming.partial_renaming_fixed_outside (h : PartialRenaming g I I') (ω : characteristic_locus) {n : prime_measure_index} (hn : n ∉ I ∪ I') : g.1 ω n = ω n :=
  uniform_criterion_iff_congruent.1 (h.exists_polynomial_lift_with_support.1 ω) n hn

theorem PartialRenaming.congr (h : PartialRenaming g I I') {ω ω' : characteristic_locus} (hω : ∀ n ∈ I ∪ I', ω n = ω' n) :
    ∀ n ∈ I ∪ I', g.1 ω n = g.1 ω' n :=
  invariant_pair_approximation_iff.1 (h.exists_polynomial_lift_with_support.2 ω ω' (invariant_pair_approximation_iff.2 hω))

theorem PartialRenaming.inverse_perm_agrees (h : PartialRenaming g I I') {ω ω' : characteristic_locus} (hω : ∀ n ∈ I ∪ I', ω n = ω' n) :
    ∀ n ∈ I ∪ I', g.1.symm ω n = g.1.symm ω' n :=
  invariant_pair_approximation_iff.1 (h.exists_polynomial_lift_with_support.exi_104.2 ω ω' (invariant_pair_approximation_iff.2 hω))

def com_108 (h : PartialRenaming g I I') (ω : characteristic_locus) : Equiv.Perm (prime_measure_product I') where
  toFun x := fin_110 I' (g.1 (flat_bound_of_surjective_tests I' ω x))
  invFun x := fin_110 I' (g.1.symm (flat_bound_of_surjective_tests I' ω x))
  left_inv x := by
    have e : ∀ n ∈ I ∪ I', flat_bound_of_surjective_tests I' ω (fin_110 I' (g.1 (flat_bound_of_surjective_tests I' ω x))) n = g.1 (flat_bound_of_surjective_tests I' ω x) n := by
      intro n hn
      by_cases h' : n ∈ I'
      · rw [extend_apply_of_mem _ _ h']
        rfl
      · have hI : n ∈ I := (Finset.mem_union.1 hn).resolve_right h'
        rw [update_apply_of_not_mem _ _ h', h.keep _ n hI, update_apply_of_not_mem _ _ h']
    funext m
    have e' := h.inverse_perm_agrees e m.1 (Finset.mem_union_right _ m.2)
    show g.1.symm (flat_bound_of_surjective_tests I' ω (fin_110 I' (g.1 (flat_bound_of_surjective_tests I' ω x)))) m.1 = x m
    rw [e', Equiv.symm_apply_apply, extend_apply_of_mem _ _ m.2]
  right_inv x := by
    have e : ∀ n ∈ I ∪ I', flat_bound_of_surjective_tests I' ω (fin_110 I' (g.1.symm (flat_bound_of_surjective_tests I' ω x))) n = g.1.symm (flat_bound_of_surjective_tests I' ω x) n := by
      intro n hn
      by_cases h' : n ∈ I'
      · rw [extend_apply_of_mem _ _ h']
        rfl
      · have hI : n ∈ I := (Finset.mem_union.1 hn).resolve_right h'
        rw [update_apply_of_not_mem _ _ h', h.partial_renaming_symm_fixes _ n hI, update_apply_of_not_mem _ _ h']
    funext m
    have e' := h.congr e m.1 (Finset.mem_union_right _ m.2)
    show g.1 (flat_bound_of_surjective_tests I' ω (fin_110 I' (g.1.symm (flat_bound_of_surjective_tests I' ω x)))) m.1 = x m
    rw [e', Equiv.apply_symm_apply, extend_apply_of_mem _ _ m.2]

theorem PartialRenaming.projection_partial_renaming (h : PartialRenaming g I I') (ω : characteristic_locus) : fin_110 I' (g.1 ω) = com_108 h ω (fin_110 I' ω) := by
  show fin_110 I' (g.1 ω) = fin_110 I' (g.1 (flat_bound_of_surjective_tests I' ω (fin_110 I' ω)))
  rw [flat_bound_coordinate_projection]

theorem PartialRenaming.comap_congr (h : PartialRenaming g I I') {ω ω' : characteristic_locus} (hω : ∀ n ∈ I, ω n = ω' n) : com_108 h ω = com_108 h ω' := by
  ext x m
  have e : ∀ n ∈ I ∪ I', flat_bound_of_surjective_tests I' ω x n = flat_bound_of_surjective_tests I' ω' x n := by
    intro n hn
    by_cases h' : n ∈ I'
    · rw [extend_apply_of_mem _ _ h', extend_apply_of_mem _ _ h']
    · rw [update_apply_of_not_mem _ _ h', update_apply_of_not_mem _ _ h']
      exact hω n ((Finset.mem_union.1 hn).resolve_right h')
  exact congrArg Fin.val (h.congr e m.1 (Finset.mem_union_right _ m.2))

theorem PartialRenaming.coordinate_projection_reconstruction (h : PartialRenaming g I I') (ω : characteristic_locus) : g.1 ω = flat_bound_of_surjective_tests I' ω (com_108 h ω (fin_110 I' ω)) := by
  funext n
  by_cases h' : n ∈ I'
  · rw [extend_apply_of_mem _ _ h', ← h.projection_partial_renaming]
    rfl
  · rw [update_apply_of_not_mem _ _ h']
    by_cases hI : n ∈ I
    · exact h.keep ω n hI
    · exact h.partial_renaming_fixed_outside ω (by simp [hI, h'])

theorem exists_disjoint_partial_renaming {Γ : Type} {T : characteristic_locus → Γ} (hT : (FilteredNilpotentGenerators.extract_weighted_indices I).Is T) (hg : prime_power_lift_condition_reindex g T = T) :
    ∃ I' : Finset prime_measure_index, Disjoint I I' ∧ PartialRenaming g I I' := by
  obtain ⟨S, hS⟩ := (show admissible_permutation g.1 from g.2)
  refine ⟨S \ I, Finset.disjoint_sdiff, ⟨hS.mono fun n hn => ?_, ?_⟩⟩
  · by_cases h : n ∈ I <;> simp [h, hn]
  · intro ω n hn
    have hk : Setoid.ker T = exists_integral_tuple_of_valuation_bound I := FiniteMeasureModels.is_iff_ker_eq.1 hT
    have e : T (g.1 ω) = T ω := by
      have := congrFun hg (g.1 ω)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
      exact this.symm
    have hf : (exists_integral_tuple_of_valuation_bound I) (g.1 ω) ω := by
      rw [← hk]
      exact e
    exact invariant_pair_approximation_iff.1 hf n hn

theorem PartialRenaming.conj (hg : PartialRenaming g I I') (hI : Disjoint I I') {e : residue_coordinate_space} {I₂ : Finset prime_measure_index} (he : residue_index_sets_compatible e I' I₂)
    (hd : Disjoint I₂ (I ∪ I')) : PartialRenaming (e * g * e) I I₂ := by
  obtain ⟨τ, hτ, hinv, h_loc_2541, hfix⟩ := he
  have heR := (show residue_index_sets_compatible e I' I₂ from ⟨τ, hτ, hinv, h_loc_2541, hfix⟩).renaming
  have hE : ∀ (ω : characteristic_locus) (n : prime_measure_index), e.1 ω n = ω (permute_prime_index τ n) := fun ω n => by
    rw [hτ, ← FiniteMeasureModels.coordinate_perm_symm hinv, FiniteMeasureModels.coordinate_perm_symm_apply]
  have hee : ∀ (ω : characteristic_locus) (n : prime_measure_index), e.1 ω (permute_prime_index τ n) = ω n := fun ω n => by
    rw [← hE (e.1 ω) n]
    exact congrArg (fun f : residue_coordinate_space => f.1 ω n) heR.2
  have hoff : ∀ (ω : characteristic_locus) (n : prime_measure_index), n ∉ I' ∪ I₂ → e.1 ω n = ω n := fun ω n hn => uniform_criterion_iff_congruent.1 (heR.1.1 ω) n hn
  have hI₂ : ∀ n ∈ I', permute_prime_index τ n ∈ I₂ := fun n hn => h_loc_2541 ▸ Finset.mem_image_of_mem _ hn
  have hI₁ : ∀ n ∈ I₂, permute_prime_index τ n ∈ I' := fun n hn => by
    rw [← h_loc_2541] at hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    rw [hinv]
    exact hk
  have hnI : ∀ n ∈ I, n ∉ I' ∪ I₂ := fun n hn h => by
    rcases Finset.mem_union.1 h with h | h
    · exact Finset.disjoint_left.1 hI hn h
    · exact Finset.disjoint_left.1 hd h (Finset.mem_union_left _ hn)
  have hmul : ∀ ω : characteristic_locus, (e * g * e).1 ω = e.1 (g.1 (e.1 ω)) := fun ω => rfl
  refine ⟨renaming_of_coordinate_dependence (fun ω n hn => ?_) (fun ω ω' h n hn => ?_), fun ω n hn => ?_⟩
  · rw [hmul]
    have hn₂ : n ∉ I₂ := fun h => hn (Finset.mem_union_right _ h)
    have h_loc_22487 : n ∉ I := fun h => hn (Finset.mem_union_left _ h)
    by_cases h₁ : n ∈ I'
    · have hm : permute_prime_index τ n ∉ I ∪ I' := Finset.disjoint_left.1 hd (hI₂ n h₁)
      rw [hE, hg.partial_renaming_fixed_outside _ hm, hee]
    · have hn' : n ∉ I' ∪ I₂ := by simp [h₁, hn₂]
      rw [hoff _ n hn', hg.partial_renaming_fixed_outside  _ (by simp [h_loc_22487, h₁]), hoff _ n hn']
  · have h1 : ∀ k ∈ I ∪ I', e.1 ω k = e.1 ω' k := by
      intro k hk
      rcases Finset.mem_union.1 hk with hk | hk
      · rw [hoff _ k (hnI k hk), hoff _ k (hnI k hk)]
        exact h k (Finset.mem_union_left _ hk)
      · rw [hE, hE]
        exact h _ (Finset.mem_union_right _ (hI₂ k hk))
    have h2 := hg.congr h1
    rw [hmul, hmul]
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [hoff _ n (hnI n hn), hoff _ n (hnI n hn)]
      exact h2 n (Finset.mem_union_left _ hn)
    · rw [hE, hE]
      exact h2 _ (Finset.mem_union_right _ (hI₁ n hn))
  · rw [hmul, hoff _ n (hnI n hn), hg.keep _ n hn, hoff _ n (hnI n hn)]

end ExtendedRiemannHypothesis_1.FiniteIndexData.IsometricOrbits
