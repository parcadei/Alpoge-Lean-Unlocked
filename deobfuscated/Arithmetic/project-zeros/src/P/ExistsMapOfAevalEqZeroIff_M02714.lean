module
public import P.ExistsResidueSpecialization_M85227

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102

def permuted_residue (g : Equiv.Perm (local_residue_space prime_measure_index)) (ω : local_residue_space prime_measure_index) : local_residue_space prime_measure_index := fun n =>
  if (Nat.unpair n.2).1 = 0 then (g (prime_measure_index.exists_residue_specialization 0 ω) (n.1, (Nat.unpair n.2).2) : Fin (n.1 + 2))
  else (ω n : Fin (n.1 + 2))

theorem measure_index_congr (ω : local_residue_space prime_measure_index) {n n' : prime_measure_index} (h : n = n') : (ω n : ℕ) = (ω n' : ℕ) := by
  subst h; rfl

theorem unpair_initial_zero (m : prime_measure_index) : Nat.unpair (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 m).2 = (0, m.2) := Nat.unpair_pair 0 m.2

theorem initial_term_unpair {n : prime_measure_index} (h : (Nat.unpair n.2).1 = 0) : prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 (n.1, (Nat.unpair n.2).2) = n := by
  have h2 : Nat.pair 0 (Nat.unpair n.2).2 = n.2 := by
    rw [← h]; exact Nat.pair_unpair n.2
  show ((n.1, Nat.pair 0 (Nat.unpair n.2).2) : ℕ × ℕ) = n
  rw [h2]
  rfl

theorem specialization_zero_comp (g : Equiv.Perm (local_residue_space prime_measure_index)) (ω : local_residue_space prime_measure_index) : prime_measure_index.exists_residue_specialization 0 (permuted_residue g ω) = g (prime_measure_index.exists_residue_specialization 0 ω) := by
  funext m
  apply Fin.ext
  show ((permuted_residue g ω (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 m)) : ℕ) = _
  have h0 : (Nat.unpair (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 m).2).1 = 0 := by rw [unpair_initial_zero]
  unfold permuted_residue
  rw [if_pos h0]
  exact measure_index_congr _ (by rw [unpair_initial_zero]; rfl)

theorem residue_perm_apply_of_ne_zero (g : Equiv.Perm (local_residue_space prime_measure_index)) (ω : local_residue_space prime_measure_index) {n : prime_measure_index} (h : (Nat.unpair n.2).1 ≠ 0) :
    permuted_residue g ω n = ω n := by
  unfold permuted_residue
  rw [if_neg h]

theorem residue_perm_apply_zero (g : Equiv.Perm (local_residue_space prime_measure_index)) (ω : local_residue_space prime_measure_index) {n : prime_measure_index} (h : (Nat.unpair n.2).1 = 0) :
    (permuted_residue g ω n : ℕ) = (g (prime_measure_index.exists_residue_specialization 0 ω) (n.1, (Nat.unpair n.2).2) : ℕ) := by
  have this : ((prime_measure_index.exists_residue_specialization 0 (permuted_residue g ω)) (n.1, (Nat.unpair n.2).2) : ℕ) =
      (g (prime_measure_index.exists_residue_specialization 0 ω) (n.1, (Nat.unpair n.2).2) : ℕ) := by rw [specialization_zero_comp]
  rw [← this]
  exact measure_index_congr _ (initial_term_unpair h).symm

theorem fixed_of_residue_eq (g : Equiv.Perm (local_residue_space prime_measure_index)) (ω : local_residue_space prime_measure_index) (hg : g (prime_measure_index.exists_residue_specialization 0 ω) = prime_measure_index.exists_residue_specialization 0 ω) :
    permuted_residue g ω = ω := by
  funext n
  by_cases h : (Nat.unpair n.2).1 = 0
  · apply Fin.ext
    rw [residue_perm_apply_zero g ω h, hg]
    exact measure_index_congr _ (initial_term_unpair h)
  · exact residue_perm_apply_of_ne_zero g ω h

theorem prime_index_action_mul (g g' : Equiv.Perm (local_residue_space prime_measure_index)) (ω : local_residue_space prime_measure_index) :
    permuted_residue g (permuted_residue g' ω) = permuted_residue (g * g') ω := by
  funext n
  by_cases h : (Nat.unpair n.2).1 = 0
  · apply Fin.ext
    rw [residue_perm_apply_zero _ _ h, residue_perm_apply_zero _ _ h, specialization_zero_comp]
    rfl
  · rw [residue_perm_apply_of_ne_zero _ _ h, residue_perm_apply_of_ne_zero _ _ h, residue_perm_apply_of_ne_zero _ _ h]

theorem uniform_criterion_iff_congruent {J : Finset prime_measure_index} {a b : local_residue_space prime_measure_index} : (exists_common_exceptional_integer J) a b ↔ ∀ n, n ∉ J → a n = b n := by
  constructor
  · intro h n hn
    have h' : (fun (ω : local_residue_space prime_measure_index) (n : {n // n ∉ J}) => ω n) a = (fun ω (n : {n // n ∉ J}) => ω n) b := h
    exact congrFun h' ⟨n, hn⟩
  · intro h
    show (fun (ω : local_residue_space prime_measure_index) (n : {n // n ∉ J}) => ω n) a = (fun ω (n : {n // n ∉ J}) => ω n) b
    funext ⟨n, hn⟩
    exact h n hn

theorem invariant_pair_approximation_iff {J : Finset prime_measure_index} {a b : local_residue_space prime_measure_index} : (exists_integral_tuple_of_valuation_bound J) a b ↔ ∀ n ∈ J, a n = b n := by
  constructor
  · intro h n hn
    have h' : (fun (ω : local_residue_space prime_measure_index) (n : J) => ω n) a = (fun ω (n : J) => ω n) b := h
    exact congrFun h' ⟨n, hn⟩
  · intro h
    show (fun (ω : local_residue_space prime_measure_index) (n : J) => ω n) a = (fun ω (n : J) => ω n) b
    funext ⟨n, hn⟩
    exact h n hn

theorem residue_inv_apply_apply (g : Equiv.Perm (local_residue_space prime_measure_index)) (ω : local_residue_space prime_measure_index) : permuted_residue g⁻¹ (permuted_residue g ω) = ω := by
  rw [prime_index_action_mul]
  apply fixed_of_residue_eq
  rw [inv_mul_cancel]
  rfl

theorem residue_apply_inv_apply (g : Equiv.Perm (local_residue_space prime_measure_index)) (ω : local_residue_space prime_measure_index) : permuted_residue g (permuted_residue g⁻¹ ω) = ω := by
  rw [prime_index_action_mul]
  apply fixed_of_residue_eq
  rw [mul_inv_cancel]
  rfl

def embedding_permutation (g : Equiv.Perm (local_residue_space prime_measure_index)) : Equiv.Perm (local_residue_space prime_measure_index) :=
  ⟨permuted_residue g, permuted_residue g⁻¹, residue_inv_apply_apply g, residue_apply_inv_apply g⟩

theorem embedding_permutation_one : embedding_permutation 1 = 1 := by
  ext ω n
  exact congrArg (fun x : local_residue_space prime_measure_index => (x n : ℕ)) (fixed_of_residue_eq 1 ω rfl)

theorem embedding_permutation_mul (g g' : Equiv.Perm (local_residue_space prime_measure_index)) : embedding_permutation (g * g') = embedding_permutation g * embedding_permutation g' := by
  ext ω n
  show (permuted_residue (g * g') ω n : ℕ) = (permuted_residue g (permuted_residue g' ω) n : ℕ)
  by_cases h : (Nat.unpair n.2).1 = 0
  · rw [residue_perm_apply_zero _ _ h, residue_perm_apply_zero _ _ h, specialization_zero_comp]
    rfl
  · rw [residue_perm_apply_of_ne_zero _ _ h, residue_perm_apply_of_ne_zero _ _ h, residue_perm_apply_of_ne_zero _ _ h]

theorem embedding_permutation_image_initial {g : Equiv.Perm (local_residue_space prime_measure_index)} {I : Finset prime_measure_index} (hg : Renaming g I) :
    Renaming (embedding_permutation g) (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0)) := by
  refine ⟨fun ω => uniform_criterion_iff_congruent.2 fun n hn => ?_, fun ω ω' hω => invariant_pair_approximation_iff.2 fun n hn => ?_⟩
  · show permuted_residue g ω n = ω n
    by_cases h : (Nat.unpair n.2).1 = 0
    · have hm : (n.1, (Nat.unpair n.2).2) ∉ I := fun hm =>
        hn (Finset.mem_image.2 ⟨_, hm, initial_term_unpair h⟩)
      apply Fin.ext
      rw [residue_perm_apply_zero g ω h, uniform_criterion_iff_congruent.1 (hg.1 (prime_measure_index.exists_residue_specialization 0 ω)) _ hm]
      exact measure_index_congr _ (initial_term_unpair h)
    · exact residue_perm_apply_of_ne_zero g ω h
  · show permuted_residue g ω n = permuted_residue g ω' n
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    have h0 : (Nat.unpair (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 m).2).1 = 0 := by rw [unpair_initial_zero]
    have hres : (exists_integral_tuple_of_valuation_bound I) (prime_measure_index.exists_residue_specialization 0 ω) (prime_measure_index.exists_residue_specialization 0 ω') :=
      invariant_pair_approximation_iff.2 fun m' hm' => invariant_pair_approximation_iff.1 hω _ (Finset.mem_image_of_mem _ hm')
    have hgm := invariant_pair_approximation_iff.1 (hg.2 _ _ hres)
    apply Fin.ext
    rw [residue_perm_apply_zero g ω h0, residue_perm_apply_zero g ω' h0]
    have hmm : ((prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 m).1, (Nat.unpair (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 m).2).2) = m := by rw [unpair_initial_zero]; rfl
    rw [measure_index_congr _ hmm, measure_index_congr _ hmm, hgm m hm]

theorem admissible_embedding_permutation (g : configuration_permutation_subgroup prime_measure_index) : admissible_permutation (embedding_permutation g.1) := by
  obtain ⟨I, hI⟩ := g.2
  exact ⟨_, embedding_permutation_image_initial hI⟩

def exists_map_of_aeval_eq_zero_iff : configuration_permutation_subgroup prime_measure_index →* configuration_permutation_subgroup prime_measure_index where
  toFun g := ⟨embedding_permutation g.1, admissible_embedding_permutation g⟩
  map_one' := Subtype.ext embedding_permutation_one
  map_mul' g g' := Subtype.ext (embedding_permutation_mul g.1 g'.1)

theorem initial_term_apply_1 (g : configuration_permutation_subgroup prime_measure_index) (ω : local_residue_space prime_measure_index) (m : prime_measure_index) :
    ((exists_map_of_aeval_eq_zero_iff g).1 ω (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 m) : ℕ) = (g.1 (prime_measure_index.exists_residue_specialization 0 ω) m : ℕ) := by
  have := congrArg (fun x : local_residue_space prime_measure_index => (x m : ℕ)) (specialization_zero_comp g.1 ω)
  exact this

theorem initial_term_apply_of_ne (g : configuration_permutation_subgroup prime_measure_index) (ω : local_residue_space prime_measure_index) {n : prime_measure_index} (hn : ∀ m, prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 m ≠ n) :
    (exists_map_of_aeval_eq_zero_iff g).1 ω n = ω n := by
  have h : (Nat.unpair n.2).1 ≠ 0 := fun h => hn _ (initial_term_unpair h)
  exact residue_perm_apply_of_ne_zero g.1 ω h

theorem renaming_under_reindexing {I : Finset prime_measure_index} {g : configuration_permutation_subgroup prime_measure_index} (hg : Renaming g.1 I) (σ : Equiv.Perm prime_measure_index) (s : configuration_permutation_subgroup prime_measure_index)
    (hs : ∀ (ω : local_residue_space prime_measure_index) (n : prime_measure_index), (s.1 ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 n) :
    s * g * s⁻¹ = exists_map_of_aeval_eq_zero_iff g := by
  have hsi : ∀ (ω : local_residue_space prime_measure_index) (n : prime_measure_index), ((s.1⁻¹ ω) n : ℕ) = (ω (σ n) : ℕ) := by
    intro ω n
    have := hs (s.1⁻¹ ω) n
    rw [show s.1 (s.1⁻¹ ω) = ω from Equiv.apply_symm_apply s.1 ω] at this
    exact this.symm
  apply Subtype.ext
  ext ω n
  show (s.1 (g.1 (s.1⁻¹ ω)) n : ℕ) = (permuted_residue g.1 ω n : ℕ)
  have hL : (s.1 (g.1 (s.1⁻¹ ω)) n : ℕ) = (g.1 (s.1⁻¹ ω) (σ.symm n) : ℕ) := by
    have := hs (g.1 (s.1⁻¹ ω)) (σ.symm n)
    rw [Equiv.apply_symm_apply] at this
    exact this
  rw [hL]
  by_cases hI : σ.symm n ∈ I
  ·
    have hn : prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 (σ.symm n) = n := by rw [← hσ _ hI, Equiv.apply_symm_apply]
    have h0 : (Nat.unpair n.2).1 = 0 := by rw [← hn, unpair_initial_zero]
    have h_cont_47 : (exists_integral_tuple_of_valuation_bound I) (s.1⁻¹ ω) (prime_measure_index.exists_residue_specialization 0 ω) := invariant_pair_approximation_iff.2 fun m hm => by
      apply Fin.ext
      rw [hsi, hσ m hm]
      rfl
    have hg' := invariant_pair_approximation_iff.1 (hg.2 _ _ h_cont_47) _ hI
    rw [hg', residue_perm_apply_zero g.1 ω h0]
    exact measure_index_congr _ (prime_measure_index.initial_term_injective (hn.trans (initial_term_unpair h0).symm)).2
  ·
    rw [uniform_criterion_iff_congruent.1 (hg.1 (s.1⁻¹ ω)) _ hI, hsi, Equiv.apply_symm_apply]
    by_cases h0 : (Nat.unpair n.2).1 = 0
    · have hm : (n.1, (Nat.unpair n.2).2) ∉ I := by
        intro hm
        apply hI
        have : σ.symm n = (n.1, (Nat.unpair n.2).2) :=
          (Equiv.symm_apply_eq σ).2 (by rw [hσ _ hm, initial_term_unpair h0])
        rw [this]; exact hm
      rw [residue_perm_apply_zero g.1 ω h0, uniform_criterion_iff_congruent.1 (hg.1 (prime_measure_index.exists_residue_specialization 0 ω)) _ hm]
      exact measure_index_congr _ (initial_term_unpair h0).symm
    · rw [residue_perm_apply_of_ne_zero g.1 ω h0]

def uniform_number_field_property_2 (I : Finset prime_measure_index) : Prop := ∀ n ∈ I, ∀ m, prime_measure_index.exists_map_of_aeval_eq_zero_iff 0 m ≠ n

end ExtendedRiemannHypothesis_1.Sub_100
