module

public import P.ArithmeticAction_M51426

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.DisjointReindexing

open Ari_102 Ari_102.PrimeLocalAnalysis

open Classical in
def patch_permutation (D : Finset prime_measure_index) (c k m : ℕ) : ℕ :=
  if (k, m) ∈ D then Nat.pair c m
  else if (Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D then (Nat.unpair m).2 else m

theorem paired_index_not_mem {D : Finset prime_measure_index} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k m : ℕ) :
    (k, Nat.pair c m) ∉ D := fun hm =>
  absurd (hc _ hm) (not_lt.2 (Nat.left_le_pair c m))

theorem patch_permutation_of_mem {D : Finset prime_measure_index} {c k m : ℕ} (h : (k, m) ∈ D) : patch_permutation D c k m = Nat.pair c m := by
  simp [patch_permutation, h]

theorem patch_permutation_pair {D : Finset prime_measure_index} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {k m : ℕ} (h : (k, m) ∈ D) :
    patch_permutation D c k (Nat.pair c m) = m := by
  simp [patch_permutation, paired_index_not_mem hc k m, h]

theorem patch_permutation_fixed {D : Finset prime_measure_index} {c k m : ℕ} (h1 : (k, m) ∉ D)
    (h2 : ¬((Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D)) : patch_permutation D c k m = m := by
  unfold patch_permutation
  rw [ite_cond_eq_false _ _ (eq_false h1), ite_cond_eq_false _ _ (eq_false h2)]

theorem involutive_patch_permutation {D : Finset prime_measure_index} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k : ℕ) :
    Function.Involutive (patch_permutation D c k) := by
  intro m
  by_cases hm : (k, m) ∈ D
  · rw [patch_permutation_of_mem hm, patch_permutation_pair hc hm]
  · by_cases h2 : (Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D
    · have hm' : m = Nat.pair c (Nat.unpair m).2 := by rw [← h2.1, Nat.pair_unpair]
      rw [hm', patch_permutation_pair hc h2.2, patch_permutation_of_mem h2.2]
    · rw [patch_permutation_fixed hm h2, patch_permutation_fixed hm h2]

def prime_index_perm {D : Finset prime_measure_index} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k : ℕ) : Equiv.Perm ℕ :=
  Function.Involutive.toPerm _ (involutive_patch_permutation hc k)

theorem permute_prime_index_involutive {D : Finset prime_measure_index} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (n : prime_measure_index) :
    permute_prime_index (prime_index_perm hc) (permute_prime_index (prime_index_perm hc) n) = n := by
  simp only [permute_prime_index, prime_index_perm, Function.Involutive.coe_toPerm]
  rw [involutive_patch_permutation hc n.1 n.2]
  rfl

theorem index_permutation_eq_embedding {D : Finset prime_measure_index} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {n : prime_measure_index} (hn : n ∈ D) :
    permute_prime_index (prime_index_perm hc) n = prime_measure_index.exists_map_of_aeval_eq_zero_iff c n := by
  simp only [permute_prime_index, prime_index_perm, Function.Involutive.coe_toPerm, prime_measure_index.exists_map_of_aeval_eq_zero_iff]
  rw [patch_permutation_of_mem (show (n.1, n.2) ∈ D from hn)]

theorem image_permutation_eq_image_embedding {D : Finset prime_measure_index} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) :
    D.image (permute_prime_index (prime_index_perm hc)) = D.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c) :=
  Finset.image_congr fun _ hn => index_permutation_eq_embedding hc hn

theorem permute_prime_index_fixed {D : Finset prime_measure_index} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {n : prime_measure_index} (hn : n ∉ D)
    (hn' : n ∉ D.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) : permute_prime_index (prime_index_perm hc) n = n := by
  simp only [permute_prime_index, prime_index_perm, Function.Involutive.coe_toPerm]
  rw [patch_permutation_fixed (show (n.1, n.2) ∉ D from hn)]
  · rfl
  rintro ⟨h1, h2⟩
  apply hn'
  refine Finset.mem_image.2 ⟨(n.1, (Nat.unpair n.2).2), h2, ?_⟩
  simp only [prime_measure_index.exists_map_of_aeval_eq_zero_iff]
  rw [← h1, Nat.pair_unpair]
  rfl

theorem index_permutation_preserves_size {D : Finset prime_measure_index} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (n : prime_measure_index) :
    SizedAtLeastTwo.size (permute_prime_index (prime_index_perm hc) n) = SizedAtLeastTwo.size n := rfl

theorem prime_measure_image_compatible (D : Finset prime_measure_index) {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) :
    ∃ σ : configuration_permutation_subgroup prime_measure_index, residue_index_sets_compatible σ D (D.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) := by
  let e : Equiv.Perm prime_measure_index := Function.Involutive.toPerm _ (permute_prime_index_involutive hc)
  obtain ⟨g, h_le_396, hg, -⟩ := move_eq_image_of_perm e (fun n => index_permutation_preserves_size hc n)
    (D ∪ D.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff c)) (fun n hn => by
      simp only [Finset.mem_union, not_or] at hn
      exact permute_prime_index_fixed hc hn.1 hn.2)
  have h_loc_14390 : g = coordinatewise_perm (prime_index_perm hc) := by
    ext ω n
    have key := hg ω (e n)
    have hee : e (e n) = n := permute_prime_index_involutive hc n
    rw [hee] at key
    rw [key]
    simp only [coordinatewise_perm, Equiv.coe_fn_mk, prime_index_perm]
    rfl
  refine ⟨⟨g, ⟨_, h_le_396⟩⟩, prime_index_perm hc, h_loc_14390, permute_prime_index_involutive hc, image_permutation_eq_image_embedding hc, ?_⟩
  intro n hn hn'
  exact permute_prime_index_fixed hc hn hn'

end ExtendedRiemannHypothesis_1.Sub_100.DisjointReindexing
