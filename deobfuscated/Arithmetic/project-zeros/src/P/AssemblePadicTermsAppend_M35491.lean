module

public import P.PrimeListOfFinset_M74281
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs lie_preservation_equations)

namespace prime_list_of_finset

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem assemble_padic_terms_append (u v : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : assemble_padic_terms (u ++ v) = assemble_padic_terms u + assemble_padic_terms v := by
  simp [assemble_padic_terms, List.map_append, List.sum_append]

theorem assemble_padic_terms_flat_map {ι : Type} (L : List ι) (f : ι → List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    assemble_padic_terms (L.flatMap f) = (L.map fun i => assemble_padic_terms (f i)).sum := by
  induction L with
  | nil => simp [assemble_padic_terms]
  | cons a L ih => simp [List.flatMap_cons, assemble_padic_terms_append, ih]

theorem witt_single_prime_power (l c : ℕ) (hc : c < m + 1) :
    assemble_polynomial_family (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : weighted_polynomial_submodule_of_lattice_pairs p m) = Finsupp.single l ((p : witt_vector_ring p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold assemble_polynomial_family
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]

def weighted_polynomial_pairs_1 (l : ℕ) (t : ℕ → padic_matrix_set_transform p) (n : ℕ) : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)

theorem assemble_weighted_pairs_of_le_succ (l : ℕ) (t : ℕ → padic_matrix_set_transform p) (n : ℕ) (hn : n ≤ m + 1) :
    assemble_padic_terms (weighted_polynomial_pairs_1 (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n, (p : witt_vector_ring p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [weighted_polynomial_pairs_1, assemble_padic_terms]
  | succ n ih =>
    have hlast := witt_single_prime_power (p := p) (m := m) l n (by omega)
    rw [weighted_polynomial_pairs_1, List.range_succ, List.map_append, assemble_padic_terms_append, ← weighted_polynomial_pairs_1, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [assemble_padic_terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]

end prime_list_of_finset

open prime_list_of_finset in
theorem prime_list_of_finset_holds : prime_list_of_finset := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => weighted_polynomial_pairs_1 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, weighted_polynomial_pairs_1, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have hlo_200 : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [hlo_200]
  · intro l
    rw [assemble_padic_terms_flat_map, Finset.sum_map_toList w.support fun i => assemble_padic_terms (weighted_polynomial_pairs_1 (m := m) i (t i) (m + 1))]
    simp only [assemble_weighted_pairs_of_le_succ _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
