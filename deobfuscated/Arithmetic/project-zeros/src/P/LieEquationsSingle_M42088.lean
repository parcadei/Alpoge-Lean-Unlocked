module

public import P.WeightedChartCondition_M85788
public import P.AssemblePadicTermsAppend_M35491
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs lie_preservation_equations)

namespace residue_fiber_error_reduction

theorem lie_equations_single {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : weighted_polynomial_submodule_of_lattice_pairs p m) = a • lie_preservation_equations k := by
  simp [lie_preservation_equations, Finsupp.smul_single]

end residue_fiber_error_reduction

open prime_list_of_finset residue_fiber_error_reduction in
theorem residue_fiber_error_bound : residue_fiber_error_reduction := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => weighted_polynomial_pairs_1 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, weighted_polynomial_pairs_1, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, lie_equations_single l _⟩
  · intro l
    rw [assemble_padic_terms_flat_map, Finset.sum_map_toList w.support fun i => assemble_padic_terms (weighted_polynomial_pairs_1 (m := m) i (t i) (m + 1))]
    simp only [assemble_weighted_pairs_of_le_succ _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
