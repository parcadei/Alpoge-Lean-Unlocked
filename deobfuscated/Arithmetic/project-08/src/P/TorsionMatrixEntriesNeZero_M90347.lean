module
public import P.IsotropicVectorsModOddPrime_M54281

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 Matrix

theorem torsion_matrix_entries_ne_zero {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (blo_104 : zmod_two_by_two_matrix_condition J) : J.det ≠ 0 ∧ J 1 0 ≠ 0 := by
  refine ⟨by simpa using blo_104.2 0, fun h0 => blo_104.2 (J 0 0) ?_⟩
  have h_loc_5274 : J 1 1 = -J 0 0 := by
    have h := blo_104.1
    rw [Matrix.trace_fin_two] at h
    linear_combination h
  rw [Matrix.det_fin_two, h0, h_loc_5274]
  ring

theorem prime_condition_of_modular_condition (h : prime_residue_matrix_condition_2) : modular_discriminant_condition := by
  intro p _ K _ ψ J s V Z ν c hψ hp blo_104 hs eva_108 hg hV h_arg_11911 hν h_mem_813 int_109 hc
  obtain ⟨dif_105, hlo_156⟩ := torsion_matrix_entries_ne_zero blo_104
  exact h p K ψ J s V Z ν c hψ hp blo_104.1 dif_105 hlo_156 hs eva_108 hg hV h_arg_11911 hν h_mem_813 int_109 hc

end w_arith.Variants_1.is_surjective_mod_prime
