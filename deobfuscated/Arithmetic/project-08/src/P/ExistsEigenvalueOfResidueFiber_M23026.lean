module
public import P.RelativeDegreeBound_M24373

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ArchimedeanEmbeddings

open AbcStatement_1 Matrix
open scoped Classical

namespace relative_trace_condition

theorem exists_eigenvalue_of_residue_fiber {p : ℕ} [Fact p.Prime] {ν : Fin 2 → ZMod p}
    {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hν : ν ≠ 0) (hg : g ∈ residue_matrix_fiber ν) (hu : IsUnit g) :
    ∃ c : ZMod p, c ≠ 0 ∧ ν ᵥ* g = c • ν := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨c, ?_, hc⟩
  rintro rfl
  obtain ⟨w, rfl⟩ := hu
  apply hν
  have h0 : ν ᵥ* (w * w⁻¹ : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ).val = 0 := by
    rw [Units.val_mul, ← Matrix.vecMul_vecMul, hc, zero_smul, Matrix.zero_vecMul]
  simpa using h0

theorem sum_smul_invariant_under_unit {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M] (ν : Fin 2 → ZMod p)
    (c : ZMod p) (hc : c ≠ 0) (f : (Fin 2 → ZMod p) → M) :
    ∑ t : ZMod p, f (t • c • ν) = ∑ t : ZMod p, f (t • ν) := by
  refine Fintype.sum_equiv (Equiv.mulRight₀ c hc) _ _ fun t => ?_
  simp [smul_smul]

end relative_trace_condition

open relative_trace_condition in
theorem relative_trace_condition_1 : relative_trace_condition := by
  intro p _ L j Λ ν h hν hG
  obtain ⟨-, -, ⟨u, -, hu, -⟩, x, y, hxy, hσ⟩ := hG
  set s : Algebraic_1 := ∑ t : ZMod p, (6 * x h (t • ν) ^ 2 - (u : Algebraic_1) / 2) with h_arg_4937
  have hs : s ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
    intro σ h_loc_13210
    obtain ⟨g, hgA, hgu, hg⟩ := hσ σ h_loc_13210
    obtain ⟨c, hc, h_loc_17816⟩ := exists_eigenvalue_of_residue_fiber hν hgA hgu
    have h_loc_20974 : σ (u : Algebraic_1) = u := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h_loc_13210 _ u.2
    have h_loc_12867 : ∀ t : ZMod p, σ (x h (t • ν)) = x h (t • c • ν) := fun t => by
      rw [(hg h _).1, Matrix.smul_vecMul, h_loc_17816]
    simp only [h_arg_4937, map_sum, map_sub, map_mul, map_pow, map_div₀, map_ofNat, h_loc_20974, h_loc_12867]
    exact sum_smul_invariant_under_unit ν c hc fun a => 6 * x h a ^ 2 - (u : Algebraic_1) / 2
  refine ⟨⟨s, hs⟩, ?_⟩
  simp only [h_arg_4937]
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [(hxy h _).1, hu]
  rfl

end Corollaries_1.zilber_pink_conjecture_1.ArchimedeanEmbeddings
