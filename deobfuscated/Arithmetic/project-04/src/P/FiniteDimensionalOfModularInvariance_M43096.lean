module
public import P.PrimeKernelExpansionData_M14444
public import P.GramFormInjective_M40215

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : residue_ring_mod_nat p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : residue_ring_mod_nat p}

theorem finite_dimensional_of_modular_invariance {ι : Type}
    (f : ι → ℍ → ℂ) (A : ℕ)
    (hf : ∀ i (g : SL(2, ℤ)), ∃ φ : ℕ → ℂ, fourier_expansion_condition p A (fun τ => f i (g • τ)) φ)
    (h_loc_9611 : ∀ i (g : SL(2, ℤ)), g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ τ, f i (g • τ) = f i τ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hle : Submodule.span ℂ (Set.range f) ≤ ModularForm.modular_function_submodule p A := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨fun γ hγ τ => h_loc_9611 i γ ?_ τ, fun γ => ?_⟩
    · have h1 := congrArg Subtype.val (CongruenceSubgroup.Gamma_mem'.mp hγ)
      simpa using h1
    · obtain ⟨φ, -, hφ⟩ := hf i γ
      exact ⟨φ, fun τ => by simpa using hφ τ⟩
  have hfin : FiniteDimensional ℂ (ModularForm.modular_function_submodule p A) := by
    rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
    exact (ModularForm.rank_le_index_mul_add_one hp A).trans_lt
      (by exact_mod_cast Cardinal.natCast_lt_aleph0)
  exact Submodule.finiteDimensional_of_le hle

end Corollaries_1
