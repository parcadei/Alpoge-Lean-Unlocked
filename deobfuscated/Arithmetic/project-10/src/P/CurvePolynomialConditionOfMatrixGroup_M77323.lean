module
public import P.GaloisApproximationBound_M15497

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma is_cusp_gamma_zero {M : ℕ} (hM : 1 ≤ M) {Γ : Subgroup SL(2, ℤ)}
    {c : OnePoint ℝ} (hc : IsCusp c Γ) : IsCusp c (Gamma0 M) := by
  have : NeZero M := ⟨by omega⟩
  have special_linear : IsCusp c 𝒮ℒ := hc.mono (by
    rintro _ ⟨g, -, rfl⟩
    exact ⟨g, rfl⟩)
  exact special_linear.of_isFiniteRelIndex

private noncomputable def change_cusp_form_level {M N : ℕ} (hM : 1 ≤ M)
    (f : CuspForm (Gamma0 M) 2)
    (hinv : ∀ γ ∈ Gamma0 N, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f) : CuspForm (Gamma0 N) 2 where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨g, hg, rfl⟩
    have h := hinv g hg
    rw [ModularForm.SL_slash] at h
    exact h
  holo' := f.holo'
  zero_at_cusps' hc := f.zero_at_cusps' (is_cusp_gamma_zero hM hc)

theorem curve_polynomial_condition_of_matrix_group : curve_polynomial_bound_1 := by
  intro M N f a hM _ hf hinv
  exact ⟨change_cusp_form_level hM f hinv, hf⟩

end Corollaries_1
