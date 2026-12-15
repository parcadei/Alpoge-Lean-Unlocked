module
public import P.ExistsChartForParameterFiber_M33429

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1

theorem exists_independent_subfamily_same_kernel {K V ι : Type} [Field K] [AddCommGroup V] [Module K V]
    [Finite ι] (φ : ι → V →ₗ[K] K) : ∃ (c : ℕ) (R : Fin c → ι),
      LinearIndependent K (fun i => φ (R i)) ∧ ∀ v, (∀ i, φ (R i) v = 0) → ∀ I, φ I v = 0 := by
  classical
  obtain ⟨b, hb, hlo_136, hli⟩ := exists_linearIndependent K (Set.range φ)
  have : Finite b := ((Set.finite_range φ).subset hb).to_subtype
  let e := Finite.equivFin b
  choose R hR using fun i : Fin (Nat.card b) => hb (e.symm i).2
  refine ⟨Nat.card b, R, ?_, ?_⟩
  · have h : (fun i => φ (R i)) = (fun x : b => (x : V →ₗ[K] K)) ∘ e.symm := funext hR
    rw [h]
    exact hli.comp _ e.symm.injective
  · intro v wed_100 I
    have hle : Submodule.span K b ≤ LinearMap.ker (LinearMap.applyₗ (R := K) v) := by
      rw [Submodule.span_le]
      intro x hx
      have := wed_100 (e ⟨x, hx⟩)
      rw [hR, Equiv.symm_apply_apply] at this
      simpa using this
    have hI : φ I ∈ Submodule.span K b := hlo_136 ▸ Submodule.subset_span (Set.mem_range_self I)
    simpa using hle hI

end Corollaries_1.GeneratedCotangent_1
