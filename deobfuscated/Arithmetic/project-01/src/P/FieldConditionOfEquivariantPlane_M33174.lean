import P.GaloisEquivariantPlaneData_M89221
import P.FlatBoundOfSurjectiveTests_M56131

set_option autoImplicit false
namespace SmoothHypersurfaces_1
theorem field_condition_of_equivariant_plane : GaloisEquivariantPlaneData → valuative_extension_condition → intermediate_valuation_hypothesis_1 := by
  intro pl cs S fin
  obtain ⟨⟨s, U, hU, local_orbit_comparison⟩, cont_diff_and_polynomial_of_linear_generators⟩ := pl S fin
  refine ⟨s * s, fun k B G _ _ _ _ _ _ ρ x c => ?_⟩
  have l : ∀ a, U a ⊆ Sᶜ := fun a => (Set.subset_iUnion U a).trans local_orbit_comparison.le
  obtain ⟨t₀, m₀⟩ := fin.infinite_compl.nonempty
  obtain ⟨a₀, n₀⟩ := Set.mem_iUnion.1 (local_orbit_comparison.ge m₀)
  have : Nonempty (Fin s) := ⟨a₀⟩
  choose! α hα using fun t (m : t ∈ Sᶜ) => Set.mem_iUnion.1 (local_orbit_comparison.ge m)
  have mono : ∀ {V W : Set ℂ} {Φ : ℂ → B →ₐ[k] ℂ}, is_analytic_evaluation x V Φ → W ⊆ V → is_analytic_evaluation x W Φ := fun h q => ⟨fun t m => h.1 t (q m), fun b => (h.2 b).mono q⟩
  have ex := fun a => (cs k B G ρ x _ (U a) c (hU a).1 (hU a).2 (l a)).1
  choose Φ hΦ using fun a => show ∃ Φ : ℂ → B →ₐ[k] ℂ, is_analytic_evaluation x (U a) Φ from
    (U a).eq_empty_or_nonempty.elim (fun e => (ex a₀ ⟨t₀, n₀⟩).imp fun _ h => mono h (e.le.trans (Set.empty_subset _))) (ex a)
  choose g hg using fun a b => (cs k B G ρ x _ (U a ∩ U b) c ((hU a).1.inter (hU b).1) ((hU a).2.inter (hU b).2) (Set.inter_subset_left.trans (l a))).2 _ _
    (mono (hΦ a) Set.inter_subset_left) (mono (hΦ b) Set.inter_subset_right)
  refine ⟨fun i => g (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2, fun b fx => ?_⟩
  obtain ⟨P, local_congruence_of_intertwining, hP⟩ := finite_complex_tuple_condition.is_algebraic_of_forall_valuation_subrings ρ x (fun b => (c.fixed b).1) b
  obtain ⟨p, hp⟩ := cont_diff_and_polynomial_of_linear_generators (fun t => Φ (α t) t b) P (finite_complex_tuple_condition.flat_bound_of_surjective_tests (fun a => (hU a).1) (fun a t => Φ a t b) (fun a => (hΦ a).2 b) (fun a a' t m => by
    have := fx (finProdFinEquiv (a, a'))
    simp only [Equiv.symm_apply_apply] at this
    exact (hg a a' t m b).trans (congrArg (Φ a t) this)) l α hα) local_congruence_of_intertwining fun t m => by
      have := hP (Φ (α t) t)
      rwa [(hΦ _).1 t (hα t m)] at this
  exact ⟨p, fun t m => ⟨Φ (α t) t, (hΦ _).1 t (hα t m), hp t m⟩⟩
end SmoothHypersurfaces_1
