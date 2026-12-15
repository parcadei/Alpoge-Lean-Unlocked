import P.ArithmeticAction_M05916
import P.Valuation_Integral_M37434
set_option autoImplicit false

namespace SmoothHypersurfaces_1

theorem valuation_of_subfield_system : polynomial_system_over_subfield → exists_frame_with_integral_products := by
  intro desc k K _ _ _ _ p m τ s m0 s0 h_lt_532
  obtain ⟨M, f, pair_eq_code_of_equality, hσ, e⟩ := analytic_slice_decomposition.norm (K := K) s0
  choose σ hσ using hσ
  refine ⟨m * (M.card + 1), f, pair_eq_code_of_equality, fun O Z h => ?_⟩
  obtain ⟨h_loc_21430, e₀⟩ := analytic_slice_decomposition.ext (L := AlgebraicClosure K) O
  have n : ∀ i, s * algebraMap K _ (tendsto_of_flat_valuation_transfer τ i) ≠ 0 := fun i => mul_ne_zero s0 ((map_ne_zero _).2 (Fin.cases one_ne_zero h_lt_532 i))
  have c : ∀ g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, (h_loc_21430.comap (g : AlgebraicClosure K →+* AlgebraicClosure K)).comap (algebraMap K _) = O := fun g => by
    rw [← e₀]
    ext x
    show g (algebraMap K _ x) ∈ h_loc_21430 ↔ algebraMap K _ x ∈ h_loc_21430
    rw [g.commutes]
  have : Finite {t // t ∈ M} := M.finite_toSet
  obtain ⟨ρ, fr, hρ⟩ := desc k K (AlgebraicClosure K) (Fin (p + 1) ⊕ {t // t ∈ M}) p m O Z τ
    (Sum.elim (fun _ => h_loc_21430) fun t => h_loc_21430.comap (σ t.1 t.2 : AlgebraicClosure K →+* AlgebraicClosure K))
    (Sum.elim (fun i => s * algebraMap K _ (tendsto_of_flat_valuation_transfer τ i)) fun _ => s * algebraMap K _ (tendsto_of_flat_valuation_transfer τ 0)) m0 (by
      rintro (i | t)
      exacts [⟨e₀, n i, h _ e₀ i⟩, ⟨c _, n 0, h _ (c _) 0⟩])
  refine ⟨ρ, fr, fun i => ?_⟩
  have a : s * algebraMap K _ (tendsto_of_flat_valuation_transfer τ i) * algebraMap K _ ρ ^ m ∈ h_loc_21430 := hρ (.inl i)
  have b := analytic_slice_decomposition.pm h_loc_21430 (algebraMap K _ ρ ^ m) M fun t ht => by
    have q : σ t ht (s * algebraMap K _ 1 * algebraMap K _ ρ ^ m) ∈ h_loc_21430 := hρ (.inr ⟨t, ht⟩)
    rwa [map_one, mul_one, map_mul, map_pow, AlgEquiv.commutes, hσ] at q
  rw [← e₀]
  show algebraMap K (AlgebraicClosure K) _ ∈ h_loc_21430
  rw [map_mul, map_mul, map_pow, e, pow_mul, pow_succ]
  convert neg_mem (mul_mem a b) using 1
  ring

end SmoothHypersurfaces_1
