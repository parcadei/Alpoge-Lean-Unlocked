module
public import P.BombieriLangConjecture_M17540

@[expose] public section

namespace w_arith.V.SchemeSetting_1

theorem prime_ideal_valuation_condition : tensor_regularity_from_valuation_tests := by
  intro h_arg_12659 hDiv h_loc_2306 h_arg_2047 k K _ _ _ _ n m A hA trace_bound_of_entry_bounds ω hω q
  obtain ⟨y, polynomial_descent_of_dehomogenization, hgen⟩ := hA.2.2.2 q
  by_cases hex : ∃ p : PrimeSpectrum A, p ≤ q ∧ p.asIdeal.height = 1
  · have key : ∀ p : PrimeSpectrum A, p ≤ q → p.asIdeal.height = 1 →
        ∃ h ∈ localization_at_prime_1 A p,
          ω = h • (PiTensorProduct.tprod K fun _ => wedgeD_1 k n y : PluriForm_1 k K n m) := by
      intro p hpq hp
      obtain ⟨O, hO, h_loc_24491⟩ := hDiv k K n A hA trace_bound_of_entry_bounds p hp
      have hreg := hω O hO
      rw [h_loc_24491] at hreg
      exact h_loc_2306 k K n m A q y polynomial_descent_of_dehomogenization hgen p hpq ω hreg
    obtain ⟨p₀, h_arg_12407, hp₀⟩ := hex
    obtain ⟨h, -, hh⟩ := key p₀ h_arg_12407 hp₀
    by_cases hW : (PiTensorProduct.tprod K fun _ => wedgeD_1 k n y : PluriForm_1 k K n m) = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, ?_⟩
      rw [hh, hW, smul_zero, Finset.univ_eq_empty, Finset.sum_empty]
    · have hmem : h ∈ localization_at_prime_1 A q := by
        refine h_arg_12659 k K n A hA q h fun p hpq hp => ?_
        obtain ⟨h', hh', h_loc_10146⟩ := key p hpq hp
        have heq : h' = h := smul_left_injective K hW (h_loc_10146.symm.trans hh)
        exact heq ▸ hh'
      refine ⟨1, fun _ => h, fun _ _ => y, fun _ => hmem, fun _ _ i => polynomial_descent_of_dehomogenization i, ?_⟩
      rw [hh, Fin.sum_univ_one]
  · have szp_100 : ∀ z : K, z ∈ localization_at_prime_1 A q := fun z =>
      h_arg_12659 k K n A hA q z fun p hpq hp => absurd ⟨p, hpq, hp⟩ hex
    obtain ⟨t, c, z, -, -, hrep⟩ := h_arg_2047 k K n m ω
    exact ⟨t, c, z, fun _ => szp_100 _, fun _ _ _ => szp_100 _, hrep⟩

end w_arith.V.SchemeSetting_1
