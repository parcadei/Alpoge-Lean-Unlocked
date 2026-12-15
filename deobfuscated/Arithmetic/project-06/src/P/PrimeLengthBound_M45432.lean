import P.MeasureBoundOfPrimeDecomposition_M57609

namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.Fin_101

theorem prime_length_bound : meromorphic_cusp_condition := by
  intro p _ B _ _ j Ω N κ η r X P G τ L S S' hS
  have hrel : ∀ A A' : N.Sub Unit, Con_101.rel A A' = eta_100 A - eta_100 (A ⊓ A') := fun _ _ => rfl
  have h_loc_17219 : ∀ A A' : Ω.Sub Unit, Con_101.rel A A' = eta_100 A - eta_100 (A ⊓ A') := fun _ _ => rfl
  have e1 := L.length S
  rw [inf_eq_left.2 hS] at e1
  refine ⟨fun h0 h_loc_23187 hS' => ?_, fun hle => ?_⟩
  · have e2 := L.length S'
    have spe_100 := L.length (S ⊔ S')
    have finite_prime_condition_of_max_valuation_diff := L.length (S ⊓ S')
    rw [inf_eq_right.2 h0] at e1
    rw [inf_eq_left.2 hS', inf_eq_right.2 h_loc_23187] at e2
    rw [inf_eq_left.2 (sup_le hS hS'), inf_eq_right.2 (h0.trans le_sup_left)] at spe_100
    rw [inf_eq_left.2 (inf_le_left.trans hS), inf_eq_right.2 (le_inf h0 h_loc_23187)] at finite_prime_condition_of_max_valuation_diff
    simp only [Set.mem_Icc] at e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff
    have hinf : L.lift (S ⊓ S') = L.lift S ⊓ L.lift S' := L.lift_inf S S' h_loc_23187
    have hsup : L.lift S ⊔ L.lift S' ≤ L.lift (S ⊔ S') :=
      sup_le (L.mono le_sup_left) (L.mono le_sup_right)
    have m1 := weight_sup_add_weight_inf S S'
    have dot_product_singleton_words := weight_sup_add_weight_inf (L.lift S) (L.lift S')
    rw [← hinf] at dot_product_singleton_words
    refine ⟨?_, ?_⟩
    · rw [h_loc_17219, hrel, ← hinf, abs_le]
      constructor <;> linarith
    · rw [hrel, inf_eq_right.2 hsup]
      linarith
  · have e2 := L.length S'
    rw [inf_eq_left.2 (hle.trans hS)] at e2
    simp only [Set.mem_Icc] at e1 e2
    have hK : eta_100 (S' ⊓ X.matrix_submodule P) ≤ eta_100 (S ⊓ X.matrix_submodule P) := subspace_measure_strict_mono.monotone (inf_le_inf_right _ hle)
    linarith

end w_arith.PrimeSumEstimates
