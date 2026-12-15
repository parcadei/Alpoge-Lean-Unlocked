import P.MvPolynomialSystemCondition_M49028

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace mv_polynomial_system_condition_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}

theorem map_coordinate_eval {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (ψ : S →ₐ[K] S')
    (r : WittCoordinateLift p κ S) (G : Pol_101 K fun _ : κ => n) :
    ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n) (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

theorem witt_coordinate_rename_compatibility (h₂ : ev_rename_polynomial_variables) (f : ι → ι') (e : κ → κ') (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n))
    (r' : WittCoordinateLift p κ' (Pol_101 K fun _ : ι' => n)) (hr : ∀ i, r' (e i) = WittVector.map (rename_polynomial_variables K n f).toRingHom (r i))
    (G : Pol_101 K fun _ : κ => n) :
    rename_polynomial_variables K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (rename_polynomial_variables K n e G) := by
  rw [h₂ p K (Pol_101 K fun _ : ι' => n) κ κ' n e r' G, map_coordinate_eval]
  have twisted_real_part_cosine_bound : (fun i => r' (e i)) = fun i => WittVector.map (rename_polynomial_variables K n f).toRingHom (r i) := funext hr
  rw [twisted_real_part_cosine_bound]

end mv_polynomial_system_condition_2

open mv_polynomial_system_condition_2 in
theorem polynomial_system_of_prime_field_conditions (h₁ : polynomial_dependence_condition) (h₂ : ev_rename_polynomial_variables) : mv_polynomial_system_condition_2 := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨h_loc_10555, h_loc_16413⟩ := hG
  refine ⟨rename_polynomial_variables K n e G, ⟨?_, ?_⟩, (witt_coordinate_rename_compatibility h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, h_loc_10555, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, h_loc_16413, rfl⟩
    rw [one_mul] at h
    have hmono : weight_filtration_1 p (fun _ : κ' => n) K 1 (k : ℝ) ≤ weight_filtration_1 p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold weight_filtration_1
      exact restrictSupport_mono K fun a (ha : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ (k : ℝ)) => ha.trans (by exact_mod_cast hk)
    exact hmono h

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
