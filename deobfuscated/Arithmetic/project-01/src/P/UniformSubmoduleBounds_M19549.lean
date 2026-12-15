import P.DerivationEmbeddingInvariance_M29818
import P.LocalCongruenceOfIntertwining_M38533

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.SubmoduleFiltration
open Submodule Set FiniteFieldExtension
theorem uniform_submodule_bounds : UniformBounds_1.intermediate_valuation_condition_2 := by
  intro Ω R _ _ _ _ M x θ exists_theta_ne_zero x1 top τ _ δ V ρ hδ fg
  have o : 1 ∈ map_aeval_eq_zero_of_ker_le Ω x := subset_span x1
  obtain ⟨c, d, d0, d1, h⟩ := specializes_of_normalized_monomials x rfl o top exists_theta_ne_zero δ hδ fg
  refine ⟨3 * c * ρ, d ^ (3 * (ρ - 0)), pow_ne_zero _ d0, fun l => ⟨fun i => (map_aeval_eq_zero_of_ker_le Ω x ^ (3 * c * i)).map (LinearMap.mulLeft Ω (θ ^ l * d ^ (3 * (ρ - i)))), ?_, ?_, 1, def_101 o _, mul_one _⟩⟩
  · rintro i hi v wed_100 _ ⟨u, hu, rfl⟩
    have e1 : 3 * (ρ - i) = 3 * (ρ - (i + 1)) + 3 := by omega
    have := h l (3 * (ρ - (i + 1))) (3 * c * i) v wed_100 u hu
    rw [← e1, ← Nat.mul_succ] at this
    exact this
  · rintro i hi _ ⟨u, hu, rfl⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    have := Submodule.mul_mem_mul (mem_span_singleton_self (R := Ω) (θ ^ l)) (local_congruence_of_intertwining o (local_number_field_estimate (pm d1 (3 * (i + t - i))) hu) (j := 3 * c * (i + t)) (by rw [Nat.add_sub_cancel_left]; exact le_of_eq (by ring)))
    rw [← mul_assoc] at this
    exact this
end UniformBounds_1.SubmoduleFiltration
