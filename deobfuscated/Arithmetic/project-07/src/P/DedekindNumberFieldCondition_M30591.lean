module
public import P.ExceptionalPrimeWeightBoundOfPowerRati_M52396

@[expose] public section

noncomputable section

namespace w_arith.quadratic_field_conjugate_height_bound

open NumberField IsDedekindDomain Real Module

theorem dedekind_number_field_condition_45 : dedekind_field_condition_34 := by
  intro h_loc_10724 h_loc_2605 L _ _ N k ρ x x₀ z hρ hx hx₀ hz
  have h := h_loc_2605 L k ρ x (exceptional_prime_set_1 ρ x \ (coordinate_prime_support ρ ∪ exceptional_prime_set_1 ρ x₀))
    (fun _ => N / Nat.gcd N (k + 2) * (k + 2).choose 2) hρ hx
    (fun v wed_100 m hm => h_loc_10724 L N k ρ x x₀ z v hρ hx hx₀ hz
      (fun hb => wed_100.2 (Or.inl hb)) (fun hm₀ => wed_100.2 (Or.inr hm₀)) wed_100.1 m hm)
  rw [prime_power_weight_bound, mul_comm, finsum_mem_mul]
  simpa only [mul_comm] using h

end w_arith.quadratic_field_conjugate_height_bound
