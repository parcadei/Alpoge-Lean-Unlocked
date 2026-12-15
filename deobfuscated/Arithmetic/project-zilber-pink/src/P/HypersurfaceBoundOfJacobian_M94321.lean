import P.ExistsFixedTripotentOfIdempotent_M72525

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.has_prescribed_valuation_weights_1
open MvPowerSeries Matrix
variable {p : ℕ} {e : Loc p} (r : BoundedProductRing e) {d j : ℕ} {y : r.O}

open Polynomial in
theorem hypersurface_bound_of_jacobian (wt : automorphic_norm_condition_1) (n : ℕ) (P : (weighted_polynomial_submodule_of_lattice_pairs r)[X]) (d : P.natDegree < n) (P0 : P ≠ 0) (h : aeval y P = 0) : y ∈ weighted_polynomial_submodule_of_lattice_pairs r := by
  have := prime_quotient_substitution_relations r
  have := char_zero_of_base_field r
  induction n generalizing P with
  | zero => omega
  | succ n ih =>
    have d0 : P.natDegree ≠ 0 := fun z => P0 (by
      rw [eq_C_of_natDegree_eq_zero z] at h ⊢
      rw [show P.coeff 0 = 0 from Subtype.ext ((aeval_C y _).symm.trans h), C_0])
    by_cases z : aeval y (derivative P) = 0
    · exact ih _ ((natDegree_derivative_lt d0).trans_le (Nat.le_of_lt_succ d)) (mt natDegree_eq_zero_of_derivative_eq_zero d0) z
    obtain ⟨a, v, q, integral_field_realization_norm_of_coords⟩ := factorial_mem_prime_of_log_norm_bound r z
    obtain ⟨y₀, m, w, rfl⟩ := exists_linear_map_of_period_uniformization r (a + 1) y
    have ev : ∀ Q : (weighted_polynomial_submodule_of_lattice_pairs r)[X], aeval y₀ Q ∈ weighted_polynomial_submodule_of_lattice_pairs r := fun Q => (aeval_algebraMap_apply r.O (⟨y₀, m⟩ : weighted_polynomial_submodule_of_lattice_pairs r) Q).symm ▸ Subtype.prop _
    obtain ⟨c, hc⟩ := sub_dvd_eval_sub (y₀ + p ^ (a + 1) * w) y₀ ((derivative P).map (algebraMap _ r.O))
    rw [eval_map_algebraMap, eval_map_algebraMap, q] at hc
    have c1 : aeval y₀ (derivative P) = p ^ a * (v - p * (w * c)) := by linear_combination -hc
    obtain ⟨i, m768693, hi⟩ := exists_left_inverse_in_weighted_submodule r wt (weighted_submodule_cancel_prime_pow r a (c1 ▸ ev _)) (is_unit_of_adic_congruence r.matrix_bound_of_embedding_weights.1.2 (is_unit_of_not_dvd_1 r integral_field_realization_norm_of_coords) ⟨-(w * c), by ring⟩)
    have le : weighted_polynomial_submodule_of_lattice_pairs r ≤ weighted_polynomial_submodule_of_lattice_pairs r ⊔ Subring.closure {w} := le_sup_left
    have monodromy_sup : w ∈ weighted_polynomial_submodule_of_lattice_pairs r ⊔ Subring.closure {w} := le_sup_right (α := Subring r.O) (Subring.subset_closure rfl)
    obtain ⟨k, hk⟩ := (P.map (Subring.inclusion le)).binomExpansion ⟨y₀, le m⟩ ⟨p ^ (a + 1) * w, mul_mem (pow_mem (natCast_mem _ p) _) monodromy_sup⟩
    have t : ∀ (Q : (weighted_polynomial_submodule_of_lattice_pairs r)[X]) x, ((Q.map (Subring.inclusion le)).eval x).1 = aeval x.1 Q := fun Q x => by
      rw [eval_map]; exact hom_eval₂ Q _ (Subring.subtype _) x
    have hk' := congrArg Subtype.val hk
    rw [derivative_map, t, Subring.coe_add, Subring.coe_add, Subring.coe_add, Subring.coe_mul, Subring.coe_mul, t, t,
      SubmonoidClass.coe_pow] at hk'
    dsimp only at hk'
    rw [h, c1] at hk'
    have m1 : aeval y₀ P = p ^ (2 * a + 1) * -((v - p * (w * c)) * w + p * (k.1 * w ^ 2)) := by linear_combination -hk'
    have m0 := weighted_submodule_cancel_prime_pow r (2 * a + 1) (m1 ▸ ev P)
    exact add_mem m (mul_mem (pow_mem (natCast_mem _ p) _) (coeff_single_one_mul_2 r (neg_mem (mul_mem m768693 m0))
      (neg_mem (mul_mem (le m768693) (mul_mem k.2 (pow_mem monodromy_sup 2)))) (by linear_combination -w * hi)))
theorem norm_algebraic_embeddings_eq (wt : automorphic_norm_condition_1) : prime_ideal_lift_condition := fun _ => ⟨1, one_pos, fun p e _ _ r => ⟨fun y ⟨P, P0, h⟩ => by
  have le : r.ι.range ≤ weighted_polynomial_submodule_of_lattice_pairs r := fun _ ⟨s, q⟩ => ⟨0, 0, by rw [pow_zero, one_mul, ← q]; exact generator_mem_piece r 0 s⟩
  exact hypersurface_bound_of_jacobian r wt _ (P.map (Subring.inclusion le)) (Nat.lt_succ_self _) ((Polynomial.map_ne_zero_iff (Subring.inclusion_injective le)).2 P0)
    ((Polynomial.eval₂_map _ _ y).trans h), fun s j y n ⟨s₀, q⟩ d l => by
  obtain ⟨i, l', v, s', u, rfl⟩ := coefficient_ratio_formula (mem_weight_of_fixed_of_mem_weight wt) j s n
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le l'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨w, k⟩ := bounded_doubled_coordinates r u (mul_mem (tau_pow_mem r (i + a + b) (a + b)) (generator_mem_piece r _ s'))
  have t : w⁻¹.1.1 * w.1.1 = 1 := congrArg Subtype.val w.inv_mul
  rw [map_natCast, map_add, map_mul, map_mul, map_pow, map_natCast, ← r.exists_uniform_valuation_bound_of_is_algebraic.2.2, ← up r (i + a + b)] at q
  exact (show r.τ.1 ^ a * w⁻¹.1.1 * r.ι s₀ = r.τ.1 ^ (i + a) * y by
    linear_combination r.τ.1 ^ a * w⁻¹.1.1 * q + r.τ.1 ^ (i + a) * y * t - r.τ.1 ^ (i + a) * y * w⁻¹.1.1 * k) ▸
      mul_mem (mul_mem (tau_pow_mem r _ a) w⁻¹.1.2) (generator_mem_piece r _ _)⟩⟩

end finite_scale_index.RankedValueSpace.has_prescribed_valuation_weights_1
