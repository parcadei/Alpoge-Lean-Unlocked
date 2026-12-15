import P.ExistsNormalizedGenericPoint_M58505
import P.ExistsUniformTraceBound_M57288

namespace NumberFieldEmbeddings_1

theorem counting_bounds_of_tower_estimates {k : ℕ → ℕ → ℕ} (hk : Computable₂ k) (bound : generic_point_arithmetic_polynomial_condition) (kernel : arithmetic_polynomial_condition_8)
    (exists_bounded_rational_representation : etale_presentation_with_log_height_bound) (dense : simultaneous_nonvanishing_at_generic_points) (equations : arithmetic_system_condition k) (exists_supported_symplectic_reduction : polynomial_relation_condition_1) : integer_ring_condition := by
  intro e C pow_dvd_of_mem_sup_span
  obtain ⟨N, c, hN, hc, h⟩ := bound
  obtain ⟨m, r, hm, hd⟩ := exists_supported_symplectic_reduction e k
  have main : polynomial_growth_bounds_compatible (fun g => N g * (m g (N g) + 1)) fun g d =>
      r g (N g) * (c g (N g * (m g (N g) + 1)) + 1) * d + ((List.range (r g (N g))).map fun n => C n d).sum := fun g =>
    have ⟨a, b, i, t⟩ := h g
    have z := mul_ne_zero a (m g (N g)).succ_ne_zero
    ⟨z, b.mul_right _, hd C pow_dvd_of_mem_sup_span kernel exists_bounded_rational_representation dense equations g _ _ a
      (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans b)) i (t _ z (dvd_mul_right _ _))⟩
  refine ⟨⟨_, _, main, fun hC g => ?_⟩, fun he hC => ?_⟩
  · exact ind_102.val_166.add (by fun_prop) (ind_102.val_166.computable_list_sum_3 (ind_102.val_166.map (by fun_prop) (hC.comp .snd .fst)))
  · obtain ⟨cm, cr⟩ := hm he hk
    have scaled_observable_family : Computable fun g => N g * (m g (N g) + 1) := ind_102.val_166.mul hN (ind_102.val_166.add (cm.comp .id hN) (.const 1))
    have nat_matrix_to_real : Computable fun x : ℕ × ℕ => r x.1 (N x.1) := (cr.comp .id hN).comp .fst
    refine ⟨_, _, scaled_observable_family, ?_, main⟩
    exact ind_102.val_166.add (ind_102.val_166.mul (ind_102.val_166.mul nat_matrix_to_real (ind_102.val_166.add ((hc.comp .id scaled_observable_family).comp .fst) (.const 1))) .snd)
      (ind_102.val_166.computable_list_sum_3 (ind_102.val_166.map (ind_102.val_166.exists_preimage_of_polynomial_relation nat_matrix_to_real) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end NumberFieldEmbeddings_1
