import P.MapUnitAssignment_M02009

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberFieldPolynomials_7.local_taylor_congruence
  NumberFieldPolynomials_7.local_taylor_congruence.polynomial_degree_condition_4 NumberFieldPolynomials_7.local_taylor_congruence.PolynomialCoordinates
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open MvPolynomialToUnivariate

private theorem sum_sq_window_le {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  obtain ⟨⟨hmono, h_le_3110⟩, exists_strip_exp_power⟩ := h
  have hsq : ∀ y, y * y ≤ G y := fun y => by
    have h1 : y * y ≤ (a + y + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (a + y + 2) ^ 2 ≤ (a + y + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num : 2 ≤ 10 ^ 2)
          (Nat.pow_le_pow_left (by omega) 2))
    exact h1.trans (h2.trans (h_le_3110 y))
  have local_valuation_transfer_of_variable_family : id ≤ G := fun y => (Nat.le_mul_self y).trans (hsq y)
  have h1 : n * t ≤ G (g + n + t) :=
    (Nat.mul_le_mul (by omega : n ≤ g + n + t) (by omega : t ≤ g + n + t)).trans (hsq _)
  have h2 : N ≤ G (g + n + t) := hN.trans (hmono (by omega))
  have h4 : G (G (g + n + t)) ≤ G^[9] (g + n + t) := by
    rw [show G^[9] (g + n + t) = G^[7] (G^[2] (g + n + t)) by rw [← Function.iterate_add_apply]]
    exact Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 7 (G^[2] (g + n + t))
  calc n * N * t = (n * t) * N := by ring
    _ ≤ G (g + n + t) * G (g + n + t) := Nat.mul_le_mul h1 h2
    _ ≤ G (G (g + n + t)) := hsq _
    _ ≤ G^[9] (g + n + t) := h4
    _ ≤ G' (g + n + t) := exists_strip_exp_power _

section Shift
variable {p : ℕ} [Fact p.Prime] {s n t : ℕ} {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S]

private theorem aeval_support_polynomial_1 (T : WittCoordinateLift p (Fin s) S) (N : Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n) :
    ev (padic_matrix_set_transform p) _
        ((fun i => local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t (T i)) + local_taylor_congruence.polynomial_degree_condition_4.finite_witt_coordinate_lift p S
            s n t) N =
      Ideal.Quotient.mk _ (ev (padic_matrix_set_transform p) _ (WittCoordinateLift.map C T + exists_universal_support_polynomial p _ S) N) := by
  have e : (fun i => local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t (T i)) + local_taylor_congruence.polynomial_degree_condition_4.finite_witt_coordinate_lift p
      S s n t =
      WittCoordinateLift.map (Ideal.Quotient.mkₐ (padic_matrix_set_transform p) (local_taylor_congruence.polynomial_degree_condition_4.atlas_relation_ideal p S s n t) :
        (Pol_101 S fun _ : Fin s => n) →+* local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t)
            (WittCoordinateLift.map C T + exists_universal_support_polynomial p _ S) := by
    rw [WittCoordinateLift.witt_lift_map_add]
    congr 1
  rw [e, ← map_coordinate_eval, Ideal.Quotient.mkₐ_eq_mk]

private theorem taylor_coeff_eq_eval_derivative (T : WittCoordinateLift p (Fin s) S) (N : Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n)
    (J : Mat_100 fun _ : Fin s => n) :
    (ev (padic_matrix_set_transform p) _ (WittCoordinateLift.map C T + exists_universal_support_polynomial p _ S) N).coeff J = ev (padic_matrix_set_transform p) _ T (D p _ J N) := by
  classical
  rw [exists_eval_sub_eq_sum (WittCoordinateLift.map C T) (exists_universal_support_polynomial p _ S) N (s := insert J (eventually_distance_bound_of_rationality p _ (padic_matrix_set_transform p) N).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
  · rw [local_taylor_congruence.polynomial_degree_condition_4.universal_support_eval_eq_map, map_monomial, map_one, local_taylor_congruence.polynomial_degree_condition_4.eval_map_const,
      coeff_C_mul, coeff_monomial]
    simp
  · intro I _ hI
    rw [local_taylor_congruence.polynomial_degree_condition_4.universal_support_eval_eq_map, map_monomial, map_one, local_taylor_congruence.polynomial_degree_condition_4.eval_map_const,
        coeff_C_mul, coeff_monomial]
    simp [hI]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
end Shift

theorem arithmetic_polynomial_reduction_1 : arithmetic_polynomial_height := by
  intro clear a G G' exists_square_parameter_configuration witt_polynomial_lift_2 γ Φ _ _ s 𝓜 I n t g hvalid hn
  obtain ⟨valuation_transfer_of_weights, hcomp, noe_100⟩ := hvalid
  obtain ⟨N, h_loc_18399, hN⟩ := witt_polynomial_lift_2 γ Φ Unit s 𝓜 I g valuation_transfer_of_weights hcomp noe_100
  refine ⟨n * N * t, sum_sq_window_le exists_square_parameter_configuration h_loc_18399, fun p _ c hc => ?_⟩
  obtain ⟨ρ, hρ, h_loc_20176⟩ := hN p (padic_matrix_set_transform p) n (t + 1) c hn hc
  have h_loc_17569 : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 ((N : ℝ) * finrank_adjoin_le_card_of_galois_labels p 1 J) :=
    fun f j hj J => (hρ f j hj).2 J
  have h_loc_3585 : ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] (T : WittCoordinateLift p (Fin s) S)
      (Θ : WittVector p S)
      (v : WittCoordinateLift p Φ S), WittCoordinatePoint 𝓜 p c T Θ v → ∃ (scale_eq_1 : WittVector p (local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S
          s n t))
        (v' : WittCoordinateLift p Φ (local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t)),
        WittCoordinatePoint 𝓜 p c
            ((fun i => local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t (T i)) + local_taylor_congruence.polynomial_degree_condition_4.finite_witt_coordinate_lift
                p S s n t) scale_eq_1 v' ∧
        ∀ g, IntegralPolynomialModel.witt_congruent n (v' g) (local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t (v g) *
          local_taylor_congruence.polynomial_degree_condition_4.eval_witt_coordinates ρ
              (fun g => local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t (v g))
                  (local_taylor_congruence.polynomial_degree_condition_4.finite_witt_coordinate_lift p S s n t) g) := by
    intro S _ _ T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings
    have hc' : ∀ g, local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t (WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c
        g)) =
        WittVector.map (algebraMap (padic_matrix_set_transform p) (local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t)) (c g) :=
            fun g => by
      ext j
      simp only [local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension, WittVector.map_coeff]
      exact (IsScalarTower.algebraMap_apply (padic_matrix_set_transform p) S (local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t)
          _).symm
    have h_loc_4584 := local_taylor_congruence.polynomial_degree_condition_4.polynomial_relation_map 𝓜 (local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t) exists_ad_nilpotent_eigenvector_of_row_pairings
    simp only [hc'] at h_loc_4584
    have h_loc_9653 : ∀ J' : Mat_100 fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ finrank_adjoin_le_card_of_galois_labels p 1 J' →
        ev (padic_matrix_set_transform p) _ (local_taylor_congruence.polynomial_degree_condition_4.finite_witt_coordinate_lift p S s n t) (monomial J' 1) = 0 :=
            fun J' hJ' => by
      rw [local_taylor_congruence.polynomial_degree_condition_4.quotient_coordinate_lift_eq, map_monomial, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
    exact h_loc_20176 (local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t)
        (fun i => local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t (T i))
      (local_taylor_congruence.polynomial_degree_condition_4.finite_witt_coordinate_lift p S s n t) (local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t Θ)
          (fun f => local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t (v f)) h_loc_4584 h_loc_9653
  refine ⟨fun J P => transform_polynomial_atlas p s n ρ J P, fun J blo_104 => ⟨fun k P hP => ?_, ?_, ?_⟩⟩
  · have h := elimination_bound_of_support hn h_loc_17569 J blo_104 hP
    refine mem_iff_support_weight_le.2 fun b hb => ((mem_iff_support_weight_le.1 h) b hb).trans ?_
    have hle : N * t ≤ n * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hn
    push_cast
    have hle' : ((N * t : ℕ) : ℝ) ≤ ((n * N * t : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · intro η ψ ζ _ _ 𝒞 b E k P hP f
    obtain ⟨R, hR, h_loc_22674⟩ := hP f
    have hY := laurent_witt_coefficient_bound (s := s) hn h_loc_17569 𝒞 𝓜.inv b E f hR
    have hH : ∀ a, ((extended_prime_polynomial p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a ∈
        weight_filtration_1 p _ (padic_matrix_set_transform p) 1 ((N * t : ℕ) : ℝ) ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) <
                local_taylor_congruence.PolynomialCoordinates.relation_term_weight_2 p a →
          ((extended_prime_polynomial p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a = 0) :=
      fun a => ⟨mem_iff_support_weight_le.2 fun b hb => ((mem_iff_support_weight_le.1 (hY J a).1) b hb).trans (by
        push_cast
        exact mul_le_mul_of_nonneg_left blo_104 (Nat.cast_nonneg N)), (hY J a).2⟩
    obtain ⟨R', h_loc_12151, h_arg_9227⟩ := laurent_polynomial_degree_control clear hn 𝒞 𝓜.inv f (N * t) k _ hH
    refine ⟨R', by rwa [← Nat.mul_assoc] at h_loc_12151, ?_⟩
    intro S _ _ T Θ v u exists_ad_nilpotent_eigenvector_of_row_pairings
    obtain ⟨scale_eq_1, v', h_loc_14615, hv'⟩ := h_loc_3585 S T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings
    have complex_function_pairing := h_loc_22674 (local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t) _ scale_eq_1 v'
      (fun j => Units.map (local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t :
          WittVector p S →* WittVector p (local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t)) (u j)) h_loc_14615
    rw [witt_eval_of_coordinate_lift v hv', witt_taylor_unit_relation hn 𝒞 𝓜.inv b E v u hv' f R, witt_taylor_eval_eq_mk,
      witt_taylor_eval_eq_mk, ← local_taylor_congruence.polynomial_degree_condition_4.quotient_constant_eq_algebra_map, ← map_mul] at complex_function_pairing
    have hcoeff := local_taylor_congruence.polynomial_degree_condition_4.coeff_eq_of_weight_le complex_function_pairing blo_104
    rw [coeff_map, coeff_C_mul, coeff_map, RingHom.coe_coe, RingHom.coe_coe,
        nested_witt_eval_diagonal] at hcoeff
    have hh := (valuation_transfer_of_weights (WittVector p S) _ T Θ v (local_taylor_congruence.polynomial_degree_condition_4.witt_condition_base_change _ hc) exists_ad_nilpotent_eigenvector_of_row_pairings.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.1
        exists_ad_nilpotent_eigenvector_of_row_pairings.2.2).2.1 f.2
    have hinv : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
    have ten_101 : (v f.2 ^ (n * N * t)).coeff 0 = (v f.2).coeff 0 ^ (n * N * t) := by
      simp only [← WittVector.constantCoeff_apply, map_pow]
    have hab : ((v f.2).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
        ((v (𝓜.inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
      rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow,
          hinv, one_pow]
    change ev (padic_matrix_set_transform p) _ v (flatten_polynomial_algebra p Φ n _) = _
    rw [hcoeff, padic_coordinate_eval, h_arg_9227 S v u, eval_unit_relation_add_degree, WittVector.mul_coeff_zero, ten_101]
    linear_combination (-((𝒞.eval_unit_relation b E v u f).coeff 0 ^ p ^ (n - 1) *
      nested_witt_eval n v (𝒞.unit_coordinate_assignment 𝓜.inv v u f)
          ((extended_prime_polynomial p s n 𝒞 𝓜.inv b E ρ f R).coeff J))) * hab
  · intro bounded_range_condition P P' height_bound_prod S _ _ T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings
    obtain ⟨scale_eq_1, v', h_loc_14615, hv'⟩ := h_loc_3585 S T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings
    have h := height_bound_prod _ _ scale_eq_1 v' h_loc_14615
    rw [witt_eval_of_coordinate_lift v hv', witt_eval_of_coordinate_lift v hv', ← map_mul, aeval_support_polynomial_1, witt_taylor_eval_eq_mk] at h
    have hcoeff := local_taylor_congruence.polynomial_degree_condition_4.coeff_eq_of_weight_le h blo_104
    rw [taylor_coeff_eq_eval_derivative, coeff_map, coeff_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHom.coe_coe, nested_witt_eval_diagonal, nested_witt_eval_diagonal]
    rfl

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
