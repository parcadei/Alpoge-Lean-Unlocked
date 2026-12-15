module
public import P.NumberFieldPolynomialCondition_M04412
public import P.ScaledWeightEqWeights_M06900

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.ArithmeticReduction w_arith.V.local_taylor_congruence
  w_arith.V.EffectiveForm_1.FiniteIndexData.MvPolynomialMonomial_1
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion MonicPlaneModel)

private theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem mul_le_lift {G G' : ℕ → ℕ} (h : Lift G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  set b := g + n + t
  have hG := h.1
  have hb : n * t ≤ G b := by
    have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n * t ≤ (b + 2) ^ 2 := by
      have : n ≤ b + 2 := by omega
      have : t ≤ b + 2 := by omega
      nlinarith
    exact h3.trans (h2.trans (hG.2 b))
  have h_le_2509 : N ≤ G b := hN.trans (hG.1 (by omega))
  have hsq : G b * G b ≤ G^[2] b := by
    have h2 : (G b + 2) ^ 2 ≤ (G b + 2) ^ (G b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have : G b * G b ≤ (G b + 2) ^ 2 := by nlinarith
    simpa using this.trans (h2.trans (hG.2 (G b)))
  have exists_strip_exp_power : G^[2] b ≤ G^[99] b :=
    Function.monotone_iterate_of_id_le (fun x => prime_power_window_bounds_1 hG x) (by norm_num : 2 ≤ 99) b
  calc n * N * t = N * (n * t) := by ring
    _ ≤ G b * G b := Nat.mul_le_mul h_le_2509 hb
    _ ≤ G' b := hsq.trans (exists_strip_exp_power.trans (h.2 b))

theorem iterated_lift_condition_holds : iterated_lift_condition := by
  intro clear G G' hGG' witt_polynomial_lift_2 γ Φ B _ _ _ s 𝓜 I g valuation_transfer_of_weights hcomp noe_100 n t hn
  obtain ⟨N, h_loc_18399, hN⟩ := witt_polynomial_lift_2 γ Φ B s 𝓜 I g valuation_transfer_of_weights hcomp noe_100
  refine ⟨n * N * t, mul_le_lift hGG' h_loc_18399, fun p _ c hc κ l E k Q R hR hF J blo_104 => ?_⟩
  obtain ⟨ρ, hρ, h_loc_20176⟩ := hN p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (t + 1) c hn hc
  have hG := polynomial_atlas_rank_bound 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((witt_tower_polynomial p 𝓜 κ n l E ρ R).coeff J).coeff a ∈
        weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < relation_term_weight_2 p a →
        ((witt_tower_polynomial p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
    fun a => ⟨mem_iff_support_weight_le.2 fun b hb => ((mem_iff_support_weight_le.1 (hG J a).1) b hb).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left blo_104 (Nat.cast_nonneg N)), (hG J a).2⟩
  obtain ⟨R', h_loc_12151, h_arg_9227⟩ := coefficient_vanishes_of_weight_bound (𝓜 := 𝓜) (κ := κ) clear hn (N * t) k _ hH
  refine ⟨R', by rwa [← Nat.mul_assoc] at h_loc_12151, ?_⟩
  intro S _ _ T Θ v u c' h1 h2 h3
  have hc' : ∀ g, witt_scalar_extension p S s n t (c' g) =
      WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_type_1 p S s n t)) (c g) := fun g => by
    ext j
    simp only [witt_scalar_extension, c', WittVector.map_coeff]
    exact (IsScalarTower.algebraMap_apply (PrimeLocalAnalysis.padic_matrix_set_transform p) S (polynomial_index_type_1 p S s n t) _).symm
  have exists_ad_nilpotent_eigenvector_of_row_pairings := polynomial_relation_map 𝓜 (witt_scalar_extension p S s n t) (c := c') ⟨h1, h2, h3⟩
  simp only [hc'] at exists_ad_nilpotent_eigenvector_of_row_pairings
  have h_loc_9653 : ∀ J' : Mat_100 fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ finrank_adjoin_le_card_of_galois_labels p 1 J' →
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (finite_witt_coordinate_lift p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
    rw [quotient_coordinate_lift_eq, map_monomial, map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
  obtain ⟨scale_eq_1, v', h_loc_14615, hv'⟩ := h_loc_20176 (polynomial_index_type_1 p S s n t) (fun i => witt_scalar_extension p S s n t (T i))
    (finite_witt_coordinate_lift p S s n t) (witt_scalar_extension p S s n t Θ) (fun f => witt_scalar_extension p S s n t (v f)) exists_ad_nilpotent_eigenvector_of_row_pairings h_loc_9653
  have complex_function_pairing := hF (polynomial_index_type_1 p S s n t)
    ((fun i => witt_scalar_extension p S s n t (T i)) + finite_witt_coordinate_lift p S s n t) scale_eq_1 v'
    (fun b => Units.map (witt_scalar_extension p S s n t) (u b)) h_loc_14615.1 h_loc_14615.2.1 h_loc_14615.2.2
  have hv'' : ∀ f, MonicPlaneModel n (v' f) (((fun f => witt_scalar_extension p S s n t (v f)) *
      eval_witt_coordinates ρ (fun f => witt_scalar_extension p S s n t (v f)) (finite_witt_coordinate_lift p S s n t)) f) := hv'
  have hg0 : (κ.local_exponent_sum_sub_correction 𝓜 l E v' (fun b => Units.map (witt_scalar_extension p S s n t) (u b))).coeff 0 =
      algebraMap S _ ((κ.local_exponent_sum_sub_correction 𝓜 l E v u).coeff 0) *
        (κ.local_exponent_sum_sub_correction 𝓜 l E (eval_witt_coordinates ρ (fun f => witt_scalar_extension p S s n t (v f))
          (finite_witt_coordinate_lift p S s n t)) 1).coeff 0 := by
    have e : (κ.local_exponent_sum_sub_correction 𝓜 l E v' (fun b => Units.map (witt_scalar_extension p S s n t) (u b))).coeff 0 =
        (κ.local_exponent_sum_sub_correction 𝓜 l E ((fun f => witt_scalar_extension p S s n t (v f)) *
          eval_witt_coordinates ρ (fun f => witt_scalar_extension p S s n t (v f)) (finite_witt_coordinate_lift p S s n t))
          (fun b => Units.map (witt_scalar_extension p S s n t) (u b))).coeff 0 := by
      rw [witt_constant_coeff_weight_formula, witt_constant_coeff_weight_formula, hv'' _ 0 hn, hv'' _ 0 hn]
    rw [e, weighted_lower_bound_mul, map_weighted_lower_bound, WittVector.mul_coeff_zero, witt_scalar_extension, WittVector.map_coeff]
  have h_le_893 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _
      (κ.tower_1 𝓜 v' (fun b => Units.map (witt_scalar_extension p S s n t) (u b))) R =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun i => witt_scalar_extension p S s n t (κ.tower_1 𝓜 v u i) *
        κ.tower_1 𝓜 (eval_witt_coordinates ρ (fun f => witt_scalar_extension p S s n t (v f))
          (finite_witt_coordinate_lift p S s n t)) 1 i) R := by
    have h := ev_eq_of_truncate_eq (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : Tow_100 Φ s => n)
      (fun i => truncate_eq_of_truncate_eq 𝓜 κ n (fun b => Units.map (witt_scalar_extension p S s n t) (u b))
        (fun g => MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 (hv'' g)) i)
    rw [h, tower_mul, show κ.tower_1 𝓜 (fun f => witt_scalar_extension p S s n t (v f))
        (fun b => Units.map (witt_scalar_extension p S s n t) (u b)) =
        fun i => witt_scalar_extension p S s n t (κ.tower_1 𝓜 v u i) from funext (map_tower_entry 𝓜 κ _ v u)]
    rfl
  have h_loc_22800 : witt_unit_substitution 𝓜 t κ v u (witt_tower_polynomial p 𝓜 κ n l E ρ R) =
      (κ.local_exponent_sum_sub_correction 𝓜 l E (eval_witt_coordinates ρ (fun f => witt_scalar_extension p S s n t (v f))
          (finite_witt_coordinate_lift p S s n t)) 1).coeff 0 ^ p ^ (n - 1) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun i => witt_scalar_extension p S s n t (κ.tower_1 𝓜 v u i) *
          κ.tower_1 𝓜 (eval_witt_coordinates ρ (fun f => witt_scalar_extension p S s n t (v f))
            (finite_witt_coordinate_lift p S s n t)) 1 i) R := by
    have hw : (fun f => WittVector.map
        (witt_unit_substitution (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := n) 𝓜 t κ v u).toRingHom (extend_witt_coordinate_lift p n ρ f)) =
        eval_witt_coordinates ρ (fun f => witt_scalar_extension p S s n t (v f)) (finite_witt_coordinate_lift p S s n t) :=
      funext fun f => witt_map_unit_substitution 𝓜 κ v u ρ f
    have h_loc_20071 : (fun b => Units.map
        (WittVector.map (p := p) (witt_unit_substitution (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := n) 𝓜 t κ v u).toRingHom :
          WittVector p (Pol_101 (Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Φ => n) fun _ : Tow_100 Φ s => n)
            fun _ : Fin s => n) →* WittVector p (polynomial_index_type_1 p S s n t))
        ((1 : Bool → (WittVector p (Pol_101 (Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Φ => n)
          fun _ : Tow_100 Φ s => n) fun _ : Fin s => n))ˣ) b)) = 1 := funext fun b => by simp
    have e1 : witt_unit_substitution 𝓜 t κ v u ((κ.local_exponent_sum_sub_correction 𝓜 l E (extend_witt_coordinate_lift p n ρ) 1).coeff 0) =
        (WittVector.map (witt_unit_substitution (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := n) 𝓜 t κ v u).toRingHom
          (κ.local_exponent_sum_sub_correction 𝓜 l E (extend_witt_coordinate_lift p n ρ) 1)).coeff 0 :=
      (WittVector.map_coeff _ _ _).symm
    rw [witt_tower_polynomial, map_mul, map_pow, e1, ← map_weighted_lower_bound, hw, h_loc_20071, map_coordinate_eval]
    congr 1
    refine DFunLike.congr_fun
      (ev_eq_of_truncate_eq (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : Tow_100 Φ s => n) fun i => ?_) R
    simp only [WittCoordinateLift.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [truncate_witt_unit_substitution, ← map_tower_entry 𝓜 κ
      (WittVector.map (witt_unit_substitution (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := n) 𝓜 t κ v u).toRingHom)
      (extend_witt_coordinate_lift p n ρ) 1, hw, h_loc_20071]
  have hL : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ ((fun i => witt_scalar_extension p S s n t (T i)) + finite_witt_coordinate_lift p S s n t) Q =
      Ideal.Quotient.mk _ (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (WittCoordinateLift.map C T + exists_universal_support_polynomial p _ S) Q) := by
    have e : (fun i => witt_scalar_extension p S s n t (T i)) + finite_witt_coordinate_lift p S s n t =
        WittCoordinateLift.map (Ideal.Quotient.mkₐ (PrimeLocalAnalysis.padic_matrix_set_transform p) (atlas_relation_ideal p S s n t) :
          (Pol_101 S fun _ : Fin s => n) →+* polynomial_index_type_1 p S s n t) (WittCoordinateLift.map C T + exists_universal_support_polynomial p _ S) := by
      rw [WittCoordinateLift.witt_lift_map_add]
      congr 1
    rw [e, ← map_coordinate_eval, Ideal.Quotient.mkₐ_eq_mk]
  have h_loc_1625 : (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (WittCoordinateLift.map C T + exists_universal_support_polynomial p _ S) Q).coeff J =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ T (D p _ J Q) := by
    classical
    rw [exists_eval_sub_eq_sum (WittCoordinateLift.map C T) (exists_universal_support_polynomial p _ S) Q (s := insert J (eventually_distance_bound_of_rationality p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) Q).support)
      (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
    · rw [universal_support_eval_eq_map, map_monomial, map_one, eval_map_const, coeff_C_mul, coeff_monomial, ite_eq_left rfl,
        mul_one]
    · intro I _ hI
      rw [universal_support_eval_eq_map, map_monomial, map_one, eval_map_const, coeff_C_mul, coeff_monomial, ite_eq_right hI,
        mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  have uniform_intermediate_valuation_condition_1 : Ideal.Quotient.mk (atlas_relation_ideal p S s n t)
      (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (WittCoordinateLift.map C T + exists_universal_support_polynomial p _ S) Q) =
      Ideal.Quotient.mk _ (C ((κ.local_exponent_sum_sub_correction 𝓜 l E v u).coeff 0 ^ p ^ (n - 1)) *
        MvPolynomial.map (witt_tower_eval 𝓜 n κ v u).toRingHom (witt_tower_polynomial p 𝓜 κ n l E ρ R)) := by
    rw [← hL, complex_function_pairing, hg0, h_le_893, map_mul, quotient_constant_eq_algebra_map, map_pow, mul_pow, mul_assoc]
    congr 1
    rw [← h_loc_22800]
    rfl
  have hcoeff : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ T (D p _ J Q) = (κ.local_exponent_sum_sub_correction 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
      aevalTower (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ v) (fun x => (κ.tower_1 𝓜 v u x.1.1).coeff x.1.2)
        ((witt_tower_polynomial p 𝓜 κ n l E ρ R).coeff J) := by
    have := coeff_eq_of_weight_le uniform_intermediate_valuation_condition_1 blo_104
    rw [h_loc_1625, coeff_C_mul, coeff_map] at this
    exact this
  have hh := (valuation_transfer_of_weights (WittVector p S) c' T Θ v (witt_condition_base_change _ hc) h1 h2 h3).2.1 κ.top
  have hinv : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
  have ten_101 : (v κ.top ^ (n * N * t)).coeff 0 = (v κ.top).coeff 0 ^ (n * N * t) := by
    simp only [← WittVector.constantCoeff_apply, map_pow]
  have hab : ((v κ.top).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
      ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
    rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv,
      one_pow]
  rw [hcoeff, h_arg_9227 S v u, weighted_bound_add_degree, WittVector.mul_coeff_zero, ten_101]
  linear_combination (-((κ.local_exponent_sum_sub_correction 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
    aevalTower (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ v) (fun x => (κ.tower_1 𝓜 v u x.1.1).coeff x.1.2)
      ((witt_tower_polynomial p 𝓜 κ n l E ρ R).coeff J))) * hab

end w_arith.V.EffectiveForm_1.FiniteIndexData
