import P.GaloisEquivariantPlaneData_M92723
import P.PrimeCountBoundOfLogBound_M26061
import P.CurveEquationBounds_M34002

noncomputable section
namespace w_arith.ArithmeticCoordinates
open NumberField Polynomial D E
open polynomial_jet_compatibility (polynomial_height_bound polynomial_degree_bound_14 polynomial_size_parameters finite_type_estimate number_field_polynomial_condition_holds_5 polynomial_size_bound_spec theta_table_size number_field_condition_verified
  polynomial_bound_add_two sextic_growth_bound)
open PowerBound (rooted_direction_relation ht_nonneg_of_number_field log_abs_discr_nonneg_2 one_le_local_polynomial_height)

def linear_add_sqrt_bound (a N d : ℕ) : ℕ :=
  PrimeSumEstimates.log_count_bound 2 (finite_sum_bound_1 (10 * d) 1 2 (finsupp_integer_weight_compatibility.trace_projected_ad_mul_ad (polynomial_height_bound a N d)))
def homogeneous_coefficient_bound (a N d : ℕ) : ℕ := finite_count_bound_2 (10 * d) 1 2 (finsupp_integer_weight_compatibility.trace_projected_ad_mul_ad (polynomial_height_bound a N d))

theorem curve_equation_bounds (a N d : ℕ) (hd : 1 ≤ d) : uniform_parameter_bounds d (Fin 5) (Fin 2) 2 1 (self_pairing_eq_one_of_not_isomorphic a N d)
    (max (max (linear_add_sqrt_bound a N d) (homogeneous_coefficient_bound a N d)) ((10 ^ 4 * polynomial_height_bound a N d ^ 8 * (homogeneous_coefficient_bound a N d + 1)) ^ 2))
    ((homogeneous_coefficient_bound a N d + 1 + 1) * polynomial_height_bound a N d) := by
  have h5 := five_le_polynomial_size_bound_1 a N d
  have h_loc_9639 := five_mul_degree_le_size_bound a N d
  have h_le_8571 : self_pairing_eq_one_of_not_isomorphic a N d ≤ polynomial_height_bound a N d := le_trans (Nat.le_self_pow (by norm_num) _) (block_size_spec.1 _)
  have h_le_6747 : polynomial_height_bound a N d ≤ polynomial_height_bound a N d ^ 8 := Nat.le_self_pow (by norm_num) _
  have h_loc_3057 : 1000 * polynomial_height_bound a N d ≤ finsupp_integer_weight_compatibility.trace_projected_ad_mul_ad (polynomial_height_bound a N d) := by unfold finsupp_integer_weight_compatibility.trace_projected_ad_mul_ad; omega
  have hι : Fintype.card (finsupp_integer_weight_compatibility.augmented_variable_index (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (finsupp_integer_weight_compatibility.base_or_paired_fiber_index (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := finite_atlas_condition_of_card_bounds (finsupp_integer_weight_compatibility.augmented_variable_index (Fin 5 × Fin d) Unit 1) (finsupp_integer_weight_compatibility.base_or_paired_fiber_index (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (finsupp_integer_weight_compatibility.trace_projected_ad_mul_ad (polynomial_height_bound a N d)) (by omega) (by omega) (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := finite_type_estimate (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (polynomial_height_bound a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact block_size_spec.2 d (Fin 5) (Fin 2) 2 1 (self_pairing_eq_one_of_not_isomorphic a N d) _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega) hC

theorem polynomial_size_bound_step {a N d J₀ Q : ℕ} (hO : uniform_parameter_bounds d (Fin 5) (Fin 2) 2 1 (self_pairing_eq_one_of_not_isomorphic a N d) J₀ Q) :
    polynomial_size_parameters a N d (polynomial_degree_bound_14 a N d * (Q + 1) : ℕ) J₀ := by
  intro F _ _ hd G α β lam hD s t hst
  have hX := zero_le_one.trans (one_le_local_polynomial_height G α β lam)
  change AbcStatement_1.ht t ≤ ((polynomial_degree_bound_14 a N d * (Q + 1) : ℕ) : ℝ) * specialization_height G α β lam + (J₀ : ℝ)
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  have blo_104 : (0 : ℝ) ≤ ((polynomial_degree_bound_14 a N d * (Q + 1) : ℕ) : ℝ) * specialization_height G α β lam :=
    mul_nonneg (Nat.cast_nonneg _) hX
  have h_loc_16021 : (J₀ : ℝ) ≤ AbcStatement_1.ht t := by linarith
  have hc : ((polynomial_degree_bound_14 a N d * (Q + 1) : ℕ) : ℝ) * specialization_height G α β lam < AbcStatement_1.ht t := by
    linarith [Nat.cast_nonneg (α := ℝ) J₀]
  obtain ⟨J, rational_matrix_algebra_extension_condition, m0, z, h_loc_20110, M, h_le_2654, h_loc_10616, h_le_4907, hz, hρ, hnx, hγ, first_period_eq, hMk, hp⟩ :=
    number_field_polynomial_condition_holds_5 polynomial_size_bound_spec arithmetic_degree_bound_spec a N d J₀ Q F hd G α β lam hD s t hst hc h_loc_16021
  obtain ⟨p, hpp, σ, h_loc_18412, hkp, -, wed_100⟩ := hO F hd J z (lie_representation_of_adjoint_generation rational_matrix_algebra_extension_condition m0) (fun _ => 0) (fun _ => degree_sum_le_cubic_bound a N + 1)
    (fun l => h_loc_20110 * wt a l) (fun _ => d * degree_sum_le_cubic_bound a N * h_loc_20110) M h_le_2654 h_loc_10616 hz hρ
    (fun j _ => ⟨le_trans (bidegree_succ_le_size_bound a N) (polynomial_size_bound_le a N d), hnx,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h_le_4907, hγ⟩)
    first_period_eq hMk
  have hk : polynomial_degree_bound_1 a N < p := lt_of_le_of_lt (polynomial_size_bound_le a N d) hkp
  obtain ⟨PairedRepresentationBounds, h_loc_19712, eva_108⟩ := analytic_domain_condition_holds_1 a N d (self_pairing_eq_one_of_not_isomorphic a N d) p σ rational_matrix_algebra_extension_condition m0 z h_loc_20110 h_le_4907 (scaled_polynomial_bound_le a N d) fun i => by
    obtain ⟨α', β', h_loc_24045, hne_107, h_loc_18421, hei_103, hxz, hx, hm, exi_115⟩ := hp p (σ i) h_loc_18412 hkp
    exact polynomial_computability a N p hk (rational_matrix_algebra_extension_condition.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β' h_loc_24045 hne_107 h_loc_18421 hei_103 hxz
      hx hm exi_115
  exact eva_108 (wed_100 PairedRepresentationBounds h_loc_19712)

theorem exists_filtered_model_lift {X d k : ℕ} (hd : 1 ≤ d) (hX : 30 * d ≤ X) (hk : rooted_direction_relation X 288 (2 * k + 2)) :
    rooted_direction_relation X (3100000000000000 * d) (PrimeSumEstimates.log_count_bound 2 (finite_sum_bound_1 (10 * d) 1 2 k)) ∧
      rooted_direction_relation X (154000000 * d) (finite_count_bound_2 (10 * d) 1 2 k) := by
  have h_le_6153 : 30 ≤ X := by omega
  have h2 : 2 ≤ X := by omega
  have hR : rooted_direction_relation X (527040 * d) (weighted_order_bound.log_card_bound (10 * d) 1 2 k) := (hk.pow _).mono h2 (by omega)
  have hE : rooted_direction_relation X 4608 (PrimeSumEstimates.residue_level_bound 1 k) := (hk.pow _).mono h2 (by omega)
  have hD := PowerBound.filtered_model_lift_prime_power hd hX hE
  have ho : E.PrimeResidueEstimates.residue_index 2 * 530 = 1198860 := by
    unfold E.PrimeResidueEstimates.residue_index E.mem_sup_multiples_iff
    norm_num
  unfold finite_count_bound_2 finite_sum_bound_1 finite_weight_bound_1 degree_growth_bound_1 PrimeSumEstimates.log_count_bound
  rw [show (2 * 1 + 3) * (10 * d) = 50 * d by omega, ho]
  generalize weighted_order_bound.log_card_bound (10 * d) 1 2 k = R at hR ⊢
  generalize PrimeSumEstimates.prime_power_bound_1 (50 * d) 2 (PrimeSumEstimates.residue_level_bound 1 k) = D at hD ⊢
  have hm := (rooted_direction_relation.const (a := 100) h_le_6153 2 (by norm_num)).mul (((hR.resolution_step_of_smooth h2).mul (hD.pow 2)).pow 3)
  exact ⟨(((hm.pow 200).mul ((rooted_direction_relation.const (a := 3) h_le_6153 1 (by norm_num)).pow _)).pow _).mono h2 (by omega),
    (((hm.pow 12).resolution_step_of_smooth h2).mul hR).mono h2 (by omega)⟩

theorem weighted_polynomial_hom : weighted_submodule_criterion := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨hK, -, hk⟩ := theta_table_size a N d ha hN exists_normalized_moment_derivative
  have hc := number_field_condition_verified a N d ha hN exists_normalized_moment_derivative
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have cast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨blo_104, hQ⟩ : rooted_direction_relation _ _ (linear_add_sqrt_bound a N d) ∧ rooted_direction_relation _ _ (homogeneous_coefficient_bound a N d) := exists_filtered_model_lift exists_normalized_moment_derivative hX ⟨hk⟩
  have h := polynomial_size_bound_step (curve_equation_bounds a N d exists_normalized_moment_derivative) F hd G α β lam hD s t hst
  rw [cast, ← Nat.cast_pow, ← Nat.cast_pow]
  generalize 15 * a * N * d = X at hK hc hX blo_104 hQ ⊢
  generalize linear_add_sqrt_bound a N d = J at blo_104 h
  generalize homogeneous_coefficient_bound a N d = Q at hQ h
  generalize polynomial_height_bound a N d = K at hK h
  have h2 : 2 ≤ X := by omega
  have hK' : rooted_direction_relation X 36 K := ⟨hK⟩
  have hS := (((rooted_direction_relation.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul (hK'.pow 8)).mul (hQ.resolution_step_of_smooth h2)).pow 2
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
    (zero_le_one.trans (one_le_local_polynomial_height G α β lam))) (Nat.cast_le.2 ?_))
  · exact (((rooted_direction_relation.mk hc).mul ((((hQ.resolution_step_of_smooth h2).resolution_step_of_smooth h2).mul hK').resolution_step_of_smooth h2)).mono h2 (by omega)).le
  · exact max_le (max_le (blo_104.mono h2 (by omega)).le (hQ.mono h2 (by omega)).le) (hS.mono h2 (by omega)).le

theorem transfer {X Y B H L S T h : ℝ} {e e' f f' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L) (h_mem_2286 : 0 ≤ Y)
    (hY : Y ≤ X ^ e) (hB : B ≤ X ^ f) (he : e + 2 * k + 2 ≤ e') (hf : f + k ≤ f') (hS : S ≤ X ^ k * (1 + H))
    (hT : T ≤ Y * (1 + S + L) + B) (hh : h ≤ X ^ k * (1 + H + T)) : h ≤ X ^ e' * (1 + H + L) + X ^ f' := by
  have h₁ := PowerBound.transfer (T := T - B) (h := h - X ^ k * B) hX hH hL h_mem_2286 hY he hS (by linarith) (by linarith)
  have h₂ : X ^ k * B ≤ X ^ f' :=
    calc X ^ k * B ≤ X ^ k * X ^ f := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = X ^ (f + k) := by ring
      _ ≤ X ^ f' := pow_le_pow_right₀ (by linarith) hf
  linarith

theorem superelliptic_bound : Superelliptic_1 := by
  rintro N m d ⟨hN, a, ha, hm⟩ F _ _ hd f hf exists_weighted_homogeneous_monic_relation s t hst
  obtain ⟨G, α, β, lam, hD, hS, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := polynomial_bound_add_two N m a F hN ha hm f hf exists_weighted_homogeneous_monic_relation
  have hT := weighted_polynomial_hom a N d F hd G α β lam hD s t (exists_ad_nilpotent_eigenvector_of_row_pairings s t hst)
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  have haN : a * N ≤ m + 1 := by rcases hm with h | h <;> omega
  have hbase : (15 * a * N * d : ℝ) ≤ 15 * (m + 1) * d := by
    have : 15 * a * N * d ≤ 15 * (m + 1) * d := Nat.mul_le_mul_right d (by rw [mul_assoc]; omega)
    exact_mod_cast this
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
  have h_loc_23855 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : 0 ≤ hU_1 f := Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _
  have hc : ((m + 2 : ℕ) : ℝ) ≤ (15 * (m + 1) * d : ℝ) ^ 1 := by push_cast; nlinarith
  have hX : (2 : ℝ) ≤ 15 * (m + 1) * d := by nlinarith
  have he : 16 * 10 ^ 7 * d + 2 * 1 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 1 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  refine transfer hX hH (log_abs_discr_nonneg_2 F) (by positivity) (pow_le_pow_left₀ (by positivity) hbase e)
    (pow_le_pow_left₀ (by positivity) hbase g) he hf'
    (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith))) (hT.trans_eq (by ring)) ?_
  exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith [ht_nonneg_of_number_field t]) (one_le_pow₀ (by linarith)))

theorem smooth_plane_bound : SmoothPlane_1 := by
  intro N d hN F _ _ hd G hG P hP0 i j hi
  obtain ⟨G', α, β, lam, hD, hS, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := sextic_growth_bound N F hN G hG
  have hT := weighted_polynomial_hom 1 N d F hd G' α β lam hD
  simp only [Nat.cast_one, mul_one] at hT
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  have hH : 0 ≤ hP_1 G := Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _
  have hL := log_abs_discr_nonneg_2 F
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have h_loc_24312 : (15 : ℝ) * N ≤ 15 * N * d := le_mul_of_one_le_right (by positivity) (by exact_mod_cast exists_normalized_moment_derivative)
  have he : 16 * 10 ^ 7 * d + 2 * 6 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 6 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  generalize (15 : ℝ) * N * d = X at hT h_loc_24312 ⊢
  have hX : (2 : ℝ) ≤ X := by linarith
  have hc : ((100 * (N + 1) ^ 6 : ℕ) : ℝ) ≤ X ^ 6 := by
    have h2 : ((N : ℝ) + 1) ^ 6 ≤ (X / 10) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h_le_6370 : 0 ≤ X ^ 6 := by positivity
    rw [div_pow] at h2
    push_cast
    linarith
  rcases exists_ad_nilpotent_eigenvector_of_row_pairings P (fun h => hi (by simp [h])) hP0 i j hi with h | ⟨s, t, hst, h⟩
  · exact (h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith) (by linarith)
      (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · exact transfer hX hH hL (by positivity) le_rfl le_rfl he hf'
      (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring)) (h.trans (mul_le_mul_of_nonneg_right hc (by linarith [ht_nonneg_of_number_field t])))

end w_arith.ArithmeticCoordinates
