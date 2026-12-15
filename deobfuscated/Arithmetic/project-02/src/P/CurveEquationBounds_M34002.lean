import P.GaloisEquivariantPlaneData_M61789
import P.HeightBoundOfDegreewiseEstimate_M05686
import P.UniformDifferentialCardinalityBound_M95433
import P.PrimePowerBound_M02305
import P.PrimeParameterGrowthBound_M98521
import P.FiniteTypeEstimate_M34390
import P.PolynomialSizeBoundSpec_M23852
import P.NumberFieldPolynomialConditionHolds_M50793
import P.PairingDegreeLePow_M14635
import P.NumberFieldConditionVerified_M28875
import P.PolynomialBoundAddTwo_M02763
import P.HeightSingletonLe_M95515
import P.BlockSizeSpec_M62478
import P.ArithmeticDegreeBoundSpec_M91550
import P.MemWeightFiltrationMono_M61570
import P.PolynomialComputability_M83964

noncomputable section
namespace w_arith.PowerBound
open NumberField Polynomial D E polynomial_jet_compatibility

def recursive_complexity_bound (a N d : ℕ) : ℕ := PrimeSumEstimates.prime_level_bound_of_quaternary_bound (PrimeSumEstimates.prime_power_level_bound PrimeSumEstimates.log_count_bound) (10 * d) 1 2
  (finsupp_integer_weight_compatibility.trace_projected_ad_mul_ad (polynomial_height_bound a N d))

theorem curve_equation_bounds (a N d : ℕ) (hd : 1 ≤ d) : uniform_parameter_bounds d (Fin 5) (Fin 2) 2 1 (self_pairing_eq_one_of_not_isomorphic a N d)
    (max (recursive_complexity_bound a N d) ((10 ^ 4 * polynomial_height_bound a N d ^ 8 * (recursive_complexity_bound a N d + 1)) ^ 2))
    ((recursive_complexity_bound a N d + 1 + 1) * polynomial_height_bound a N d) := by
  have pullback_snd_point_property := PrimeSumEstimates.logarithmic_sum_bound_1 MultivariatePolynomialCoefficients.bounded_period_expansion_bound _ (PrimeSumEstimates.finite_log_bound_holds_2 @PrimeSumEstimates.prime_power_bound _
    (PrimeSumEstimates.uniform_residue_bound_of_log_sum PrimeSumEstimates.exists_power_bounded_log_majorant (PrimeSumEstimates.finite_log_sum_condition_holds @E.PrimeResidueEstimates.prime_residue_condition_holds_7)))
  have h5 := five_le_polynomial_size_bound_1 a N d
  have h_loc_9639 := five_mul_degree_le_size_bound a N d
  have h_le_8571 : self_pairing_eq_one_of_not_isomorphic a N d ≤ polynomial_height_bound a N d := le_trans (Nat.le_self_pow (by norm_num) _) (block_size_spec.1 _)
  have h_le_6747 : polynomial_height_bound a N d ≤ polynomial_height_bound a N d ^ 8 := Nat.le_self_pow (by norm_num) _
  have h_loc_3057 : 1000 * polynomial_height_bound a N d ≤ finsupp_integer_weight_compatibility.trace_projected_ad_mul_ad (polynomial_height_bound a N d) := by unfold finsupp_integer_weight_compatibility.trace_projected_ad_mul_ad; omega
  have hι : Fintype.card (finsupp_integer_weight_compatibility.augmented_variable_index (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (finsupp_integer_weight_compatibility.base_or_paired_fiber_index (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := pullback_snd_point_property (finsupp_integer_weight_compatibility.augmented_variable_index (Fin 5 × Fin d) Unit 1) (finsupp_integer_weight_compatibility.base_or_paired_fiber_index (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (finsupp_integer_weight_compatibility.trace_projected_ad_mul_ad (polynomial_height_bound a N d)) (by omega) (by omega) (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := finite_type_estimate (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (polynomial_height_bound a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact block_size_spec.2 d (Fin 5) (Fin 2) 2 1 (self_pairing_eq_one_of_not_isomorphic a N d) _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega) hC

section
variable {F : Type} [Field F] [NumberField F]

theorem ht_nonneg_of_number_field (x : F) : 0 ≤ AbcStatement_1.ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

variable (F) in
theorem log_abs_discr_nonneg_2 : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem one_le_local_polynomial_height (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F) : 1 ≤ specialization_height G α β lam := by
  have h₁ : 0 ≤ bivariate_coefficient_height G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _
  have h₂ : 0 ≤ hP_1 lam := Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _
  unfold specialization_height
  linarith [ht_nonneg_of_number_field α, ht_nonneg_of_number_field β, log_abs_discr_nonneg_2 F]
end

theorem polynomial_bound_succ : uniform_triple_bound_condition fun a N d => polynomial_degree_bound_14 a N d + 1 := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hlt
  have h1 := one_le_local_polynomial_height G α β lam
  change (((polynomial_degree_bound_14 a N d + 1) * (J₀ + Q + 1) : ℕ) : ℝ) * specialization_height G α β lam < _ at hlt
  refine number_field_polynomial_condition_holds_5 polynomial_size_bound_spec arithmetic_degree_bound_spec a N d J₀ Q F hd G α β lam hD s t hst
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.mul_le_mul (by omega) (by omega))) (by linarith)) hlt)
    (le_trans ?_ hlt.le)
  refine le_trans (Nat.cast_le.2 ?_) (le_mul_of_one_le_right (Nat.cast_nonneg _) h1)
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem weighted_polynomial_hom : weighted_submodule_criterion := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  refine (curve_parameter_bound_transfer polynomial_bound_succ polynomial_computability analytic_domain_condition_holds_1 (curve_equation_bounds a N d exists_normalized_moment_derivative) F hd G α β lam hD s t hst).trans
    (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (one_le_local_polynomial_height G α β lam)))
  obtain ⟨hK, -, hk⟩ := theta_table_size a N d ha hN exists_normalized_moment_derivative
  have hc := number_field_condition_verified a N d ha hN exists_normalized_moment_derivative
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have cast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  rw [cast, ← Nat.cast_pow, Nat.cast_le]
  have hT : rooted_direction_relation _ _ (recursive_complexity_bound a N d) := prime_level_growth_estimate exists_normalized_moment_derivative hX ⟨hk⟩
  generalize 15 * a * N * d = X at hK hc hX hT ⊢
  generalize recursive_complexity_bound a N d = T at hT ⊢
  generalize polynomial_height_bound a N d = K at hK ⊢
  have h2 : 2 ≤ X := by omega
  have hK' : rooted_direction_relation X 36 K := ⟨hK⟩
  have blo_104 := (((rooted_direction_relation.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul (hK'.pow 8)).mul (hT.resolution_step_of_smooth h2)).pow 2
  have hmax : rooted_direction_relation X (6300000000000000 * d) (max T ((10 ^ 4 * K ^ 8 * (T + 1)) ^ 2)) :=
    ⟨max_le (hT.mono h2 (by omega)).le (blo_104.mono h2 (by omega)).le⟩
  have hQ : rooted_direction_relation X (6300000000000000 * d) ((T + 1 + 1) * K) := (((hT.resolution_step_of_smooth h2).resolution_step_of_smooth h2).mul hK').mono h2 (by omega)
  exact ((((rooted_direction_relation.mk hc).resolution_step_of_smooth h2).mul ((hmax.add h2 hQ).resolution_step_of_smooth h2)).mono h2 (by omega)).le

theorem transfer {X Y H L S T h : ℝ} {e e' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L) (h_mem_2286 : 0 ≤ Y) (hY : Y ≤ X ^ e)
    (he : e + 2 * k + 2 ≤ e') (hS : S ≤ X ^ k * (1 + H)) (hT : T ≤ Y * (1 + S + L)) (hh : h ≤ X ^ k * (1 + H + T)) :
    h ≤ X ^ e' * (1 + H + L) := by
  have hX1 : 1 ≤ X := by linarith
  have hk : 1 ≤ X ^ k := one_le_pow₀ hX1
  have hE : 1 ≤ X ^ e := one_le_pow₀ hX1
  have hA : 0 ≤ 1 + H + L := by linarith
  have h₁ : 1 + S + L ≤ 2 * (X ^ k * (1 + H + L)) := by nlinarith
  have h₂ : T ≤ X ^ e * (2 * (X ^ k * (1 + H + L))) :=
    hT.trans ((mul_le_mul_of_nonneg_left h₁ h_mem_2286).trans (mul_le_mul_of_nonneg_right hY (by positivity)))
  have h₃ : 1 + H ≤ X ^ e * (X ^ k * (1 + H + L)) :=
    le_trans (by linarith) ((le_mul_of_one_le_left hA hk).trans (le_mul_of_one_le_left (by positivity) hE))
  have h₄ : 1 + H + T ≤ X ^ 2 * (X ^ e * (X ^ k * (1 + H + L))) := by
    have h4 : (3 : ℝ) ≤ X ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ X ^ e * (X ^ k * (1 + H + L)) by positivity)
    linarith
  calc h ≤ X ^ k * (X ^ 2 * (X ^ e * (X ^ k * (1 + H + L)))) := hh.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    _ = X ^ (e + 2 * k + 2) * (1 + H + L) := by ring
    _ ≤ X ^ e' * (1 + H + L) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 he) hA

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
  have he : 7 * 10 ^ 15 * d + 2 * 1 + 2 ≤ 10 ^ 16 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 16 * d = e' at he ⊢
  refine transfer hX hH (log_abs_discr_nonneg_2 F) (by positivity) (pow_le_pow_left₀ (by positivity) hbase e) he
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
  have he : 7 * 10 ^ 15 * d + 2 * 6 + 2 ≤ 10 ^ 16 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 16 * d = e' at he ⊢
  generalize (15 : ℝ) * N * d = X at hT h_loc_24312 ⊢
  have hX : (2 : ℝ) ≤ X := by linarith
  have hc : ((100 * (N + 1) ^ 6 : ℕ) : ℝ) ≤ X ^ 6 := by
    have h2 : ((N : ℝ) + 1) ^ 6 ≤ (X / 10) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h_le_6370 : 0 ≤ X ^ 6 := by positivity
    rw [div_pow] at h2
    push_cast
    linarith
  rcases exists_ad_nilpotent_eigenvector_of_row_pairings P (fun h => hi (by simp [h])) hP0 i j hi with h | ⟨s, t, hst, h⟩
  · exact h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith) (by linarith)
      (by positivity))
  · exact transfer hX hH hL (by positivity) le_rfl he (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring)) (h.trans (mul_le_mul_of_nonneg_right hc (by linarith [ht_nonneg_of_number_field t])))

end w_arith.PowerBound
