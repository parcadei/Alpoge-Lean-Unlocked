import P.UniformDifferentialCardinalityBound_M95433
import P.PrimePowerBound_M02305
import P.PrimeParameterGrowthBound_M98521

namespace w_arith.ArithmeticCoordinates
def degree_growth_bound_1 (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def finite_weight_bound_1 (c n E k : ℕ) : ℕ := (k + 1) * PrimeSumEstimates.prime_power_bound_1 c n E ^ 2
def finite_sum_bound_1 (a s n k : ℕ) : ℕ :=
  finite_weight_bound_1 ((2 * s + 3) * a) n (PrimeSumEstimates.residue_level_bound s k) (weighted_order_bound.log_card_bound a s n k)
def finite_count_bound_2 (a s n k : ℕ) : ℕ := (degree_growth_bound_1 (finite_sum_bound_1 a s n k) + 1) * weighted_order_bound.log_card_bound a s n k
end w_arith.ArithmeticCoordinates

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial PrimeSumEstimates w_arith.E w_arith.E.finsupp_integer_weight_compatibility

variable [Pol_100] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

theorem common_zero_bound_of_span (span : card_common_zeros_le_of_not_dvd) {J₀ Q : ℕ} (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hL : CountingScaleBounds ι κ φ n s k) (he : 0 ≤ e)
    (field_tower_derivation_property_of_uniformity : (2 * s + 8) * e ≤ period_point_functional k s) (extend_index_unit : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / period_point_functional k s) ≤ Pol_100.sz k)
    (hF : ∀ x : PairedCoordinateIndices ι φ s k, (paired_variable_data ι κ φ n s k x).AdmissibleHeightParameters → (∀ l, (paired_variable_data ι κ φ n s k x).τ l ≤ 1) →
      residue_error_condition (paired_variable_data ι κ φ n s k x) (analytic_error_weight e) e → prime_scale_condition (paired_variable_data ι κ φ n s k x) (analytic_error_weight e) e J₀ Q) :
    finite_atlas_condition ι κ φ n s k (max J₀ ((Q + 1) * Pol_100.sz k)) ((Q + 1) * Pol_100.sz k) := by
  intro J pl w g τ γ M hJ' hτ mat_106 hM h_loc_9014
  have h_loc_16021 : (J₀ : ℝ) ≤ J := (Nat.cast_le.2 (le_max_left _ _)).trans hJ'
  have blo_104 : (((Q + 1) * Pol_100.sz k : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (le_max_right _ _)).trans hJ'
  have hs := hL.le
  have val_151 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := finite_type_condition_holds_2 ι κ φ n s k hι hκ hφ hn hnk hL
  have h_le_7021 : 1 ≤ Pol_100.sz k := le_trans val_151 hk.le
  have h_loc_7132 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_le_7021) blo_104
  obtain ⟨x, hA, hG, -⟩ := finite_index_condition_holds_1 ι φ s k hι hφ val_151 hs g τ γ (fun j f => derivation_finset_prod (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((mat_106 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_loc_7132.le, by
      rw [div_le_iff₀ h_loc_7132]; linarith [((mat_106 j hj).1 f).2.2.2]⟩, (mat_106 j hj).2.2.1, (mat_106 j hj).2.2.2⟩)
  have hM' : derivation_finset_prod M ≤ ((paired_variable_data ι κ φ n s k x).k : ℝ) * J :=
    h_loc_9014.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_loc_7132.le)
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, szp_100⟩ := hF x (hwf x) (fintype_property ι κ φ n s k x val_151) (paired_variable_mod_prime val_151 he field_tower_derivation_property_of_uniformity x) J h_loc_16021 M hM hM'
  refine ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, ?_⟩
  intro y ex ρ h_loc_11337 hρ h_arg_4358
  obtain ⟨p, hp, N, h_arg_894, hkp, h_loc_21313, size_le_theta_pow, h_arg_13839⟩ := szp_100 _ _
    (polynomial_evaluation_condition_holds_7 polynomial_elimination_principle_1 ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex ρ x blo_104 hτ
      (fun j hj => ⟨(mat_106 j hj).1, (mat_106 j hj).2.1⟩) h_loc_19743 h_loc_11337 (fun i => (hρ i).1) h_arg_4358 hA)
  refine ⟨p, hp, h_arg_894, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => h_arg_894 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, height_ratio_le⟩ := polynomial_degree_condition_holds_7 ι κ φ n s k pl w y ex ρ q p z hp.out hpq (fun i => (hρ i).2) h_arg_4358 hz
  obtain ⟨len, exists_bihomogeneous_coordinates, rules⟩ := h_arg_13839 _ hrep
  exact paired_variable_substitution span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, height_ratio_le c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact val_151) hkp h_loc_21313 size_le_theta_pow (fun _ _ => Int.ModEq.refl _) he field_tower_derivation_property_of_uniformity extend_index_unit exists_bihomogeneous_coordinates
    (dq := fun i f => derivation_finset_prod (w i f) / J) (fun _ _ => rfl) hG rules hA

end w_arith.ConstantTuple_1.PolynomialCoordinates_4

namespace w_arith.ArithmeticCoordinates
open PrimeSumEstimates

section
open Ari_102 Ari_102.number_field_zeta_condition E E.RationalUltrascale E.PrimeResidueEstimates

theorem prime_count_bound_of_log_bound (T : FiniteVariableData) (field_tower_polynomial_criterion : T.V → ℝ) (s : Pri_101.RationalUltrascale) (m : ℕ) (J : ℝ) (hyp : PrimeListAlgorithms.CubicSplittingHeightData T s m)
    (hl : ∀ r ∈ T.rules, 0 ≤ field_tower_polynomial_criterion r.z ∧ field_tower_polynomial_criterion r.z ≤ T.k) (blo_104 : log_count_bound T.n m ≤ J) :
    ultrascale_parameter_bound T field_tower_polynomial_criterion s m (degree_growth_bound_1 m) J := by
  obtain ⟨local_congruence_of_intertwining⟩ := G.exponent_growth
  obtain ⟨A⟩ := nonempty_dense_rational_places local_congruence_of_intertwining
  obtain ⟨d⟩ := nonempty_subspace_degree A
  obtain ⟨-, n0, hQ, h_loc_20795⟩ := cubic_splitting_size_bounds hyp
  have mem_of_coordinate_extension : 10 ^ 6 * (mem_sup_multiples_iff 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ h_loc_20795
    have h₁ : mem_sup_multiples_iff 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold mem_sup_multiples_iff; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (mem_sup_multiples_iff 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, h_loc_18107, hK, depth⟩ := exists_power_bounded_log_majorant T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [log_count_bound, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) blo_104)
  have hT : 10 ^ 6 * ((mem_sup_multiples_iff 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ h_loc_18107
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 mem_of_coordinate_extension)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := model_lifting_principles_1.finite_set_bound_5 logarithmic_bound_data T.n _ _ _ _ J t (prime_sum_parameters_of_log_le hT hK (log_le_of_power_bound n0 hT hK depth)) hQ h_loc_20795 h_loc_18107
  obtain ⟨S, num, exi_138, sizes⟩ :=
    finite_log_sum_condition_holds @prime_residue_condition_holds_7 d (RealEstimates_1.uniform_box_bounds d) T.n J t _ n0 hT hK depth s₁ s₂
  exact backward_orbit_estimate ⟨num, exi_138, hQ, n0, h_loc_20795, h_loc_18107, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans blo_104) le_rfl
end

section
open Ari_102 Ari_102.number_field_zeta_condition E

theorem prime_count_bound_specialized (T : FiniteVariableData) (field_tower_polynomial_criterion : T.V → ℝ) (c E : ℕ) (wf : T.AdmissibleHeightParameters) (hτ : ∀ l, T.τ l ≤ 1)
    (hc : Fintype.card T.ι ≤ c) (hE : 4 ≤ E) (sp : residue_error_condition T field_tower_polynomial_criterion (1 / E)) :
    prime_scale_condition T field_tower_polynomial_criterion (1 / E) (log_count_bound T.n (finite_weight_bound_1 c T.n E T.k)) (degree_growth_bound_1 (finite_weight_bound_1 c T.n E T.k)) := by
  intro J blo_104 M hM h_loc_9014
  obtain ⟨s, coordinate_row_pairing, h_arg_1582, finite_sequence_average, sF, exists_bihomogeneous_coordinates⟩ := prime_power_bound T.dep T.n c E wf.ne wf.dep hc hE
  have dedekind_weierstrass_of_integrality : 4 ≤ prime_power_bound_1 c T.n E := by
    have pos : 0 < prime_power_bound_1 c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold finite_weight_bound_1 at blo_104 ⊢
  generalize prime_power_bound_1 c T.n E = F at *
  have finitary_prime_condition : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have lie_bracket_eq_zero_of_ne : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) finitary_prime_condition
  generalize (1 : ℝ) / E = e at *
  have com_109 : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have h_loc_17112 : (4 : ℝ) ≤ F := by exact_mod_cast dedekind_weierstrass_of_integrality
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have fintype_matrix_fiber : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have OrthogonalTripotentDecomposition : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have complex_block_matrix : 0 ≤ J := (Nat.cast_nonneg _).trans blo_104
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, hy⟩ :=
    prime_count_bound_of_log_bound (rescale_variable_data e T) (fun v => (1 - e) * field_tower_polynomial_criterion v - e) s ((T.k + 1) * F ^ 2) J
    ⟨perturbation_preserves_height_parameters wf he lie_bracket_eq_zero_of_ne sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), coordinate_row_pairing.trans OrthogonalTripotentDecomposition, h_arg_1582, finite_sequence_average,
      sF.trans (mul_le_mul_of_nonneg_right OrthogonalTripotentDecomposition s.period_index_pos.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact adjusted_weight_mem_interval he lie_bracket_eq_zero_of_ne (sp r hr).1 (sp r hr).2.1)
    blo_104 M hM (h_loc_9014.trans (mul_le_mul_of_nonneg_right (by linarith) complex_block_matrix))
  refine ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, h_loc_18412, ex, un, h_arg_7422, h_arg_11408, rules⟩ := hy y a (perturbation_preserves_exponent_data hV)
  have σ1 : 1 ≤ σ := by linarith
  have is_compatible_lie_extension := s.period_index_pos
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ h_arg_7422) is_compatible_lie_extension.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) finite_sequence_average
  refine ⟨p, hp, (1 - e) * (s.N * σ), h_loc_18412, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans h_arg_7422).trans ((le_self_pow₀ σ1 (by norm_num)).trans h_arg_11408)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans h_arg_11408
  · have law := exists_bihomogeneous_coordinates p W ζ σ X y' T.k wf.card.2.2 ex un h_arg_7422 h_arg_11408
    refine ⟨_, law, perturbed_length_estimate he lie_bracket_eq_zero_of_ne (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) com_109, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
end

open ConstantTuple_1 ConstantTuple_1.PolynomialCoordinates_4 in
theorem finite_atlas_condition_of_card_bounds (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ) (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n) (hnk : n ≤ k)
    (hs : s ≤ k) : E.finite_atlas_condition ι κ φ n s k (max (log_count_bound n (finite_sum_bound_1 a s n k)) (finite_count_bound_2 a s n k))
      (finite_count_bound_2 a s n k) := by
  letI := weighted_order_bound.specialization_degree_bound a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  have fil_101 : CountingScaleBounds ι κ φ n s k :=
    weighted_order_bound.level_operator_size_bound hι hκ hφ ha hak hn hnk hs (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound (Fintype.card ι) n (polynomial_size_bound_5 k s)) (fueter_polya_parameter_bound (Fintype.card ι) n (polynomial_size_bound_5 k s)))
  have four : 4 ≤ residue_level_bound s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  refine common_zero_bound_of_span (weighted_order_bound.common_zero_bound a s n MultivariatePolynomialCoefficients.bounded_period_expansion_bound) (hι.trans hak)
    (hκ.trans hak) (hφ.trans hak) hn hnk fil_101
    (by positivity) (adjacent_norm_difference_le hk hs) (exists_discriminant_log_bound hk a s n)
    fun x wf hτ sp => prime_count_bound_specialized _ _ ((2 * s + 3) * a) (residue_level_bound s k) wf hτ ?_ four sp
  show Fintype.card (CompatibleLevelOperators ι κ φ s) ≤ _
  exact weighted_order_bound.card_compatible_level_operators_le hι hκ hφ ha

end w_arith.ArithmeticCoordinates
