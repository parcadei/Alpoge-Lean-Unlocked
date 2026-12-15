import P.AdmissibleScale_M54950
import P.WeightedResidueEstimate_M55760
import P.EventuallyAvoidSmallDivisors_M86183
import P.ResidueDerivationData_M13863

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open Ari_102.PrimeLocalAnalysis.polynomial_point_condition (prime_ideal_extension_step scaled_pair_sum integral_tuple_of_filtration)
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right finsum_over_fiber_eq_base_add_ite)

namespace prime_residue_reduction_1

theorem complexity_cast_eq_half_add_two (t : ℝ) : (lie_word_functional_of_graph_condition t : ℝ) = 2 + (exists_balanced_sum_decomposition t : ℝ) / 2 := by
  simp [lie_word_functional_of_graph_condition]

theorem elliptic_relation_descent {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) : ((exists_balanced_sum_decomposition t + 2 : ℕ) : ℝ) ≤ l := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have hc : (exists_balanced_sum_decomposition t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  have a : t ≤ t ^ 13 := le_self_pow₀ h1 (by norm_num)
  have b : 1 ≤ t ^ 7 := one_le_pow₀ h1
  have e : t ^ 20 = t ^ 7 * t ^ 13 := by ring
  push_cast
  nlinarith

theorem sum_affine_prime_weights (H : ℕ) (c : ℝ) :
    ∑ v : Fin (H + 2), (2 + (equivariant_prime_family_bound v : ℝ) * c) = 2 * ((H : ℝ) + 2) + (2 + (H : ℝ) / 2) * c := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, weighted_residue_bound_2.sum_min_shift_div_pow]
  simp
  ring

theorem quadratic_estimate_of_gap {N S T a L B : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) (ha : 0 ≤ a) (hS : S ≤ T * a) (hL : S - N ≤ L)
    (hB : a * L ≤ B) (hB0 : 0 ≤ B) : N * (S - N) ≤ T * B := by
  rcases le_total (S - N) 0 with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hN, mul_nonneg hT hB0]
  · calc N * (S - N) ≤ (T * a) * L := mul_le_mul (by linarith) hL h (by positivity)
      _ = T * (a * L) := by ring
      _ ≤ T * B := mul_le_mul_of_nonneg_left hB hT

theorem affine_weight_bound {H r ν : ℝ} (hH : 0 ≤ H) (hr : r ≤ ν + 5) :
    2 * (H + 2) + (2 + H / 2) * r ≤ (2 + H / 2) * (ν + 14) := by
  nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 + H / 2 by positivity)]

theorem ultrascale_bounds {H R l : ℝ} (hk : H + 2 ≤ l) (hR : R ≤ l ^ 2) (hlo_118 : 0 ≤ R) (hl : 3 ≤ l) :
    (H + 2) * R + 2 * (H + 2) ≤ l ^ 4 := by
  have a1 : (H + 2) * R ≤ l * l ^ 2 := mul_le_mul hk hR hlo_118 (by positivity)
  have a2 : l ≤ l ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have a3 := mul_le_mul_of_nonneg_right hl (show 0 ≤ l ^ 3 by positivity)
  nlinarith

theorem product_bound_by_fourth_power {T c l J D₁ D₂ : ℝ} (adj_101 : 0 ≤ T) (hT : T ≤ l) (hc0 : 0 ≤ c) (hc : c ≤ l)
    (h_le_6526 : D₁ ≤ J ^ 2 / 2) (h_loc_679 : D₂ ≤ J ^ 2 / 2) (hl : 2 ≤ l) (h_le_6825 : l ^ 7 ≤ J) : T * (c * (D₁ + D₂ + l ^ 5)) ≤ J ^ 4 := by
  have h_le_3496 : l ^ 2 ≤ l ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have blo_104 : 2 ≤ J := (le_self_pow₀ (by linarith) (by norm_num)).trans' hl |>.trans h_le_6825
  calc T * (c * (D₁ + D₂ + l ^ 5)) ≤ T * (c * (J ^ 2 + l ^ 5)) := by gcongr; linarith
    _ ≤ l * (l * (J ^ 2 + l ^ 5)) := by gcongr
    _ = l ^ 2 * J ^ 2 + l ^ 7 := by ring
    _ ≤ J * J ^ 2 + J := by gcongr; linarith
    _ ≤ J ^ 4 := by
        have e1 := mul_le_mul_of_nonneg_right blo_104 (show 0 ≤ J * J ^ 2 by positivity)
        have e2 : J ≤ J * J ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
        have spe_100 : J ^ 4 = J * (J * J ^ 2) := by ring
        linarith

theorem prime_counting_scale_bound {D S L F T c l D₁ D₂ σ : ℝ} (hD : D ≤ S + L * F + l ^ 15)
    (hS : S ≤ T * (c * (D₁ + D₂ + l ^ 5))) (hF : L * F ≤ L * (T * c * σ)) (hme_102 : 1 ≤ T * c) (hl : 2 ≤ l) :
    D ≤ T * c * (D₁ + D₂ + σ * L + l ^ 21) := by
  have c1 : l ^ 5 + l ^ 15 ≤ l ^ 21 := polynomial_point_condition.add_powers_le_large_power hl 5 15
  have c2 : l ^ 15 ≤ T * c * l ^ 15 := le_mul_of_one_le_left (by positivity) hme_102
  have curve_point_vanishing_of_fiber_hypotheses := mul_le_mul_of_nonneg_left c1 (show 0 ≤ T * c by linarith)
  nlinarith

end prime_residue_reduction_1

open prime_residue_reduction_1 in
theorem prime_residue_reduction_holds : prime_residue_reduction_1 := by
  intro log_terms_le_fractional_powers filtration_pair_component red lines local_derivation_defect h_arg_13399 K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hj hQ exh_100 he₁ he₂ h_le_6526 h_loc_679
  obtain ⟨hT, dependent_of_height_axioms, hbe, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ hom_200 s := (w_arith.Pri_100.le_threshold_of_le_million le_rfl).trans hT
  have hl : hom_200 s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans dependent_of_height_axioms
  have t1 : (1 : ℝ) ≤ hom_200 s := by linarith
  have h_le_5368 : 10 ^ 6 ≤ s.lam := ht.trans ((le_self_pow₀ t1 (by norm_num)).trans hl)
  have hw := w_arith.Pri_100.eventually_iff_affine_relations.1 w_arith.Pri_100.eventually_number_field_approximation s hW.ok
  have h_le_6114 := w_arith.Pri_100.eventually_iff_affine_relations.1 (w_arith.Pri_100.eventually_prime_weight_pos (C₀ := 10) le_rfl) s hW.ok
  have h_le_6825 : s.lam ^ 7 ≤ s.J :=
    (pow_le_pow_right₀ (by linarith) (by have := K.exponent_lower_bound; omega)).trans hbe
  have h_le_3496 : s.lam ≤ s.lam ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have blo_104 : 10 ^ 6 ≤ s.J := by linarith
  have hk : ((exists_balanced_sum_decomposition (hom_200 s) + 2 : ℕ) : ℝ) ≤ s.lam := elliptic_relation_descent ht hl
  have hk' : (exists_balanced_sum_decomposition (hom_200 s) : ℝ) + 2 ≤ s.lam := by exact_mod_cast hk
  have adj_101 : (lie_word_functional_of_graph_condition (hom_200 s) : ℝ) = 2 + (exists_balanced_sum_decomposition (hom_200 s) : ℝ) / 2 := complexity_cast_eq_half_add_two _
  have h_ne_zero_173 : (0 : ℝ) ≤ exists_balanced_sum_decomposition (hom_200 s) := Nat.cast_nonneg _
  have hlo : s.lam / 2 ≤ lo (weight_pairing_of_twisted_conjugacy s) s.lam := hw.lower_scale_ge
  have h_loc_22453 : lo (weight_pairing_of_twisted_conjugacy s) s.lam ≤ s.lam := hw.lo_le
  have h_le_3126 : 1 ≤ (lie_word_functional_of_graph_condition (hom_200 s) : ℝ) * lo (weight_pairing_of_twisted_conjugacy s) s.lam := by rw [adj_101]; nlinarith
  obtain ⟨y, z, R, r, hR, wed_100, hDz, mab_100⟩ := filtration_pair_component U hA hW hj h_le_6526 h_loc_679
  choose hf hz h_loc_21451 hy hzy h_mem_2362 using wed_100
  have h_le_6014 : ∑ v, d.D (z v) ≤ s.J ^ 4 := hDz.trans (product_bound_by_fourth_power (by rw [adj_101]; positivity)
    (by rw [adj_101]; linarith) (by linarith) h_loc_22453 h_le_6526 h_loc_679 (by linarith) h_le_6825)
  have h_loc_10644 := red z R Q hf hz hA hW.ok hQ hk hR exh_100 h_le_6014
  obtain ⟨h_le_3312, log_height_rat_cast_le_1⟩ := polynomial_point_condition.uniform_box_coordinate_bound hA hf hz hQ h_loc_21451
  obtain ⟨_, rfl, h_loc_19600⟩ := w_arith.Pri_100.uniform_measure_of_box_bounds hA 2
  have valuation_condition_of_analytic_hypotheses : ((exists_balanced_sum_decomposition (hom_200 s) + 2 : ℕ) : ℝ) ≤ s.lam ^ 2 := hk.trans (le_self_pow₀ (by linarith) two_ne_zero)
  have hhf := w_arith.Pri_100.eventually_iff_affine_relations.1 h_loc_19600 s hW.ok (integral_tuple_of_filtration z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl valuation_condition_of_analytic_hypotheses hR
  generalize (integral_tuple_of_filtration z R hf hz).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1)) = h₀ at h_le_3312 log_height_rat_cast_le_1 hhf h_loc_10644
  change d.D h₀ ≤ ∑ v, d.D (z v) + Real.log Q * (isi_100 h₀.exists_maximal_ideal_of_valuation * (∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation - isi_100 h₀.exists_maximal_ideal_of_valuation)) + s.lam ^ 15
    at hhf
  push_cast at h_le_3312
  have hε0 : 0 ≤ ε₁ + ε₂ := add_nonneg (polynomial_point_condition.exception_bound_nonneg U.iterate_upper_bound_add h_le_6114) (polynomial_point_condition.exception_bound_nonneg U.lift₂ h_le_6114)
  have torsion_points_modular_matrix_property : eval_append_rename_right s 5 ≤ 10⁻¹ := by
    have h1 : (hom_200 s)⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    exact (pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)).trans h1
  have hti : s.inu_100 1 ≤ 10⁻¹ := by
    rw [Sc.inu_100, pow_one]
    exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨p, h_loc_19040, h_arg_9585⟩ := (mab_100.eve_100 h_loc_10644).weighted_finset_estimate (by linarith) h_le_6114
  have h_loc_2028 := log_terms_le_fractional_powers hW p
  have h_le_8804 : ε₁ + ε₂ ≤ 2 * (hom_200 s)⁻¹ ^ 5 := by
    have integral_polynomial_hypothesis_of_aux_conditions : eval_append_rename_right s 5 = (hom_200 s)⁻¹ ^ 5 := rfl
    linarith
  obtain ⟨hν, h_arg_12164, height_bound_prod⟩ := h_arg_13399 h_loc_2028 hj hε0 h_le_8804
  have h_loc_17868 := (lines (𝒮 p) h_loc_2028 hj (U.eventually_norm_sub_fderiv_le_second_variable p)).2
  have h_loc_20176 := local_derivation_defect (r := r) (r₀ := 2) (fun v => A.map_105 p.1 (y v)) (fun v => A.map_105 p.1 (z v).exists_maximal_ideal_of_valuation) (Q : ℤ)
    h_loc_2028 hν h_loc_17868 h_arg_12164 fun v => ⟨(residue_map_preserves_invariants p.1 (y v)).2.trans (hy v), (h_loc_19040 v).trans (by linarith),
      (residue_map_preserves_invariants p.1 _).1.trans (Mri_100.filtration_invariant_eq_zero (paired_integrals_unit A) _),
      by rw [← DenseRationalPlaceSystem.map_to_residue_field_smul_2]; exact (dist_map_to_residue_field_le p.1 _ _).trans (h_mem_2362 v)⟩
  have hr : r ≤ scale_weight_2 (weight_pairing_of_twisted_conjugacy s) s.lam j + (lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 5) := by
    have h1 : isi_100 (A.map_105 p.1 (y 0)) ≤ dist (A.map_105 p.1 (y 0)) ((𝒮 p).exi_102 (U.x p 0)) + isi_100 ((𝒮 p).exi_102 (U.x p 0)) :=
      dist_triangle _ _ _
    have h2 : isi_100 ((𝒮 p).exi_102 (U.x p 0)) = scale_weight_2 (weight_pairing_of_twisted_conjugacy s) s.lam j := (h_loc_17868 _).1
    rw [(residue_map_preserves_invariants p.1 (y 0)).2, hy 0] at h1
    linarith [h_loc_19040 0]
  have hS : ∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation ≤ 2 * ((exists_balanced_sum_decomposition (hom_200 s) : ℝ) + 2) + (2 + (exists_balanced_sum_decomposition (hom_200 s) : ℝ) / 2) * r := by
    rw [← sum_affine_prime_weights]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : isi_100 (z v).exists_maximal_ideal_of_valuation ≤ dist (z v).exists_maximal_ideal_of_valuation (equivariant_prime_family_bound v • y v) + isi_100 (equivariant_prime_family_bound v • y v) := dist_triangle _ _ _
    rw [gauss_valuation_smul, hy v] at h1
    linarith [h_mem_2362 v]
  have hza : ∑ v, dist (A.map_105 p.1 (z v)) (A.map_105 p.1 (z v).exists_maximal_ideal_of_valuation) ≤ 2 * ((exists_balanced_sum_decomposition (hom_200 s) : ℝ) + 2) := by
    refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [dist_comm]
    exact (polynomial_point_condition.residue_distance_bound p.1 _ _).trans (by rw [dist_self]; linarith [h_loc_21451 v])
  have hD := (polynomial_point_condition.residue_distance_bound p.1 h₀ _).trans (add_le_add h_le_3312 ((h_arg_9585 fun v => A.map_105 p.1 (z v).exists_maximal_ideal_of_valuation).trans
    (add_le_add hza le_rfl)))
  have h_loc_6109 : isi_100 (int_109 p.1 (prime_ideal_extension_step _) (fun v => A.map_105 p.1 (z v).exists_maximal_ideal_of_valuation) (Q : ℤ)) ≤
      isi_100 h₀.exists_maximal_ideal_of_valuation + dist (A.map_105 p.1 h₀.exists_maximal_ideal_of_valuation) (int_109 p.1 (prime_ideal_extension_step _) (fun v => A.map_105 p.1 (z v).exists_maximal_ideal_of_valuation) (Q : ℤ)) := by
    have h1 := dist_triangle (int_109 p.1 (prime_ideal_extension_step _) (fun v => A.map_105 p.1 (z v).exists_maximal_ideal_of_valuation) (Q : ℤ)) (A.map_105 p.1 h₀.exists_maximal_ideal_of_valuation) 0
    have h2 : dist (A.map_105 p.1 h₀.exists_maximal_ideal_of_valuation) 0 = isi_100 h₀.exists_maximal_ideal_of_valuation := (residue_map_preserves_invariants p.1 _).2
    have h3 := dist_comm (int_109 p.1 (prime_ideal_extension_step _) (fun v => A.map_105 p.1 (z v).exists_maximal_ideal_of_valuation) (Q : ℤ)) (A.map_105 p.1 h₀.exists_maximal_ideal_of_valuation)
    show dist _ 0 ≤ _
    linarith
  have hsa : ∑ v, isi_100 (A.map_105 p.1 (z v).exists_maximal_ideal_of_valuation) = ∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation :=
    Finset.sum_congr rfl fun v _ => (residue_map_preserves_invariants p.1 _).2
  rw [hsa] at h_loc_20176
  have h_loc_4797 : prime_weight_parameter (hom_200 s) (weight_pairing_of_twisted_conjugacy s) s.lam (scale_weight_2 (weight_pairing_of_twisted_conjugacy s) s.lam j) (lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 6) (2 * 2) +
      5 * ((exists_balanced_sum_decomposition (hom_200 s) : ℝ) + 2) =
      prime_weight_parameter (hom_200 s) (weight_pairing_of_twisted_conjugacy s) s.lam (scale_weight_2 (weight_pairing_of_twisted_conjugacy s) s.lam j) (lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    unfold prime_weight_parameter
    ring
  have hdiff : ∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation - isi_100 h₀.exists_maximal_ideal_of_valuation ≤
      prime_weight_parameter (hom_200 s) (weight_pairing_of_twisted_conjugacy s) s.lam (scale_weight_2 (weight_pairing_of_twisted_conjugacy s) s.lam j) (lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    linarith
  have hT : (0 : ℝ) ≤ lie_word_functional_of_graph_condition (hom_200 s) := by rw [adj_101]; positivity
  have hle_130 : 0 ≤ lo (weight_pairing_of_twisted_conjugacy s) s.lam := by linarith
  have hX : ∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation ≤ lie_word_functional_of_graph_condition (hom_200 s) * (scale_weight_2 (weight_pairing_of_twisted_conjugacy s) s.lam j + lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 14) := by
    rw [adj_101]
    have := affine_weight_bound h_ne_zero_173 (show r ≤ scale_weight_2 (weight_pairing_of_twisted_conjugacy s) s.lam j + lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 5 by linarith)
    linarith
  have h_loc_18223 : 0 ≤ det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy s) := by linarith [hw.half_le_step, hw.pos]
  have h_le_7000 : (lie_word_functional_of_graph_condition (hom_200 s) : ℝ) * lo (weight_pairing_of_twisted_conjugacy s) s.lam * finsum_over_fiber_eq_base_add_ite s =
      lie_word_functional_of_graph_condition (hom_200 s) * ((1 + 3 / √(hom_200 s)) * lo (weight_pairing_of_twisted_conjugacy s) s.lam ^ 2 * det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy s)) := by
    rw [w_arith.Pri_100.finsum_over_fiber_eq_base_add_ite]
    ring
  have hfac : isi_100 h₀.exists_maximal_ideal_of_valuation * (∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation - isi_100 h₀.exists_maximal_ideal_of_valuation) ≤ lie_word_functional_of_graph_condition (hom_200 s) * lo (weight_pairing_of_twisted_conjugacy s) s.lam * finsum_over_fiber_eq_base_add_ite s := by
    rw [h_le_7000]
    refine quadratic_estimate_of_gap dist_nonneg hT (by have := mul_nonneg hle_130 hε0; linarith) hX hdiff height_bound_prod (by positivity)
  have h_loc_2990 := mul_le_mul_of_nonneg_left hfac (Real.log_natCast_nonneg Q)
  refine ⟨h₀.exists_maximal_ideal_of_valuation, log_height_rat_cast_le_1.mono ?_ (hhf.trans ?_), ?_⟩
  · push_cast
    exact ultrascale_bounds hk' hR (Nat.cast_nonneg _) (by linarith)
  · exact prime_counting_scale_bound le_rfl hDz h_loc_2990 h_le_3126 (by linarith)
  · refine (mab_100.eve_100 h_loc_10644).mono (by linarith) fun q ⟨h₁, h₂⟩ => ?_
    have hkp : exists_balanced_sum_decomposition (hom_200 s) + 2 ≤ (q.1 : ℕ) := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
      exact_mod_cast hk.trans ((h_le_3496.trans h_le_6825).trans (this.trans q.2.1))
    have hc := polynomial_point_condition.fin_three_cast_injective_1 (AlgebraicClosure (ZMod q.1)) q.1 hkp
    rw [EquivariantResidueModel.map_interpolate_filtration_at_int _ hc]
    have h4 : ∑ v, dist (A.map_105 q.1 (z v)) ((𝒮 q).exi_102 (equivariant_prime_family_bound v • U.x q v)) ≤
        2 * ((exists_balanced_sum_decomposition (hom_200 s) : ℝ) + 2) + (2 + (exists_balanced_sum_decomposition (hom_200 s) : ℝ) / 2) * (lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 5) := by
      rw [← sum_affine_prime_weights]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [EquivariantResidueModel.map_nnreal_smul]
      have d1 := dist_triangle (A.map_105 q.1 (z v)) (equivariant_prime_family_bound v • A.map_105 q.1 (y v)) (equivariant_prime_family_bound v • (𝒮 q).exi_102 (U.x q v))
      rw [MetricCone.dist_smul_smul] at d1
      have d2 : dist (A.map_105 q.1 (z v)) (equivariant_prime_family_bound v • A.map_105 q.1 (y v)) ≤ 2 := by
        rw [← DenseRationalPlaceSystem.map_to_residue_field_smul_2]
        exact (dist_map_to_residue_field_le q.1 _ _).trans (hzy v)
      have d3 := mul_le_mul_of_nonneg_left (h₁ v) (NNReal.coe_nonneg (equivariant_prime_family_bound v))
      linarith
    have h5 := (polynomial_point_condition.residue_distance_bound q.1 h₀ _).trans (add_le_add h_le_3312 ((h₂ fun v => (𝒮 q).exi_102 (equivariant_prime_family_bound v • U.x q v)).trans
      (add_le_add h4 le_rfl)))
    rw [adj_101]
    have := affine_weight_bound h_ne_zero_173 (le_refl (lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 5))
    linarith

end w_arith.E.PrimeResidueEstimates
