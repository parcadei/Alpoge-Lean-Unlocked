import P.AdmissibleScale_M54950
import P.ConeNormLeAddDist_M46390
import P.EventuallyAvoidSmallDivisors_M86183
import P.ResidueDerivationData_M13863
import P.EventuallySiegelFamilyEstimate_M71891

section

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

theorem quadratic_estimate_of_gap {N S T a L B : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) (ha : 0 ≤ a) (hS : S ≤ T * a)
    (hL : S - N ≤ L)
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
    (h_le_6526 : D₁ ≤ J ^ 2 / 2) (h_loc_679 : D₂ ≤ J ^ 2 / 2) (hl : 2 ≤ l) (h_le_6825 : l ^ 7 ≤ J) :
        T * (c * (D₁ + D₂ + l ^ 5)) ≤ J ^ 4 := by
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
    (hS : S ≤ T * (c * (D₁ + D₂ + l ^ 5))) (hF : L * F ≤ L * (T * c * σ)) (hme_102 : 1 ≤ T * c)
    (hl : 2 ≤ l) :
    D ≤ T * c * (D₁ + D₂ + σ * L + l ^ 21) := by
  have c1 : l ^ 5 + l ^ 15 ≤ l ^ 21 := polynomial_point_condition.add_powers_le_large_power hl 5 15
  have c2 : l ^ 15 ≤ T * c * l ^ 15 := le_mul_of_one_le_left (by positivity) hme_102
  have curve_point_vanishing_of_fiber_hypotheses := mul_le_mul_of_nonneg_left c1 (show 0 ≤ T * c by linarith)
  nlinarith

end prime_residue_reduction_1

open prime_residue_reduction_1 in
theorem prime_residue_reduction_holds : prime_residue_reduction_1 := by
  intro log_terms_le_fractional_powers filtration_pair_component red lines local_derivation_defect h_arg_13399 K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hj hQ exh_100 he₁
      he₂ h_le_6526 h_loc_679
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
  have valuation_condition_of_analytic_hypotheses : ((exists_balanced_sum_decomposition (hom_200 s) + 2 : ℕ) : ℝ) ≤ s.lam ^ 2 :=
      hk.trans (le_self_pow₀ (by linarith) two_ne_zero)
  have hhf := w_arith.Pri_100.eventually_iff_affine_relations.1 h_loc_19600 s hW.ok (integral_tuple_of_filtration z R hf hz) R Q hQ (fun _ => rfl)
      (fun _ => rfl) rfl valuation_condition_of_analytic_hypotheses hR
  generalize (integral_tuple_of_filtration z R hf hz).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1)) = h₀ at h_le_3312 log_height_rat_cast_le_1 hhf h_loc_10644
  change d.D h₀ ≤ ∑ v, d.D (z v) + Real.log Q *
      (isi_100 h₀.exists_maximal_ideal_of_valuation * (∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation - isi_100 h₀.exists_maximal_ideal_of_valuation)) + s.lam ^ 15
    at hhf
  push_cast at h_le_3312
  have hε0 : 0 ≤ ε₁ + ε₂ := add_nonneg (polynomial_point_condition.exception_bound_nonneg U.iterate_upper_bound_add h_le_6114)
      (polynomial_point_condition.exception_bound_nonneg U.lift₂ h_le_6114)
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
  have h_loc_20176 := local_derivation_defect (r := r) (r₀ := 2) (fun v => A.map_105 p.1 (y v))
      (fun v => A.map_105 p.1 (z v).exists_maximal_ideal_of_valuation) (Q : ℤ)
    h_loc_2028 hν h_loc_17868 h_arg_12164 fun v => ⟨(residue_map_preserves_invariants p.1 (y v)).2.trans (hy v),
        (h_loc_19040 v).trans (by linarith),
      (residue_map_preserves_invariants p.1 _).1.trans (Mri_100.filtration_invariant_eq_zero (paired_integrals_unit A) _),
      by rw [← DenseRationalPlaceSystem.map_to_residue_field_smul_2]; exact (dist_map_to_residue_field_le p.1 _ _).trans (h_mem_2362 v)⟩
  have hr : r ≤ scale_weight_2 (weight_pairing_of_twisted_conjugacy s) s.lam j + (lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 5) := by
    have h1 : isi_100 (A.map_105 p.1 (y 0)) ≤ dist (A.map_105 p.1 (y 0)) ((𝒮 p).exi_102 (U.x p 0)) + isi_100
        ((𝒮 p).exi_102 (U.x p 0)) :=
      dist_triangle _ _ _
    have h2 : isi_100 ((𝒮 p).exi_102 (U.x p 0)) = scale_weight_2 (weight_pairing_of_twisted_conjugacy s) s.lam j := (h_loc_17868 _).1
    rw [(residue_map_preserves_invariants p.1 (y 0)).2, hy 0] at h1
    linarith [h_loc_19040 0]
  have hS : ∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation ≤ 2 * ((exists_balanced_sum_decomposition (hom_200 s) : ℝ) + 2) +
      (2 + (exists_balanced_sum_decomposition (hom_200 s) : ℝ) / 2) * r := by
    rw [← sum_affine_prime_weights]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : isi_100 (z v).exists_maximal_ideal_of_valuation ≤ dist (z v).exists_maximal_ideal_of_valuation (equivariant_prime_family_bound v • y v) + isi_100 (equivariant_prime_family_bound v • y v) :=
        dist_triangle _ _ _
    rw [gauss_valuation_smul, hy v] at h1
    linarith [h_mem_2362 v]
  have hza : ∑ v, dist (A.map_105 p.1 (z v)) (A.map_105 p.1 (z v).exists_maximal_ideal_of_valuation) ≤
      2 * ((exists_balanced_sum_decomposition (hom_200 s) : ℝ) + 2) := by
    refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [dist_comm]
    exact (polynomial_point_condition.residue_distance_bound p.1 _ _).trans (by rw [dist_self]; linarith [h_loc_21451 v])
  have hD := (polynomial_point_condition.residue_distance_bound p.1 h₀ _).trans
      (add_le_add h_le_3312 ((h_arg_9585 fun v => A.map_105 p.1 (z v).exists_maximal_ideal_of_valuation).trans
    (add_le_add hza le_rfl)))
  have h_loc_6109 : isi_100 (int_109 p.1 (prime_ideal_extension_step _) (fun v => A.map_105 p.1 (z v).exists_maximal_ideal_of_valuation) (Q : ℤ)) ≤
      isi_100 h₀.exists_maximal_ideal_of_valuation + dist (A.map_105 p.1 h₀.exists_maximal_ideal_of_valuation)
              (int_109 p.1 (prime_ideal_extension_step _) (fun v => A.map_105 p.1 (z v).exists_maximal_ideal_of_valuation) (Q : ℤ)) := by
    have h1 := dist_triangle (int_109 p.1 (prime_ideal_extension_step _) (fun v => A.map_105 p.1 (z v).exists_maximal_ideal_of_valuation) (Q : ℤ))
        (A.map_105 p.1 h₀.exists_maximal_ideal_of_valuation) 0
    have h2 : dist (A.map_105 p.1 h₀.exists_maximal_ideal_of_valuation) 0 = isi_100 h₀.exists_maximal_ideal_of_valuation := (residue_map_preserves_invariants p.1 _).2
    have h3 := dist_comm (int_109 p.1 (prime_ideal_extension_step _) (fun v => A.map_105 p.1 (z v).exists_maximal_ideal_of_valuation) (Q : ℤ))
        (A.map_105 p.1 h₀.exists_maximal_ideal_of_valuation)
    show dist _ 0 ≤ _
    linarith
  have hsa : ∑ v, isi_100 (A.map_105 p.1 (z v).exists_maximal_ideal_of_valuation) = ∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation :=
    Finset.sum_congr rfl fun v _ => (residue_map_preserves_invariants p.1 _).2
  rw [hsa] at h_loc_20176
  have h_loc_4797 : prime_weight_parameter (hom_200 s) (weight_pairing_of_twisted_conjugacy s) s.lam (scale_weight_2 (weight_pairing_of_twisted_conjugacy s) s.lam j)
      (lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 6) (2 * 2) +
      5 * ((exists_balanced_sum_decomposition (hom_200 s) : ℝ) + 2) =
      prime_weight_parameter (hom_200 s) (weight_pairing_of_twisted_conjugacy s) s.lam (scale_weight_2 (weight_pairing_of_twisted_conjugacy s) s.lam j)
          (lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    unfold prime_weight_parameter
    ring
  have hdiff : ∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation - isi_100 h₀.exists_maximal_ideal_of_valuation ≤
      prime_weight_parameter (hom_200 s) (weight_pairing_of_twisted_conjugacy s) s.lam (scale_weight_2 (weight_pairing_of_twisted_conjugacy s) s.lam j)
          (lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    linarith
  have hT : (0 : ℝ) ≤ lie_word_functional_of_graph_condition (hom_200 s) := by rw [adj_101]; positivity
  have hle_130 : 0 ≤ lo (weight_pairing_of_twisted_conjugacy s) s.lam := by linarith
  have hX : ∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation ≤ lie_word_functional_of_graph_condition (hom_200 s) *
      (scale_weight_2 (weight_pairing_of_twisted_conjugacy s) s.lam j + lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 14) := by
    rw [adj_101]
    have := affine_weight_bound h_ne_zero_173 (show r ≤ scale_weight_2 (weight_pairing_of_twisted_conjugacy s) s.lam j + lo (weight_pairing_of_twisted_conjugacy s) s.lam *
        (ε₁ + ε₂) + 5 by linarith)
    linarith
  have h_loc_18223 : 0 ≤ det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy s) := by linarith [hw.half_le_step, hw.pos]
  have h_le_7000 : (lie_word_functional_of_graph_condition (hom_200 s) : ℝ) * lo (weight_pairing_of_twisted_conjugacy s) s.lam * finsum_over_fiber_eq_base_add_ite s =
      lie_word_functional_of_graph_condition (hom_200 s) * ((1 + 3 / √(hom_200 s)) * lo (weight_pairing_of_twisted_conjugacy s) s.lam ^ 2 * det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy s)) := by
    rw [w_arith.Pri_100.finsum_over_fiber_eq_base_add_ite]
    ring
  have hfac : isi_100 h₀.exists_maximal_ideal_of_valuation * (∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation - isi_100 h₀.exists_maximal_ideal_of_valuation) ≤
      lie_word_functional_of_graph_condition (hom_200 s) * lo (weight_pairing_of_twisted_conjugacy s) s.lam * finsum_over_fiber_eq_base_add_ite s := by
    rw [h_le_7000]
    refine quadratic_estimate_of_gap dist_nonneg hT (by have := mul_nonneg hle_130 hε0; linarith) hX hdiff height_bound_prod
        (by positivity)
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
        2 * ((exists_balanced_sum_decomposition (hom_200 s) : ℝ) + 2) + (2 + (exists_balanced_sum_decomposition (hom_200 s) : ℝ) / 2) *
            (lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 5) := by
      rw [← sum_affine_prime_weights]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [EquivariantResidueModel.map_nnreal_smul]
      have d1 := dist_triangle (A.map_105 q.1 (z v)) (equivariant_prime_family_bound v • A.map_105 q.1 (y v))
          (equivariant_prime_family_bound v • (𝒮 q).exi_102 (U.x q v))
      rw [MetricCone.dist_smul_smul] at d1
      have d2 : dist (A.map_105 q.1 (z v)) (equivariant_prime_family_bound v • A.map_105 q.1 (y v)) ≤ 2 := by
        rw [← DenseRationalPlaceSystem.map_to_residue_field_smul_2]
        exact (dist_map_to_residue_field_le q.1 _ _).trans (hzy v)
      have d3 := mul_le_mul_of_nonneg_left (h₁ v) (NNReal.coe_nonneg (equivariant_prime_family_bound v))
      linarith
    have h5 := (polynomial_point_condition.residue_distance_bound q.1 h₀ _).trans
        (add_le_add h_le_3312 ((h₂ fun v => (𝒮 q).exi_102 (equivariant_prime_family_bound v • U.x q v)).trans
      (add_le_add h4 le_rfl)))
    rw [adj_101]
    have := affine_weight_bound h_ne_zero_173 (le_refl (lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 5))
    linarith

end w_arith.E.PrimeResidueEstimates

end

end

section

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open Ari_102.PrimeLocalAnalysis.polynomial_point_condition (prime_ideal_extension_step scaled_pair_sum)
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right finsum_over_fiber_eq_base_add_ite)

namespace prime_residue_implication

theorem half_le_lower_factor {t l : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l) : l / 2 ≤ lo (t⁻¹ ^ 2) l := by
  have h : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  rw [lo]
  nlinarith

theorem height_parameter_estimate_1 {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lo (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8 ≤ real_residue_estimate t / 2 := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hlo : t ^ 20 / 2 ≤ lo (t⁻¹ ^ 2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (half_le_lower_factor t1 ((pow_nonneg t0.le 20).trans hl))
  have x0 : 0 < t⁻¹ := inv_pos.2 t0
  have x1 : t⁻¹ ≤ 10⁻¹ ^ 6 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ht
  have e1 : 14 / lo (t⁻¹ ^ 2) l ≤ 28 * t⁻¹ ^ 20 := by
    rw [div_le_iff₀ (by linarith [pow_pos t0 20]), inv_pow]
    calc (14 : ℝ) = 28 * (t ^ 20)⁻¹ * (t ^ 20 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have e2 : t⁻¹ ^ 6 ≤ real_residue_estimate t := by
    have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, by nlinarith⟩
    rw [real_residue_estimate, pow_succ, div_eq_mul_inv]
    gcongr
  have spe_100 : t⁻¹ ^ 20 ≤ t⁻¹ ^ 8 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have finite_prime_condition_of_max_valuation_diff : 62 * t⁻¹ ^ 2 ≤ 1 := by
    have : t⁻¹ ^ 2 ≤ (10⁻¹ ^ 6) ^ 2 := by gcongr
    linarith [show (62 : ℝ) * (10⁻¹ ^ 6) ^ 2 ≤ 1 by norm_num]
  have integral_polynomial_hypothesis_of_aux_conditions : 31 * t⁻¹ ^ 8 ≤ t⁻¹ ^ 6 / 2 := by
    have : t⁻¹ ^ 8 = t⁻¹ ^ 6 * t⁻¹ ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos x0 6]
  linarith

end prime_residue_implication

open prime_residue_implication in
theorem prime_residue_implication_holds : prime_residue_implication := by
  intro log_terms_le_fractional_powers has_100 polynomial_and_ideal_conditions K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW local_measure_eq hj hQ exh_100 he₁ he₂ h_le_6526 h_loc_679
  obtain ⟨h, log_height_rat_cast_le_1, good⟩ := has_100 U hA hW hj hQ exh_100 he₁ he₂ h_le_6526 h_loc_679
  obtain ⟨hT, dependent_of_height_axioms, -, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ hom_200 s := (w_arith.Pri_100.le_threshold_of_le_million le_rfl).trans hT
  have hl : hom_200 s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans dependent_of_height_axioms
  have level_ne_one : 1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL : s.lam / 2 ≤ lo (weight_pairing_of_twisted_conjugacy s) s.lam := half_le_lower_factor (by linarith) (by linarith)
  have polynomial_relation_iff : (2 : ℝ) ≤ lie_word_functional_of_graph_condition (hom_200 s) := by
    exact_mod_cast (le_self_add : (2 : ℝ≥0) ≤ 2 + exists_balanced_sum_decomposition (hom_200 s) / 2)
  have h_lt_325 : (0 : ℝ) < lo (weight_pairing_of_twisted_conjugacy s) s.lam := by linarith
  have h_mem_1944 : 1 ≤ (lie_word_functional_of_graph_condition (hom_200 s) : ℝ) * lo (weight_pairing_of_twisted_conjugacy s) s.lam := by nlinarith
  have coe : (((lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam)⁻¹ : ℝ≥0) : ℝ) =
      ((lie_word_functional_of_graph_condition (hom_200 s) : ℝ) * lo (weight_pairing_of_twisted_conjugacy s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, scale_tolerance, Real.coe_toNNReal _ h_lt_325.le]
  have eva_108 : lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam ≠ 0 := by
    intro h0
    have := congrArg ((↑) : ℝ≥0 → ℝ) h0
    rw [NNReal.coe_mul, scale_tolerance, Real.coe_toNNReal _ h_lt_325.le, NNReal.coe_zero] at this
    linarith
  refine ⟨(lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam)⁻¹ • h,
    (log_height_rat_cast_le_1.smul hA (lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ h_mem_1944)
  · rw [coe, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  · have tr := polynomial_and_ideal_conditions (𝒮 p) (Q : ℤ) (log_terms_le_fractional_powers hW p) (local_measure_eq p) hj (U.eventually_norm_sub_fderiv_le_second_variable p)
    have adj_101 : lie_word_functional_of_graph_condition (hom_200 s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at polynomial_relation_iff
      linarith
    set Z := int_109 p.1 (prime_ideal_extension_step (exists_balanced_sum_decomposition (hom_200 s) + 2)) (fun v => equivariant_prime_family_bound v • U.x p v) Q
    set b := (𝒮 p).T.EquivariantPeriodMap j 1 (homogeneous_gluing_base_change (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p)
    have e0 : lie_word_functional_of_graph_condition (hom_200 s) • exists_branched_fibers_and_pullback (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q =
        (lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam) • b := by
      rw [← smul_smul]
      rfl
    have e1 : (𝒮 p).exi_102 b = (lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam)⁻¹ • (𝒮 p).exi_102
        ((lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam) • b) := by
      rw [EquivariantResidueModel.map_nnreal_smul, smul_smul, inv_mul_cancel₀ eva_108, one_smul]
    have d2 : dist ((𝒮 p).exi_102 Z) ((𝒮 p).exi_102 ((lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam) • b)) ≤
        lie_word_functional_of_graph_condition (hom_200 s) * (3 * lo (weight_pairing_of_twisted_conjugacy s) s.lam * (real_residue_estimate (hom_200 s) + (hom_200 s)⁻¹ ^ 8)) := by
      rw [← e0, EquivariantResidueModel.dist_embedding_eq]
      calc dist Z _ = dist (lie_word_functional_of_graph_condition (hom_200 s) • (lie_word_functional_of_graph_condition (hom_200 s))⁻¹ • Z)
            (lie_word_functional_of_graph_condition (hom_200 s) • exists_branched_fibers_and_pullback (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ adj_101, one_smul]
        _ = lie_word_functional_of_graph_condition (hom_200 s) * dist ((lie_word_functional_of_graph_condition (hom_200 s))⁻¹ • Z) (exists_branched_fibers_and_pullback (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) :=
            MetricCone.dist_smul_smul _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := height_parameter_estimate_1 ht hl
    have h_le_8739 : weight_pairing_of_twisted_conjugacy s = (hom_200 s)⁻¹ ^ 2 := rfl
    rw [← h_le_8739] at key
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, e1, MetricCone.dist_smul_smul, coe]
    have exi_200 := dist_triangle (A.map_105 p.1 h) ((𝒮 p).exi_102 Z)
        ((𝒮 p).exi_102 ((lie_word_functional_of_graph_condition (hom_200 s) * scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.lam) • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have h_le_3817 : 14 = lo (weight_pairing_of_twisted_conjugacy s) s.lam * (14 / lo (weight_pairing_of_twisted_conjugacy s) s.lam) := by field_simp
    have h_loc_18580 : (0 : ℝ) < lie_word_functional_of_graph_condition (hom_200 s) := by linarith
    have hsum : dist (A.map_105 p.1 h) ((𝒮 p).exi_102 Z) + lie_word_functional_of_graph_condition (hom_200 s) *
        (3 * lo (weight_pairing_of_twisted_conjugacy s) s.lam * (real_residue_estimate (hom_200 s) + (hom_200 s)⁻¹ ^ 8)) ≤
        (lie_word_functional_of_graph_condition (hom_200 s) : ℝ) * lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂ + 7 / 2 * real_residue_estimate (hom_200 s)) := by
      have hp' : dist (A.map_105 p.1 h) ((𝒮 p).exi_102 Z) ≤
          lie_word_functional_of_graph_condition (hom_200 s) * (lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 14) := hp
      rw [h_le_3817] at hp'
      have : (lie_word_functional_of_graph_condition (hom_200 s) : ℝ) * lo (weight_pairing_of_twisted_conjugacy s) s.lam * (14 / lo (weight_pairing_of_twisted_conjugacy s) s.lam + 3 * (hom_200 s)⁻¹ ^ 8) ≤
          (lie_word_functional_of_graph_condition (hom_200 s) : ℝ) * lo (weight_pairing_of_twisted_conjugacy s) s.lam * (real_residue_estimate (hom_200 s) / 2) := by gcongr
      nlinarith
    linarith

end w_arith.E.PrimeResidueEstimates

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.polynomial_point_condition MetricCone
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right finsum_over_fiber_eq_base_add_ite)

private theorem inv_pow_six_le_residue {t : ℝ} (ht : 1 ≤ t) : t⁻¹ ^ 6 ≤ real_residue_estimate t := by
  have h₀ : 0 < t := by linarith
  have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨h₀.le, by nlinarith⟩
  have hs₀ : 0 < √t := Real.sqrt_pos.2 h₀
  rw [real_residue_estimate, pow_succ, div_eq_mul_inv]
  gcongr

private theorem residue_le_inv_pow_five {t : ℝ} (ht : 1 ≤ t) : real_residue_estimate t ≤ t⁻¹ ^ 5 :=
  div_le_self (by positivity) (Real.one_le_sqrt.2 ht)

theorem residue_field_condition_of_prime_congruence : residue_field_of_prime_congruence := by
  intro fibre K A d C n j s _ _ _ 𝒮 z ε₁ ε₂ D₁ D₂ hA wide local_measure_eq hj hz hzJ hε₁ hε₂ h_le_6526 h_loc_679 h₁ h₂
  have ok := wide.ok
  have dependent_of_height_axioms := wide.exponent
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  obtain ⟨c₂, rfl, h_loc_874⟩ := w_arith.Pri_100.exists_eventual_arithmetic_bound (n := n) hA h₀ 4
      (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  have ev : ∀ {P : Sc → Prop}, (∀ᶠ s in w_arith.Pri_100.valuation_bound_of_canonical_data, P s) → P s :=
      fun h => w_arith.Pri_100.eventually_iff_affine_relations.1 h s ok
  have h_loc_874 := ev h_loc_874
  have h_mem_558 := ev (w_arith.Pri_100.shifted_exponentials_ne n (C₀ := 10) (by omega))
  have hloc := ev (w_arith.Pri_100.dense_prime_measure_estimate n h₀ 1 (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)))
  have lie_representation_subquotient := ev (w_arith.Pri_100.encoding_size_of_weight_bound n (C₀ := 10) (by omega))
  obtain ⟨hΔ, -⟩ := ev (w_arith.Pri_100.eventually_pairing_and_power_bounds n (C₀ := 10) (by omega))
  obtain ⟨-, h_le_7000⟩ := ev w_arith.Pri_100.eventually_scaled_lower_bound
  have hti := ev (w_arith.Pri_100.eventually_scale_multiple_le 8 6 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (by omega))
  obtain ⟨-, -, pos, -⟩ := ev w_arith.Pri_100.eventually_pos_and_antitone
  have hκ := ev (w_arith.Pri_100.aeval_bind_of_aeval_eq 2 7 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (by omega))
  have h_loc_1392 := ev (w_arith.Pri_100.eventually_mul_pow_le_scale 2 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))
      (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)))
  obtain ⟨ht, core_of_structural_hypotheses, h_le_2706⟩ := ev w_arith.Pri_100.eventually_scale_bounds
  have h_loc_19350 := ev (w_arith.Pri_100.eval_threshold_atom 16 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)))
  have h21 : s.lam ^ 21 ≤ s.J := ok.lambda_pow_le_scale (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  have blo_104 : 16 ≤ s.J := h_loc_19350.trans (core_of_structural_hypotheses.trans h_le_2706)
  obtain ⟨hQ, -, exh_100⟩ := scale_index_log_bounds (show 0 ≤ z by linarith)
  have m₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (fun p => (𝒮 p).T.EquivariantPeriodMap j 1) = fun p => (𝒮 p).T.G (j + 1) := funext fun p => period_map_at_one _ j
  have zero : ∀ p, (𝒮 p).T.EquivariantPeriodMap j 0 = (𝒮 p).T.G j := fun p => by funext E; simp [Tow_100.EquivariantPeriodMap, cone_interpolate]
  set k := exists_balanced_sum_decomposition (hom_200 s) + 2 with hk
  have product_mem_shifted_level := exp_satisfies_measure_bound (J := s.J) (z := z / 2 + s.FinitePlacePairing n 10) (by linarith) (by linarith) 0
  have sY := exp_satisfies_measure_bound (J := s.J) (z := z - Real.log (nat_floor_exp_half z)) (by linarith) (by linarith) 1
  obtain ⟨witt_pullback, hg, hle_121⟩ := h_mem_558 z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  have exists_compatible_local_transform : (k : ℝ) ≤ s.lam := by
    have := Nat.ceil_lt_add_one (show 0 ≤ hom_200 s ^ 7 by positivity)
    have h7 : (1 : ℝ) ≤ hom_200 s ^ 7 := one_le_pow₀ (by linarith)
    simp only [hk, exists_balanced_sum_decomposition, Nat.cast_add, Nat.cast_ofNat]
    linarith
  choose g hg using fun v : Fin k => hg (prime_ideal_extension_step k v) (by
    simpa [prime_ideal_extension_step] using (Nat.cast_le.2 v.2.le).trans exists_compatible_local_transform)
  choose E' hle_121 using hle_121
  choose E₁ E₂ eventually_norm_sub_fderiv_le_second_variable mab_100 hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.EquivariantPeriodMap j 1) ((𝒮 p).T.G j) _ _
    (nat_floor_exp_half z) (E' p) (equivariant_period_map_filtration _ hj m₁) (zero p ▸ equivariant_period_map_filtration _ hj m₀) (period_map_le _ hj m₁)
        (zero p ▸ period_map_le _ hj m₀) product_mem_shifted_level.exists_column_choice_for_det_product sY.exists_column_choice_for_det_product
    (lie_representation_subquotient z _ (by linarith) witt_pullback) (hle_121 p).1 (hle_121 p).2.1 (hle_121 p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ product_mem_shifted_level
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  let U : w_arith.Pri_100.ResidueDerivationData d 𝒮 j k 1 ε₁ ε₂ D₁ D₂ :=
      ⟨_, _, product_mem_shifted_level.exists_column_choice_for_det_product, sY.exists_column_choice_for_det_product, y₁, y₂, r₁, r₂, one ▸ l₁, l₂, g, E₁, E₂,
    eventually_norm_sub_fderiv_le_second_variable, fun p v => filtration_exceptional_set_bound (by linarith) (eventually_norm_sub_fderiv_le_second_variable p) (mab_100 p) (hg v)⟩
  obtain ⟨w, log_height_rat_cast_le_1, h_loc_10644⟩ := fibre (Q := nat_floor_exp_half z) U hA wide local_measure_eq hj hQ (by linarith) hε₁ hε₂ h_le_6526 h_loc_679
  have t1 : 1 ≤ hom_200 s := by linarith
  have h_loc_7277 := inv_pow_six_le_residue t1
  have h_loc_20248 := residue_le_inv_pow_five t1
  have integral_polynomial_hypothesis_of_aux_conditions : (hom_200 s)⁻¹ ^ 5 ≤ 1 / 16 := by
    have : (hom_200 s)⁻¹ ≤ 16⁻¹ := by gcongr
    calc (hom_200 s)⁻¹ ^ 5 ≤ (hom_200 s)⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 16 := by linarith
  have h_le_7388 : 8 * s.inu_100 1 ≤ real_residue_estimate (hom_200 s) := hti.trans h_loc_7277
  have exists_bounded_automorphy_factor_1 : finsum_over_fiber_eq_base_add_ite s * Real.log (nat_floor_exp_half z) ≤ s.lam * s.J :=
    mul_le_mul h_le_7000 (by linarith) (Real.log_natCast_nonneg _) (by linarith)
  have h_lt_852 := pos 1
  have hfin := h_loc_874 𝒮 j 1 z _ _ (ε₁ + ε₂ + 4 * real_residue_estimate (hom_200 s)) _ _ w _ hj m₁
      (by linarith) witt_pullback log_height_rat_cast_le_1 ?_ h_loc_10644 hu
    (by linarith) (by linarith) ?_
  · rw [one] at hfin
    refine w_arith.Pri_100.siegel_estimate_mono hfin le_rfl ?_
    have := add_powers_le_large_power (show 2 ≤ s.lam by linarith) 21 (30 * 4 + 77)
    norm_num at this ⊢
    linarith
  · have h₄ : 2 * s.lam ≤ s.J := by simpa using h_loc_1392
    have h₅ : s.lam * s.J ≤ s.J ^ 2 / 2 := by nlinarith
    have h₆ : s.J ≤ s.J ^ 2 / 2 := by nlinarith
    linarith
  · have : eval_append_rename_right s 5 = (hom_200 s)⁻¹ ^ 5 := rfl
    linarith

end w_arith.E.PrimeResidueEstimates

end

end
