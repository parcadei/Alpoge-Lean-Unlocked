module
public import P.FractionalLinearDifference_M62941
public import P.HeightInvariantUnderFieldAut_M52888

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 IntegralPolynomialModules

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem card_roots_le_nat_degree [DecidableEq F] {n : ℕ} {P : F[X]} (hP : P ≠ 0)
    {v : Fin n → F} (wed_100 : Function.Injective v) :
    (Finset.univ.filter fun i ↦ P.eval (v i) = 0).card ≤ P.natDegree := by
  rw [← Finset.card_image_of_injective _ wed_100]
  refine card_le_degree_of_subset_roots fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_def.2 hx)
  exact (mem_roots hP).2 (Finset.mem_filter.1 hi).2

omit [NumberField F] in
private theorem exists_three_nonzero_evaluations {P : F[X]} (hP : P ≠ 0)
    (exists_weighted_homogeneous_monic_relation : P.natDegree ≤ 10) {v : Fin 20 → F} (wed_100 : Function.Injective v) :
    ∃ e : Fin 3 ↪ Fin 20, ∀ k, P.eval (v (e k)) ≠ 0 := by
  classical
  have house_zero_2 := card_roots_le_nat_degree hP wed_100
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 20))) fun i ↦ P.eval (v i) = 0
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have h_le_2863 : 3 ≤ (Finset.univ.filter fun i ↦ ¬P.eval (v i) = 0).card := by omega
  obtain ⟨t, polynomial_criterion_of_level_bounds, hcard⟩ := Finset.exists_subset_card_eq h_le_2863
  refine ⟨(t.orderEmbOfFin hcard).toEmbedding, fun k ↦ ?_⟩
  exact (Finset.mem_filter.1 (polynomial_criterion_of_level_bounds (t.orderEmbOfFin_mem hcard k))).2

private theorem root_height_le_1 (scaled_root_bound : dedekind_uniformity) {P : F[X]} (hP : P ≠ 0)
    (exists_weighted_homogeneous_monic_relation : P.natDegree ≤ 10) {b : ℕ} (hb : polynomial_growth_in_rational_combinations b P) {w : F} (hw : P.eval w = 0) :
    ht w ≤ (2 * (10 + 1) * b + 1 : ℕ) := by
  have h := scaled_root_bound F F P 10 b w hP exists_weighted_homogeneous_monic_relation hb.2 (by rw [coe_aeval_eq_eval]; exact hw)
  exact_mod_cast h

omit [NumberField F] in
private theorem polynomial_pair_eval_coeffs {A B : F[X]} (hA : A.natDegree ≤ 1)
    (hB : B.natDegree ≤ 1) (z w : F) :
    polynomial_pair_eval_1 A B z w = fractional_linear_difference (A.coeff 1) (A.coeff 0) (B.coeff 1) (B.coeff 0) z w := by
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hA, eq_X_add_C_of_natDegree_le_one hB]
  simp only [polynomial_pair_eval_1, fractional_linear_difference, eval_add, eval_mul, eval_C, eval_X]
  ring

private theorem iterate_bounds_of_prime_power_window {G : ℕ → ℕ} (h : Num_100 G) (g : ℕ) :
    G^[2] g ≤ G^[5] g ∧ G^[4] g ≤ G^[5] g ∧ 2 * (10 + 1) * G^[3] g + 1 ≤ G^[5] g := by
  have h₃ : 1000 ≤ G^[3] g := h.up (h.thousand_le_majorant g) (by norm_num)
  have h₄ : 2 * (10 + 1) * G^[3] g ≤ G^[4] g := h.mat_101 (by omega) le_rfl
  have h₁ : 1 ≤ G^[4] g := h.up (show 1 ≤ G^[3] g by omega) (by norm_num)
  exact ⟨h.iterate_le_size_add_mul (by norm_num) le_rfl, h.iterate_le_size_add_mul (by norm_num) le_rfl, h.lev_100 h₄ h₁⟩

theorem number_field_polynomial_condition_200 : field_prime_condition := by
  classical
  intro G G' hG scaled_root_bound hint h_loc_11649 hquot height_ratio_le h_loc_11972 g F _ _ τ T p hF hT hp hpT hpg
  have h_le_7478 : g ≤ G g := (hG.1.weight_lt_of_boundary_bound g).le
  have h_le_5658 : G g ≤ G (G g) := (hG.1.weight_lt_of_boundary_bound _).le
  obtain ⟨hN₂, h_arg_8395, log_size_le⟩ := iterate_bounds_of_prime_power_window hG.1 g
  have h_loc_13876 : ∀ i, ht (τ (p i)) ≤ g := fun i ↦ by rw [height_invariant_under_field_aut F τ]; exact hpg i
  have h_inj_106 : Function.Injective fun i ↦ τ (p i) := τ.injective.comp hp
  obtain ⟨A, B, hAB, valuation_test_element, h_le_2249, h_loc_23078, h_loc_7283, hL⟩ := hint g F p (fun i ↦ τ (p i)) hpg h_loc_13876
  have hA : A ≠ 0 := by
    rintro rfl
    have hB := hAB.resolve_left (not_not.2 rfl)
    have h := card_roots_le_nat_degree hB h_inj_106
    rw [Finset.filter_true_of_mem fun i _ ↦ by simpa [polynomial_pair_eval_1] using hL i,
      Finset.card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨A', B', hAD, hBD, hunit⟩ := extract_gcd A B
  have h_loc_21879 : (gcd A B).Monic := by
    rw [← normalize_gcd]
    exact monic_normalize fun h ↦ hA ((gcd_eq_zero_iff A B).1 h).1
  have hcop : IsCoprime A' B' := (gcd_isUnit_iff_isRelPrime.1 hunit).isCoprime
  generalize gcd A B = D at hAD hBD h_loc_21879
  subst hAD hBD
  obtain ⟨hD0, h_ne_zero_385⟩ := mul_ne_zero_iff.1 hA
  have h_loc_10572 : D.natDegree + A'.natDegree ≤ 10 := by rw [← natDegree_mul hD0 h_ne_zero_385]; exact valuation_test_element
  have h_loc_20842 : polynomial_growth_in_rational_combinations (G^[2] g) D := height_ratio_le (G g) F _ D hA h_loc_23078 h_loc_21879 (dvd_mul_right D A')
  have h_loc_1505 : polynomial_growth_in_rational_combinations (G^[3] g) A' := h_loc_11972 (G^[2] g) F D A' hD0 h_loc_20842 (h_loc_23078.mono h_le_5658)
  have h_loc_19132 : polynomial_growth_in_rational_combinations (G^[3] g) B' := h_loc_11972 (G^[2] g) F D B' hD0 h_loc_20842 (h_loc_7283.mono h_le_5658)
  have hfac : ∀ z w, polynomial_pair_eval_1 (D * A') (D * B') z w = D.eval w * polynomial_pair_eval_1 A' B' z w := by
    intro z w
    simp only [polynomial_pair_eval_1, eval_mul]
    ring
  have hcast : ((G^[5] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hG.le le_rfl (by norm_num)
  have hoff : ∀ z ∈ T, polynomial_pair_eval_1 (D * A') (D * B') z (τ z) ≠ 0 → ht z ≤ G^[5] g := by
    intro z hz h_loc_23182
    refine (h_loc_11649 (G g) F τ T p _ _ (hF.mono h_le_7478) hT hp hpT
      (fun i ↦ (hpg i).trans (by exact_mod_cast h_le_7478)) valuation_test_element h_le_2249 h_loc_23078 h_loc_7283 hL z hz h_loc_23182).trans ?_
    exact_mod_cast hN₂
  have h_loc_24747 : ∀ {P : F[X]} (z : F), P ≠ 0 → P.natDegree ≤ 10 → polynomial_growth_in_rational_combinations (G^[3] g) P →
      P.eval (τ z) = 0 → ht z ≤ G^[5] g := by
    intro P z hP exists_weighted_homogeneous_monic_relation hPb hz
    rw [← height_invariant_under_field_aut F τ z]
    exact (root_height_le_1 scaled_root_bound hP exists_weighted_homogeneous_monic_relation hPb hz).trans (by exact_mod_cast log_size_le)
  have h_loc_16740 : polynomial_growth_in_rational_combinations (G^[3] g) D := h_loc_20842.mono (hG.1.weight_lt_of_boundary_bound _).le
  by_cases exists_weighted_homogeneous_monic_relation : A'.natDegree ≤ 1 ∧ B'.natDegree ≤ 1
  · right
    refine ⟨A'.coeff 1, A'.coeff 0, B'.coeff 1, B'.coeff 0, ?_, ?_, fun z hz hc ↦ ?_⟩
    · by_contra h
      simp only [ne_eq, not_or, not_not] at h
      apply h_ne_zero_385
      rw [eq_X_add_C_of_natDegree_le_one exists_weighted_homogeneous_monic_relation.1, h.1, h.2.1]
      simp
    · obtain ⟨e, he⟩ := exists_three_nonzero_evaluations hD0 (by omega) h_inj_106
      refine ⟨e, fun k ↦ ?_⟩
      have h := hL (e k)
      rw [hfac, polynomial_pair_eval_coeffs exists_weighted_homogeneous_monic_relation.1 exists_weighted_homogeneous_monic_relation.2] at h
      exact (mul_eq_zero.1 h).resolve_left (he k)
    · refine le_trans ?_ hcast
      by_cases h_loc_23182 : polynomial_pair_eval_1 (D * A') (D * B') z (τ z) = 0
      · rw [hfac, polynomial_pair_eval_coeffs exists_weighted_homogeneous_monic_relation.1 exists_weighted_homogeneous_monic_relation.2] at h_loc_23182
        exact h_loc_24747 z hD0 (by omega) h_loc_16740 ((mul_eq_zero.1 h_loc_23182).resolve_right hc)
      · exact hoff z hz h_loc_23182
  · left
    intro z hz
    refine le_trans ?_ hcast
    by_cases h_loc_23182 : polynomial_pair_eval_1 (D * A') (D * B') z (τ z) = 0
    swap
    · exact hoff z hz h_loc_23182
    rw [hfac] at h_loc_23182
    by_cases hDz : D.eval (τ z) = 0
    · exact h_loc_24747 z hD0 (by omega) h_loc_16740 hDz
    by_cases h_loc_7099 : A'.eval (τ z) = 0
    · exact h_loc_24747 z h_ne_zero_385 (by omega) h_loc_1505 h_loc_7099
    have hL' := (mul_eq_zero.1 h_loc_23182).resolve_left hDz
    have hq := hquot (G^[3] g) F A' B' h_loc_1505 h_loc_19132 hcop (τ z) h_loc_7099
    have h_loc_22856 : B'.eval (τ z) / A'.eval (τ z) = -z := by
      rw [div_eq_iff h_loc_7099]
      simp only [polynomial_pair_eval_1] at hL'
      linear_combination hL'
    rw [h_loc_22856, height_neg, height_invariant_under_field_aut F τ] at hq
    have h2 : 2 ≤ max A'.natDegree B'.natDegree :=
      (not_and_or.1 exists_weighted_homogeneous_monic_relation).elim (fun h ↦ le_max_of_le_left (by omega))
        fun h ↦ le_max_of_le_right (by omega)
    have h2' : (2 : ℝ) * ht z ≤ (max A'.natDegree B'.natDegree : ℕ) * ht z :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (ht_nonneg_of_number_field z)
    have h4 : ((G (G^[3] g) : ℕ) : ℝ) ≤ G^[5] g := by exact_mod_cast h_arg_8395
    linarith

end Corollaries_1.NumberFieldPolynomials_4
