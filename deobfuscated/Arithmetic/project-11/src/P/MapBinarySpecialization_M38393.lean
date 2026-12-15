import P.GeometricSumBound_M27105
import P.IntegerWeightMulLe_M93981

noncomputable section

namespace ExplicitBounds_1.Curves_1

open NumberField Polynomial Module Ari_102 w_arith w_arith.D Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

def ternary_function_degree_bound (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (1 + 4 * (N * (a * (N - 1))) + 2 * (cr a N d * (N + 1)))

section

variable {F : Type} [Field F] [NumberField F]

private theorem binary_support_card_bound {R : Type} [CommSemiring R]
    {P : MvPolynomial (Fin 2) R} {D : ℕ} (hP : P.IsHomogeneous D) : P.support.card ≤ D + 1 := by
  have exists_weighted_homogeneous_monic_relation : ∀ m ∈ P.support, m 0 + m 1 = D := fun m hm => by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hP (MvPolynomial.mem_support_iff.1 hm)
  calc P.support.card ≤ (Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m 0) (fun m hm => ?_) fun m hm m' hm' h => ?_
        · simp only [Finset.coe_range, Set.mem_Iio]
          have := exists_weighted_homogeneous_monic_relation m hm
          omega
        · have h1 := exists_weighted_homogeneous_monic_relation m hm
          have h2 := exists_weighted_homogeneous_monic_relation m' hm'
          simp only at h
          ext i
          fin_cases i <;> simp <;> omega
    _ = D + 1 := Finset.card_range _

private theorem witt_constant_coeff_ne_zero {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)) (u : 𝓞 F) (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) :
    witt_constant_coeff (σ u) ≠ 0 := by
  intro h0
  obtain ⟨v, wed_100⟩ := dvd_cast_norm u
  have h1 := congrArg (witt_constant_coeff.comp σ) wed_100
  simp only [RingHom.comp_apply, map_intCast, map_mul, h0, zero_mul] at h1
  exact hp ((CharP.intCast_eq_zero_iff (padic_matrix_set_transform p) p _).1 h1)

private theorem weighted_monic_map_1 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedHomogeneousMonic a N G) (φ : R →+* S) :
    WeightedHomogeneousMonic a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  natDegree_eq := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  coeff_is_homogeneous i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.coeff_is_homogeneous i hi).map φ

private theorem map_binary_specialization {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (q : Fin 2) :
    auxiliary_polynomial_pair (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (auxiliary_polynomial_pair G m0
        q) := by
  fin_cases q
  · simp only [auxiliary_polynomial_pair, expand_to_five_variables, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    exact RingHom.ext fun u => (MvPolynomial.map_rename φ _ u).symm
  · simp [auxiliary_polynomial_pair]

private theorem house_pair_bound {P : MvPolynomial (Fin 2) (𝓞 F)} {D : ℕ} {B L : ℝ}
    (hP : P.IsHomogeneous D) (hB : ∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ B)
    (g : Fin 2 → 𝓞 F) (hg : ∀ i, Real.log (max 1 (house ((g i : 𝓞 F) : F))) ≤ L) :
    Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F))) ≤
      Real.log (D + 1) + B + D * L := by
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB 0)
  have h_lt_325 : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans (hg 0)
  have h_loc_5629 : ∀ m ∈ P.support, house (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) ≤
      Real.exp B * Real.exp L ^ D := by
    intro m hm
    have exists_weighted_homogeneous_monic_relation : m 0 + m 1 = D := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
        hP (MvPolynomial.mem_support_iff.1 hm)
    have h_mem_2490 : ∀ i, house ((g i : 𝓞 F) : F) ≤ Real.exp L := fun i => le_exp_of_log_max_le (hg i)
    have hcoe : (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) =
        ((P.coeff m : 𝓞 F) : F) * (((g 0 : 𝓞 F) : F) ^ m 0 * ((g 1 : 𝓞 F) : F) ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [hcoe, ← exists_weighted_homogeneous_monic_relation, pow_add]
    refine (house_mul_le _ _).trans (mul_le_mul (le_exp_of_log_max_le (hB m))
      ((house_mul_le _ _).trans ?_) (house_nonneg _) (Real.exp_pos _).le)
    rw [house_pow, house_pow]
    exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (h_mem_2490 0) _)
      (pow_le_pow_left₀ (house_nonneg _) (h_mem_2490 1) _) (pow_nonneg (house_nonneg _) _) (by positivity)
  have hsum : house ((MvPolynomial.eval g P : 𝓞 F) : F) ≤
      (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    rw [MvPolynomial.eval_eq']
    refine (house_sum_le_card_mul _ _ h_loc_5629).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast binary_support_card_bound hP)
      (by positivity)
  have hpos : (1 : ℝ) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp hB0) (one_le_pow₀ (Real.one_le_exp h_lt_325)))
  calc Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F)))
      ≤ Real.log ((D + 1) * (Real.exp B * Real.exp L ^ D)) :=
        Real.log_le_log (by positivity) (max_le hpos hsum)
    _ = Real.log (D + 1) + B + D * L := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_exp]
      ring

end

theorem weighted_monic_height_estimate_1 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ
      → 0 ≤ L → E₃ ≠ 0 →
      WeightedHomogeneousMonic a N rational_matrix_algebra_extension_condition → (∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) :
          F))) ≤ Λ) →
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
        L →
      m0 ≠ 0 → z 0 ≠ 0 →
      MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 →
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative
        (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 →
      (∀ q, MvPolynomial.eval z (auxiliary_polynomial_pair rational_matrix_algebra_extension_condition m0 q) = 0) →
      ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ w_arith.derivation_finset_prod E ≤ w_arith.derivation_finset_prod E₃ + (ternary_function_degree_bound auxiliary_degree_bound_2) a N d * (1
          + Λ) + 2 *
        d * (a * N ^ 2 + 1) * L ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)), ¬ (p : ℤ) ∣ E →
          WeightedHomogeneousMonic a N (rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)) ∧
          MvPolynomial.eval ![0, 1] (exists_residue_specialization (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (derivative (witt_polynomial_map σ rational_matrix_algebra_extension_condition))) ≠ 0 ∧
          MvPolynomial.eval ![witt_constant_coeff (σ (z 0)), witt_constant_coeff (σ (z 2))] (exists_residue_specialization (witt_polynomial_map σ rational_matrix_algebra_extension_condition)
              (derivative
            (witt_polynomial_map σ rational_matrix_algebra_extension_condition))) ≠ 0 ∧
          witt_constant_coeff (σ (z 0)) ≠ 0 ∧ witt_constant_coeff (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (auxiliary_polynomial_pair (rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)) (σ m0) q) = 0
            := by
  intro a N d F _ _ hd rational_matrix_algebra_extension_condition m0 z E₃ Λ L hΛ hL specialize_rename_eq_aeval hne_107 combine_polynomial_atlases commute_adjoin_of_commute_pow h_loc_8439 hz2 hm0 hx0 hei_103 hxz hrel
  set D := N * (a * (N - 1)) with hD
  set R := bivariate_eliminant rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition)
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have h_loc_6505 : exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (map_binary_transform _ _ _ rational_matrix_algebra_extension_condition _ hne_107.monic).symm
  have hRh : R.IsHomogeneous D := .of_map hinj
    (h_loc_6505 ▸ resultant_derivative_homogeneous (singular_etale_chart_of_integral_map hne_107))
  have hH : ∀ i m, Real.log (max 1 (house ((((derivative rational_matrix_algebra_extension_condition).coeff i).coeff m : 𝓞 F) : F))) ≤
      Λ + N := by
    intro i m
    rw [coeff_derivative_cast, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have nonnegative_scale_3 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      rw [show ((((i : 𝓞 F) + 1) * (rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff m : 𝓞 F) : F) =
        (((i : 𝓞 F) + 1 : 𝓞 F) : F) * (((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff m : 𝓞 F) : F) by norm_cast]
      linarith [log_house_mul_le (((i : 𝓞            F) + 1 : 𝓞 F) : F)
        (((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff m : 𝓞 F) : F),
        log_house_nat_succ_le                             (F := F) i, combine_polynomial_atlases (i + 1) m]
    · have h0 : rational_matrix_algebra_extension_condition.coeff (i + 1) = 0 := coeff_eq_zero_of_natDegree_lt
        (by rw [hne_107.natDegree_eq]; omega)
      rw [h0, (by simp : (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff m = 0), mul_zero,
        log_max_one_house_zero]
      positivity
  have h_le_2062 : ∀ i, ((derivative rational_matrix_algebra_extension_condition).coeff i).totalDegree ≤ a * N := by
    intro i
    by_cases h0 : (derivative rational_matrix_algebra_extension_condition).coeff i = 0
    · simp [h0]
    · rw [(derivative_coeff_homogeneous hne_107 i).totalDegree h0]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤
      auxiliary_degree_bound_2 a N d * (1 + (Λ + N)) :=
    number_field_monic_polynomial_bound a N d F hd rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition) (Λ + N) (by positivity) hne_107
      ((natDegree_derivative_le _).trans (by rw [hne_107.natDegree_eq]; omega)) h_le_2062
      (fun i m => (combine_polynomial_atlases i m).trans (by linarith)) hH
  set r1 := MvPolynomial.eval ![0, 1] R
  set r2 := MvPolynomial.eval ![z 0, z 2] R
  have h_ne_126 : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (algebraMap (𝓞 F) F ∘ g)
      (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) =
      algebraMap (𝓞 F) F (MvPolynomial.eval g R) := fun g => by rw [h_loc_6505, MvPolynomial.map_eval]
  have h_ne_zero_652 : r1 ≠ 0 := fun h => hei_103 <| by
    rw [show ![(0 : F), 1] = algebraMap (𝓞 F) F ∘ ![0, 1] by ext i; fin_cases i <;> simp, h_ne_126]
    exact (map_eq_zero_iff _ hinj).2 h
  have h_ne_zero_951 : r2 ≠ 0 := fun h => hxz <| by
    rw [show ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] = algebraMap (𝓞 F) F ∘ ![z 0, z 2] by
      ext i; fin_cases i <;> rfl, h_ne_126]
    exact (map_eq_zero_iff _ hinj).2 h
  set E := E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
    (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))) with hE
  refine ⟨E, ?_, dvd_mul_right _ _, ?_, ?_⟩
  · simp only [hE, mul_ne_zero_iff, Algebra.norm_ne_zero_iff]
    exact ⟨specialize_rename_eq_aeval, hx0, hm0, h_ne_zero_652, h_ne_zero_951⟩
  ·
    have hnorm : ∀ u : 𝓞 F, w_arith.derivation_finset_prod (Algebra.norm ℤ u) ≤ d * Real.log (max 1 (house (u : F))) :=
      fun u => hd ▸ norm_height_le u
    have map_ring_bifiltration_exp_mul_exp := house_pair_bound hRh hB ![0, 1] (L := 0) fun i => by
      fin_cases i <;> simp [house_zero, house_one]
    have lie_bracket_matrix_intertwine := house_pair_bound hRh hB ![z 0, z 2] fun i => by fin_cases i <;> assumption
    have h_le_6487 : Real.log ((D : ℝ) + 1) ≤ D := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (D : ℝ) + 1 by positivity)]
    have h_le_3096 : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        calc D ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hc0 : (0 : ℝ) ≤ auxiliary_degree_bound_2 a N d := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hsplit : w_arith.derivation_finset_prod E ≤ w_arith.derivation_finset_prod E₃ + (w_arith.derivation_finset_prod (Algebra.norm ℤ (z 0)) + (w_arith.derivation_finset_prod (Algebra.norm
        ℤ m0) +
        (w_arith.derivation_finset_prod (Algebra.norm ℤ r1) + w_arith.derivation_finset_prod (Algebra.norm ℤ r2)))) := by
      linarith [integer_weight_mul_le_2 E₃ (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
        (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))), integer_weight_mul_le_2 (Algebra.norm ℤ (z 0))
        (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)),
        integer_weight_mul_le_2 (Algebra.norm ℤ m0) (Algebra.norm ℤ r1 * Algebra.norm ℤ r2),
        integer_weight_mul_le_2 (Algebra.norm ℤ r1) (Algebra.norm ℤ r2)]
    have h_loc_9592 : ((ternary_function_degree_bound auxiliary_degree_bound_2 a N d : ℕ) : ℝ) =
        d * (1 + 4 * D + 2 * (auxiliary_degree_bound_2 a N d * (N + 1))) := by
      simp only [ternary_function_degree_bound, hD]
      push_cast
      ring
    rw [h_loc_9592]
    have g1 := mul_le_mul_of_nonneg_left h_loc_8439 has_matrix_derivative_at_ratio
    have g2 := mul_le_mul_of_nonneg_left commute_adjoin_of_commute_pow has_matrix_derivative_at_ratio
    have lift_compatibility_of_intertwining := mul_le_mul_of_nonneg_left map_ring_bifiltration_exp_mul_exp has_matrix_derivative_at_ratio
    have level_subgroup_of_matrix_and_polynomial := mul_le_mul_of_nonneg_left lie_bracket_matrix_intertwine has_matrix_derivative_at_ratio
    have s1 : (d : ℝ) * (D * L) ≤ d * (a * N ^ 2 * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_3096 hL) has_matrix_derivative_at_ratio
    have s2 : (d : ℝ) * (auxiliary_degree_bound_2 a N d * (1 + (Λ + N))) ≤
        d * (auxiliary_degree_bound_2 a N d * ((N + 1) * (1 + Λ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) has_matrix_derivative_at_ratio
      nlinarith
    have t1 : 0 ≤ (d : ℝ) * D * Λ := by positivity
    have t2 : (d : ℝ) * Real.log (D + 1) ≤ d * D := mul_le_mul_of_nonneg_left h_le_6487 has_matrix_derivative_at_ratio
    have matrix_submodule_bound_combined : 0 ≤ (d : ℝ) * L := by positivity
    have integral_base_of_positive_level : 0 ≤ (d : ℝ) * (a * N ^ 2 * L) := by positivity
    have valuation_of_lie_reduction_1 : 0 ≤ (d : ℝ) * D := by positivity
    linarith [hnorm (z 0), hnorm m0, hnorm r1, hnorm r2]
  · intro p _ σ h_loc_19534
    have hnd : ∀ u : 𝓞 F, Algebra.norm ℤ u ∣ E → witt_constant_coeff (σ u) ≠ 0 :=
      fun u hu => witt_constant_coeff_ne_zero σ u fun h => h_loc_19534 (h.trans hu)
    have h_loc_10644 : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (witt_constant_coeff.comp σ ∘ g)
        (exists_residue_specialization (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (derivative (witt_polynomial_map σ rational_matrix_algebra_extension_condition))) =
        witt_constant_coeff.comp σ (MvPolynomial.eval g R) := by
      intro g
      rw [witt_polynomial_map_eq_map, Polynomial.derivative_map]
      change MvPolynomial.eval _ (bivariate_eliminant _ _) = _
      rw [← map_binary_transform _ _ _ rational_matrix_algebra_extension_condition _ hne_107.monic, MvPolynomial.map_eval]
    have h_mem_1509 : Algebra.norm ℤ r1 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) _
    have h_mem_880 : Algebra.norm ℤ r2 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _) _
    refine ⟨weighted_monic_map_1 hne_107 σ, ?_, ?_, hnd _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _),
      hnd _ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _), fun q => ?_⟩
    · rw [show ![(0 : padic_matrix_set_transform p), 1] = witt_constant_coeff.comp σ ∘ ![0, 1]
        by ext i; fin_cases i <;> simp, h_loc_10644]
      exact hnd r1 h_mem_1509
    · rw [show ![witt_constant_coeff (σ (z 0)), witt_constant_coeff (σ (z 2))] = witt_constant_coeff.comp σ ∘ ![z 0, z
        2] by
        ext i; fin_cases i <;> rfl, h_loc_10644]
      exact hnd r2 h_mem_880
    · have h := MvPolynomial.map_eval σ z (auxiliary_polynomial_pair rational_matrix_algebra_extension_condition m0 q)
      rw [hrel q, map_zero] at h
      rw [map_binary_specialization]
      exact h.symm

end ExplicitBounds_1.Curves_1
