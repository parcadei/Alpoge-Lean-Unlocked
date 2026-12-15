import P.PolynomialBoundTransform_M43338
import P.FgAdjoinAndIsTranscendenceBasis_M04365
import P.FgAdjoinAndIsTranscendenceBasis_M11848

noncomputable section
namespace w_arith.D
open NumberField Polynomial Ari_102
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

def ternary_function_degree_bound (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (1 + 4 * (N * (a * (N - 1))) + 2 * (cr a N d * (N + 1)))

section Lemmas

variable {F : Type} [Field F] [NumberField F]

private theorem binary_support_card_bound {R : Type} [CommSemiring R] {P : MvPolynomial (Fin 2) R} {D : ℕ}
    (hP : P.IsHomogeneous D) : P.support.card ≤ D + 1 := by
  have exists_weighted_homogeneous_monic_relation : ∀ m ∈ P.support, m 0 + m 1 = D := by
    intro m hm
    have h := hP (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa [Fin.sum_univ_two] using h
  calc P.support.card ≤ (Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m 0) ?_ ?_
        · intro m hm
          have := exists_weighted_homogeneous_monic_relation m hm
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro m hm m' hm' h
          have h1 := exists_weighted_homogeneous_monic_relation m hm
          have h2 := exists_weighted_homogeneous_monic_relation m' hm'
          simp only at h
          ext i
          fin_cases i <;> simp <;> omega
    _ = D + 1 := Finset.card_range _

private theorem witt_constant_coeff_ne_zero {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)) (u : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) : witt_constant_coeff_1 (σ u) ≠ 0 := by
  intro h0
  apply hp
  obtain ⟨v, wed_100⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {u}))
  have h1 : (((Ideal.absNorm (Ideal.span {u}) : ℕ)) : padic_matrix_set_transform p) = 0 := by
    have := congrArg (witt_constant_coeff_1.comp σ) wed_100
    rw [map_mul, map_natCast] at this
    rw [← this]
    simp [h0]
  rw [Ideal.absNorm_span_singleton, CharP.cast_eq_zero_iff (padic_matrix_set_transform p) p] at h1
  exact Int.natCast_dvd.2 h1

private theorem map_eval_2 {R S σ : Type} [CommRing R] [CommRing S] (φ : R →+* S) (g : σ → R)
    (P : MvPolynomial σ R) : φ (MvPolynomial.eval g P) = MvPolynomial.eval (φ ∘ g) (MvPolynomial.map φ P) := by
  rw [MvPolynomial.eval_map]
  show φ (MvPolynomial.eval₂ (RingHom.id R) g P) = _
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]

private theorem map_eval_pair {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (P : MvPolynomial (Fin 2) R)
    (x z : R) : φ (MvPolynomial.eval ![x, z] P) = MvPolynomial.eval ![φ x, φ z] (MvPolynomial.map φ P) := by
  have h : (φ ∘ ![x, z]) = ![φ x, φ z] := by
    funext i
    fin_cases i <;> rfl
  rw [map_eval_2, h]

private theorem coeff_derivative_cast {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (i : ℕ) :
    (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm]
  congr 1
  rw [map_add (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R), map_natCast, map_one]

private theorem weighted_monic_map_1 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedMonicPolynomial a N G) (φ : R →+* S) :
    WeightedMonicPolynomial a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.hom i hi).map φ

private theorem map_binary_specialization {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : (MvPolynomial (Fin 2) R)[X])
    (m0 : R) (q : Fin 2) : lie_representation_of_adjoint_generation (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (lie_representation_of_adjoint_generation G m0 q) := by
  fin_cases q
  · simp only [lie_representation_of_adjoint_generation, reindex_block_relation, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    exact RingHom.ext fun u => (MvPolynomial.map_rename φ _ u).symm
  · simp [lie_representation_of_adjoint_generation]

private theorem is_homogeneous_coeff_derivative {K : Type} [Field K] {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G)
    (i : ℕ) : ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative_cast]
  by_cases hi : i + 1 ≤ N
  · have he : a * (N - 1) - a * i = 0 + a * (N - (i + 1)) := by
      rw [← mul_tsub, zero_add]
      congr 1
      omega
    rw [he]
    exact (MvPolynomial.isHomogeneous_C _ _).mul (hG.hom (i + 1) hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem derivative_coeff_zero_of_weight_lt {K : Type} [Field K] {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G)
    (i : ℕ) (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have h := Nat.lt_of_mul_lt_mul_left hi
  rw [coeff_derivative_cast, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]

private theorem resultant_derivative_homogeneous_1 (hr : bivariate_resultant_map) {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : WeightedMonicPolynomial a N G) : (bivariate_resultant_1 G (derivative G)).IsHomogeneous (N * (a * (N - 1))) := by
  have hF : CommonFormallyEtaleHypersurfaceChart a N (map_integral_polynomial G) := by
    have h := weighted_monic_map_1 hG (algebraMap (𝓞 F) F)
    exact ⟨h.monic, h.deg, h.hom⟩
  have hres := residue_specialization_homogeneous hF (is_homogeneous_coeff_derivative hF) (derivative_coeff_zero_of_weight_lt hF)
  have is_unit_of_matrix_base_change : exists_residue_specialization (map_integral_polynomial G) (derivative (map_integral_polynomial G)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) (bivariate_resultant_1 G (derivative G)) := by
    rw [hr _ _ _ G _ hG.monic, Polynomial.derivative_map]
    rfl
  rw [is_unit_of_matrix_base_change] at hres
  intro m hm
  apply hres
  rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)]

private theorem house_pair_bound {P : MvPolynomial (Fin 2) (𝓞 F)} {D : ℕ} {B L : ℝ} (hP : P.IsHomogeneous D)
    (hB : ∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ B) (g : Fin 2 → 𝓞 F)
    (hg : ∀ i, Real.log (max 1 (house ((g i : 𝓞 F) : F))) ≤ L) :
    Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F))) ≤ Real.log (D + 1) + B + D * L := by
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ {y : 𝓞 F} {c : ℝ}, Real.log (max 1 (house (y : F))) ≤ c → house (y : F) ≤ Real.exp c := fun h =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)
  have h_loc_5629 : ∀ m ∈ P.support, house (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) ≤
      Real.exp B * Real.exp L ^ D := by
    intro m hm
    have exists_weighted_homogeneous_monic_relation : m 0 + m 1 = D := by
      have h := hP (MvPolynomial.mem_support_iff.1 hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
      simpa [Fin.sum_univ_two] using h
    have h_lt_325 : ∀ i, house ((g i : 𝓞 F) : F) ≤ Real.exp L := fun i => parabolic_lie_automorphism_exp_of_nilpotent_ad (hg i)
    have hcoe : (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) =
        ((P.coeff m : 𝓞 F) : F) * (((g 0 : 𝓞 F) : F) ^ m 0 * ((g 1 : 𝓞 F) : F) ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [hcoe, ← exists_weighted_homogeneous_monic_relation, pow_add]
    refine (house_mul_le _ _).trans (mul_le_mul (parabolic_lie_automorphism_exp_of_nilpotent_ad (hB m)) ((house_mul_le _ _).trans ?_) (house_nonneg _)
      (Real.exp_pos _).le)
    rw [house_pow, house_pow]
    exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (h_lt_325 0) _) (pow_le_pow_left₀ (house_nonneg _) (h_lt_325 1) _)
      (pow_nonneg (house_nonneg _) _) (pow_nonneg (Real.exp_pos _).le _)
  have hsum : house ((MvPolynomial.eval g P : 𝓞 F) : F) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    have hc : ((MvPolynomial.eval g P : 𝓞 F) : F) =
        ∑ m ∈ P.support, (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) := by
      rw [MvPolynomial.eval_eq']
      push_cast
      rfl
    rw [hc]
    unfold house
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum h_loc_5629).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast binary_support_card_bound hP) (by positivity)
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB 0)
  have h_lt_325 : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans (hg 0)
  have hpos : (1 : ℝ) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    have h1 : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    exact one_le_mul_of_one_le_of_one_le h1
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB0) (one_le_pow₀ (Real.one_le_exp h_lt_325)))
  calc Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F)))
      ≤ Real.log ((D + 1) * (Real.exp B * Real.exp L ^ D)) := Real.log_le_log (by positivity) (max_le hpos hsum)
    _ = Real.log (D + 1) + B + D * L := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_pow, Real.log_exp]
      ring

end Lemmas

theorem recursive_degree_bound_suffices {cr : ℕ → ℕ → ℕ → ℕ} (hr : bivariate_resultant_map) (hs : ternary_growth_condition cr) : auxiliary_lie_span_condition (ternary_function_degree_bound cr) := by
  intro a N d F _ _ hd rational_matrix_algebra_extension_condition m0 z E₃ Λ L hΛ hL specialize_rename_eq_aeval hne_107 combine_polynomial_atlases commute_adjoin_of_commute_pow h_loc_8439 hz2 hm0 hx0 hei_103 hxz hrel
  set D := N * (a * (N - 1)) with hD
  set R := bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition) with hR
  have hRh : R.IsHomogeneous D := resultant_derivative_homogeneous_1 hr hne_107
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hH : ∀ i m, Real.log (max 1 (house ((((derivative rational_matrix_algebra_extension_condition).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
    intro i m
    rw [coeff_derivative_cast, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have hc : ((((i : 𝓞 F) + 1) * (rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff m : 𝓞 F) : F) =
          (((i + 1 : ℕ) : ℤ) : F) * (((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff m : 𝓞 F) : F) := by
        push_cast
        rfl
      have hk : house ((((i + 1 : ℕ) : ℤ) : F)) = (i : ℝ) + 1 := by
        rw [house_intCast]
        push_cast
        exact abs_of_nonneg (by positivity)
      have h1 := house_mul_le ((((i + 1 : ℕ) : ℤ) : F)) (((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff m : 𝓞 F) : F)
      rw [hk] at h1
      have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      have hmax : max 1 (house ((((i + 1 : ℕ) : ℤ) : F) * (((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff m : 𝓞 F) : F))) ≤
          ((i : ℝ) + 1) * max 1 (house (((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff m : 𝓞 F) : F)) :=
        max_le (one_le_mul_of_one_le_of_one_le hi1 (le_max_left _ _))
          (h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
      have exh_100 : Real.log ((i : ℝ) + 1) ≤ N := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (i : ℝ) + 1 by positivity)
        have nonnegative_scale_3 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        linarith
      rw [hc]
      calc Real.log (max 1 (house ((((i + 1 : ℕ) : ℤ) : F) * (((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff m : 𝓞 F) : F))))
          ≤ Real.log (((i : ℝ) + 1) * max 1 (house (((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff m : 𝓞 F) : F))) :=
            Real.log_le_log (by positivity) hmax
        _ = Real.log ((i : ℝ) + 1) + Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff m : 𝓞 F) : F))) :=
            Real.log_mul (by positivity) (by positivity)
        _ ≤ Λ + N := by linarith [combine_polynomial_atlases (i + 1) m]
    · have hz : (rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff m = 0 := by
        rw [coeff_eq_zero_of_natDegree_lt (by rw [hne_107.deg]; omega)]
        simp
      rw [hz, mul_zero]
      have h0 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) ≤ 0 := by
        have := translated_modular_norm.height_eq_embedding_sum_sub_log_norm (F := F) (c := 0) (by norm_num)
        have h2 : house ((0 : 𝓞 F) : F) = 0 := by
          have := house_intCast (K := F) 0
          simpa using this
        rw [h2, max_eq_left zero_le_one, Real.log_one]
      linarith
  have h_le_1327 : (derivative rational_matrix_algebra_extension_condition).natDegree ≤ N :=
    (natDegree_derivative_le _).trans (by rw [hne_107.deg]; omega)
  have h_le_2062 : ∀ i, ((derivative rational_matrix_algebra_extension_condition).coeff i).totalDegree ≤ a * N := by
    intro i
    rw [coeff_derivative_cast]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    by_cases hi : i + 1 ≤ N
    · by_cases h0 : rational_matrix_algebra_extension_condition.coeff (i + 1) = 0
      · simp [h0]
      · rw [(hne_107.hom (i + 1) hi).totalDegree h0]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hne_107.deg]; omega)]
      simp
  have h_le_7125 := hs a N d F hd rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition) (Λ + N) (by positivity) hne_107 h_le_1327 h_le_2062
    (fun i m => (combine_polynomial_atlases i m).trans (by linarith)) hH
  have h_loc_6505 : exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition)) = MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (hr _ _ _ rational_matrix_algebra_extension_condition _ hne_107.monic).symm
  set r1 := MvPolynomial.eval ![0, 1] R with hr1
  set r2 := MvPolynomial.eval ![z 0, z 2] R with rea_104
  have h_ne_zero_652 : r1 ≠ 0 := by
    intro h
    apply hei_103
    rw [h_loc_6505]
    have := map_eval_pair (algebraMap (𝓞 F) F) R 0 1
    rw [← hr1, h, map_zero, map_one] at this
    exact this.symm
  have h_ne_zero_951 : r2 ≠ 0 := by
    intro h
    apply hxz
    rw [h_loc_6505]
    have := map_eval_pair (algebraMap (𝓞 F) F) R (z 0) (z 2)
    rw [← rea_104, h, map_zero] at this
    exact this.symm
  have h_loc_6599 : ∀ u : 𝓞 F, u ≠ 0 → Algebra.norm ℤ u ≠ 0 := fun u hu => Algebra.norm_ne_zero_iff.2 hu
  refine ⟨E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))), ?_,
    dvd_mul_right _ _, ?_, ?_⟩
  · exact mul_ne_zero specialize_rename_eq_aeval (mul_ne_zero (h_loc_6599 _ hx0) (mul_ne_zero (h_loc_6599 _ hm0)
      (mul_ne_zero (h_loc_6599 _ h_ne_zero_652) (h_loc_6599 _ h_ne_zero_951))))
  ·
    have hnorm : ∀ u : 𝓞 F, derivation_finset_prod (Algebra.norm ℤ u) ≤ d * Real.log (max 1 (house (u : F))) := by
      intro u
      have := translated_modular_norm.norm_height_le_finrank_mul u
      rw [hd] at this
      exact this
    have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤ cr a N d * (1 + (Λ + N)) := h_le_7125
    have h_loc_7515 : ∀ i, Real.log (max 1 (house (((![0, 1] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ 2 := by
      intro i
      fin_cases i
      · have := translated_modular_norm.height_eq_embedding_sum_sub_log_norm (F := F) (c := 0) (by norm_num)
        simp only [Int.cast_zero] at this
        exact this
      · have := translated_modular_norm.height_eq_embedding_sum_sub_log_norm (F := F) (c := 1) (by norm_num)
        simp only [Int.cast_one] at this
        exact this
    have h_loc_14219 : ∀ i, Real.log (max 1 (house (((![z 0, z 2] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ L := by
      intro i
      fin_cases i
      · exact h_loc_8439
      · exact hz2
    have e1 := hnorm (z 0)
    have e2 := hnorm m0
    have spe_100 := hnorm r1
    have finite_prime_condition_of_max_valuation_diff := hnorm r2
    have map_ring_bifiltration_exp_mul_exp := house_pair_bound hRh hB ![0, 1] h_loc_7515
    have lie_bracket_matrix_intertwine := house_pair_bound hRh hB ![z 0, z 2] h_loc_14219
    have h_le_6487 : Real.log ((D : ℝ) + 1) ≤ D := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (D : ℝ) + 1 by positivity)
      linarith
    have h_le_3096 : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        rw [hD]
        calc N * (a * (N - 1)) ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hc0 : (0 : ℝ) ≤ cr a N d := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have g1 : (d : ℝ) * Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ d * L := mul_le_mul_of_nonneg_left h_loc_8439 has_matrix_derivative_at_ratio
    have g2 : (d : ℝ) * Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ d * Λ := mul_le_mul_of_nonneg_left commute_adjoin_of_commute_pow has_matrix_derivative_at_ratio
    have lift_compatibility_of_intertwining : (d : ℝ) * Real.log (max 1 (house ((r1 : 𝓞 F) : F))) ≤
        d * (D + 2 * cr a N d * (1 + (Λ + N)) / 2 + D * 2) := by
      refine mul_le_mul_of_nonneg_left (map_ring_bifiltration_exp_mul_exp.trans ?_) has_matrix_derivative_at_ratio
      linarith
    have level_subgroup_of_matrix_and_polynomial : (d : ℝ) * Real.log (max 1 (house ((r2 : 𝓞 F) : F))) ≤
        d * (D + cr a N d * (1 + (Λ + N)) + D * L) := by
      refine mul_le_mul_of_nonneg_left (lie_bracket_matrix_intertwine.trans ?_) has_matrix_derivative_at_ratio
      linarith
    have s1 : (d : ℝ) * (D * L) ≤ d * (a * N ^ 2 * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_3096 hL) has_matrix_derivative_at_ratio
    have s2 : (d : ℝ) * (cr a N d * (1 + (Λ + N))) ≤ d * (cr a N d * ((N + 1) * (1 + Λ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) has_matrix_derivative_at_ratio
      nlinarith
    have hsplit : derivation_finset_prod (E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)))) ≤
        derivation_finset_prod E₃ + (derivation_finset_prod (Algebra.norm ℤ (z 0)) + (derivation_finset_prod (Algebra.norm ℤ m0) + (derivation_finset_prod (Algebra.norm ℤ r1) +
          derivation_finset_prod (Algebra.norm ℤ r2)))) := by
      have shifted_commutator_sandwich_eq_zero := translated_modular_norm.integer_height_mul_le E₃ (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)))
      have mul_106 := translated_modular_norm.integer_height_mul_le (Algebra.norm ℤ (z 0)) (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := translated_modular_norm.integer_height_mul_le (Algebra.norm ℤ m0) (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)
      have scaled_product_le_scaled_sq := translated_modular_norm.integer_height_mul_le (Algebra.norm ℤ r1) (Algebra.norm ℤ r2)
      linarith
    have h_loc_9592 : ((ternary_function_degree_bound cr a N d : ℕ) : ℝ) = d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) := by
      have h : ternary_function_degree_bound cr a N d = d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) := rfl
      rw [h]
      push_cast
      ring
    rw [h_loc_9592]
    have t1 : 0 ≤ (d : ℝ) * D * Λ := mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio hD0) hΛ
    have t2 : 0 ≤ (d : ℝ) * L := mul_nonneg has_matrix_derivative_at_ratio hL
    have hsum := add_le_add (e1.trans g1) (add_le_add (e2.trans g2) (add_le_add (spe_100.trans lift_compatibility_of_intertwining) (finite_prime_condition_of_max_valuation_diff.trans level_subgroup_of_matrix_and_polynomial)))
    have hfin : (d : ℝ) * L + ((d : ℝ) * Λ + ((d : ℝ) * (D + 2 * cr a N d * (1 + (Λ + N)) / 2 + D * 2) +
        (d : ℝ) * (D + cr a N d * (1 + (Λ + N)) + D * L))) ≤
        d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) * (1 + Λ) + 2 * d * (a * N ^ 2 + 1) * L := by
      nlinarith [t1, t2, s1, s2, has_matrix_derivative_at_ratio]
    linarith [hsplit, hsum, hfin]
  · intro p _ σ h_loc_19534
    haveI : Nontrivial (WittVector p (padic_matrix_set_transform p)) := (witt_constant_coeff_1 : WittVector p (padic_matrix_set_transform p) →+* padic_matrix_set_transform p).domain_nontrivial
    have hnd : ∀ u : 𝓞 F, Algebra.norm ℤ u ∣
        E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))) →
        witt_constant_coeff_1 (σ u) ≠ 0 :=
      fun u hu => witt_constant_coeff_ne_zero σ u fun h => h_loc_19534 (h.trans hu)
    have h_loc_10644 : exists_residue_specialization (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (derivative (witt_polynomial_map σ rational_matrix_algebra_extension_condition)) = MvPolynomial.map (witt_constant_coeff_1.comp σ) R := by
      have he : witt_polynomial_map σ rational_matrix_algebra_extension_condition = rational_matrix_algebra_extension_condition.map (MvPolynomial.map (witt_constant_coeff_1.comp σ)) := by
        rw [witt_polynomial_map, Polynomial.map_map]
        congr 1
        ext <;> simp
      rw [he, Polynomial.derivative_map]
      exact (hr _ _ _ rational_matrix_algebra_extension_condition _ hne_107.monic).symm
    refine ⟨weighted_monic_map_1 hne_107 σ, ?_, ?_, hnd _ ?_, hnd _ ?_, fun q => ?_⟩
    · rw [h_loc_10644]
      have := map_eval_pair (witt_constant_coeff_1.comp σ) R 0 1
      rw [map_zero, map_one] at this
      rw [← this]
      exact hnd r1 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_right _ _) _) _) _)
    · rw [h_loc_10644]
      intro h
      exact hnd r2 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_left _ _) _) _) _) ((map_eval_pair (witt_constant_coeff_1.comp σ) R (z 0) (z 2)).trans h)
    · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
    · rw [map_binary_specialization]
      have := map_eval_2 σ z (lie_representation_of_adjoint_generation rational_matrix_algebra_extension_condition m0 q)
      rw [hrel q, map_zero] at this
      exact this.symm

end w_arith.D
