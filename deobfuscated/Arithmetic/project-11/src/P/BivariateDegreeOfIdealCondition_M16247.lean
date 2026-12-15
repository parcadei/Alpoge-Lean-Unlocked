import P.CoeffDegreeLeWeightedDegree_M14169
import P.DvdDerivativeMul_M96405
import P.FgAdjoinAndIsTranscendenceBasis_M51743

noncomputable section

namespace ExplicitBounds_1.Curves_1

open Polynomial

private theorem bivariate_degree_of_ideal_condition {K : Type} [Field K] {a A n : ℕ} {u : K[X][X]} (hw : iterated_polynomial_condition_1 a n u)
    (hA : u.natDegree ≤ A) : bidegree_le A n u := by
  refine ⟨hA, fun i => ?_⟩
  by_cases h : u.coeff i = 0
  · simp [h]
  · have := hw i h
    have : (0 : ℤ) ≤ a * i := by positivity
    omega

private theorem bivariate_degree_derivative {K : Type} [Field K] {A T : ℕ} {u : K[X][X]}
    (h : bidegree_le A T u) : bidegree_le (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.derivative_coeff_bound.2⟩

theorem irreducible_derivation_criterion :
    ∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (G : L[X][X]), G.Monic → G.natDegree = N → 1 ≤ N →
      Irreducible (G.map (mapRingHom (algebraMap L (AlgebraicClosure L)))) →
      (∀ u w : L[X][X], u.natDegree ≤ N - 1 → bivariate_polynomial_triple_condition G u w →
        w = 0 ∧ ∃ c : L, u = C (C c) * derivative G) ∧
      (∀ x y : L[X][X], y.natDegree < N → x * G + y * derivative G = 0 → x = 0 ∧ y = 0) := by
  intro L _ _ N G h_monic_17 hN hN1 hirr
  set ι := algebraMap L (AlgebraicClosure L)
  set φ : L[X][X] →+* (AlgebraicClosure L)[X][X] := mapRingHom (mapRingHom ι)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap ι.injective
  have hinj : Function.Injective φ :=
    map_injective _ (map_injective _ ι.injective)
  have hmb : (G.map (mapRingHom ι)).Monic := h_monic_17.map _
  have h_le_2509 : (G.map (mapRingHom ι)).natDegree = N := by rw [h_monic_17.natDegree_map, hN]
  have hgb : derivative (G.map (mapRingHom ι)) ≠ 0 :=
    derivative_ne_zero_of_monic hmb (by omega) (by rw [h_le_2509]; exact_mod_cast (by omega : N ≠ 0))
  have con_105 : (derivative (G.map (mapRingHom ι))).natDegree ≤ N - 1 :=
    (natDegree_derivative_le _).trans (by rw [h_le_2509])
  constructor
  · intro u w hu hR
    have hRb := derivation_relation_map ι hR
    obtain ⟨valuation_det_le_of_span, hcb⟩ := exists_scalar_derivative_mod (AlgebraicClosure L) _
      (u.map (mapRingHom ι)) hmb hirr ⟨w.map (mapRingHom ι), hRb⟩
    have house_zero_2 : u.map (mapRingHom ι) = C (C valuation_det_le_of_span) * derivative (G.map (mapRingHom ι)) := by
      refine sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hcb ?_)
      rw [h_le_2509]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hu)
        ((natDegree_C_mul_le _ _).trans con_105))) (by omega)
    have h_mem_2490 : (derivative G).coeff (N - 1) = (N : L[X]) := by
      rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hN1, ← hN, h_monic_17.coeff_natDegree,
        one_mul]
    have co_mul_vec_eq_map_of_real_mul_vec := congrArg (fun q => (q.coeff (N - 1)).coeff 0) house_zero_2
    simp only [coeff_map, coe_mapRingHom, coeff_C_mul, derivative_map, h_mem_2490, Polynomial.map_natCast,
      natCast_coeff_zero] at co_mul_vec_eq_map_of_real_mul_vec
    have lie_103 : (N : L) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c : L := (u.coeff (N - 1)).coeff 0 / N
    have h_le_7033 : valuation_det_le_of_span = ι c := by
      rw [map_div₀, co_mul_vec_eq_map_of_real_mul_vec, map_natCast, mul_div_cancel_right₀ valuation_det_le_of_span (by exact_mod_cast lie_103)]
    have hu' : u = C (C c) * derivative G := by
      apply hinj
      simp only [φ, coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, ← h_le_7033, ← derivative_map]
      exact house_zero_2
    refine ⟨?_, c, hu'⟩
    have h0 : G * w = 0 := by
      rw [bivariate_polynomial_triple_condition, bivariate_polynomial_transform_6, hu', coordinate_derivation_const_mul] at hR
      rw [← hR]; ring
    exact (mul_eq_zero.mp h0).resolve_left h_monic_17.ne_zero
  · intro x y hy hxy
    have h_loc_9235 : x.map (mapRingHom ι) * G.map (mapRingHom ι) +
        y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) = 0 := by
      simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_zero]
        using congrArg (Polynomial.map (mapRingHom ι)) hxy
    have hdvd : G.map (mapRingHom ι) ∣ y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) :=
      ⟨-x.map (mapRingHom ι), by linear_combination h_loc_9235⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · have hy0 : y = 0 := hinj <| by
        simpa [φ] using eq_zero_of_dvd_of_natDegree_lt h
          (by rw [h_le_2509]; exact natDegree_map_le.trans_lt hy)
      rw [hy0, zero_mul, add_zero] at hxy
      exact ⟨(mul_eq_zero.mp hxy).resolve_right h_monic_17.ne_zero, hy0⟩
    · have := natDegree_le_of_dvd h hgb
      omega

theorem derivative_ne_zero_of_factorization :
    ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
      G₁.Monic → G₂.Monic → 1 ≤ G₁.natDegree → 1 ≤ G₂.natDegree → G.natDegree = N → N < p →
      iterated_polynomial_condition_1 a (a * N : ℕ) G →
      derivative G ≠ 0 ∧
      ((∃ u w : K[X][X], bidegree_le (N - 1) (a * N) u ∧ bidegree_le (2 * N) (2 * a * N) w ∧
        bivariate_polynomial_triple_condition G u w ∧ (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative G)) ∨
        (∃ x y : K[X][X], bidegree_le (N - 1) (a * N) x ∧ bidegree_le (N - 1) (a * N) y ∧
          x * G + y * derivative G = 0 ∧ (x ≠ 0 ∨ y ≠ 0))) := by
  intro K _ p _ a N G G₁ G₂ hG h1 h2 val_151 valuation_condition_of_analytic_hypotheses hN h_lt_359 hwt
  have exists_weighted_homogeneous_monic_relation : G₁.natDegree + G₂.natDegree = N := by rw [← hN, hG, h1.natDegree_mul h2]
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    have := Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff K p k).mp h) hkp
    omega
  obtain ⟨tez_100, twm_100⟩ := curve_field_criterion_holds K a N G G₁ G₂ hG h1 h2 hN hwt
  have evr_100 : bidegree_le G₁.natDegree (a * G₁.natDegree) G₁ := bivariate_degree_of_ideal_condition tez_100 le_rfl
  have blm_100 : bidegree_le G₂.natDegree (a * G₂.natDegree) G₂ := bivariate_degree_of_ideal_condition twm_100 le_rfl
  have haN : a * G₁.natDegree + a * G₂.natDegree = a * N := by rw [← mul_add, exists_weighted_homogeneous_monic_relation]
  have hg : derivative G ≠ 0 :=
    derivative_ne_zero_of_monic (hG ▸ h1.mul h2) (by omega)
      (by rw [hN]; exact hcast N (by omega) h_lt_359)
  refine ⟨hg, ?_⟩
  have bG : bidegree_le N (a * N) G := by rw [hG, ← exists_weighted_homogeneous_monic_relation, mul_add]; exact evr_100.mul blm_100
  have norm_correction_le_tenth := bivariate_degree_derivative evr_100
  have norm_bound_high_imaginary := bivariate_degree_derivative blm_100
  by_cases hex : ∃ c : K, derivative G₁ * G₂ = C (C c) * derivative G
  · obtain ⟨c, hc⟩ := hex
    right
    refine ⟨-derivative G₂, C (C (1 - c)) * G₂, norm_bound_high_imaginary.exi_106.mono (by omega) (by omega),
      (blm_100.bound_const_mul _).mono (by omega) (by omega), ?_,
      Or.inl (neg_ne_zero.mpr (derivative_ne_zero_of_monic h2 valuation_condition_of_analytic_hypotheses (hcast _ valuation_condition_of_analytic_hypotheses (by omega))))⟩
    rw [hG, derivative_mul] at hc ⊢
    simp only [map_sub, map_one]
    linear_combination G₂ * hc
  · push Not at hex
    have hR := derivation_relation_of_product G₁ G₂
    rw [← hG] at hR
    refine Or.inl ⟨_, _, (norm_correction_le_tenth.mul blm_100).mono (by omega) (by omega), ?_, hR, Or.inr hex⟩
    have definable_vector_combination := bG.derivative_coeff_bound
    have h_loc_22392 := bG.house_transform_le
    have valuation_div_two_le : bidegree_le N (a * N) (derivative G₂ * house_transform_le G₁ -
        house_transform_le G₂ * derivative G₁) :=
      ((blm_100.derivative_coeff_bound.mul evr_100.house_transform_le).mono (by omega) (by omega)).fg_adjoin_and_is_transcendence_basis
        ((blm_100.house_transform_le.mul evr_100.derivative_coeff_bound).mono (by omega) (by omega))
    have valuation_log_deriv_le_one : ∀ {A T : ℕ} {v : K[X][X]}, bidegree_le A T v →
        bidegree_le (N + A) (a * N + T) (jacobian_corrected_partial_derivation G v) := fun wed_100 =>
      (definable_vector_combination.mul wed_100.house_transform_le).fg_adjoin_and_is_transcendence_basis (h_loc_22392.mul wed_100.derivative_coeff_bound)
    have h_loc_755 : 2 * a * N = a * N + a * N := by ring
    have t1 := ((evr_100.derivative_coeff_bound.mul blm_100.derivative_coeff_bound).mul valuation_div_two_le).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t2 := (blm_100.derivative_coeff_bound.mul (valuation_log_deriv_le_one evr_100.derivative_coeff_bound)).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have matrix_submodule_bound_combined := (evr_100.derivative_coeff_bound.mul (valuation_log_deriv_le_one blm_100.derivative_coeff_bound)).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t11 := t1.add t1
    rw [← two_mul] at t11
    exact (t11.exi_106.add t2).fg_adjoin_and_is_transcendence_basis matrix_submodule_bound_combined

end ExplicitBounds_1.Curves_1
