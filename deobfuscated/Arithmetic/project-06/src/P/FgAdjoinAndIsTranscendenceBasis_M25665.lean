import P.HouseTransformLe_M94622

noncomputable section
namespace w_arith.D
open Polynomial

section Deriv
variable {K : Type} [Field K]

private theorem coeff_transform_eq_derivative (u : K[X][X]) (i : ℕ) : (polynomial_bound_transform u).coeff i = derivative (u.coeff i) := by
  unfold polynomial_bound_transform
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem polynomial_bound_transform_add (u v : K[X][X]) : polynomial_bound_transform (u + v) = polynomial_bound_transform u + polynomial_bound_transform v := by
  ext1 i; simp only [coeff_transform_eq_derivative, coeff_add, derivative_add]

private theorem polynomial_transform_mul (u v : K[X][X]) : polynomial_bound_transform (u * v) = polynomial_bound_transform u * v + u * polynomial_bound_transform v := by
  ext1 i
  simp only [coeff_transform_eq_derivative, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem polynomial_transform_const (c : K) : polynomial_bound_transform (C (C c) : K[X][X]) = 0 := by
  ext1 i; simp only [coeff_transform_eq_derivative, coeff_C, coeff_zero]; split_ifs <;> simp

theorem polynomial_transform_map_1 {L : Type} [Field L] (f : K →+* L) (u : K[X][X]) :
    (polynomial_bound_transform u).map (mapRingHom f) = polynomial_bound_transform (u.map (mapRingHom f)) := by
  ext1 i; simp only [coeff_map, coeff_transform_eq_derivative, coe_mapRingHom, derivative_map]

private theorem polynomial_derivation_mul (G u v : K[X][X]) : polynomial_zero_locus_definable G (u * v) = polynomial_zero_locus_definable G u * v + u * polynomial_zero_locus_definable G v := by
  simp only [polynomial_zero_locus_definable, polynomial_transform_mul, derivative_mul]; ring

theorem polynomial_operator_const_mul (G u : K[X][X]) (c : K) : polynomial_zero_locus_definable G (C (C c) * u) = C (C c) * polynomial_zero_locus_definable G u := by
  rw [polynomial_derivation_mul]; simp only [polynomial_zero_locus_definable, polynomial_transform_const, derivative_C, mul_zero, sub_zero, zero_mul, zero_add]

theorem map_polynomial_zero_locus {L : Type} [Field L] (f : K →+* L) (G u : K[X][X]) :
    (polynomial_zero_locus_definable G u).map (mapRingHom f) = polynomial_zero_locus_definable (G.map (mapRingHom f)) (u.map (mapRingHom f)) := by
  simp only [polynomial_zero_locus_definable, Polynomial.map_sub, Polynomial.map_mul, polynomial_transform_map_1, derivative_map]

theorem bivariate_relation_map {L : Type} [Field L] (f : K →+* L) {G u w : K[X][X]} (h : polynomial_triple_relation G u w) :
    polynomial_triple_relation (G.map (mapRingHom f)) (u.map (mapRingHom f)) (w.map (mapRingHom f)) := by
  unfold polynomial_triple_relation at h ⊢
  rw [derivative_map, ← map_polynomial_zero_locus, ← map_polynomial_zero_locus, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_sub,
    ← Polynomial.map_mul, h]

theorem polynomial_operator_product_derivative (G₁ G₂ : K[X][X]) :
    polynomial_triple_relation (G₁ * G₂) (derivative G₁ * G₂)
      (-(2 * (derivative G₁ * derivative G₂ * (derivative G₂ * polynomial_bound_transform G₁ - polynomial_bound_transform G₂ * derivative G₁))) +
        derivative G₂ * polynomial_zero_locus_definable (G₁ * G₂) (derivative G₁) - derivative G₁ * polynomial_zero_locus_definable (G₁ * G₂) (derivative G₂)) := by
  unfold polynomial_triple_relation
  simp only [polynomial_zero_locus_definable, polynomial_transform_mul, polynomial_bound_transform_add, derivative_mul, derivative_add]
  ring

end Deriv

section Box
variable {K : Type} [Field K]

private theorem bivariate_polynomial_bounds.mono {A A' T T' : ℕ} {u : K[X][X]} (h : bivariate_polynomial_bounds A T u) (hA : A ≤ A') (hT : T ≤ T') :
    bivariate_polynomial_bounds A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

private theorem bivariate_polynomial_bounds.mul {A₁ A₂ T₁ T₂ : ℕ} {u v : K[X][X]} (hu : bivariate_polynomial_bounds A₁ T₁ u) (wed_100 : bivariate_polynomial_bounds A₂ T₂ v) :
    bivariate_polynomial_bounds (A₁ + A₂) (T₁ + T₂) (u * v) :=
  ⟨natDegree_mul_le.trans (add_le_add hu.1 wed_100.1), fun i => by
    rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hu.2 _) (wed_100.2 _))⟩

private theorem bivariate_polynomial_bounds.add {A T : ℕ} {u v : K[X][X]} (hu : bivariate_polynomial_bounds A T u) (wed_100 : bivariate_polynomial_bounds A T v) : bivariate_polynomial_bounds A T (u + v) :=
  ⟨(natDegree_add_le _ _).trans (max_le hu.1 wed_100.1), fun i => by
    rw [coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hu.2 i) (wed_100.2 i))⟩

private theorem bivariate_polynomial_bounds.exi_106 {A T : ℕ} {u : K[X][X]} (hu : bivariate_polynomial_bounds A T u) : bivariate_polynomial_bounds A T (-u) :=
  ⟨by rw [natDegree_neg]; exact hu.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hu.2 i⟩

private theorem bivariate_polynomial_bounds.fg_adjoin_and_is_transcendence_basis {A T : ℕ} {u v : K[X][X]} (hu : bivariate_polynomial_bounds A T u) (wed_100 : bivariate_polynomial_bounds A T v) : bivariate_polynomial_bounds A T (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add wed_100.exi_106

theorem bivariate_polynomial_bounds.bivariate_bounds_const_mul {A T : ℕ} {u : K[X][X]} (c : K) (hu : bivariate_polynomial_bounds A T u) : bivariate_polynomial_bounds A T (C (C c) * u) :=
  ⟨(natDegree_C_mul_le _ _).trans hu.1, fun i => by rw [coeff_C_mul]; exact (natDegree_C_mul_le _ _).trans (hu.2 i)⟩

private theorem bivariate_polynomial_bounds.derivative_coeff_bound {A T : ℕ} {u : K[X][X]} (hu : bivariate_polynomial_bounds A T u) : bivariate_polynomial_bounds (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right hu.1 1), fun i => by
    rw [coeff_derivative]
    refine natDegree_mul_le.trans ?_
    rw [← Nat.cast_succ, natDegree_natCast, add_zero]
    exact hu.2 _⟩

theorem bivariate_polynomial_bounds.polynomial_bound_transform {A T : ℕ} {u : K[X][X]} (hu : bivariate_polynomial_bounds A T u) : bivariate_polynomial_bounds A T (polynomial_bound_transform u) :=
  ⟨natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
      rw [coeff_transform_eq_derivative, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hu.1 hn), derivative_zero],
    fun i => by rw [coeff_transform_eq_derivative]; exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans (hu.2 i))⟩

theorem bivariate_bounds_of_differential_height {a A n : ℕ} {u : K[X][X]} (hw : DifferentialHeightData a (n : ℕ) u) (hA : u.natDegree ≤ A) : bivariate_polynomial_bounds A n u := by
  refine ⟨hA, fun i => ?_⟩
  by_cases h : u.coeff i = 0
  · rw [h, natDegree_zero]; exact Nat.zero_le _
  · have := hw i h
    have : (0 : ℤ) ≤ (a : ℤ) * i := by positivity
    omega

end Box

section CharP

theorem derivative_ne_zero_of_monic {K : Type} [Field K] {P : K[X][X]} (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : (P.natDegree : K) ≠ 0) : derivative P ≠ 0 := by
  intro h
  have h1 := congrArg (fun q => (q.coeff (P.natDegree - 1)).coeff 0) h
  simp only [coeff_derivative, Nat.sub_add_cancel hk, hP.coeff_natDegree, one_mul, coeff_zero] at h1
  apply hc
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hk] at h1
  simpa using h1

theorem polynomial_field_result : arithmetic_polynomial_hypothesis_10 := by
  intro hw K _ p _ a N G G₁ G₂ hG h1 h2 val_151 valuation_condition_of_analytic_hypotheses hN h_lt_359 hwt
  have exists_weighted_homogeneous_monic_relation : G₁.natDegree + G₂.natDegree = N := by rw [← hN, hG, h1.natDegree_mul h2]
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    rw [CharP.cast_eq_zero_iff K p] at h
    have := Nat.eq_zero_of_dvd_of_lt h hkp; omega
  obtain ⟨tez_100, twm_100⟩ := hw K a N G G₁ G₂ hG h1 h2 hN hwt
  have evr_100 : bivariate_polynomial_bounds G₁.natDegree (a * G₁.natDegree) G₁ := bivariate_bounds_of_differential_height tez_100 le_rfl
  have blm_100 : bivariate_polynomial_bounds G₂.natDegree (a * G₂.natDegree) G₂ := bivariate_bounds_of_differential_height twm_100 le_rfl
  have haN : a * G₁.natDegree + a * G₂.natDegree = a * N := by rw [← mul_add, exists_weighted_homogeneous_monic_relation]
  have hg : derivative G ≠ 0 :=
    derivative_ne_zero_of_monic (hG ▸ h1.mul h2) (by omega) (by rw [hN]; exact hcast N (by omega) h_lt_359)
  refine ⟨hg, ?_⟩
  have has_deriv_at_linear_mul_difference : derivative G₂ ≠ 0 := derivative_ne_zero_of_monic h2 valuation_condition_of_analytic_hypotheses (hcast _ valuation_condition_of_analytic_hypotheses (by omega))
  have bG : bivariate_polynomial_bounds N (a * N) G := by rw [hG, ← exists_weighted_homogeneous_monic_relation, mul_add]; exact evr_100.mul blm_100
  have definable_vector_combination := bG.derivative_coeff_bound
  have h_loc_22392 := bG.polynomial_bound_transform
  have norm_correction_le_tenth := evr_100.derivative_coeff_bound
  have norm_bound_high_imaginary := blm_100.derivative_coeff_bound
  have bu : bivariate_polynomial_bounds (N - 1) (a * N) (derivative G₁ * G₂) := (norm_correction_le_tenth.mul blm_100).mono (by omega) (by omega)
  have valuation_div_two_le : bivariate_polynomial_bounds N (a * N) (derivative G₂ * polynomial_bound_transform G₁ - polynomial_bound_transform G₂ * derivative G₁) :=
    ((norm_bound_high_imaginary.mul evr_100.polynomial_bound_transform).mono (by omega) (by omega)).fg_adjoin_and_is_transcendence_basis ((blm_100.polynomial_bound_transform.mul norm_correction_le_tenth).mono (by omega) (by omega))
  have h_loc_22268 : bivariate_polynomial_bounds (N + G₁.natDegree) (a * N + a * G₁.natDegree) (polynomial_zero_locus_definable G (derivative G₁)) :=
    ((definable_vector_combination.mul norm_correction_le_tenth.polynomial_bound_transform).mono (by omega) (by omega)).fg_adjoin_and_is_transcendence_basis ((h_loc_22392.mul norm_correction_le_tenth.derivative_coeff_bound).mono (by omega) (by omega))
  have h_loc_18098 : bivariate_polynomial_bounds (N + G₂.natDegree) (a * N + a * G₂.natDegree) (polynomial_zero_locus_definable G (derivative G₂)) :=
    ((definable_vector_combination.mul norm_bound_high_imaginary.polynomial_bound_transform).mono (by omega) (by omega)).fg_adjoin_and_is_transcendence_basis ((h_loc_22392.mul norm_bound_high_imaginary.derivative_coeff_bound).mono (by omega) (by omega))
  have h_loc_755 : 2 * a * N = a * N + a * N := by ring
  have t1 : bivariate_polynomial_bounds (2 * N) (2 * a * N) (derivative G₁ * derivative G₂ *
      (derivative G₂ * polynomial_bound_transform G₁ - polynomial_bound_transform G₂ * derivative G₁)) := ((norm_correction_le_tenth.mul norm_bound_high_imaginary).mul valuation_div_two_le).mono (by omega) (by omega)
  have t2 : bivariate_polynomial_bounds (2 * N) (2 * a * N) (derivative G₂ * polynomial_zero_locus_definable G (derivative G₁)) :=
    (norm_bound_high_imaginary.mul h_loc_22268).mono (by omega) (by omega)
  have matrix_submodule_bound_combined : bivariate_polynomial_bounds (2 * N) (2 * a * N) (derivative G₁ * polynomial_zero_locus_definable G (derivative G₂)) :=
    (norm_correction_le_tenth.mul h_loc_18098).mono (by omega) (by omega)
  have exists_approximation_of_norm_lt : bivariate_polynomial_bounds (2 * N) (2 * a * N) (-(2 * (derivative G₁ * derivative G₂ *
      (derivative G₂ * polynomial_bound_transform G₁ - polynomial_bound_transform G₂ * derivative G₁))) + derivative G₂ * polynomial_zero_locus_definable G (derivative G₁) -
        derivative G₁ * polynomial_zero_locus_definable G (derivative G₂)) := by
    have h_loc_9356 := t1.add t1
    rw [← two_mul] at h_loc_9356
    exact (h_loc_9356.exi_106.add t2).fg_adjoin_and_is_transcendence_basis matrix_submodule_bound_combined
  have hR := polynomial_operator_product_derivative G₁ G₂
  rw [← hG] at hR
  by_cases hex : ∃ c : K, derivative G₁ * G₂ = C (C c) * derivative G
  · obtain ⟨c, hc⟩ := hex
    right
    refine ⟨-derivative G₂, C (C (1 - c)) * G₂, norm_bound_high_imaginary.exi_106.mono (by omega) (by omega),
      (blm_100.bivariate_bounds_const_mul _).mono (by omega) (by omega), ?_, Or.inl (neg_ne_zero.mpr has_deriv_at_linear_mul_difference)⟩
    rw [hG, derivative_mul] at hc ⊢
    simp only [map_sub, map_one]
    linear_combination G₂ * hc
  · push Not at hex
    exact Or.inl ⟨_, _, bu, exists_approximation_of_norm_lt, hR, Or.inr hex⟩

end CharP

section CharZero

theorem polynomial_field_ring_result : number_field_polynomial_hypothesis_16 := by
  intro hk L _ _ N G h_monic_17 hN hN1 hirr
  set ι := algebraMap L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap ι.injective
  have hinj : Function.Injective (fun u : L[X][X] => u.map (mapRingHom ι)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ ι.injective)
  have hmb : (G.map (mapRingHom ι)).Monic := h_monic_17.map _
  have h_le_2509 : (G.map (mapRingHom ι)).natDegree = N := by rw [h_monic_17.natDegree_map, hN]
  have hgb : derivative (G.map (mapRingHom ι)) ≠ 0 :=
    derivative_ne_zero_of_monic hmb (by omega) (by rw [h_le_2509]; exact_mod_cast (by omega : N ≠ 0))
  have con_105 : (derivative (G.map (mapRingHom ι))).natDegree ≤ N - 1 :=
    (natDegree_derivative_le _).trans (by rw [h_le_2509])
  constructor
  · intro u w hu hR
    have hRb := bivariate_relation_map ι hR
    obtain ⟨valuation_det_le_of_span, hcb⟩ := hk (AlgebraicClosure L) (G.map (mapRingHom ι)) (u.map (mapRingHom ι)) hmb hirr
      ⟨w.map (mapRingHom ι), hRb⟩
    have house_zero_2 : u.map (mapRingHom ι) - C (C valuation_det_le_of_span) * derivative (G.map (mapRingHom ι)) = 0 := by
      refine eq_zero_of_dvd_of_natDegree_lt hcb ?_
      rw [h_le_2509]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le ((natDegree_map_le).trans hu)
        ((natDegree_C_mul_le _ _).trans con_105))) (by omega)
    have h_mem_2490 : (derivative G).coeff (N - 1) = (N : L[X]) := by
      rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hN1, ← hN, h_monic_17.coeff_natDegree, one_mul]
    have co_mul_vec_eq_map_of_real_mul_vec := congrArg (fun q => (q.coeff (N - 1)).coeff 0) (sub_eq_zero.mp house_zero_2)
    rw [coeff_map, coe_mapRingHom, coeff_map, coeff_C_mul, derivative_map, coeff_map, h_mem_2490, coe_mapRingHom,
      Polynomial.map_natCast, coeff_C_mul, natCast_coeff_zero] at co_mul_vec_eq_map_of_real_mul_vec
    have lie_103 : (N : L) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c : L := (u.coeff (N - 1)).coeff 0 / N
    have h_le_7033 : valuation_det_le_of_span = ι c := by
      rw [map_div₀, co_mul_vec_eq_map_of_real_mul_vec, map_natCast]
      exact (mul_div_cancel_right₀ valuation_det_le_of_span (by exact_mod_cast (by omega : N ≠ 0))).symm
    have hu' : u = C (C c) * derivative G := by
      apply hinj
      show u.map (mapRingHom ι) = (C (C c) * derivative G).map (mapRingHom ι)
      rw [Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, Polynomial.map_C, ← h_le_7033, ← derivative_map]
      exact sub_eq_zero.mp house_zero_2
    refine ⟨?_, c, hu'⟩
    unfold polynomial_triple_relation at hR
    rw [hu', polynomial_operator_const_mul] at hR
    have h0 : G * w = 0 := by rw [← hR]; ring
    exact (mul_eq_zero.mp h0).resolve_left h_monic_17.ne_zero
  · intro x y hy hxy
    have h_loc_9235 : x.map (mapRingHom ι) * G.map (mapRingHom ι) +
        y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) = 0 := by
      have := congrArg (Polynomial.map (mapRingHom ι)) hxy
      simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_zero] using this
    have hdvd : G.map (mapRingHom ι) ∣ y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) :=
      ⟨-x.map (mapRingHom ι), by linear_combination h_loc_9235⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · have hy0 : y.map (mapRingHom ι) = 0 :=
        eq_zero_of_dvd_of_natDegree_lt h (by rw [h_le_2509]; exact lt_of_le_of_lt natDegree_map_le hy)
      have h_loc_1219 : y = 0 := hinj (by simpa using hy0)
      rw [h_loc_1219, zero_mul, add_zero] at hxy
      exact ⟨(mul_eq_zero.mp hxy).resolve_right h_monic_17.ne_zero, h_loc_1219⟩
    · exfalso
      have := natDegree_le_of_dvd h hgb
      omega

end CharZero

end w_arith.D
