import P.ExistsSIntegerToValuationSubring_M03822

namespace NumberFieldEmbeddings_1.RelativeForm_1

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField Height Module ComplexTorusAction exponential_integrability_flag_lifting w_arith.AbelianHeights_1.RelativeForm_1
open scoped Polynomial AlgebraicGeometry

open SingularEtaleChart in
theorem integrality_of_number_field_condition : chart_good_locus → arithmetic_scheme_lifting_condition := by
  intro hC L _ ι _ G δ t H v ht hH wed_100
  classical
  let w : ι → (Fin δ → Option (Option (Fin G))) → 𝓞 L := fun i m => ⟨v i m, ((wed_100 i).2 m).1⟩
  have hw : ∀ i m, house (algebraMap (𝓞 L) L (w i m)) ≤ Real.exp H := fun i m => ((wed_100 i).2 m).2
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin G) (integers_to_algebraic_numbers L)) :=
    MvPolynomial.map_injective _ integer_embedding_injective
  have hrel : ∀ i, rational_shadow_estimate (v i) = (gram_form_eq_quadratic_of_sum (w i)).map (MvPolynomial.map (integers_to_algebraic_numbers L)) := by
    intro i
    rw [base_change_of_compatible_maps, rational_shadow_eq_gram_form]
    rfl
  set P : ι → (MvPolynomial (Fin G) (𝓞 L))[X] := fun i => gram_form_eq_quadratic_of_sum (w i)
  have h_loc_13041 : ∀ i, 1 ≤ (P i).natDegree := by
    intro i
    have := (wed_100 i).1.1
    rwa [hrel i, Polynomial.natDegree_map_eq_of_injective hinj] at this
  have h_le_7579 : ∀ i, (P i).natDegree ≤ δ := fun i => nat_degree_gram_form_le _
  have hP0 : ∀ i, P i ≠ 0 := fun i => Polynomial.ne_zero_of_natDegree_gt (h_loc_13041 i)
  set l : ι → MvPolynomial (Fin G) (𝓞 L) := fun i => (P i).leadingCoeff
  set Φ : ι → (MvPolynomial (Fin G) (𝓞 L))[X] := fun i => (P i).integralNormalization
  set r : ι → MvPolynomial (Fin G) (𝓞 L) :=
    fun i => (Φ i).resultant (Polynomial.derivative (Φ i))
  have hlo_200 : ∀ i, l i ≠ 0 := fun i => Polynomial.leadingCoeff_ne_zero.mpr (hP0 i)
  have hr0 : ∀ i, r i ≠ 0 := fun i =>
    resultant_integral_normalization_ne_zero _ (by rw [← hrel i]; exact (wed_100 i).1)
  have h_cont_57 : ∀ i, (Φ i).natDegree = (P i).natDegree :=
    fun i => Polynomial.natDegree_integralNormalization
  have h_le_7816 : ∀ i, (Polynomial.derivative (Φ i)).natDegree ≤ δ :=
    fun i => (Polynomial.natDegree_derivative_le _).trans (by rw [h_cont_57]; have := h_le_7579 i; omega)
  set D : ℕ := Fintype.card ι * (δ + 2 * δ * (δ + δ * δ)) with hD
  set Q := ∏ i, l i * r i with h_loc_22225
  have h_ne_zero_368 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hlo_200 i) (hr0 i)
  have h_le_7668 : ∀ i k, ((Φ i).coeff k).totalDegree ≤ δ + δ * δ := fun i k =>
    total_degree_integral_normalization_coeff_le _ (fun k => total_degree_coeff_gram_form_le _ k) (h_le_7579 i) k
  have group_admissibility : Q.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (l i * r i).totalDegree ≤ ∑ _i : ι, (δ + 2 * δ * (δ + δ * δ)) := by
          refine Finset.sum_le_sum fun i _ =>
            (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ ?_)
          · exact total_degree_coeff_gram_form_le _ _
          · refine (total_degree_resultant_le_2 _ _ _ _ (δ + δ * δ) (h_le_7668 i)
              (derivative_coeff_total_degree_le _ _ (h_le_7668 i))).trans ?_
            have h1 := h_le_7816 i
            have h2 : (Φ i).natDegree ≤ δ := by rw [h_cont_57]; exact h_le_7579 i
            have : (Φ i).natDegree + (Polynomial.derivative (Φ i)).natDegree ≤ 2 * δ := by omega
            calc _ ≤ 2 * δ * (δ + δ * δ) := Nat.mul_le_mul_right _ this
              _ = _ := rfl
      _ = D := by simp [hD]
  obtain ⟨u₀, h_mem_1062, h_loc_16678⟩ := cone_condition_of_prime_windows Q h_ne_zero_368 D group_admissibility
  have h_le_6539 : Fintype.card ι ≤ t := by omega
  have h_lt_1323 : δ ≤ t := by omega
  have h_le_4013 : G ≤ t := by omega
  have h_le_2284 : finrank ℚ L ≤ t := by omega
  set M : ℝ := (t : ℝ) + 2 with hM
  have h_loc_17611 : (D : ℝ) ≤ M ^ 5 := by
    have : D ≤ t * (t + 2 * t * (t + t * t)) := by
      rw [hD]
      exact Nat.mul_le_mul h_le_6539 (by gcongr)
    calc (D : ℝ) ≤ ((t * (t + 2 * t * (t + t * t)) : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ M ^ 5 := by
        have : 0 ≤ M ^ 5 - ((t * (t + 2 * t * (t + t * t)) : ℕ) : ℝ) := by
          rw [hM]; push_cast; ring_nf; positivity
        linarith
  have hN1 : (1 : ℝ) ≤ M ^ 5 :=
    one_le_pow₀ (by rw [hM]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  have hu : ∀ j, |(u₀ j : ℝ)| ≤ M ^ 5 := by
    intro j
    rw [abs_of_nonneg (by exact_mod_cast (h_mem_1062 j).1)]
    exact (show ((u₀ j : ℤ) : ℝ) ≤ D by exact_mod_cast (h_mem_1062 j).2).trans h_loc_17611
  set B₀ : ℝ := ((G : ℝ) + 2) ^ δ * Real.exp H * (M ^ 5) ^ δ
  have h_le_1807 : 1 ≤ B₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (Real.one_le_exp hH)) (one_le_pow₀ hN1)
  set E : ℝ := ((δ : ℝ) + 1) * B₀ ^ δ
  have number_field_polynomial_4 : 1 ≤ E := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h_le_1807)
  set H' : ℝ := M ^ 6 * (1 + H) with h_le_7456
  have hbound : ((2 * δ).factorial : ℝ) * E ^ (2 * δ) ≤ Real.exp H' :=
    fac_100 t δ G h_lt_1323 h_le_4013 H (M ^ 5) hH hN1 le_rfl
  have h_loc_6280 : ∀ i k, house (eval_integral_coordinates L u₀ ((P i).coeff k)) ≤ B₀ := fun i k =>
    house_eval_gram_coeff_le u₀ (w i) H (M ^ 5) hN1 hu (hw i) k
  have h_le_98 : ∀ i k, house (eval_integral_coordinates L u₀ ((Φ i).coeff k)) ≤ B₀ ^ δ := fun i k =>
    house_eval_integral_normalization_coeff_le u₀ _ B₀ h_le_1807 (h_loc_6280 i) (h_loc_13041 i) (h_le_7579 i) k
  have hl : ∀ i, house (eval_integral_coordinates L u₀ (l i)) ≤ Real.exp H' := by
    intro i
    have hδ1 : 1 ≤ δ := (h_loc_13041 i).trans (h_le_7579 i)
    calc house (eval_integral_coordinates L u₀ (l i)) ≤ B₀ := h_loc_6280 i _
      _ ≤ B₀ ^ δ := le_self_pow₀ h_le_1807 (by omega)
      _ ≤ E := le_mul_of_one_le_left (by positivity) (by linarith)
      _ ≤ E ^ (2 * δ) := le_self_pow₀ number_field_polynomial_4 (by omega)
      _ ≤ ((2 * δ).factorial : ℝ) * E ^ (2 * δ) :=
        le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
      _ ≤ _ := hbound
  have hr : ∀ i, house (eval_integral_coordinates L u₀ (r i)) ≤ Real.exp H' := by
    intro i
    have h_le_5050 : (Φ i).natDegree ≤ δ := by rw [h_cont_57]; exact h_le_7579 i
    have e : eval_integral_coordinates L u₀ (r i) = ((Φ i).map (eval_integral_coordinates L u₀)).resultant
        ((Polynomial.derivative (Φ i)).map (eval_integral_coordinates L u₀)) (Φ i).natDegree
        (Polynomial.derivative (Φ i)).natDegree := by
      rw [Polynomial.resultant_map_map]
    rw [e]
    refine (house_resultant_le _ _ _ _ E (by linarith) (fun k => ?_) (fun k => ?_)).trans ?_
    · rw [Polynomial.coeff_map]
      exact (h_le_98 i k).trans (le_mul_of_one_le_left (by positivity) (by linarith))
    · rw [Polynomial.coeff_map]
      refine (house_eval_derivative_coeff_le u₀ _ _ (by positivity) (h_le_98 i) h_le_5050 k).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · refine le_trans ?_ hbound
      have hs : (Φ i).natDegree + (Polynomial.derivative (Φ i)).natDegree ≤ 2 * δ := by
        have := h_le_7816 i; omega
      exact mul_le_mul (by exact_mod_cast Nat.factorial_le hs) (pow_le_pow_right₀ number_field_polynomial_4 hs)
        (by positivity) (by positivity)
  let y : ι ⊕ ι → L := Sum.elim (fun i => eval_integral_coordinates L u₀ (l i)) (fun i => eval_integral_coordinates L u₀ (r i))
  have hy : ∀ k, IsIntegral ℤ (y k) ∧ house (y k) ≤ Real.exp H' := by
    rintro (i | i)
    · exact ⟨RingOfIntegers.isIntegral_coe _, hl i⟩
    · exact ⟨RingOfIntegers.isIntegral_coe _, hr i⟩
  have measure_consistency : 0 ≤ H' := by positivity
  obtain ⟨n, form_nonneg_of_mem, h_loc_25213, h_arg_9832⟩ := (hC L (ι ⊕ ι) y).2 H' measure_consistency hy
  have eva_108 : ∀ i, eval_integral_coordinates L u₀ (l i) ≠ 0 ∧ eval_integral_coordinates L u₀ (r i) ≠ 0 := by
    intro i
    have h := Finset.prod_ne_zero_iff.mp (by rwa [h_loc_22225, map_prod] at h_loc_16678) i (Finset.mem_univ _)
    rw [map_mul] at h
    have h_loc_9490 := IsFractionRing.injective (𝓞 L) L
    exact ⟨(map_ne_zero_iff _ h_loc_9490).mpr (left_ne_zero_of_mul h),
      (map_ne_zero_iff _ h_loc_9490).mpr (right_ne_zero_of_mul h)⟩
  refine ⟨u₀, n, form_nonneg_of_mem, ?_, fun i => ?_⟩
  · refine h_loc_25213.trans ?_
    rw [Fintype.card_sum]
    have h1 : ((Fintype.card ι + Fintype.card ι : ℕ) : ℝ) ≤ 2 * t := by
      exact_mod_cast (by omega : Fintype.card ι + Fintype.card ι ≤ 2 * t)
    have h2 : (finrank ℚ L : ℝ) ≤ t := by exact_mod_cast h_le_2284
    have h3 : 2 * (t : ℝ) * t ≤ M ^ 3 := by
      have : 0 ≤ M ^ 3 - 2 * (t : ℝ) * t := by rw [hM]; ring_nf; positivity
      linarith
    calc ((Fintype.card ι + Fintype.card ι : ℕ) : ℝ) * (finrank ℚ L * H')
        ≤ (2 * t) * (t * H') := by gcongr
      _ = (2 * t * t) * M ^ 6 * (1 + H) := by rw [h_le_7456]; ring
      _ ≤ M ^ 3 * M ^ 6 * (1 + H) := by gcongr
      _ = (t + 2) ^ 9 * (1 + H) := by rw [hM]; ring
  · rw [hrel i, Polynomial.leadingCoeff_map_of_injective hinj,
      Polynomial.integralNormalization_map _ _ ((map_ne_zero_iff _ hinj).mpr (hlo_200 i))]
    obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (Φ i)
      (Polynomial.derivative (Φ i)) le_rfl le_rfl (Or.inl (by rw [h_cont_57]; have := h_loc_13041 i; omega))
    refine ⟨(Polynomial.monic_integralNormalization (hP0 i)).map _, ?_,
      ⟨integral_polynomial_of_map _, fun k => by rw [Polynomial.coeff_map]; exact integral_polynomial_of_map _⟩, ?_,
      ⟨p.map (MvPolynomial.map (integers_to_algebraic_numbers L)), q.map (MvPolynomial.map (integers_to_algebraic_numbers L)),
        MvPolynomial.map (integers_to_algebraic_numbers L) (r i), fun k => ⟨?_, ?_⟩, ?_, ?_⟩⟩
    · exact Polynomial.natDegree_map_le.trans
        (by rw [Polynomial.natDegree_integralNormalization]; exact h_le_7579 i)
    · rw [map_eval_integral_coordinates]
      exact h_arg_9832 (Sum.inl i) (eva_108 i).1
    · rw [Polynomial.coeff_map]; exact integral_polynomial_of_map _
    · rw [Polynomial.coeff_map]; exact integral_polynomial_of_map _
    · have := congrArg (Polynomial.map (MvPolynomial.map (integers_to_algebraic_numbers L))) e
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at this
      rw [Polynomial.derivative_map, ← this]
      ring
    · rw [map_eval_integral_coordinates]
      exact h_arg_9832 (Sum.inr i) (eva_108 i).2

end NumberFieldEmbeddings_1.RelativeForm_1
