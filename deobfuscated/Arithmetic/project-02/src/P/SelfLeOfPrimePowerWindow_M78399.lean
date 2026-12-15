module
public import P.PrimeWindowStrictlyIncreases_M00780
public import P.AlgebraicSizeOfBoundedFamily_M33764
public import P.LogHeightNormalizedCoordinates_M25733
public import P.SpecialisesWithPolynomialInverse_M38101
public import P.CoordinateConditionIff_M47074
public import P.TranslatedVariableMemSubring_M57528
public import P.ExistsChartForParameterFiber_M33429
import P.ExistsAnalyticInverseAdd_M16151

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

private theorem self_le_of_prime_power_window_1 {G : ℕ → ℕ} (h_loc_21843 : Num_100 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (h_loc_21843.2 b)

private theorem apply_le_iterate_bound {G : ℕ → ℕ} (h_loc_21843 : Num_100 G) (m : ℕ) : G m ≤ EffectiveForm_1.iterate_bound G m := by
  have h : m ≤ EffectiveForm_1.size_parameter m :=
    (Nat.le_add_right m 2).trans (Nat.le_self_pow (by positivity) _)
  exact h_loc_21843.1 (h.trans ((self_le_of_prime_power_window_1 h_loc_21843 _).trans (self_le_of_prime_power_window_1 h_loc_21843 _)))

private theorem constant_coeff_aeval_3 {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (p : MvPolynomial ι ℤ) :
    MvPowerSeries.constantCoeff (aeval w p) = aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hw0]

private theorem aeval_algebra_map {ι R K : Type} [CommRing R] [Algebra ℤ R] [CommRing K]
    [Algebra R K] (w : ι → R) (p : MvPolynomial ι ℤ) :
    aeval (fun i => algebraMap R K (w i)) p = algebraMap R K (aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem homogeneous_family_extension_bound {G : ℕ → ℕ} (h_loc_21843 : Num_100 G) (h_loc_2020 : Pol_100.EquivariantRadialContraction G) {k : Type}
    [Field k] [NumberField k] {r : ℕ} {h_arg_4678 : Type} {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k}
    (ω : HomogeneousMatrixFamily ρ) {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F)
    {ι : Type} [Fintype ι] (T : Finset ι) (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : polynomial_coordinate_family_condition T coordinate_polynomials_1 x) (m : ℕ) (hm : ∀ i ∉ T, Bounded_1 m (coordinate_polynomials_1 i)) (hcard : Fintype.card ι ≤ m)
    (definable_exists_of_reindexing : Fin (r + 1) → ι) (hxc : ∀ l, x (definable_exists_of_reindexing l) = z l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) (Z : PointedFieldExtension k r)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (h_loc_16558 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (definable_exists_of_reindexing l))) (I₀ : Fin Z.n → Fin ω.g)
    (h_loc_8869 : Fintype.card (Fin Z.n → Fin ω.g) ≤ EffectiveForm_1.size_parameter m) (BoundedTranscendenceData : MvPolynomial ι ℤ)
    (h_loc_19869 : aeval x BoundedTranscendenceData ≠ 0) (P : (Fin Z.n → Fin ω.g) → MvPolynomial ι ℤ)
    (hP : ∀ I, Bounded_1 (EffectiveForm_1.size_parameter m) (P I))
    (hPe : ∀ I, e (Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i)) I) *
      algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w BoundedTranscendenceData) ^ Z.n =
        algebraMap _ _ (aeval w (P I)))
    (hI₀ : Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i)) I₀ ≠ 0) (hP₀ : aeval x (P I₀) ≠ 0)
    (halg : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i)) I / Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i)) I₀))
        (Z.ξ l))
    (stable_subspace_of_commuting_span : ¬ Exceptional_1 (G (EffectiveForm_1.growth_step G m)) fun t : T => x t) (l : Fin (r + 1)) :
    logHeight₁ (z l) ≤
      (EffectiveForm_1.iterate_bound G m + 1) * (logHeight (fun I => aeval x (P I)) + 2 * finrank ℚ F) := by
  classical
  have : CharZero (FractionRing (MvPowerSeries T F)) :=
    charZero_of_injective_algebraMap (R := F) (RingHom.injective _)
  have h_loc_22492 := h_loc_2020.exists_bounded_rational_representation
  have hlo_138 := h_loc_2020.dependent
  have h_loc_23042 := h_loc_2020.norm
  have h_mem_1411 := h_loc_2020.quotient_jacobian_relation
  set M := Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i)) with hM
  set W : ι → FractionRing (MvPowerSeries T F) := fun i => algebraMap _ _ (w i) with h_loc_14994
  have hWp := fun p : MvPolynomial ι ℤ =>
    aeval_algebra_map (K := FractionRing (MvPowerSeries T F)) w p
  have hinj := IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  have hD : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w BoundedTranscendenceData) ≠ 0 := by
    refine (map_ne_zero_iff _ hinj).2 fun h => h_loc_19869 ?_
    rw [← constant_coeff_aeval_3 x w hw0, h, map_zero]
  have he : Function.Injective e := e.toRingHom.injective
  set a : (Fin Z.n → Fin ω.g) → FractionRing (MvPowerSeries T F) := fun I =>
    algebraMap _ _ (aeval w (P I)) / algebraMap _ _ (aeval w (P I₀)) with h_loc_17518
  have h_ne_zero_230 : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w (P I₀)) ≠ 0 := by
    rw [← hPe I₀]
    exact mul_ne_zero ((map_ne_zero_iff _ he).2 hI₀) (pow_ne_zero _ hD)
  have haM : ∀ I, a I = e (M I / M I₀) := fun I => by
    simp only [h_loc_17518, ← hPe, map_div₀]
    exact mul_div_mul_right _ _ (pow_ne_zero _ hD)
  have ha : ∀ I, Quo_100 (EffectiveForm_1.size_parameter m) W (a I) := fun I =>
    ⟨P I, P I₀, hP I, hP I₀, fun h => h_ne_zero_230 ((hWp _).symm.trans h),
      ((congrArg (· * a I) (hWp (P I₀))).trans (mul_div_cancel₀ _ h_ne_zero_230)).trans (hWp (P I)).symm⟩
  let E : FinitelyIndexedField :=
    { K := FractionRing (MvPowerSeries T F), τ := T, y := fun t => W t,
      indep := by
        convert translated_variable_mem_subring (T := T) (F := F) (fun t => x t) using 1
        all_goals first
          | exact Subsingleton.elim _ _
          | (funext t; simp only [h_loc_14994, h_mem_1890]) }
  have h_loc_13771 : ∀ l, Alg_102 (G m) E.y (W l) :=
    h_mem_1411 m ι (FractionRing (MvPowerSeries T F)) T coordinate_polynomials_1 W hcard hm (by
      convert formal_coordinate_solution_of_constant_terms T coordinate_polynomials_1 x hx w hw0 hw using 1
      exact Subsingleton.elim _ _)
  have h_loc_18858 : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) (W (definable_exists_of_reindexing l)) := by
    let φ := e.toRingHom.toRatAlgHom
    have is_unit_of_matrix_base_change : (IntermediateField.adjoin ℚ (Set.range fun I => M I / M I₀)).map φ =
        IntermediateField.adjoin ℚ (Set.range a) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      congr 2
      funext I
      exact (haM I).symm
    have h := (halg l).ringHom_of_comp_eq
      ((IntermediateField.adjoin ℚ (Set.range fun I => M I / M I₀)).equivMap φ) e
      (AlgEquiv.injective _) (RingHom.ext fun _ => rfl)
    rw [is_unit_of_matrix_base_change, h_loc_16558 l] at h
    exact h
  have hτ : Fintype.card E.τ ≤ m :=
    (Fintype.card_le_of_injective (Subtype.val : T → ι) Subtype.val_injective).trans hcard
  obtain ⟨L, A, hL, hA, hlead, hrel⟩ :=
    algebraic_size_transfer h_loc_21843 h_loc_22492 hlo_138 E W m hτ h_loc_13771 h_loc_8869 a ha (W (definable_exists_of_reindexing l)) (h_loc_13771 (definable_exists_of_reindexing l)) h_loc_18858
  have hspec := specialises_with_polynomial_inverse w x hw0 P (P I₀) hP₀
  have h_loc_10905 : aeval (fun I => aeval x (P I) / aeval x (P I₀)) (A (Fin.last L)) ≠ 0 :=
    algebraic_size_of_bounded_family h_loc_21843 h_loc_23042 E W Subtype.val rfl a m
      (fun j => Alg_102.mono (apply_le_iterate_bound h_loc_21843 m) (h_loc_13771 j))
      (fun j => quotient_size_coordinate_bound h_loc_21843 h_loc_22492 E W m h_loc_13771 a ha j)
      (A (Fin.last L)) (hA _) hlead x _ hspec stable_subspace_of_commuting_span
  have h_loc_14739 : ∑ j, aeval (fun I => aeval x (P I) / aeval x (P I₀)) (A j) * z l ^ (j : ℕ) = 0 := by
    let R : MvPolynomial (ι ⊕ (Fin Z.n → Fin ω.g)) ℤ :=
      ∑ j, rename Sum.inr (A j) * X (Sum.inl (definable_exists_of_reindexing l)) ^ (j : ℕ)
    have h2 := hspec R (by
      simp only [R, map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_inl,
        Sum.elim_comp_inr]
      exact hrel)
    simp only [R, map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_inl,
      Sum.elim_comp_inr] at h2
    rw [← hxc]
    exact h2
  have scaled_root_bound := height_bound_of_normalized_root A hA (fun I => aeval x (P I)) I₀ hP₀ (z l) h_loc_10905 h_loc_14739
  have hh := logHeight_nonneg (fun I => aeval x (P I))
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have exh_100 : Real.log ((L : ℝ) + 1) ≤ EffectiveForm_1.iterate_bound G m := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L + 1 by positivity)
    have hL' : (L : ℝ) ≤ EffectiveForm_1.iterate_bound G m := by exact_mod_cast hL
    linarith
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hS : (0 : ℝ) ≤ EffectiveForm_1.iterate_bound G m := Nat.cast_nonneg _
  have h1 : (finrank ℚ F : ℝ) * Real.log (L + 1) ≤ finrank ℚ F * EffectiveForm_1.iterate_bound G m :=
    mul_le_mul_of_nonneg_left exh_100 hd
  have h2 : (EffectiveForm_1.iterate_bound G m : ℝ) * finrank ℚ F * Real.log 2 ≤ EffectiveForm_1.iterate_bound G m * finrank ℚ F :=
    mul_le_of_le_one_right (mul_nonneg hS hd) h_loc_5194
  nlinarith

end Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
