module
public import P.GeneratedCotangentOfHomogeneousSystem_M31510
public import P.CoordinateHeightNonneg_M26918
public import P.FiniteMulSupportMaxOne_M44734
public import P.HeightBoundOfAuxiliaryEstimates_M23074
public import P.Specialise_M96793
public import P.ExistsChartForParameterFiber_M33429
public import P.LeSizeParameter_M94570
public import P.BoundedCoordinateSubstitution_M65203
public import P.ConstantCoeffAevalRatMvPolynomial_M34214
public import P.AevalEqOfCoordinateEq_M51630
public import P.SelfLeOfPrimePowerWindow_M78399
public import P.NatAbsCoeffLeOfUnitTorusBound_M68039
public import P.PowerSeriesCoordinateSpecialization_M11162
public import P.HeightBoundOfAuxiliaryEstimates_M00606
public import P.LogHeightLeSumLogHeight_M61191
import P.AdjoinEqTopOfConsecutiveOrders_M71365

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial GeneratedCotangent_1

private theorem constant_coeff_aeval_mv_polynomial {R S σ τ : Type} [CommSemiring R]
    [CommSemiring S] [Algebra R S] (u : σ → MvPowerSeries τ S) (p : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (aeval u p) =
      aeval (fun l => MvPowerSeries.constantCoeff (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem faltings_coset_bound_specialization {G : ℕ → ℕ} (h_loc_21843 : w_arith.V.EffectiveForm_1.Num_100 G)
    (h_loc_2020 : w_arith.V.EffectiveForm_1.Pol_100.EquivariantRadialContraction G) (h_le_5518 : w_arith.V.EffectiveForm_1.uniform_arithmetic_bounds_1 G (w_arith.V.EffectiveForm_1.faltings_coset_bound G))
    {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {h_arg_4678 : Type} [Fintype h_arg_4678]
    {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k}
    (ω : HomogeneousCoefficientSystem ρ) (hD : LogCotangent_1.effective_coset_condition_1 g θ ρ ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1))
    (h_ne_208 : z o = 1) (ho : ω.Λ o = ∅) {ι : Type} [Fintype ι] (T : Finset ι)
    (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T coordinate_polynomials_1 x) (m : ℕ)
    (hm : ∀ i ∉ T, w_arith.V.EffectiveForm_1.Bounded_1 m (coordinate_polynomials_1 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (definable_exists_of_reindexing : Fin (r + 1) → ι) (h_mem_467 : ι) (hxc : ∀ l, x (definable_exists_of_reindexing l) = z l) (h_loc_6906 : x h_mem_467 = algebraMap k F θ)
    (hcov : ∀ i, i = h_mem_467 ∨ ∃ l, i = definable_exists_of_reindexing l)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) (h_loc_4089 : w h_mem_467 = algebraMap F (MvPowerSeries T F) (x h_mem_467))
    (Z : PointedFieldExtension k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (h_mem_190 : Z.o = o) (h_loc_16558 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (definable_exists_of_reindexing l)))
    (h_loc_1763 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (h_loc_1613 : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω.generated_cotangent_of_homogeneous_system a (Z.D i)) I₀ ≠ 0)
    (hnew : ∀ h : MvPolynomial ι ℤ, w_arith.V.EffectiveForm_1.Bounded_1 (EffectiveForm_1.size_parameter m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    (halg : (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω.generated_cotangent_of_homogeneous_system a (Z.D i)) I /
        Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω.generated_cotangent_of_homogeneous_system a (Z.D i)) I₀)) (Z.ξ l)))
    (stable_subspace_of_commuting_span : ¬ w_arith.V.EffectiveForm_1.Exceptional_1 (G (EffectiveForm_1.growth_step G m)) fun t : T => x t) :
    logHeight z ≤ cubic_scaled_iterate_bound G m * ω.filtered_finite_place_log_norm_sum z +
      EffectiveForm_1.iterate_growth_size_bound G (w_arith.V.EffectiveForm_1.faltings_coset_bound G) m (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have house_zero_2 : aeval (fun l => w (definable_exists_of_reindexing l)) (ρ i) = 0 := by
      apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
      rw [← GeneratedCotangent_1.ArithmeticExtensions_2.power_series_coordinate_specialization Z e (fun l => w (definable_exists_of_reindexing l)) h_loc_16558,
        h_loc_1613, map_zero, map_zero]
    have h := congrArg MvPowerSeries.constantCoeff house_zero_2
    rw [constant_coeff_aeval_mv_polynomial, map_zero] at h
    simpa only [hw0, hxc] using h
  have hr : r + 1 ≤ m := hD.generated_cotangent_of_homogeneous_system.succ_rank_le_genus.trans hgm
  have h_le_6218 : ω.g ≤ m := hD.generated_cotangent_of_homogeneous_system.exists_filtration_index.trans hgm
  have hm1 : 1 ≤ m := by omega
  have hn : Z.n ≤ m := by
    have h_loc_12416 := Fintype.card_congr ν
    simp only [Fintype.card_fin, Fintype.card_coe] at h_loc_12416
    have := Finset.card_le_univ T
    omega
  obtain ⟨BoundedTranscendenceData, N, -, hN, h_le_890, hDN⟩ :=
    GeneratedCotangent_1.ArithmeticExtensions_2.bounded_coordinate_substitution T coordinate_polynomials_1 x hx m hm hcard w h_mem_1890 hw
  obtain ⟨P, hP, hPe, hPx⟩ := GeneratedCotangent_1.ArithmeticExtensions_2.effective_coset_coordinate_bound ω.generated_cotangent_of_homogeneous_system hD.generated_cotangent_of_homogeneous_system z o T x m hcard hgm definable_exists_of_reindexing h_mem_467
    hxc h_loc_6906 w hw0 h_loc_4089 Z e ν h_mem_190 h_loc_16558 h_loc_1763 BoundedTranscendenceData N hN hDN
  set Φ := GeneratedCotangent_1.ArithmeticExtensions_2.indexed_vector_family_1 ω.generated_cotangent_of_homogeneous_system z o (GeneratedCotangent_1.ArithmeticExtensions_2.linear_series_coefficient w) definable_exists_of_reindexing ν with hΦ
  have h_ne_zero_52 : aeval w BoundedTranscendenceData ≠ 0 := fun h => h_le_890 (by
    rw [← GeneratedCotangent_1.ArithmeticExtensions_2.constant_coeff_aeval_rat_mv_polynomial x w hw0, h, map_zero])
  have h_loc_2631 : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w (P I₀)) ≠ 0 := by
    rw [← hPe I₀]
    refine mul_ne_zero ((map_ne_zero_iff e (RingHom.injective e.toRingHom)).2 hI₀)
      (pow_ne_zero _ ?_)
    exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPowerSeries T F) _)).2 h_ne_zero_52
  have hP₀ : aeval x (P I₀) ≠ 0 :=
    hnew (P I₀) (hP I₀) (by rwa [← MvPolynomial.aeval_algebraMap_apply] at h_loc_2631)
  have h_mem_2415 : Φ I₀ ≠ 0 := fun h => hP₀ (by rw [hPx I₀, h, mul_zero])
  have hfP : logHeight (fun I => aeval x (P I)) = logHeight Φ := by
    have : (fun I => aeval x (P I)) = aeval x BoundedTranscendenceData ^ Z.n • Φ := by
      funext I
      rw [hPx I, Pi.smul_apply, smul_eq_mul]
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ h_le_890)]
  have h_loc_8869 : Fintype.card (Fin Z.n → Fin ω.g) ≤ EffectiveForm_1.size_parameter m := by
    simpa [Fintype.card_fun] using GeneratedCotangent_1.ArithmeticExtensions_2.pow_le_size_parameter h_le_6218 hn
  have h_loc_18213 := fun l => GeneratedCotangent_1.ArithmeticExtensions_2.homogeneous_family_extension_bound h_loc_21843 h_loc_2020 ω.generated_cotangent_of_homogeneous_system z T coordinate_polynomials_1 x hx m hm
    hcard definable_exists_of_reindexing hxc w hw0 h_mem_1890 hw Z e h_loc_16558 I₀ h_loc_8869 BoundedTranscendenceData h_le_890 P hP hPe hI₀ hP₀ halg stable_subspace_of_commuting_span l
  obtain ⟨μ, hμ0, h_loc_15469, h_arg_11062⟩ := hD.generated_cotangent_of_homogeneous_system.specialization_of_nonzero_coeff
  have hθ : logHeight₁ (algebraMap k F θ) ≤ 2 * ((m : ℝ) + 1) * finrank ℚ F := by
    have h_le_1514 : logHeight₁ (algebraMap k F θ) ≤ 2 * (g + 1) * finrank ℚ F := by
      refine GeneratedCotangent_1.ArithmeticExtensions_2.log_height_root_le_1 μ hμ0 h_loc_15469 _ ?_
      have := MvPolynomial.aeval_algebraMap_apply F (fun _ : Unit => θ) μ
      simp only [Function.comp_def] at this
      rw [this, h_arg_11062, map_zero]
    have h_le_2360 : (g : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hgm 1
    have hd : (0 : ℝ) ≤ finrank ℚ F := by positivity
    nlinarith
  have hframe := Corollaries_1.LogCotangent_1.ArithmeticExtensions_2.homogeneous_family_degree_bound h_le_5518 ω hD z o h_ne_208 ho hz T coordinate_polynomials_1 x hx m hm hcard
    hgm definable_exists_of_reindexing h_mem_467 hxc h_loc_6906 hcov (GeneratedCotangent_1.ArithmeticExtensions_2.linear_series_coefficient w)
    (GeneratedCotangent_1.ArithmeticExtensions_2.linear_coeff_coordinate_shift x w h_mem_1890)
    (fun s i hi => GeneratedCotangent_1.ArithmeticExtensions_2.linear_coeff_of_formal_solution coordinate_polynomials_1 x w hw0 hw s i hi)
    (GeneratedCotangent_1.ArithmeticExtensions_2.normalized_chart_coordinate_bound z o h_ne_208 x definable_exists_of_reindexing hxc w hw0 Z e h_loc_16558 h_loc_1613) ν I₀ h_mem_2415 stable_subspace_of_commuting_span
  have hdisc : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [log_abs_number_field_discr_nonneg_1 F]
  have hsum :
      ∑ l, logHeight₁ (z l) ≤ m * (EffectiveForm_1.iterate_bound G m + 1) * (logHeight Φ + 2 * finrank ℚ F) := by
    calc ∑ l, logHeight₁ (z l)
        ≤ ∑ _l : Fin (r + 1), ((EffectiveForm_1.iterate_bound G m + 1) * (logHeight Φ + 2 * finrank ℚ F) : ℝ) :=
          Finset.sum_le_sum fun l _ => by rw [← hfP]; exact h_loc_18213 l
      _ = (r + 1) * ((EffectiveForm_1.iterate_bound G m + 1) * (logHeight Φ + 2 * finrank ℚ F)) := by simp
      _ ≤ _ := by
          rw [← mul_assoc]
          have hr' : ((r + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hr
          have : (0 : ℝ) ≤ (EffectiveForm_1.iterate_bound G m + 1) * (logHeight Φ + 2 * finrank ℚ F) := by
            positivity
          push_cast at hr'
          nlinarith
  simpa only [EffectiveForm_1.iterate_growth_size_bound, cubic_scaled_iterate_bound] using Corollaries_1.LogCotangent_1.ArithmeticExtensions_2.height_bound_of_auxiliary_estimates
    (R := EffectiveForm_1.iterate_bound G m) (C := w_arith.V.EffectiveForm_1.faltings_coset_bound G (EffectiveForm_1.growth_step G m) (finrank ℚ F)) (d := finrank ℚ F)
    hm1 hdisc (logHeight_nonneg _) (ω.coordinate_height_nonneg z)
    (w_arith.V.PolynomialFieldExtensions.log_height_le_sum_log_height z) hsum hθ
    (by simpa only [EffectiveForm_1.growth_step, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one] using hframe)

end Corollaries_1.LogCotangent_1
