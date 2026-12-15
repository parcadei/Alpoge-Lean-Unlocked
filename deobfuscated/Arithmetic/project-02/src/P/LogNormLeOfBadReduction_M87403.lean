import P.ModelLiftingPrinciples_M83199

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.FinitePlaceValuation

private lemma exists_integer_valuation {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {D : F} (hD : D ≠ 0) :
    ∃ k : ℤ, w D = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).mpr hD)]
  exact ⟨_, by rw [NNReal.coe_zpow]; rfl⟩

private lemma place_map_eq_pow {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) (wed_100 : v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w}) (D : F) :
    v (algebraMap F E D) = w D ^ (v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)) := by
  obtain ⟨w', hw', hvw⟩ := wed_100
  rw [Set.mem_singleton_iff] at hw'
  subst hw'
  have : v.maximalIdeal.asIdeal.LiesOver w'.maximalIdeal.asIdeal := ⟨hvw.symm⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w'.maximalIdeal v.maximalIdeal D
  have e1 : FinitePlace.equivHeightOneSpectrum.symm v.maximalIdeal = v := by
    rw [Equiv.symm_apply_eq]; rfl
  have e2 : FinitePlace.equivHeightOneSpectrum.symm w'.maximalIdeal = w' := by
    rw [Equiv.symm_apply_eq]; rfl
  rw [e1, e2] at h
  exact h


theorem sum_log_above_eq_finrank_mul_log {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (D : F) :
    ∑ᶠ v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w}, Real.log (v (algebraMap F E D)) = finrank F E * Real.log (w D) := by
  set p := w.maximalIdeal.asIdeal
  let h : Ideal (𝓞 E) → ℝ := fun q => ((q.ramificationIdx (𝓞 F) * q.inertiaDeg (𝓞 F) : ℕ) : ℝ) * Real.log (w D)
  have rational_function_derivation_identity : ∑ᶠ v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w}, Real.log (v (algebraMap F E D)) =
      ∑ᶠ q ∈ p.primesOver (𝓞 E), h q := by
    refine finsum_mem_eq_of_bijOn (fun v : FinitePlace E => v.maximalIdeal.asIdeal) ⟨?_, ?_, ?_⟩ ?_
    · intro v wed_100
      obtain ⟨w', hw', hvw⟩ := wed_100
      rw [Set.mem_singleton_iff] at hw'
      subst hw'
      exact ⟨v.maximalIdeal.isPrime, ⟨hvw.symm⟩⟩
    · intro v₁ _ v₂ _ h12
      exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext h12)
    · intro q hq
      obtain ⟨hqp, h_loc_8304⟩ := hq
      have eva_108 : q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot q
      refine ⟨FinitePlace.mk ⟨q, hqp, eva_108⟩, ?_, ?_⟩
      · refine ⟨w, rfl, ?_⟩
        rw [FinitePlace.maximalIdeal_mk]
        exact h_loc_8304.over.symm
      · simp [FinitePlace.maximalIdeal_mk]
    · intro v wed_100
      rw [place_map_eq_pow w v wed_100 D, Real.log_pow]
  rw [rational_function_derivation_identity, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  simp only [h, ← Finset.sum_mul]
  congr 1
  rw [← Nat.cast_sum]
  have := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 E)
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E]
  exact_mod_cast this

private lemma one_lt_abs_norm_maximal_ideal_1 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) :
    (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

theorem log_norm_le_of_bad_reduction {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (D : F) (hD : D ≠ 0)
    (h : w D < 1) : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w D) := by
  obtain ⟨k, hk⟩ := exists_integer_valuation w hD
  have hN := one_lt_abs_norm_maximal_ideal_1 w
  rw [hk] at h ⊢
  have hk' : k < 0 := by
    by_contra hc
    push Not at hc
    exact absurd h (not_lt.mpr (one_le_zpow₀ hN.le hc))
  rw [Real.log_zpow]
  have val_151 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  have hl : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_pos hN
  nlinarith

theorem twice_log_norm_le_neg_log_product {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (s t : F) (hs0 : s ≠ 0)
    (exc_101 : t ≠ 0) (hs : w s < 1) (ht : w t < 1) :
    2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w (s * t)) := by
  have h1 := log_norm_le_of_bad_reduction w s hs0 hs
  have h2 := log_norm_le_of_bad_reduction w t exc_101 ht
  have hs' : w s ≠ 0 := (FinitePlace.pos_iff.mpr hs0).ne'
  have ht' : w t ≠ 0 := (FinitePlace.pos_iff.mpr exc_101).ne'
  rw [map_mul, Real.log_mul hs' ht']
  linarith

private lemma nat_cast_le_one_of_nonarchimedean_2 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (k : ℕ) :
    w (k : F) ≤ 1 := by
  have := FinitePlace.norm_le_one (K := F) w.maximalIdeal (k : 𝓞 F)
  rw [FinitePlace.norm_embedding_eq] at this
  simpa using this

theorem finite_place_weight_nat_le {F : Type} [Field F] [NumberField F] (k : ℕ) (hk : 0 < k) :
    finite_place_set_weight {w : FinitePlace F | w (k : F) ≠ 1} ≤ finrank ℚ F * Real.log k := by
  have matrix_comparison_of_local_data : (k : F) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace F => w (k : F)).Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) matrix_comparison_of_local_data
  set T := hfin.toFinset
  have hmem : ∀ w, w ∈ T ↔ w (k : F) ≠ 1 := by
    intro w; simp [T, Set.Finite.mem_toFinset, Function.mem_mulSupport]
  have hST : {w : FinitePlace F | w (k : F) ≠ 1} = (T : Set (FinitePlace F)) := by
    ext w; simp [hmem]
  have height_bound_prod : ∏ w ∈ T, w (k : F) = ((|Algebra.norm ℚ (k : F)|⁻¹ : ℚ) : ℝ) := by
    rw [← FinitePlace.prod_eq_inv_abs_norm matrix_comparison_of_local_data]
    refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
    intro w hw; exact (hmem w).mpr hw
  have hnorm : Algebra.norm ℚ (k : F) = (k : ℚ) ^ finrank ℚ F := by
    rw [show (k : F) = algebraMap ℚ F k by simp, Algebra.norm_algebraMap]
  have exh_100 : ∑ w ∈ T, Real.log (w (k : F)) = -(finrank ℚ F * Real.log k) := by
    rw [← Real.log_prod (fun w _ => (FinitePlace.pos_iff.mpr matrix_comparison_of_local_data).ne'), height_bound_prod, hnorm]
    push_cast
    rw [abs_of_nonneg (by positivity), Real.log_inv, Real.log_pow]
  unfold finite_place_set_weight
  rw [hST, finsum_mem_coe_finset]
  have : ∀ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w (k : F)) := by
    intro w hw
    refine log_norm_le_of_bad_reduction w _ matrix_comparison_of_local_data (lt_of_le_of_ne (nat_cast_le_one_of_nonarchimedean_2 w k) ?_)
    exact (hmem w).mp hw
  calc ∑ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
      ≤ ∑ w ∈ T, -Real.log (w (k : F)) := Finset.sum_le_sum this
    _ = finrank ℚ F * Real.log k := by rw [Finset.sum_neg_distrib, exh_100, neg_neg]

private lemma place_under_extension_unique {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {w₁ w₂ : FinitePlace F} {v : FinitePlace E} (h₁ : v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w₁})
    (h₂ : v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w₂}) : w₁ = w₂ := by
  obtain ⟨a, ha, h1⟩ := h₁
  obtain ⟨b, hb, h2⟩ := h₂
  rw [Set.mem_singleton_iff] at ha hb
  subst ha
  subst hb
  exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext (h1.symm.trans h2))

theorem finsum_partition_by_restriction {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (exists_lift_of_coeff_mem_range : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) (f : FinitePlace E → ℝ) (hf : (Function.support f).Finite) :
    ∑ᶠ v, f v = ∑ᶠ w : FinitePlace F, ∑ᶠ v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w}, f v := by
  classical
  have hex : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w} := by
    intro v
    have wed_100 : v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E (Set.univ : Set (FinitePlace F)) := by
      rw [(exists_lift_of_coeff_mem_range.2.2.1 F E).1]; trivial
    obtain ⟨w, -, hw⟩ := wed_100
    exact ⟨w, w, rfl, hw⟩
  choose π hπ using hex
  have h_loc_11385 : ∀ w, DenseRationalPlaceSystem.exists_field_extension_of_integral E {w} = {v | π v = w} := by
    intro w; ext v; constructor
    · intro wed_100; exact place_under_extension_unique (hπ v) wed_100
    · intro wed_100
      simp only [Set.mem_ofPred_eq] at wed_100
      rw [← wed_100]; exact hπ v
  set T := hf.toFinset
  have hsub : Function.support f ⊆ (T : Set (FinitePlace E)) := by
    intro v wed_100; simpa [T] using wed_100
  have hinner : ∀ w, ∑ᶠ v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w}, f v = ∑ v ∈ T with π v = w, f v := by
    intro w
    rw [h_loc_11385 w, finsum_mem_def, finsum_eq_sum_of_support_subset _ (s := T), Finset.sum_filter]
    · rfl
    · intro v wed_100
      refine hsub fun h0 => wed_100 ?_
      simp [Set.indicator_apply, h0]
  simp_rw [hinner]
  rw [finsum_eq_sum_of_support_subset _ (s := T.image π), finsum_eq_sum_of_support_subset f hsub]
  · convert (Finset.sum_fiberwise_of_maps_to (fun v wed_100 => Finset.mem_image_of_mem π wed_100) (f := f)).symm
  · intro w hw
    by_contra hn
    apply hw
    refine Finset.sum_eq_zero fun v wed_100 => ?_
    rw [Finset.mem_filter] at wed_100
    exact absurd (wed_100.2 ▸ Finset.mem_image_of_mem π wed_100.1) hn

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.FinitePlaceValuation
