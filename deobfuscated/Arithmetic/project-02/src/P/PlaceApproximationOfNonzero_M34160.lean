import P.IsMeromorphicUnitAtCusp_M10354
import P.RegularAwayFromPoleCriterion_M17263
import P.PrimeSpecializationOfUniformizer_M86727

noncomputable section
namespace w_arith.SmoothCurve_1.SublatticeShiftAndTailConditions
open PolynomialLinearAlgebra_1 Module NumberField valuation_operator_compatibility.LocalGermData SmoothCurve_1.CyclicInvariantDivisor valuation_property_2
open LaurentSeries (derivative)
open scoped LaurentSeries

private theorem place_approximation_of_nonzero {F : Type} [Field F] [NumberField F] {g n m : ℕ} {A : Subalgebra F F⸨X⸩}
    {χ : Fin n → A →ₐ[F] F} {h c : ℝ} (hh : character_height_bound g χ h) (a : InfinitePlace F → F)
    (a' : FinitePlace F → F) (ha : ∀ v, a v ≠ 0) (ha' : ∀ v, a' v ≠ 0)
    (hinf : ∀ (E : Type) [Field E] [Algebra F E] (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E),
      laurent_embedding_bound_1 g χ (InfinitePlace.mk σ).1 ι μ →
        ‖σ (μ ^ m * algebraMap F E (a (InfinitePlace.mk (σ.comp (algebraMap F E)))))‖ ≤ c)
    (hfin : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (v : FinitePlace F) (w : FinitePlace E)
      (ι : A →ₐ[F] E⸨X⸩) (μ : E), (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → laurent_embedding_bound_1 g χ w.1 ι μ →
        w (μ ^ m * algebraMap F E (a' v)) ≤ 1)
    (h_arg_10567 : {v : FinitePlace F | v (a' v) ≠ 1}.Finite) :
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤
      m * h + finrank ℚ F * Real.log c := by
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, h_loc_19258, hsum⟩ := hh
  obtain ⟨h_loc_19043, r, hr, h_arg_7379⟩ := DifferentialExactness.marked_subalgebra_family_of_reduction F E
  have hI : ∀ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      (a (w.comap (algebraMap F E)))) ≤ w.mult * (Real.log c - m * Real.log (w (μ w))) := by
    intro w
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨ι, hι⟩ := hμ w
    have hσ : InfinitePlace.mk (w.embedding.comp (algebraMap F E)) = w.comap (algebraMap F E) := by
      rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
    have hdisc : laurent_embedding_bound_1 g χ (InfinitePlace.mk w.embedding).1 ι (μ w) := by rwa [InfinitePlace.mk_embedding]
    have hb := hinf E w.embedding ι (μ w) hdisc
    rw [hσ, map_mul, map_pow, norm_mul, norm_pow, InfinitePlace.norm_embedding_eq,
      InfinitePlace.norm_embedding_eq] at hb
    have h1 : 0 < w (μ w) := InfinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E (a (w.comap (algebraMap F E)))) :=
      InfinitePlace.pos_iff.2 ((map_ne_zero _).2 (ha _))
    have hl := Real.log_le_log (by positivity) hb
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow] at hl
    rw [InfinitePlace.comap_apply]
    linarith
  have hF : ∀ w : FinitePlace E, Real.log (w (algebraMap F E (a' (r w)))) ≤ -(m * Real.log (w (ν w))) := by
    intro w
    obtain ⟨ι, hι⟩ := hν w
    have hb := hfin E (r w) w ι (ν w) (fun x => hr w x) hι
    have h1 : 0 < w (ν w) := FinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E (a' (r w))) := FinitePlace.pos_iff.2 ((map_ne_zero _).2 (ha' _))
    have hb' : w (ν w) ^ m * w (algebraMap F E (a' (r w))) ≤ 1 := by
      simpa only [show ∀ x : E, w x = w.1 x from fun _ => rfl, map_mul, map_pow] using hb
    have hl := Real.log_le_log (by positivity) hb'
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow, Real.log_one] at hl
    linarith
  obtain ⟨hfinite, hfeq⟩ := h_arg_7379 a' h_arg_10567
  have hsupp : ∀ {ι : Type} (f : ι → ℝ) (s : Set ι), s.Finite → (∀ i ∉ s, f i = 0) →
      Function.HasFiniteSupport f := fun f s hs hf =>
    hs.subset (Function.support_subset_iff'.2 hf)
  have h_loc_16302 : ∑ᶠ w : FinitePlace E, Real.log (w (algebraMap F E (a' (r w)))) ≤
      -(m * ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) := by
    rw [mul_finsum, ← finsum_neg_distrib]
    refine finsum_le_finsum (hsupp _ _ hfinite fun w hw => ?_) (hsupp _ _ h_loc_19258 fun w hw => ?_) hF
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
  have h_loc_17628 : ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      (a (w.comap (algebraMap F E)))) ≤
      Real.log c * finrank ℚ E - m * ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) := by
    refine (Finset.sum_le_sum fun w _ => hI w).trans_eq ?_
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have h_loc_15794 := h_loc_19043 fun v => Real.log (v (a v))
  have exists_weighted_homogeneous_monic_relation : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E, Nat.cast_mul]
  have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 Module.finrank_pos
  have h_le_3312 : (m : ℝ) * -(∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) +
      ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ m * (finrank F E * h) :=
    mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m)
  rw [exists_weighted_homogeneous_monic_relation] at h_loc_17628
  refine le_of_mul_le_mul_left ?_ hpos
  linarith

theorem field_extension_of_arithmetic_bounds : WittHomogeneityHypotheses → number_field_absolute_value_condition_16 → absolute_height_condition_3 → local_absolute_value_bound_1 → strict_power_series_frobenius_lift → curve_section_condition := by
  intro hK hE h_loc_3728 h_loc_14536 scaled_ball_mean_le_integral g n hg m M N hm
  have hG := hK.toValuationChainHypotheses
  obtain ⟨c, -, hc⟩ := scaled_ball_mean_le_integral g m M N hg
  refine ⟨Real.log c, fun F₀ F _ _ _ _ _ P σ h hgen hh => ?_⟩
  obtain ⟨j₀, hj⟩ := (hG.valuation_field_data F₀ P.C).1 P.x
  obtain ⟨hA, I, hI, h0, -, -⟩ := hG.field_property F₀ P j₀ hj
  have := valuation_operator_compatibility.CartierDivisor.integer_integrality_property hG.cells F₀ _ _ I hA h0
  obtain ⟨i, j, L, χ, -, hχ, hk⟩ := exists_injective_series_parameters hG hE σ hj hI
  have weight_difference_bound : DifferentialExactness.laurent_subalgebra_condition g (regular_away_from_pole_algebra j) := by
    rw [L.ring, ← hgen]
    exact (model_lifting_principles_1.absolute_value_compatibility_3 hG.cells DifferentialExactness.marked_subalgebra_family_of_reduction F₀ F _ 0 _ Fin.elim0 hA.2).1
  have curve_chart_of_generic_point := marked_subalgebra_extension_bound DifferentialExactness.marked_subalgebra_family_of_reduction L.ring hA.2.1 hk (hh.2 j₀ I (hgen ▸ hg) hj hI)
  rw [hgen] at curve_chart_of_generic_point
  have computable_pred_forall_finite : global_absolute_value_condition_7 := model_lifting_principles_1.absolute_value_condition_49 (DifferentialExactness.projective_matrix_criterion Genus_1.OppositeUnipotentFactorization.eli_100) DifferentialExactness.local_absolute_value_bound_holds_1
    model_lifting_principles_1.field_condition_13 model_lifting_principles_1.clear
  rw [σ.divisor]
  have h_mem_1663 : IsFunctionField_1 F σ.C.field := (hG.words' F σ.C).1
  obtain ⟨-, e, lie_bracket_eq_zero_of_ne⟩ := hG.dedekind_domain_data_1 F σ.C
  have he : ∀ x, (e x).1.toSubring = localRing_1 x := fun x => (lie_bracket_eq_zero_of_ne x).1
  have hPx := hG.geometric_field_condition_2 F σ.C σ.x j L.above
  let Q : Fin n → ValuationSubring σ.C.field := fun i => (e (σ.y i).exists_balanced_affine_rescaling).1
  have hPc : ∀ i, Over F (Q i) ∧ ∀ f (c : regular_away_from_pole_algebra j), j f = c.1 →
      (Q i).valuation (f - algebraMap F σ.C.field (χ i c)) < 1 := fun i =>
    ⟨(e (σ.y i).exists_balanced_affine_rescaling).2, fun f c hf => valuation_lt_one_of_regular e he _ (hχ i f c hf)⟩
  have mat_106 := mem_differential_space_iff e he (fun i => (σ.y i).exists_balanced_affine_rescaling) m
  intro t s a s' a' ht hs hs' hfin
  have mem_base_of_mem_dvr_localizations := (hPx.1 t).1 ht
  obtain ⟨hw0, hw, hwc, hc0⟩ := derivative_pow_of_order_one (F := F) mem_base_of_mem_dvr_localizations m
  have h_loc_16547 : Transcendental F t := by
    intro halg
    obtain ⟨b, rfl⟩ := h_mem_1663.2 t halg
    have := weight_difference_bound.1 _ ((regular_away_from_pole_algebra j).algebraMap_mem b)
    rw [AlgHom.commutes] at mem_base_of_mem_dvr_localizations
    omega
  have h_loc_2934 := h_loc_14536 F σ.C.field h_mem_1663 j t m ⟨t, mem_base_of_mem_dvr_localizations⟩ h_loc_16547 hm n χ Q hPc
  have h_loc_24578 := h_loc_3728 F σ.C.field h_mem_1663 j t m ⟨t, mem_base_of_mem_dvr_localizations⟩ h_loc_16547 hm
  have key : ∀ (g : σ.C.field) (b : F), regular_at_point σ.x.exists_balanced_affine_rescaling (g - algebraMap F _ b) →
      (j g * derivative F (j t) ^ m).coeff 0 = b * (j t).coeff 1 ^ m := by
    intro g b wed_100
    obtain ⟨h1, h2⟩ := (hPx.2 g b).1 wed_100
    rw [(product_coeff_of_nonneg_order hw0 hw h1).2, hwc, h2]
  have hle := place_approximation_of_nonzero (m := m) (c := c) curve_chart_of_generic_point (fun v => a v * (j t).coeff 1 ^ m) (fun v => a' v * (j t).coeff 1 ^ m)
    (fun v => mul_ne_zero (hs v).1.2.2 (pow_ne_zero _ hc0)) (fun v => mul_ne_zero (hs' v).1.2.2 (pow_ne_zero _ hc0))
    (fun E _ _ ρ ι μ hd => by
      rw [← key _ _ (hs _).1.2.1]
      exact hc F _ h_mem_1663 E j n χ ρ ι μ _ t mem_base_of_mem_dvr_localizations weight_difference_bound hd ((h_loc_2934 _).2 ⟨_, rfl, (mat_106 _).1 (hs _).1.1⟩) ((hs _).2 _ rfl))
    (fun E _ _ _ v w ι μ hvw hd => by
      rw [← key _ _ (hs' v).1.2.1]
      exact computable_pred_forall_finite F E g n m _ χ v.1 w ι μ _ hg hm weight_difference_bound hvw hd ((h_loc_2934 _).2 ⟨_, rfl, (mat_106 _).1 (hs' v).1.1⟩)
        ((h_loc_24578 v.1 (s' v)).2 (hs' v).2))
    ((finite_nonunit_places_mul_pow_iff hc0 m a').2 hfin)
  rw [infinite_place_log_sum hc0 m a a' (fun v => (hs v).1.2.2) (fun v => (hs' v).1.2.2) hfin] at hle
  refine hle.trans_eq ?_
  rw [← Module.finrank_mul_finrank ℚ F₀ F, Nat.cast_mul]
  ring

end w_arith.SmoothCurve_1.SublatticeShiftAndTailConditions
