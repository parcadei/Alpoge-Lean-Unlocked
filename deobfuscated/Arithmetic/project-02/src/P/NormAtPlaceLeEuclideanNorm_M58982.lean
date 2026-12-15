import P.ModelLiftingPrinciples_M89658
import P.TraceEqSumInfinitePlaces_M69040
import P.ExistsPlaceNormLePow_M19607
import P.AbsNormLeHousePowFinrank_M70444
import P.InfinitePlaceApplyLeHouse_M73938

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1.local_factor_prime_data_condition
open NumberField NumberField.mixedEmbedding Module w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.homogeneous_opposite_map_criterion
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

def integral_lattice (hR : dedekind_ideal_condition_4) (m : ℕ) : Submodule ℤ (𝓞 F) where
  carrier := {x | ring_element_condition_1 m x}
  add_mem' hx hy := ((hR _ m).2.1 _ _ hx hy).1
  zero_mem' := by simpa using (hR (𝓞 F) m).1 0
  smul_mem' c x hx := by
    change ring_element_condition_1 m (c • x)
    rw [zsmul_eq_mul]
    exact ((hR _ m).2.1 _ _ ((hR _ m).1 c) hx).2.2

def integer_mixed_embedding : 𝓞 F →+ euclidean.mixedSpace F :=
  (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp
    ((mixedEmbedding F).toAddMonoidHom.comp (algebraMap (𝓞 F) F).toAddMonoidHom)

theorem integer_mixed_embedding_apply (a : 𝓞 F) :
    integer_mixed_embedding a = (euclidean.toMixed F).symm (mixedEmbedding F (a : F)) := rfl

private def mixed_space_transform_1 (z : mixedSpace F) : mixedSpace F := (z.1, fun w => (starRingEnd ℂ) (z.2 w) / 2)

private theorem mixed_pairing_transform (z : euclidean.mixedSpace F) (u : mixedSpace F) :
    inner ℝ z ((euclidean.toMixed F).symm u) = mixed_space_pairing F (mixed_space_transform_1 (euclidean.toMixed F z)) u := by
  rw [WithLp.prod_inner_apply]
  simp only [mixed_space_pairing, mixed_space_transform_1, PiLp.inner_apply, real_inner_eq_re_inner]
  simp [euclidean.toMixed]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring

private theorem mixed_pairing_mul_right (u x v : mixedSpace F) :
    mixed_space_pairing F u (x * v) = mixed_space_pairing F (x * u) v := by
  simp only [mixed_space_pairing, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring_nf

omit [NumberField F] in
private theorem mixed_transform_injective : Function.Injective (mixed_space_transform_1 (F := F)) := by
  intro z z' h
  simp only [mixed_space_transform_1, Prod.mk.injEq, funext_iff] at h
  refine Prod.ext (funext h.1) (funext fun w => ?_)
  have := h.2 w
  rw [div_left_inj' two_ne_zero] at this
  exact (starRingEnd ℂ).injective this

private theorem norm_sq_real_complex_places (m : mixedSpace F) :
    ‖(euclidean.toMixed F).symm m‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, ‖m.1 w‖ ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖m.2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]

private theorem mixed_transform_norm_le (z : euclidean.mixedSpace F) :
    ‖(euclidean.toMixed F).symm (mixed_space_transform_1 (euclidean.toMixed F z))‖ ≤ ‖z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  have hz : z = (euclidean.toMixed F).symm (euclidean.toMixed F z) := by simp
  conv_rhs => rw [hz]
  rw [norm_sq_real_complex_places, norm_sq_real_complex_places]
  refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => ?_)
  simp only [mixed_space_transform_1, norm_div, Complex.norm_conj, Complex.norm_two]
  nlinarith [sq_nonneg ‖(euclidean.toMixed F z).2 w‖]

private theorem norm_at_place_le_euclidean_norm (m : mixedSpace F) (w : InfinitePlace F) :
    normAtPlace w m ≤ ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (normAtPlace_nonneg w m) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_real_complex_places]
  by_cases hw : w.IsReal
  · rw [normAtPlace_apply_of_isReal hw]
    exact (Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsReal} => ‖m.1 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨w, hw⟩)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hw']
    exact (Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsComplex} => ‖m.2 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨w, hw'⟩)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem mixed_embedding_mul_norm_le (y m : mixedSpace F) {h : ℝ} (hh : 0 ≤ h)
    (hy : ∀ w, normAtPlace w y ≤ h) :
    ‖(euclidean.toMixed F).symm (y * m)‖ ≤ h * ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hh (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, norm_sq_real_complex_places, norm_sq_real_complex_places, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun w _ => ?_) (Finset.sum_le_sum fun w _ => ?_)
  · rw [Prod.fst_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isReal w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)
  · rw [Prod.snd_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isComplex w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)

theorem house_le_embedding_norm (a : 𝓞 F) : house (a : F) ≤ ‖integer_mixed_embedding a‖ :=
  house_le_of_forall_le fun w => by
    rw [← normAtPlace_apply w (a : F)]
    exact norm_at_place_le_euclidean_norm _ w

theorem embedding_norm_le_finrank_mul_house (a : 𝓞 F) : ‖integer_mixed_embedding a‖ ≤ finrank ℚ F * house (a : F) := by
  have h1 : ‖(euclidean.toMixed F).symm (1 : mixedSpace F)‖ ≤ finrank ℚ F := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_real_complex_places]
    simp only [Prod.fst_one, Prod.snd_one, Pi.one_apply, norm_one, one_pow, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have hc := InfinitePlace.card_add_two_mul_card_eq_rank F
    have hd : 1 ≤ finrank ℚ F := finrank_pos
    have : Fintype.card {w : InfinitePlace F // w.IsReal} + Fintype.card {w : InfinitePlace F // w.IsComplex}
        ≤ finrank ℚ F ^ 2 := by
      unfold InfinitePlace.nrRealPlaces InfinitePlace.nrComplexPlaces at hc
      nlinarith
    exact_mod_cast this
  rw [integer_mixed_embedding_apply, mul_comm]
  have h := mixed_embedding_mul_norm_le (mixedEmbedding F (a : F)) 1 (house_nonneg _) fun w => by
    rw [normAtPlace_apply]
    exact infinite_place_apply_le_house_1 w _
  rw [mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left h1 (house_nonneg _))

theorem one_le_embedding_norm {a : 𝓞 F} (ha : a ≠ 0) : 1 ≤ ‖integer_mixed_embedding a‖ := by
  have ha' : (a : F) ≠ 0 := by exact_mod_cast ha
  obtain ⟨w, hw⟩ := exists_place_norm_le_pow (I := (1 : FractionalIdeal (𝓞 F)⁰ F))
    ((FractionalIdeal.mem_one_iff _).2 ⟨a, rfl⟩) ha'
  rw [FractionalIdeal.absNorm_one] at hw
  have hw1 : 1 ≤ w (a : F) := by
    by_contra h
    push_neg at h
    have : w (a : F) ^ finrank ℚ F < 1 := pow_lt_one₀ (by positivity) h finrank_pos.ne'
    norm_num at hw
    linarith
  rw [integer_mixed_embedding_apply]
  exact hw1.trans ((normAtPlace_apply w (a : F)).symm.le.trans (norm_at_place_le_euclidean_norm _ w))

private theorem exists_nat_mul_mem_int_adjoin {L : Submodule ℤ (𝓞 F)} {Δ : 𝓞 F} (h_ne_zero_829 : Δ ≠ 0)
    (hΔ : ∀ t : 𝓞 F, Δ * t ∈ L) : ∃ M : ℕ, 0 < M ∧ ∀ t : 𝓞 F, (M : 𝓞 F) * t ∈ L := by
  refine ⟨Ideal.absNorm (Ideal.span {Δ}), ?_, fun t => ?_⟩
  · exact Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
      exact h_ne_zero_829)
  · obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {Δ}))
    rw [← hs, mul_comm s, mul_assoc]
    exact hΔ _

theorem exists_integral_family_bounded_house (hR : dedekind_ideal_condition_4) (reduced : integral_local_model_condition) (m : ℕ) {Δ : 𝓞 F} (h_ne_zero_829 : Δ ≠ 0)
    (hΔ : ∀ t : 𝓞 F, ring_element_condition_1 m (Δ * t)) :
    ∃ (k : ℕ) (β : Fin k → 𝓞 F), k ≤ finrank ℚ F ∧ (∀ j, ring_element_condition_1 m (β j)) ∧
      (∀ j, house ((β j : 𝓞 F) : F) ≤
        (k : ℝ) ^ (Nat.clog 2 k + 2) * (house (Δ : F) * Real.exp (log_discriminant F))) ∧
      ∀ y : 𝓞 F, ring_element_condition_1 m y → ∃ c : Fin k → ℤ, y = ∑ j, (c j : 𝓞 F) * β j ∧
        ∀ j, |(c j : ℝ)| ≤ (k : ℝ) ^ (Nat.clog 2 k + 1) *
          Real.exp (Real.log k * (1 + Real.log k / 2)) * (finrank ℚ F * house (y : F)) := by
  set L := integral_lattice (F := F) hR m
  obtain ⟨k, v⟩ := Submodule.basisOfPid (RingOfIntegers.basis F) L
  have hk : k ≤ finrank ℚ F := by
    have h := Submodule.finrank_le L
    rwa [Module.finrank_eq_card_basis v, Fintype.card_fin, RingOfIntegers.rank] at h
  set ψ : 𝓞 F →+ euclidean.mixedSpace F := integer_mixed_embedding with h_loc_18013
  have h_inj_116 : Function.Injective ψ := by
    intro a a' h
    rw [h_loc_18013, integer_mixed_embedding_apply, integer_mixed_embedding_apply] at h
    have h2 := (euclidean.toMixed F).symm.injective h
    exact RingOfIntegers.coe_injective ((mixedEmbedding_injective F) h2)
  set b : Fin k → euclidean.mixedSpace F := fun i => ψ (v i : 𝓞 F) with h_arg_12842
  have hmem : ∀ z, z ∈ Submodule.span ℤ (Set.range b) ↔ ∃ p : L, ψ p = z := by
    intro z
    have h : (Set.range b) = (ψ.comp L.subtype.toAddMonoidHom).toIntLinearMap '' Set.range v := by
      rw [← Set.range_comp]
      rfl
    rw [h, ← Submodule.map_span, v.span_eq, Submodule.map_top, LinearMap.mem_range]
    rfl
  set bounded_rename_monomial_mul_var : Fin k → mixedSpace F := fun i => mixedEmbedding F ((v i : 𝓞 F) : F) with h_arg_13794
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range bounded_rename_monomial_mul_var) := by
    obtain ⟨M, hM, hML⟩ := exists_nat_mul_mem_int_adjoin h_ne_zero_829 (L := L) hΔ
    have int_109 : ∀ p : L, mixedEmbedding F ((p : 𝓞 F) : F) ∈ Submodule.span ℝ (Set.range bounded_rename_monomial_mul_var) := by
      intro p
      let Φ : L →+ mixedSpace F := (mixedEmbedding F).toAddMonoidHom.comp
        ((algebraMap (𝓞 F) F).toAddMonoidHom.comp L.subtype.toAddMonoidHom)
      have hΦ : Φ p = ∑ i, v.repr p i • Φ (v i) := by
        conv_lhs => rw [← v.sum_repr p]
        rw [map_sum]
        simp only [map_zsmul]
      have hp : mixedEmbedding F ((p : 𝓞 F) : F) = ∑ i, (v.repr p i : ℝ) • bounded_rename_monomial_mul_var i := by
        change Φ p = _
        rw [hΦ]
        exact Finset.sum_congr rfl fun i _ => (Int.cast_smul_eq_zsmul ℝ _ _).symm
      rw [hp]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [← (latticeBasis F).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hj := int_109 ⟨(M : 𝓞 F) * RingOfIntegers.basis F j, hML _⟩
    have he : mixedEmbedding F (((M : 𝓞 F) * RingOfIntegers.basis F j : 𝓞 F) : F) =
        (M : ℝ) • latticeBasis F j := by
      rw [latticeBasis_apply, integralBasis_apply, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      simp
    simp only at hj
    rw [he] at hj
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have := Submodule.smul_mem _ (M : ℝ)⁻¹ hj
    rwa [smul_smul, inv_mul_cancel₀ hM', one_smul] at this
  have entry_bound_and_exists_pullback : finrank ℚ F ≤ k := by
    have h1 := finrank_range_le_card (R := ℝ) bounded_rename_monomial_mul_var
    rw [Fintype.card_fin] at h1
    unfold Set.finrank at h1
    have h2 : finrank ℝ (⊤ : Submodule ℝ (mixedSpace F)) ≤ finrank ℝ (Submodule.span ℝ (Set.range bounded_rename_monomial_mul_var)) :=
      Submodule.finrank_mono htop
    rw [finrank_top, mixedEmbedding.finrank] at h2
    omega
  have dedekind_bound_of_eliminant : LinearIndependent ℝ bounded_rename_monomial_mul_var :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop
      (by rw [Fintype.card_fin, mixedEmbedding.finrank]; omega)
  have hb : LinearIndependent ℝ b :=
    dedekind_bound_of_eliminant.map' (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap
      (LinearMap.ker_eq_bot.mpr (euclidean.toMixed F).symm.injective)
  have h_loc_3002 : ∀ z ∈ Submodule.span ℤ (Set.range b), z ≠ 0 → 1 ≤ 1 * ‖z‖ := by
    intro z hz h_loc_8439
    obtain ⟨p, rfl⟩ := (hmem z).1 hz
    rw [one_mul]
    refine one_le_embedding_norm fun h => h_loc_8439 ?_
    rw [h, map_zero]
  set ρ' := house (Δ : F) * Real.exp (log_discriminant F) with h_loc_17569
  have h_loc_16134 : ∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 →
      lattice_vector_condition (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ' * ‖y‖ := by
    intro y _ hy0 hy
    set p := mixed_space_transform_1 (euclidean.toMixed F y)
    obtain ⟨α, hα, h_analytic_3⟩ := exists_dual_preimage (mixedEmbedding F (Δ : F) * p) fun t => by
      obtain ⟨q, hq⟩ := hy (ψ (Δ * t)) ((hmem _).2 ⟨⟨Δ * t, hΔ t⟩, rfl⟩)
      refine ⟨q, ?_⟩
      rw [← hq, h_loc_18013, integer_mixed_embedding_apply, mixed_pairing_transform, ← mixed_pairing_mul_right]
      push_cast
      rw [map_mul]
    have hα0 : α ≠ 0 := by
      rintro rfl
      rw [map_zero] at h_analytic_3
      have h_loc_1869 : (Δ : F) ≠ 0 := by exact_mod_cast h_ne_zero_829
      have hp0 : p = 0 := by
        have h1 : mixedEmbedding F ((Δ : F)⁻¹) * (mixedEmbedding F (Δ : F) * p) = p := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h_loc_1869, map_one, one_mul]
        rw [← h1, ← h_analytic_3, mul_zero]
      apply hy0
      have h2 : mixed_space_transform_1 (euclidean.toMixed F y) = mixed_space_transform_1 (euclidean.toMixed F 0) := by
        rw [map_zero]
        exact hp0.trans (by simp [mixed_space_transform_1]; rfl)
      exact (euclidean.toMixed F).injective (mixed_transform_injective h2)
    have combine_arithmetic_bounds : integral_family_condition (id : 𝓞 F → 𝓞 F) α := by
      intro i
      obtain ⟨q, hq⟩ := (FractionalIdeal.mem_dual one_ne_zero).1 hα (i : F)
        ((FractionalIdeal.mem_one_iff _).2 ⟨i, rfl⟩)
      exact ⟨q, by simpa [Algebra.traceForm_apply] using hq.symm⟩
    have hei_109 := number_field_exponential_condition F α combine_arithmetic_bounds hα0
    have height_linear_forms_le : house α ≤ house (Δ : F) * ‖y‖ := by
      refine house_le_of_forall_le fun w => ?_
      rw [← normAtPlace_apply w α, h_analytic_3]
      refine (norm_at_place_le_euclidean_norm _ w).trans ?_
      refine (mixed_embedding_mul_norm_le _ p (house_nonneg (Δ : F)) fun w' => ?_).trans ?_
      · rw [normAtPlace_apply]
        exact infinite_place_apply_le_house_1 w' _
      · exact mul_le_mul_of_nonneg_left (mixed_transform_norm_le y) (house_nonneg (Δ : F))
    have he : Real.exp (log_discriminant F) * Real.exp (-log_discriminant F) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (1 : ℝ) = Real.exp (log_discriminant F) * Real.exp (-log_discriminant F) := he.symm
      _ ≤ Real.exp (log_discriminant F) * (house (Δ : F) * ‖y‖) :=
          mul_le_mul_of_nonneg_left (hei_109.trans height_linear_forms_le) (Real.exp_pos _).le
      _ = ρ' * ‖y‖ := by rw [h_loc_17569]; ring
  obtain ⟨b', h_loc_12334, hlen, h_loc_18213⟩ := reduced (euclidean.mixedSpace F) k b 1 ρ' hb h_loc_3002 h_loc_16134
  have h_exists_31 : ∀ j, ∃ p : L, ψ p = b' j := fun j =>
    (hmem _).1 (h_loc_12334 ▸ Submodule.subset_span ⟨j, rfl⟩)
  choose β hβ using h_exists_31
  refine ⟨k, fun j => (β j : 𝓞 F), hk, fun j => (β j).2, fun j => ?_, fun y hy => ?_⟩
  · exact (house_le_embedding_norm _).trans ((hβ j).symm ▸ hlen j)
  · have hyL : ψ y ∈ Submodule.span ℤ (Set.range b') := h_loc_12334 ▸ (hmem _).2 ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℤ |>.1 hyL
    refine ⟨c, h_inj_116 ?_, fun j => ?_⟩
    · rw [← hc, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← zsmul_eq_mul, map_zsmul, hβ j]
    · have h := h_loc_18213 (fun j => (c j : ℝ)) j
      have hs : ∑ j, (c j : ℝ) • b' j = ψ y := by
        rw [← hc]
        exact Finset.sum_congr rfl fun j _ => Int.cast_smul_eq_zsmul ℝ _ _
      rw [hs, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left (embedding_norm_le_finrank_mul_house y) (by positivity))

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1.local_factor_prime_data_condition
