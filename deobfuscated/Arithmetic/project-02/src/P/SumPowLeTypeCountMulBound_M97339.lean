import P.Closed_M25736

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace eval_ratio_le_local_bound

theorem sum_rpow_le_sum_of_rpow {ι : Type*} (s : Finset ι) (f : ι → ENNReal) {e : ℝ} (he : 0 < e)
    (he1 : e ≤ 1) : (∑ j ∈ s, f j) ^ e ≤ ∑ j ∈ s, f j ^ e := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [ENNReal.zero_rpow_of_pos he]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ he.le he1).trans (add_le_add le_rfl ih)

theorem sum_pow_le_type_count_mul_bound {ι : Type*} [Fintype ι] (z : ι → ℂ) {m i : ℕ} (hm : 2 ≤ m) (hi : 0 < i) :
    ENNReal.ofReal (‖∑ j, z j ^ i‖ ^ (2 / (m * i) : ℝ)) ≤ ∑ j, ‖z j‖ₑ ^ (2 / m : ℝ) := by
  have par_101 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hm0 : (0 : ℝ) < m := by linarith
  have mul_vec_mem_kernel : (0 : ℝ) < i := by linarith
  have he : (0 : ℝ) < 2 / (m * i) := by positivity
  have he1 : (2 / (m * i) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) he.le, ofReal_norm]
  calc ‖∑ j, z j ^ i‖ₑ ^ (2 / (m * i) : ℝ)
      ≤ (∑ j, ‖z j‖ₑ ^ i) ^ (2 / (m * i) : ℝ) := by
        refine ENNReal.rpow_le_rpow ?_ he.le
        exact (enorm_sum_le _ _).trans (le_of_eq (by simp [enorm_pow]))
    _ ≤ ∑ j, (‖z j‖ₑ ^ i) ^ (2 / (m * i) : ℝ) := sum_rpow_le_sum_of_rpow _ _ he he1
    _ = ∑ j, ‖z j‖ₑ ^ (2 / m : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
        field_simp

theorem frame_coordinate_transcendental {K : Type} [Field K] [Algebra base_field K] (X : Frame base_field K) :
    Transcendental base_field X.x := by
  show ¬IsAlgebraic base_field X.x
  intro halg
  have hint : IsIntegral base_field X.x := halg.isIntegral
  have exists_weighted_homogeneous_monic_relation := IsAlgClosed.degree_eq_one_of_irreducible base_field (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one base_field X.x exists_weighted_homogeneous_monic_relation
  have h1 := X.hD
  rw [← hc, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem injective_eval_of_transcendental (σ : base_field →+* ℂ) {T : ℂ} (hT : ¬IsAlgebraic ℚ T) :
    Function.Injective (Polynomial.eval₂RingHom σ T) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  let _ : Algebra base_field ℂ := σ.toAlgebra
  have : IsScalarTower ℚ base_field ℂ := IsScalarTower.of_algebraMap_eq fun r =>
    DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ ℂ)
      ((algebraMap base_field ℂ).comp (algebraMap ℚ base_field))) r
  apply hT
  refine IsAlgebraic.restrictScalars ℚ (S := base_field) ⟨p, hp0, ?_⟩
  simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hp

theorem exists_embedding_adjoin_simple {K : Type} [Field K] [Algebra base_field K] (x : K) (hx : Transcendental base_field x)
    (σ : base_field →+* ℂ) {T : ℂ} (hT : ¬IsAlgebraic ℚ T) : ∃ τ : base_field⟮x⟯ →+* ℂ,
      ∀ p : Polynomial base_field, τ (Polynomial.aeval (AdjoinSimple.gen base_field x) p) = p.eval₂ σ T := by
  refine ⟨(RatFunc.liftRingHom (Polynomial.eval₂RingHom σ T)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (injective_eval_of_transcendental σ hT))).comp
    ((RatFunc.algEquivOfTranscendental x hx).symm : base_field⟮x⟯ →+* RatFunc base_field), fun p => ?_⟩
  simp [RatFunc.algEquivOfTranscendental_symm_aeval, RatFunc.liftRingHom_algebraMap]

theorem exists_power_sum_representation {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F base_field]
    [Algebra K₀ K] [Algebra base_field K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F base_field K]
    (X : Frame base_field K) (hadj : adjoin base_field (Set.range (algebraMap K₀ K)) = ⊤)
    (σ : base_field →+* ℂ) (m i : ℕ) (φ t : K₀) (q p : Polynomial base_field) (hm : 2 ≤ m) (hi : 0 < i)
    (ht : algebraMap K₀ K t = X.x)
    (hp : Polynomial.aeval (AdjoinSimple.gen base_field X.x) p =
      Algebra.trace base_field⟮X.x⟯ K ((algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i))
    (T : ℂ) (hT : ¬IsAlgebraic ℚ T) :
    ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2) ≤
      ∑' χ : {χ : ProjectiveCoordinateCover K₀ (σ.comp (algebraMap F base_field)) // χ.1 t = T},
        ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
  classical
  have hx := frame_coordinate_transcendental X
  obtain ⟨τ, hτ⟩ := exists_embedding_adjoin_simple X.x hx σ hT
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have mul_vec_mem_kernel : (0 : ℝ) < i := by exact_mod_cast hi
  have he : (0 : ℝ) < 2 / (m * i) := by positivity
  by_cases hq : q.eval₂ σ T = 0
  · simp [hq]
  by_cases hfin : FiniteDimensional base_field⟮X.x⟯ K
  swap
  · have h0 : Algebra.trace base_field⟮X.x⟯ K = 0 := Algebra.trace_eq_zero_of_not_exists_basis _
      (fun ⟨s, ⟨b⟩⟩ => hfin (Module.Finite.of_basis b))
    have hp0 : p.eval₂ σ T = 0 := by rw [← hτ p, hp, h0, LinearMap.zero_apply, map_zero]
    simp [hp0, Real.zero_rpow he.ne']
  have := hfin
  let _ : Algebra base_field⟮X.x⟯ ℂ := τ.toAlgebra
  have : CharZero base_field⟮X.x⟯ :=
    charZero_of_injective_algebraMap (algebraMap base_field base_field⟮X.x⟯).injective
  have : Algebra.IsIntegral base_field⟮X.x⟯ K := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsSeparable base_field⟮X.x⟯ K := Algebra.IsSeparable.of_integral _ _
  have h_loc_5786 : ∀ (ψ : K →ₐ[base_field⟮X.x⟯] ℂ) (r : Polynomial base_field),
      ψ (algebraMap base_field⟮X.x⟯ K (Polynomial.aeval (AdjoinSimple.gen base_field X.x) r)) =
        r.eval₂ σ T := by
    intro ψ r
    rw [ψ.commutes, RingHom.algebraMap_toAlgebra, hτ]
  have h_loc_5539 : ∀ (ψ : K →ₐ[base_field⟮X.x⟯] ℂ) (r : Polynomial base_field),
      ψ (Polynomial.aeval X.x r) = r.eval₂ σ T := by
    intro ψ r
    have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom base_field base_field⟮X.x⟯ K)
      (AdjoinSimple.gen base_field X.x) r
    simp only [IsScalarTower.coe_toAlgHom', AdjoinSimple.algebraMap_gen] at h
    rw [h, h_loc_5786]
  have h_loc_9247 : ∀ (ψ : K →ₐ[base_field⟮X.x⟯] ℂ) (c : base_field), ψ (algebraMap base_field K c) = σ c := by
    intro ψ c
    have h := h_loc_5539 ψ (Polynomial.C c)
    simpa using h
  have h_loc_18357 : ∀ ψ : K →ₐ[base_field⟮X.x⟯] ℂ, ψ X.x = T := by
    intro ψ
    have h := h_loc_5539 ψ Polynomial.X
    simpa using h
  have trace_bound_of_entry_bounds := trace_eq_sum_embeddings ℂ (K := base_field⟮X.x⟯) (L := K)
    (x := (algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i)
  rw [← hp, RingHom.algebraMap_toAlgebra, hτ] at trace_bound_of_entry_bounds
  simp only [map_pow, map_mul, h_loc_5539] at trace_bound_of_entry_bounds
  have h_loc_17970 : p.eval₂ σ T = q.eval₂ σ T ^ (m * i) *
      ∑ ψ : K →ₐ[base_field⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i := by
    rw [trace_bound_of_entry_bounds, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    ring
  have hlo_102 : ‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2 =
      ‖∑ ψ : K →ₐ[base_field⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i‖ ^ (2 / (m * i) : ℝ) := by
    have hQ : 0 < ‖q.eval₂ σ T‖ := norm_pos_iff.2 hq
    rw [h_loc_17970, norm_mul, norm_pow, Real.mul_rpow (by positivity) (norm_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
    have h2 : ((m * i : ℕ) : ℝ) * (2 / (m * i)) = 2 := by push_cast; field_simp
    rw [h2, Real.rpow_two]
    exact mul_div_cancel_left₀ _ (by positivity)
  let ι : (K →ₐ[base_field⟮X.x⟯] ℂ) → {χ : ProjectiveCoordinateCover K₀ (σ.comp (algebraMap F base_field)) // χ.1 t = T} :=
    fun ψ => ⟨⟨(ψ : K →+* ℂ).comp (algebraMap K₀ K), by
      ext a
      simp only [RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F base_field K]
      exact h_loc_9247 ψ _⟩, by
      simp only [RingHom.comp_apply]
      rw [ht]
      exact h_loc_18357 ψ⟩
  have hinj : Function.Injective ι := by
    intro ψ₁ ψ₂ h
    have h' : ∀ a, ψ₁ (algebraMap K₀ K a) = ψ₂ (algebraMap K₀ K a) := fun a =>
      congrArg (fun χ : {χ : ProjectiveCoordinateCover K₀ (σ.comp (algebraMap F base_field)) // χ.1 t = T} =>
        χ.1.1 a) h
    let E : IntermediateField base_field K :=
      ((ψ₁ : K →+* ℂ).eqLocusField (ψ₂ : K →+* ℂ)).toIntermediateField fun c => by
        rw [RingHom.mem_eqLocusField]
        exact (h_loc_9247 ψ₁ c).trans (h_loc_9247 ψ₂ c).symm
    have hle : adjoin base_field (Set.range (algebraMap K₀ K)) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact RingHom.mem_eqLocusField.2 (h' a)
    rw [hadj] at hle
    ext y
    exact RingHom.mem_eqLocusField.1 (hle (IntermediateField.mem_top (x := y)))
  rw [hlo_102]
  calc ENNReal.ofReal (‖∑ ψ : K →ₐ[base_field⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i‖ ^ (2 / (m * i) : ℝ))
      ≤ ∑ ψ : K →ₐ[base_field⟮X.x⟯] ℂ, ‖ψ (algebraMap K₀ K φ)‖ₑ ^ (2 / m : ℝ) :=
        sum_pow_le_type_count_mul_bound (fun ψ : K →ₐ[base_field⟮X.x⟯] ℂ => ψ (algebraMap K₀ K φ)) hm hi
    _ = ∑ χ ∈ Finset.univ.image ι, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
        rfl
    _ ≤ _ := ENNReal.sum_le_tsum _

end eval_ratio_le_local_bound

theorem eval_ratio_le_local_bound : closed_norm_comparison_condition := by
  intro _ F K₀ _ _ _ _ _ K _ _ _ _ _ _ _ _ X d hadj _ _ σ m i φ t q p hm hi ht hp
  unfold embedding_pair_size
  refine MeasureTheory.lintegral_mono_ae ?_
  have h_loc_13536 : MeasureTheory.volume {T : ℂ | IsAlgebraic ℚ T} = 0 :=
    (Algebraic.countable ℚ ℂ).measure_zero _
  have hae : ∀ᵐ T : ℂ, ¬IsAlgebraic ℚ T := MeasureTheory.ae_iff.2 (by simpa using h_loc_13536)
  filter_upwards [hae] with T hT
  exact eval_ratio_le_local_bound.exists_power_sum_representation X hadj σ m i φ t q p hm hi ht hp T hT

end w_arith.ValuedFieldExtensions_5.Scheme
