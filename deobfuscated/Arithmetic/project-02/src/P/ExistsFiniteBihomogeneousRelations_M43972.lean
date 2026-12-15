import P.ResidueBasisLifts_M35447

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.IntermediateFieldBases

open PowerSeries

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

variable (Ω) in
noncomputable def exists_finite_bihomogeneous_relations (φ : F →+* PowerSeries F) : Subring (PowerSeries F) :=
  Subring.closure (Set.range (PowerSeries.map (algebraMap Ω F)) ∪ Set.range φ)

theorem power_series_mem_intermediate_field {K : Type} [Field K] {ι : PowerSeries F →+* K} (hι : Function.Injective ι)
    {E : Subfield K} {ψ : F →+* PowerSeries F}
    (h_mem_2487 : ∀ p, ι (PowerSeries.map (algebraMap Ω F) p) ∈ E) (hψ : ∀ f, ι (ψ f) ∈ E) {g : PowerSeries F}
    (hg : ∃ u ∈ exists_finite_bihomogeneous_relations Ω ψ, ∃ v ∈ exists_finite_bihomogeneous_relations Ω ψ, v ≠ 0 ∧ g * v = u) : ι g ∈ E := by
  obtain ⟨u, hu, v, wed_100, height_cons_one_le_sum, huv⟩ := hg
  have hle : exists_finite_bihomogeneous_relations Ω ψ ≤ E.toSubring.comap ι :=
    Subring.closure_le.mpr (Set.union_subset (Set.range_subset_iff.mpr h_mem_2487)
      (Set.range_subset_iff.mpr hψ))
  have h_ne_zero_667 : ι v ≠ 0 := (map_ne_zero_iff ι hι).mpr height_cons_one_le_sum
  have : ι g = ι u / ι v := by rw [eq_div_iff h_ne_zero_667, ← map_mul, huv]
  rw [this]
  exact E.div_mem (hle hu) (hle wed_100)

theorem eval_const_ne_zero_of_transcendental {x : F} (hx : Transcendental Ω x) {p : Polynomial (PowerSeries Ω)}
    (hp : p ≠ 0) : p.eval₂ (PowerSeries.map (algebraMap Ω F)) (PowerSeries.C x) ≠ 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, p.coeff k ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (Polynomial.ext fun k => by simp [h k])
  obtain ⟨n, hn⟩ : ∃ n, PowerSeries.coeff n (p.coeff k) ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (PowerSeries.ext fun n => by simp [h n])
  let q : Polynomial Ω := ∑ i ∈ p.support, Polynomial.monomial i (PowerSeries.coeff n (p.coeff i))
  have hq : q ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.coeff · k) h0
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at this
    exact hn (by simpa [hk] using this)
  intro h
  apply hx
  refine ⟨q, hq, ?_⟩
  have := congrArg (PowerSeries.coeff n) h
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum] at this
  simp only [q, map_sum, Polynomial.aeval_monomial]
  simpa [← map_pow, PowerSeries.coeff_mul_C, PowerSeries.coeff_map] using this

theorem power_series_embedding_over_complex [Algebra ℂ Ω] (DerivationPlaceConditions : Ω →+* PowerSeries Ω) (witt_places : F →+* PowerSeries F)
    (hd : ∀ c, witt_places (algebraMap Ω F c) = PowerSeries.map (algebraMap Ω F) (DerivationPlaceConditions c))
    (hC : ∀ z : ℂ, DerivationPlaceConditions (algebraMap ℂ Ω z) = PowerSeries.C (algebraMap ℂ Ω z))
    (x : F) (hx : Transcendental Ω x)
    (h1 : ∀ f, ∃ u ∈ exists_finite_bihomogeneous_relations Ω (PowerSeries.C (R := F)), ∃ v ∈ exists_finite_bihomogeneous_relations Ω (PowerSeries.C (R := F)),
      v ≠ 0 ∧ witt_places f * v = u)
    (h2 : ∀ f, ∃ u ∈ exists_finite_bihomogeneous_relations Ω witt_places, ∃ v ∈ exists_finite_bihomogeneous_relations Ω witt_places, v ≠ 0 ∧ PowerSeries.C f * v = u) :
    ∀ μ ∈ derivation_vanishes_on_generated_field Ω F, DerivationPlaceConditions μ = PowerSeries.C μ := by
  classical
  intro μ hμ
  let L := FractionRing (PowerSeries Ω)
  let K := AlgebraicClosure (FractionRing (PowerSeries F))
  let ι : PowerSeries F →+* K :=
    (algebraMap (FractionRing (PowerSeries F)) K).comp (algebraMap (PowerSeries F) _)
  have hι : Function.Injective ι := (algebraMap (FractionRing (PowerSeries F)) K).injective.comp
    (IsFractionRing.injective (PowerSeries F) (FractionRing (PowerSeries F)))
  let φ : PowerSeries Ω →+* PowerSeries F := PowerSeries.map (algebraMap Ω F)
  have hφ : Function.Injective φ := PowerSeries.map_injective _ (algebraMap Ω F).injective
  let _ : Algebra L K := (IsFractionRing.lift (A := PowerSeries Ω) (K := L) (g := ι.comp φ)
    (hι.comp hφ)).toAlgebra
  have hLK : ∀ p, algebraMap L K (algebraMap (PowerSeries Ω) L p) = ι (φ p) := fun p =>
    IsFractionRing.lift_algebraMap _ p
  let Ω'' := algebraicClosure L K
  have _ : IsAlgClosed Ω'' := IsAlgClosure.isAlgClosed L
  let ρ : PowerSeries Ω →+* Ω'' := (algebraMap L Ω'').comp (algebraMap _ L)
  have hρ : Function.Injective ρ := (algebraMap L Ω'').injective.comp
    (IsFractionRing.injective (PowerSeries Ω) L)
  have h_loc_9004 : ∀ p, (ρ p : K) = ι (φ p) := hLK
  let _ : Algebra ℂ Ω'' := (ρ.comp ((PowerSeries.C (R := Ω)).comp (algebraMap ℂ Ω))).toAlgebra
  let i : Ω →ₐ[ℂ] Ω'' := { ρ.comp PowerSeries.C with commutes' := fun _ => rfl }
  let e : Ω →ₐ[ℂ] Ω'' := { ρ.comp DerivationPlaceConditions with
    commutes' := fun z => by
      change ρ (DerivationPlaceConditions (algebraMap ℂ Ω z)) = ρ (PowerSeries.C (algebraMap ℂ Ω z))
      rw [hC] }
  have key : ∀ (ψ : F →+* PowerSeries F) (g : PowerSeries F),
      (∃ u ∈ exists_finite_bihomogeneous_relations Ω ψ, ∃ v ∈ exists_finite_bihomogeneous_relations Ω ψ, v ≠ 0 ∧ g * v = u) →
      ι g ∈ IntermediateField.adjoin Ω'' (Set.range (ι.comp ψ)) := fun ψ g hg =>
    power_series_mem_intermediate_field (E := (IntermediateField.adjoin Ω'' (Set.range (ι.comp ψ))).toSubfield) hι
      (fun p => by rw [← h_loc_9004]; exact IntermediateField.algebraMap_mem _ (ρ p))
      (fun f => IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩) hg
  let h_loc_11123 := IntermediateField.adjoin Ω'' (Set.range (ι.comp (PowerSeries.C (R := F))))
  let j : F →+* h_loc_11123 := (ι.comp PowerSeries.C).codRestrict h_loc_11123
    fun f => IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩
  let j' : F →+* h_loc_11123 := (ι.comp witt_places).codRestrict h_loc_11123 fun f => key PowerSeries.C (witt_places f) (h1 f)
  have affine_row_derivative : Transcendental Ω'' (j x) := by
    have t1 : Transcendental L (ι (PowerSeries.C x)) := by
      rintro ⟨p, hp, hpx⟩
      have hq := IsLocalization.integerNormalization_eval₂_eq_zero (nonZeroDivisors (PowerSeries Ω))
        (algebraMap L K) p hpx
      have hcomp : (algebraMap L K).comp (algebraMap (PowerSeries Ω) L) = ι.comp φ :=
        RingHom.ext hLK
      rw [hcomp, ← Polynomial.hom_eval₂] at hq
      exact eval_const_ne_zero_of_transcendental hx (mt IsFractionRing.integerNormalization_eq_zero_iff.mp hp)
        (hι (hq.trans (map_zero ι).symm))
    have t2 : Transcendental Ω'' (ι (PowerSeries.C x)) :=
      (Algebra.IsAlgebraic.transcendental_iff L Ω'').mp t1
    exact (transcendental_algebraMap_iff (A := K) (algebraMap h_loc_11123 K).injective).mp t2
  have hj : GeneratingFieldBaseChange i.toRingHom j := by
    refine ⟨fun a => ?_, ?_, ⟨x, affine_row_derivative⟩⟩
    · apply Subtype.ext
      change ι (PowerSeries.C (algebraMap Ω F a)) = (ρ (PowerSeries.C a) : K)
      rw [h_loc_9004, PowerSeries.map_C]
    · apply IntermediateField.lift_injective h_loc_11123
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
  have adjoint_mul_vec_eq_zero : IntermediateField.adjoin Ω'' (Set.range j') = ⊤ := by
    apply IntermediateField.lift_injective h_loc_11123
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    apply le_antisymm
    · exact IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun f => (j' f).2)
    · refine IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun f => ?_)
      exact key witt_places _ (h2 f)
  have hj' : GeneratingFieldBaseChange e.toRingHom j' := by
    refine ⟨fun a => ?_, adjoint_mul_vec_eq_zero, ?_⟩
    · apply Subtype.ext
      change ι (witt_places (algebraMap Ω F a)) = (ρ (DerivationPlaceConditions a) : K)
      rw [h_loc_9004, hd]
    · by_contra eva_108
      push Not at eva_108
      have _ : Algebra.IsAlgebraic Ω'' (IntermediateField.adjoin Ω'' (Set.range j')) :=
        IntermediateField.isAlgebraic_adjoin fun _ ⟨f, hf⟩ => hf ▸
          (not_not.mp (eva_108 f)).isIntegral
      have hmem : j x ∈ IntermediateField.adjoin Ω'' (Set.range j') := adjoint_mul_vec_eq_zero ▸ trivial
      exact affine_row_derivative (IntermediateField.isAlgebraic_iff.mp
        (Algebra.IsAlgebraic.isAlgebraic (⟨j x, hmem⟩ : IntermediateField.adjoin Ω'' (Set.range j'))))
  have := hμ Ω'' h_loc_11123 i e j j' hj hj'
  exact (hρ this).symm

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.IntermediateFieldBases
