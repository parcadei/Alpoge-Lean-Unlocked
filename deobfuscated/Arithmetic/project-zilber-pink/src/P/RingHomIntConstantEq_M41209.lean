module
public import P.MemIdealIffAevalEqZero_M93806
public import P.CyclotomicConeConditions_M40837
public import P.MulCastMemIdeal_M75570
public import P.ConeConditionOfPrimeWindows_M23795
public import P.ExistsSimpleLieAlgebraRealization_M45192
public import P.MatrixSpecializationOfInjectiveMap_M81207
public import P.VanishesOfVanishesOnCover_M70363
public import P.SpanEqTopOfLocalizedRadical_M90344
public import P.SmoothLocalizationRelation_M16006

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

variable {g M : ℕ}

open MvPolynomial

private theorem exists_common_weighted_bound (P : WeightedGenerators g M) {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : ι → polynomial_index_space_1 g) (F' : κ → polynomial_index_space_1 g) (d d' : ℕ)
    (hF : ∀ i, F i ∈ rational_polynomial_subalgebra g M ∧ period_degree_condition d (F i))
    (hF' : ∀ j, F' j ∈ rational_polynomial_subalgebra g M ∧ period_degree_condition d' (F' j)) :
    ∃ c : ℕ, 0 < c ∧ ∃ W : ι → MvPolynomial P.sta_100 ℤ, (∀ i, (W i).IsWeightedHomogeneous P.weighted_norm_mul_le d) ∧
      (∀ i, aeval P.standard_monomial (W i) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (F i)) ∧
      ∃ D : κ → MvPolynomial P.sta_100 ℤ, (∀ j, (D j).IsWeightedHomogeneous P.weighted_norm_mul_le d') ∧
        ∀ j, aeval P.standard_monomial (D j) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (F' j) := by
  classical
  choose n G hn hG e using fun i => P.standard_monomial_scalar_identity (hF i).1 (hF i).2
  choose n' G' hn' hG' e' using fun j => P.standard_monomial_scalar_identity (hF' j).1 (hF' j).2
  have hdvd : ∀ i, n i ∣ (∏ i, n i) * ∏ j, n' j := fun i =>
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  have h_loc_24136 : ∀ j, n' j ∣ (∏ i, n i) * ∏ j, n' j := fun j =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  refine ⟨(∏ i, n i) * ∏ j, n' j,
    Nat.mul_pos (Finset.prod_pos fun i _ => hn i) (Finset.prod_pos fun j _ => hn' j),
    fun i => C ((((∏ i, n i) * ∏ j, n' j) / n i : ℕ) : ℤ) * G i, fun i => (hG i).C_mul _, fun i => ?_,
    fun j => C ((((∏ i, n i) * ∏ j, n' j) / n' j : ℕ) : ℤ) * G' j, fun j => (hG' j).C_mul _, fun j => ?_⟩
  · rw [map_mul, aeval_C, e i, algebraMap_int_eq, eq_intCast, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (hdvd i)]
  · rw [map_mul, aeval_C, e' j, algebraMap_int_eq, eq_intCast, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (h_loc_24136 j)]

private theorem exists_reindex_chain (P : WeightedGenerators g M) (n₂ : (Der_100 g 2 → Der_100 g M) → ℤ)
    (hn₂ : ∀ σ, n₂ σ ≠ 0 → derivation_index_compatibility σ) (h₂ : polynomial_index_of_multiplicities M n₂ ≠ 0)
    (σ₀ : Der_100 g 2 → Der_100 g M) (h_ne_zero_819 : derivation_index_compatibility σ₀)
    (h₀ : (rank_reindex_matrix M σ₀).1 ≠ 0) :
    ∃ (r : ℕ) (ch : Fin r → MvPolynomial P.sta_100 ℤ), (∀ k, (ch k).IsWeightedHomogeneous P.weighted_norm_mul_le (4 ^ g)) ∧
      (∀ k, ∃ n : (Der_100 g 2 → Der_100 g M) → ℤ, (∀ σ, n σ ≠ 0 → derivation_index_compatibility σ) ∧
        aeval P.standard_monomial (ch k) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n)) ∧
      (∀ k, aeval P.standard_monomial (ch k) ≠ 0) ∧
      (∀ σ, derivation_index_compatibility σ → (rank_reindex_matrix M σ).1 ≠ 0 → ∃ k,
        aeval P.standard_monomial (ch k) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ).1) ∧
      ∃ k₁ k₂, aeval P.standard_monomial (ch k₁) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ₀).1 ∧
        aeval P.standard_monomial (ch k₂) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n₂) := by
  classical
  let h_loc_16589 : Option {σ : Der_100 g 2 → Der_100 g M //
      derivation_index_compatibility σ ∧ (rank_reindex_matrix M σ).1 ≠ 0} → (Der_100 g 2 → Der_100 g M) → ℤ :=
    fun o => o.elim n₂ fun σ τ => if τ = σ.1 then 1 else 0
  have h_ne_zero_1268 : ∀ o σ, h_loc_16589 o σ ≠ 0 → derivation_index_compatibility σ := by
    rintro (_ | ⟨σ', hσ', _⟩) σ h
    · exact hn₂ σ h
    · by_cases hs : σ = σ'
      · exact hs ▸ hσ'
      · simp [h_loc_16589, hs] at h
  have hte : ∀ σ', polynomial_index_of_multiplicities M (h_loc_16589 (some σ')) = (rank_reindex_matrix M σ'.1).1 := by
    intro σ'
    simp [h_loc_16589, polynomial_index_of_multiplicities]
  have hnz : ∀ o, polynomial_index_of_multiplicities M (h_loc_16589 o) ≠ 0 := by
    rintro (_ | σ')
    · exact h₂
    · rw [hte]
      exact σ'.2.2
  let e := Fintype.equivFin (Option {σ : Der_100 g 2 → Der_100 g M //
    derivation_index_compatibility σ ∧ (rank_reindex_matrix M σ).1 ≠ 0})
  refine ⟨_, fun k => derivation_exponent_polynomial (h_loc_16589 (e.symm k)), fun k => P.relative_polynomial_linear_combination _,
    fun k => ⟨_, h_ne_zero_1268 _, P.aeval_standard_monomial_transform _⟩, fun k => ?_, fun σ hσ h_le_6533 => ⟨e (some ⟨σ, hσ, h_le_6533⟩), ?_⟩,
    e (some ⟨σ₀, h_ne_zero_819, h₀⟩), e none, ?_, ?_⟩
  · rw [P.aeval_standard_monomial_transform]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g))).2 (hnz _)
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_standard_monomial_transform, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_standard_monomial_transform, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_standard_monomial_transform]
    rfl

private theorem ring_hom_int_constant_eq {σ S : Type*} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ) :
    f (C n) = f' (C n) :=
  RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n

private theorem constant_mul_mem_of_dvd {σ : Type*} {J : Ideal (MvPolynomial σ ℤ)} {a N : ℤ} (h : a ∣ N)
    {y : MvPolynomial σ ℤ} (hy : C a * y ∈ J) : C N * y ∈ J := by
  obtain ⟨q, rfl⟩ := h
  rw [C_mul, mul_comm (C a), mul_assoc]
  exact J.mul_mem_left _ hy

private theorem quotient_mem_radical_span {σ ι : Type*} (I : Ideal (MvPolynomial σ ℤ)) (v : ι → MvPolynomial σ ℤ)
    {x : MvPolynomial σ ℤ} (hx : x ∈ (I ⊔ Ideal.span (Set.range v)).radical) :
    Ideal.Quotient.mk I x ∈ (Ideal.span (Set.range fun i => Ideal.Quotient.mk I (v i))).radical := by
  have h := Ideal.map_radical_le (f := Ideal.Quotient.mk I) (Ideal.mem_map_of_mem _ hx)
  rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, ← Set.range_comp] at h

private theorem span_localization_eq_top_of_mem_radical {R ι : Type*} [CommRing R] (v : ι → R) {t : R}
    (ht : t ∈ (Ideal.span (Set.range v)).radical) :
    Ideal.span (Set.range fun i => algebraMap R (Localization.Away t) (v i)) = ⊤ := by
  obtain ⟨n, hn⟩ := ht
  have h := Ideal.mem_map_of_mem (algebraMap R (Localization.Away t)) hn
  rw [Ideal.map_span, ← Set.range_comp] at h
  refine Ideal.eq_top_of_isUnit_mem _ h ?_
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit t).pow n

private theorem exists_generator_image_ne_zero {R ι : Type*} [CommRing R] (φ : R →+* ℂ) (v : ι → R) {x : R}
    (hx : x ∈ (Ideal.span (Set.range v)).radical) (hφ : φ x ≠ 0) : ∃ i, φ (v i) ≠ 0 := by
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range v) ≤ RingHom.ker φ :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact hφ ((RingHom.ker_isPrime φ).radical_le_iff.2 hle hx)

private theorem etale_localization_evaluation {R ι : Type} [CommRing R] (t u : R) (x : ι → R)
    (h : (aeval fun i => algebraMap R (Localization.Away u) (x i) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away u).toRingHom.Etale) :
    (aeval fun i => algebraMap (Localization.Away t)
        (Localization.Away (algebraMap R (Localization.Away t) u))
        (algebraMap R (Localization.Away t) (x i)) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away (algebraMap R (Localization.Away t) u)).toRingHom.Etale := by
  have h' := CoordinateRings.vanishes_of_vanishes_on_cover (A := ℤ) x (fun _ : Unit => u) (u * t)
    (Ideal.le_radical (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(), rfl⟩))) fun _ => h
  have : IsLocalization.Away (u * t) (Localization.Away (algebraMap R (Localization.Away t) u)) :=
    IsLocalization.Away.mul (S := Localization.Away t) _ t u
  let e := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t))
    (Localization.Away (algebraMap R (Localization.Away t) u))
  have he : (e.toAlgHom.toRingHom).Etale := RingHom.Etale.of_bijective e.bijective
  have h'' := RingHom.Etale.stableUnderComposition _ _ h' he
  convert h'' using 1
  refine MvPolynomial.ringHom_ext (fun n => ring_hom_int_constant_eq _ _ n) (fun i => ?_)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, aeval_X]
  rw [← IsScalarTower.algebraMap_apply]
  exact (e.commutes (x i)).symm

private theorem weighted_frame_polynomial_representation (P : WeightedGenerators g M) {c : ℕ}
    (W : Frame g M → MvPolynomial P.sta_100 ℤ)
    (hW : ∀ f, aeval P.standard_monomial (W f) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f))
    {Ψ : Type} (U : Ψ → P.exists_factor_cyclic_quotient) (fr : Ψ → Frame g M)
    (hU : ∀ l, (aeval fun i : polynomial_grid g => algebraMap P.exists_factor_cyclic_quotient (Localization.Away (U l))
      (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inl (fr l i)))) :
        MvPolynomial (polynomial_grid g) ℤ →ₐ[ℤ] Localization.Away (U l)).toRingHom.Etale)
    {extended_automorphy_subgroup : MvPolynomial P.sta_100 ℤ} (h_loc_2815 : extended_automorphy_subgroup ∉ P.valuation_approximation_of_dedekind)
    (ht : Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup ∈ (Ideal.span (Set.range U)).radical)
    [Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup))]
    (f : Frame g M) (hf : W f ∉ P.valuation_approximation_of_dedekind) {arithmetic_matrix_subgroup : MvPolynomial P.sta_100 ℤ} (h_loc_17460 : arithmetic_matrix_subgroup ∉ P.valuation_approximation_of_dedekind)
    (hfu : (aeval fun i : polynomial_grid g => algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind arithmetic_matrix_subgroup))
      (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inl (f i)))) :
        MvPolynomial (polynomial_grid g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind arithmetic_matrix_subgroup)).toRingHom.Etale) :
    Nonempty (valuation_level_condition.ScaledCoordinateDerivations ℤ
      (fun s => algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup))
        (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inl (f s)))))
      (algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (W f)))) := by
  classical
  have pairing_sub_left : Algebra.FormallySmooth ℤ (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) := inferInstance
  let ι : P.exists_factor_cyclic_quotient →+* relative_polynomial g := Ideal.Quotient.lift P.valuation_approximation_of_dedekind (aeval P.standard_monomial).toRingHom fun a ha => ha
  have hι : ∀ G, ι (Ideal.Quotient.mk P.valuation_approximation_of_dedekind G) = aeval P.standard_monomial G := fun G => rfl
  have h_inj_60 : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have eva_108 : ∀ G, G ∉ P.valuation_approximation_of_dedekind → aeval P.standard_monomial G ≠ 0 := fun G hG h => hG ((P.mem_ideal_iff_aeval_eq_zero G).2 h)
  have htu : IsUnit (ι (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) := (eva_108 extended_automorphy_subgroup h_loc_2815).isUnit
  let : Algebra (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (relative_polynomial g) :=
    (IsLocalization.Away.lift (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup) htu).toAlgebra
  have : @IsScalarTower ℤ (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (relative_polynomial g) Algebra.toSMul
      Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have hlift : ∀ r, algebraMap (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (relative_polynomial g)
      (algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) r) = ι r :=
    fun r => IsLocalization.lift_eq _ r
  have hinj : Function.Injective
      (algebraMap (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (relative_polynomial g)) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) b
    have h1 := congrArg (algebraMap (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (relative_polynomial g))
      (IsLocalization.mk'_spec (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) r s)
    rw [map_mul, hb, zero_mul, hlift] at h1
    rw [h_inj_60 (h1.symm.trans (map_zero ι).symm)]
    exact IsLocalization.mk'_zero _
  let d : polynomial_grid g → @Derivation ℤ (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (relative_polynomial g) _ _ _ _
      Algebra.toModule Algebra.toModule :=
    fun a => ((relative_derivation a).restrictScalars ℤ).compAlgebraMap
      (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup))
  have hd : ∀ a r, d a (algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) r) =
      relative_derivation a (ι r) := fun a r => by
    rw [← hlift r]
    rfl
  have dif_105 : ∀ f' : Frame g M, (Matrix.of fun a j => d a
      (algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup))
        (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inl (f' j)))))).det =
      algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f') := by
    intro f'
    rw [show frame_index M f' = combine_polynomial_indices fun s => theta_constant M (f' s) from rfl, ← combine_indices_algebra_map]
    congr 1
    ext a j
    rw [Matrix.of_apply, Matrix.of_apply, hd, hι, aeval_X]
    rfl
  have hlo_136 : Submodule.span (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup))
      (Set.range fun a => KaehlerDifferential.D ℤ (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup))
        (algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup))
          (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inl a))))) = ⊤ := by
    have h := CoordinateRings.localized_evaluation_map (A := ℤ)
      (B := Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup) U ht
      (fun l i => Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inl (fr l i)))) hU
    rw [eq_top_iff, ← h]
    exact Submodule.span_mono (by rintro _ ⟨p, rfl⟩; exact ⟨fr p.1 p.2, rfl⟩)
  have h_loc_9054 : algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup))
      (Ideal.Quotient.mk P.valuation_approximation_of_dedekind arithmetic_matrix_subgroup) ≠ 0 := fun h => eva_108 arithmetic_matrix_subgroup h_loc_17460 (by rw [← hι, ← hlift, h, map_zero])
  have hframe : algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f) ≠ 0 := fun h =>
    eva_108 _ hf (by rw [hW, h, mul_zero])
  refine w_arith.AnalyticHypotheses.matrix_specialization_of_injective_map hinj _
    (fun f' => algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (W f'))) d (c : relative_polynomial g) (fun f' => ?_) hlo_136
    (fun ω hω => @CoordinateRings.smooth_localization_relation ℤ _ (relative_polynomial g) (polynomial_grid g) _ _ _ _ _ _ _ _
      pairing_sub_left _ _ hinj _ _ h_loc_9054 (etale_localization_evaluation _ _ _ hfu) d
      (by have h := dif_105 f; rw [← h] at hframe; exact hframe) ω hω) f
  rw [hlift, hι, hW, dif_105]

private theorem cyclotomic_aeval_residue_character (hM : 0 < M) :
    Polynomial.aeval (residue_character_component M) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 := by
  have hn : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hn
  have hl : residue_character_component M = Complex.exp (2 * Real.pi * Complex.I / ((8 * M ^ 2 : ℕ) : ℂ)) := by
    rw [residue_character_component, Nat.cast_mul, Nat.cast_pow]
    norm_num
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic, hl]
  exact h.isRoot_cyclotomic (by positivity)

theorem WeightedGenerators.period_evaluation_compatibility_1 (h_inj_100 : dedekind_fiber.field_ideal_condition_2) (hM : 0 < M) (h4 : 4 ∣ M)
    (hfin : field_level_condition g M) (trace_bound_of_entry_bounds : level_algebraic_relation_condition g M) (log_height_rat_cast_le_1 : field_polynomial_bound g M)
    (h_loc_1568 : rank_parameter_condition g M) (P : WeightedGenerators g M)
    (σ₀ : Der_100 g 2 → Der_100 g M) (n₂ : (Der_100 g 2 → Der_100 g M) → ℤ)
    (h_ne_zero_819 : derivation_index_compatibility σ₀) (hn₂ : ∀ σ, n₂ σ ≠ 0 → derivation_index_compatibility σ)
    (h₀ : (rank_reindex_matrix M σ₀).1 ≠ 0) (h₂ : polynomial_index_of_multiplicities M n₂ ≠ 0)
    (hreg : ∀ x₁ x₂ : P.ring,
      (x₁ : relative_polynomial g) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ₀).1 →
      (x₂ : relative_polynomial g) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) :
    ∃ T : FramedConeData g M, T.CyclotomicConeConditions := by
  classical
  obtain ⟨c, hc, W, h_loc_9690, hW, D, h_loc_17854, hD⟩ := exists_common_weighted_bound P (fun f : Frame g M => frame_index M f)
    (fun E : Fin g → Der_100 g M => rank_index_polynomial M E) (matrix_size_bound_3 g) (g + 2)
    (fun f => ⟨frame_index_mem_subalgebra M f, frame_index_degree_1 M f⟩)
    (fun E => ⟨rank_index_mem_subalgebra M E, period_degree_of_rank_index_polynomial M E⟩)
  obtain ⟨r, ch, h_le_8577, hch, h_arg_7290, h_arg_4274, k₁, k₂, hk₁, hk₂⟩ := exists_reindex_chain P n₂ hn₂ h₂ σ₀ h_ne_zero_819 h₀
  obtain ⟨a, m, exists_chart_for_parameter_fiber, eqn, Δ, ha, h_mem_1469, h_loc_15054, h_loc_8800, hlo_136, h_loc_84, h_arg_892, het⟩ :=
    P.exists_affine_ratio_cover hfin trace_bound_of_entry_bounds h_loc_1568 hc W h_loc_9690 hW D h_loc_17854 hD ch h_le_8577 hch
  obtain ⟨N₁, hN₁, h_arg_3163⟩ := P.frame_polynomial_relation h_loc_1568 hc W hW D hD ch hch
  have eva_108 : ∀ G, G ∉ P.valuation_approximation_of_dedekind ↔ aeval P.standard_monomial G ≠ 0 := fun G => (P.mem_ideal_iff_aeval_eq_zero G).not
  have h_inj_168 : Function.Injective (algebraMap (polynomial_index_space_1 g) (relative_polynomial g)) := IsFractionRing.injective _ _
  have hch₁ : ch k₁ ∉ P.valuation_approximation_of_dedekind := (eva_108 _).2 (by rw [hk₁]; exact (map_ne_zero_iff _ h_inj_168).2 h₀)
  have h_loc_8917 : ∀ f : MvPolynomial P.sta_100 ℤ, ch k₂ * f ∈ P.valuation_approximation_of_dedekind ⊔ Ideal.span {ch k₁} →
      ∃ n : ℕ, 0 < n ∧ C (n : ℤ) * f ∈ P.valuation_approximation_of_dedekind ⊔ Ideal.span {ch k₁} := by
    intro f hf
    obtain ⟨a', ha', b, hb, hab⟩ := Submodule.mem_sup.1 hf
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    have ha0 : aeval P.standard_monomial a' = 0 := (P.mem_ideal_iff_aeval_eq_zero a').1 ha'
    let x₁ : P.ring := ⟨aeval P.standard_monomial (ch k₁), P.aeval_standard_monomial_mem _⟩
    let x₂ : P.ring := ⟨aeval P.standard_monomial (ch k₂), P.aeval_standard_monomial_mem _⟩
    let y : P.ring := ⟨aeval P.standard_monomial f, P.aeval_standard_monomial_mem _⟩
    let z : P.ring := ⟨aeval P.standard_monomial q, P.aeval_standard_monomial_mem _⟩
    have hxy : x₂ * y = z * x₁ := by
      apply Subtype.ext
      change aeval P.standard_monomial (ch k₂) * aeval P.standard_monomial f = aeval P.standard_monomial q * aeval P.standard_monomial (ch k₁)
      rw [← map_mul, ← map_mul, ← hab, map_add, ha0, zero_add]
    have hy : Ideal.Quotient.mk (Ideal.span {x₁}) y = 0 := by
      refine hreg x₁ x₂ hk₁ hk₂ ?_
      change Ideal.Quotient.mk _ x₂ * Ideal.Quotient.mk _ y = Ideal.Quotient.mk _ x₂ * 0
      rw [← map_mul, hxy, mul_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x₁)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hy)
    obtain ⟨n, hn, G, hG⟩ := P.exists_standard_monomial_multiple w.2
    have hN : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      rw [Nat.cast_pow]
      exact Int.natAbs_sq n
    refine ⟨n.natAbs ^ 2, pow_pos (Int.natAbs_pos.2 hn) 2, ?_⟩
    rw [hN, show C (n ^ 2) * f = (C (n ^ 2) * f - C n * G * ch k₁) + C n * G * ch k₁ by ring]
    refine Submodule.add_mem_sup ((P.mem_ideal_iff_aeval_eq_zero _).2 ?_)
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    have hwv : (w : relative_polynomial g) * aeval P.standard_monomial (ch k₁) = aeval P.standard_monomial f := congrArg Subtype.val hw
    rw [map_sub, map_mul, map_mul, map_mul, aeval_C, aeval_C, ← hG, ← hwv]
    simp only [algebraMap_int_eq, eq_intCast]
    push_cast
    ring
  obtain ⟨Nf, h_loc_23878, hlo_133⟩ := P.exists_eventual_measure_bound h_inj_100 log_height_rat_cast_le_1
    (((Finset.univ.image ch ∪ Finset.univ.image W) ∪ Finset.univ.image D).filter (· ∉ P.valuation_approximation_of_dedekind))
    (fun G hG => (Finset.mem_filter.1 hG).2) (ch k₁) (ch k₂) hch₁
    (fun x₁ x₂ h₁ h₂ => hreg x₁ x₂ (h₁.trans hk₁) (h₂.trans hk₂))
    ⟨4 ^ g, 4 ^ g, by positivity, by positivity, h_le_8577 k₁, h_le_8577 k₂⟩
  obtain ⟨value, h_loc_302⟩ : ∃ value : P.η → Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ τ, Siegel_1 τ →
      ∀ (G : MvPolynomial P.sta_100 ℤ) (F : polynomial_index_space_1 g), aeval P.standard_monomial G = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F →
        ∀ x : complex_coordinate_domain g, x.1 none = 1 → matrix_of_coordinates x.1 = τ →
          aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) G = F.1 x :=
    ⟨fun y τ => if h : Siegel_1 τ then (P.cone_condition_of_prime_windows h).choose y else 0, fun τ hτ => by
      simpa only [hτ, ↓reduceDIte] using (P.cone_condition_of_prime_windows hτ).choose_spec⟩
  set N₀ := a.natAbs * N₁ * Nf with hN₀
  have h_lt_913 : 0 < N₀ := Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.2 ha) hN₁) h_loc_23878
  have haN : ∀ N : ℕ, N₀ ∣ N → a ∣ (N : ℤ) := fun N h =>
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((dvd_mul_right a.natAbs N₁).mul_right Nf).trans h))
  have h_loc_11732 : ∀ N : ℕ, N₀ ∣ N → (N₁ : ℤ) ∣ (N : ℤ) := fun N h =>
    Int.natCast_dvd_natCast.2 (((dvd_mul_left N₁ a.natAbs).mul_right Nf).trans h)
  have h_loc_15928 : Nf ∣ N₀ := dvd_mul_left _ _
  have h_loc_8913 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun f => Ideal.Quotient.mk P.valuation_approximation_of_dedekind (W f))).radical := fun N hN k =>
    quotient_mem_radical_span _ _ (constant_mul_mem_of_dvd (h_loc_11732 N hN) (h_arg_3163 k).1)
  have h_loc_5576 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun E => Ideal.Quotient.mk P.valuation_approximation_of_dedekind (D E))).radical := fun N hN k =>
    quotient_mem_radical_span _ _ (constant_mul_mem_of_dvd (h_loc_11732 N hN) (h_arg_3163 k).2)
  have h_loc_2870 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun p : Frame g M × (Fin g → Der_100 g M) =>
        Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C a * (ch k * D p.2 * W p.1)))).radical := by
    intro N hN k
    have h₁ : Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C a * ch k)}).radical := by
      refine Ideal.le_radical ?_
      obtain ⟨b, hb⟩ := haN N hN
      have h_loc_3918 : C (N : ℤ) * ch k = C b * (C a * ch k) := by rw [hb, C_mul]; ring
      rw [h_loc_3918, map_mul (Ideal.Quotient.mk P.valuation_approximation_of_dedekind) (C b)]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C a * ch k)))
    have hmem : Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C a * ch k)} *
          Ideal.span (Set.range fun f => Ideal.Quotient.mk P.valuation_approximation_of_dedekind (W f)) *
          Ideal.span (Set.range fun E => Ideal.Quotient.mk P.valuation_approximation_of_dedekind (D E))).radical := by
      rw [Ideal.radical_mul, Ideal.radical_mul]
      exact ⟨⟨h₁, h_loc_8913 N hN k⟩, h_loc_5576 N hN k⟩
    refine Ideal.radical_mono ?_ hmem
    rw [Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le]
    intro z hz
    obtain ⟨binary_component, hxy, w, hw, rfl⟩ := Set.mem_mul.1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hxy
    obtain ⟨E, rfl⟩ := hw
    obtain ⟨f, rfl⟩ := hy
    rw [Set.mem_singleton_iff.1 hx]
    refine Ideal.subset_span ⟨(f, E), ?_⟩
    simp only [map_mul]
    ring
  have hsmooth : ∀ N : ℕ, N₀ ∣ N → ∀ k,
      Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * ch k))) :=
    fun N hN k => CoordinateRings.smooth_localization_away _ _ (h_loc_2870 N hN k) fun p =>
      CoordinateRings.smooth_of_etale_aeval _ (het k p.1 p.2)
  have hint : ∀ y, ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.sta_100 ℤ) ∈ P.valuation_approximation_of_dedekind := by
    intro y
    obtain ⟨q, hq, tan_101⟩ := P.integral y
    refine ⟨q, hq, (P.mem_ideal_iff_aeval_eq_zero _).2 ?_⟩
    have hφ : (aeval P.standard_monomial : MvPolynomial P.sta_100 ℤ →ₐ[ℤ] relative_polynomial g).toRingHom.comp
        (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (relative_polynomial g)) (relative_polynomial_of_rank M) :=
      MvPolynomial.ringHom_ext (fun n => ring_hom_int_constant_eq _ _ n)
        (fun a => by simp [WeightedGenerators.standard_monomial])
    have h := Polynomial.hom_eval₂ q (rename Sum.inl).toRingHom
      (aeval P.standard_monomial : MvPolynomial P.sta_100 ℤ →ₐ[ℤ] relative_polynomial g).toRingHom (X (Sum.inr y))
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.trans tan_101
  refine ⟨{
      cone :=
        { θ := Der_100 g M, η := P.η, Φ := Frame g M, A := Fin m, wt := P.wt, «I» := P.valuation_approximation_of_dedekind,
          eventually_filtration_succ_eq := fun G hG n => P.weighted_homogeneous_component_mem hG n, integral := hint,
          k₁ := matrix_size_bound_3 g, W := W, weighted_homogeneous_2 := h_loc_9690,
          bound := fun α => (Finset.univ.image fun i => (Sum.inl ((exists_chart_for_parameter_fiber α).2.1 i) : P.sta_100))ᶜ,
          eqn := eqn, section_mem_ring_of_prime_power_window := h_mem_1469, Δ := Δ, polynomial_family_spec := h_loc_15054, mul_right_compatibility := h_loc_8800, span := hlo_136 }
      index_equiv_3 := Equiv.refl _, frame_equiv := Equiv.refl _, value := value, c := c, constant_coeff_pos_of_quadratic := hc, k₁_eq := rfl,
      dense_rational_place_criterion := ?_, ρ := (aeval P.standard_monomial : MvPolynomial P.sta_100 ℤ →ₐ[ℤ] relative_polynomial g).toRingHom,
      evaluation_identity_1 := rfl, map_X_inl := fun a => aeval_X _ _, map_cone_weight := hW, D := D, weighted_homogeneous_1 := h_loc_17854, map_matrix_element := hD,
      root := X (Sum.inr P.root), root_weighted_homogeneous := ?_, map_root_1 := (aeval_X _ _).trans P.general_position_singleton_of_pow_eq_one,
      r := r, ch := ch, weighted_homogeneous := h_le_8577, exists_integer_weights := ?_,
      polynomial_ne_zero_1 := fun k => (eva_108 _).2 (h_arg_7290 k),
      exists_polynomial_of_mem := fun F hF => P.exists_substitution_difference hF, exists_mul_pow_mem_of_mem_minimal_prime := ?_,
      polynomial_degree_condition_124 := fun G d hG => P.relative_degree_of_weighted_homogeneous hG,
      N₀ := N₀, initial_index_pos := h_lt_913, smooth := hsmooth,
      matrix_of_diagonal_off_range := fun N hN k => span_localization_eq_top_of_mem_radical _ (h_loc_8913 N hN k),
      span_range_deriv_eq_top_of_transcendence_basis := fun N hN k => span_localization_eq_top_of_mem_radical _ (h_loc_5576 N hN k), univariate_coordinate_grading := ?_,
      Φ := Polynomial.cyclotomic (8 * M ^ 2) ℤ, monic_1 := Polynomial.cyclotomic.monic _ _,
      prime_condition_4 := ?_, separable_mod_prime := fun p hp h_loc_6042 => (hlo_133 p hp fun h => h_loc_6042 (h.trans h_loc_15928)).1,
      k₁ := k₁, k₂ := k₂, fibre := ?_, exists_product_dvd_delta := ?_, mem_radical_span_of_basic_open_cover := ?_ },
    ⟨rfl, fun σ hσ h_le_6533 => h_arg_4274 σ hσ fun h => h_le_6533 (Subtype.ext h), h_loc_8917⟩⟩
  · intro τ hτ
    obtain ⟨x₀, h_arg_10531, h_arg_9899⟩ := exists_siegel_lift_with_value hτ 1
    have wed_100 : ∀ (G : MvPolynomial P.sta_100 ℤ) (F : polynomial_index_space_1 g),
        aeval P.standard_monomial G = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F →
        aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) G = w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀ F :=
      fun G F h => h_loc_302 τ hτ G F h x₀ h_arg_9899 h_arg_10531
    have blo_104 : ∀ f, w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀ (frame_index M f) = derivation_divergence M τ f := fun f => by
      change (frame_index M f).1 x₀ = _
      rw [frame_index_apply, h_arg_9899, h_arg_10531, one_pow, one_mul]
    have hT : ∀ σ, w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀ (rank_reindex_matrix M σ).1 = theta_level_value M τ σ := by
      intro σ
      rw [rank_reindex_matrix, SubmonoidClass.coe_finsetProd, map_prod, theta_level_value]
      refine Finset.prod_congr rfl fun s _ => ?_
      change (theta_constant M (σ s)).1 x₀ = _
      rw [theta_coordinate_apply, h_arg_9899, h_arg_10531, one_mul]
    have h_loc_3366 : ∀ f, aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) (W f) =
        c * derivation_divergence M τ f := fun f => by
      rw [wed_100 (W f) ((c : polynomial_index_space_1 g) * frame_index M f) (by rw [map_mul, map_natCast]; exact hW f), map_mul,
        map_natCast, blo_104]
    have h_loc_17076 : ∀ E, aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) (D E) =
        c * w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀ (rank_index_polynomial M E) := fun E => by
      rw [wed_100 (D E) ((c : polynomial_index_space_1 g) * rank_index_polynomial M E) (by rw [map_mul, map_natCast]; exact hD E), map_mul,
        map_natCast]
    have hI : ∀ G ∈ P.valuation_approximation_of_dedekind, aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) G = 0 := fun G hG =>
      (wed_100 G 0 (by rw [map_zero]; exact (P.mem_ideal_iff_aeval_eq_zero G).1 hG)).trans (map_zero _)
    obtain ⟨σ, hσ, hστ⟩ := h_loc_1568.2 τ hτ
    let φ : rational_polynomial_subalgebra g M →+* ℂ :=
      (w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀).toRingHom.comp (rational_polynomial_subalgebra g M).val.toRingHom
    have h_ne_zero_604 : φ (rank_reindex_matrix M σ) ≠ 0 := by
      change w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀ (rank_reindex_matrix M σ).1 ≠ 0
      rw [hT]
      exact hστ
    obtain ⟨f, hf⟩ := exists_generator_image_ne_zero φ _ (h_loc_1568.1 σ hσ).1 h_ne_zero_604
    obtain ⟨E, hE⟩ := exists_generator_image_ne_zero φ _ (h_loc_1568.1 σ hσ).2 h_ne_zero_604
    change w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀ (frame_index M f) ≠ 0 at hf
    change w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀ (rank_index_polynomial M E) ≠ 0 at hE
    rw [blo_104] at hf
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    change (∀ G ∈ P.valuation_approximation_of_dedekind, aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) G = 0) ∧
      (∃ α, aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) (Δ α) ≠ 0) ∧
      (∃ f, aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) (W f) ≠ 0) ∧
      ∀ f, aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) (W f) = c * derivation_divergence M τ f
    refine ⟨hI, ?_, ⟨f, by rw [h_loc_3366]; exact mul_ne_zero hc' hf⟩, h_loc_3366⟩
    obtain ⟨h_loc_22116, h_loc_7430⟩ := h_arg_4274 σ hσ fun h => hστ (by rw [← hT, h, map_zero])
    by_contra szp_100
    push Not at szp_100
    let ψ : MvPolynomial P.sta_100 ℤ →+* ℂ :=
      (aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) : MvPolynomial P.sta_100 ℤ →ₐ[ℤ] ℂ).toRingHom
    have hle : P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range Δ) ≤ RingHom.ker ψ :=
      sup_le (fun G hG => hI G hG) (Ideal.span_le.2 (by rintro _ ⟨α, rfl⟩; exact szp_100 α))
    have h0 := (RingHom.ker_isPrime ψ).radical_le_iff.2 hle (h_arg_892 h_loc_22116 f E)
    rw [RingHom.mem_ker] at h0
    change aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) (C a * (ch h_loc_22116 * D E * W f)) = 0 at h0
    rw [map_mul, map_mul, map_mul, aeval_C, wed_100 _ _ h_loc_7430, hT, h_loc_17076, h_loc_3366] at h0
    refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hστ (mul_ne_zero hc' hE)) (mul_ne_zero hc' hf)) h0
    simpa using ha
  · rw [← P.root_weight_eq_zero]
    exact isWeightedHomogeneous_X ℤ _ (Sum.inr P.root : P.sta_100)
  · intro k
    obtain ⟨n, hn, e⟩ := hch k
    refine ⟨n, hn, e.trans ?_⟩
    simp only [polynomial_index_of_multiplicities, map_sum, map_mul, map_intCast]
  · intro G k
    obtain ⟨n, hn, e⟩ := hch k
    obtain ⟨hx, hxi⟩ := P.standard_evaluation_integral G
    obtain ⟨m', hm'⟩ := integral_element_multiple_mem hfin trace_bound_of_entry_bounds h_loc_1568 hn hx hxi
    obtain ⟨F, hF, h_monic_44⟩ := Subalgebra.mem_map.1 hm'
    refine ⟨m', F, hF, ?_⟩
    change aeval P.standard_monomial G * aeval P.standard_monomial (ch k) ^ m' = _
    rw [e, ← h_monic_44]
    rfl
  · intro N hN k f hf
    change W f ∉ P.valuation_approximation_of_dedekind at hf
    by_cases ht : C (N : ℤ) * ch k ∈ P.valuation_approximation_of_dedekind
    · have h0 : (0 : P.exists_factor_cyclic_quotient) ∈ Submonoid.powers (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * ch k)) :=
        (Submonoid.mem_powers_iff _ _).2 ⟨1, by rw [pow_one, Ideal.Quotient.eq_zero_iff_mem.2 ht]⟩
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * ch k))) :=
        IsLocalization.subsingleton h0
      exact ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    · refine Classical.choice ?_
      have h_loc_20200 : aeval P.standard_monomial (ch k) ≠ 0 := fun h =>
        ht ((P.mem_ideal_iff_aeval_eq_zero _).2 (by rw [map_mul, h, mul_zero]))
      obtain ⟨E, hE⟩ : ∃ E, D E ∉ P.valuation_approximation_of_dedekind := by
        by_contra szp_100
        push Not at szp_100
        obtain ⟨n, hn⟩ := h_loc_5576 N hN k
        have h_loc_22273 : Ideal.span (Set.range fun E => Ideal.Quotient.mk P.valuation_approximation_of_dedekind (D E)) = ⊥ :=
          Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.2 (szp_100 E))
        rw [h_loc_22273, Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, P.mem_ideal_iff_aeval_eq_zero, map_pow] at hn
        exact ht ((P.mem_ideal_iff_aeval_eq_zero _).2 (pow_eq_zero_iff'.1 hn).1)
      have h_loc_17460 : C a * (ch k * D E * W f) ∉ P.valuation_approximation_of_dedekind := by
        rw [eva_108, map_mul, map_mul, map_mul, aeval_C]
        refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero h_loc_20200 ((eva_108 _).1 hE)) ((eva_108 _).1 hf))
        rw [algebraMap_int_eq, eq_intCast]
        have : CharZero (relative_polynomial g) := charZero_of_injective_algebraMap (algebraMap ℚ (relative_polynomial g)).injective
        exact_mod_cast ha
      have := hsmooth N hN k
      exact weighted_frame_polynomial_representation P W hW
        (fun p : Frame g M × (Fin g → Der_100 g M) => Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C a * (ch k * D p.2 * W p.1)))
        Prod.fst (fun p => het k p.1 p.2) ht (h_loc_2870 N hN k) f hf h_loc_17460 (het k f E)
  · change Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.sta_100 ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      P.valuation_approximation_of_dedekind
    rw [P.mem_ideal_iff_aeval_eq_zero, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (P.gen P.root) _ = 0
    rw [P.general_position_singleton_of_pow_eq_one, Polynomial.aeval_algebraMap_apply, cyclotomic_aeval_residue_character hM, map_zero]
  · intro p hp h_loc_6042 transfer_of_algebraic_independent_images _ _ ω hω
    obtain ⟨hprime, hnot, h_loc_12347⟩ := (hlo_133 p hp fun h => h_loc_6042 (h.trans h_loc_15928)).2 transfer_of_algebraic_independent_images ω hω
    refine ⟨hprime, fun k' hk' => hnot _ ?_, fun f hf => hnot _ ?_, fun E hE => hnot _ ?_, h_loc_12347⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem ch (Finset.mem_univ k'))), hk'⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem W (Finset.mem_univ f))), hf⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_right _
        (Finset.mem_image_of_mem D (Finset.mem_univ E)), hE⟩
  · intro α
    exact ⟨(exists_chart_for_parameter_fiber α).1, (exists_chart_for_parameter_fiber α).2.1, (exists_chart_for_parameter_fiber α).2.2, (h_loc_84 α).1, (h_loc_84 α).2.1,
      (dvd_mul_left _ _).trans (h_loc_84 α).2.2⟩
  · intro k f E
    obtain ⟨b, hb⟩ := haN N₀ dvd_rfl
    have h := Ideal.mul_mem_left _ (C b) (h_arg_892 k f E)
    convert h using 1
    rw [hb, C_mul]
    ring

theorem WeightedGenerators.derivation_rank_level_comparison (h_inj_100 : dedekind_fiber.field_ideal_condition_2) (hM : 0 < M) (h4 : 4 ∣ M)
    (hfin : field_level_condition g M) (trace_bound_of_entry_bounds : level_algebraic_relation_condition g M) (log_height_rat_cast_le_1 : field_polynomial_bound g M)
    (h_loc_1568 : rank_parameter_condition g M) (P : WeightedGenerators g M)
    (σ₀ : Der_100 g 2 → Der_100 g M) (n₂ : (Der_100 g 2 → Der_100 g M) → ℤ)
    (h_ne_zero_819 : derivation_index_compatibility σ₀) (hn₂ : ∀ σ, n₂ σ ≠ 0 → derivation_index_compatibility σ)
    (h₀ : (rank_reindex_matrix M σ₀).1 ≠ 0) (h₂ : polynomial_index_of_multiplicities M n₂ ≠ 0)
    (hreg : ∀ x₁ x₂ : P.ring,
      (x₁ : relative_polynomial g) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ₀).1 →
      (x₂ : relative_polynomial g) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) :
    Nonempty (FramedConeData g M) :=
  let ⟨T, _⟩ := P.period_evaluation_compatibility_1 h_inj_100 hM h4 hfin trace_bound_of_entry_bounds log_height_rat_cast_le_1 h_loc_1568 σ₀ n₂ h_ne_zero_819 hn₂ h₀ h₂ hreg
  ⟨T⟩

end w_arith.AbelianHeights_1
