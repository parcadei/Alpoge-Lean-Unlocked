module
public import P.ExistsEvenPeriodWitnesses_M57245
public import P.ExistsLiftedFieldBasis_M65004
public import P.LocalProfilesLeOne_M36059

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}
variable [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility]

variable {t f : L}

private theorem valuation_aeval_le_one_13 {K M : Type} [Field K] [Field M] [Algebra K M] (P : PadicComplexValuation K M) {x : M}
    (hx : P.1 x ≤ 1) (q : K[X]) : P.1 (aeval x q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine P.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine mul_le_one' ?_ (pow_le_one' hx _)
  rcases eq_or_ne (q.coeff i) 0 with h | h
  · simp [h]
  · exact (P.2.2 _ h).le

private theorem valuation_root_monic_le_one {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {q : K[X]} (hq : q.Monic) (hc : ∀ i, v (q.coeff i) ≤ 1) {y : K} (hy : q.eval y = 0) :
    v y ≤ 1 := by
  have hl : q ∈ lifts v.integer.subtype := (lifts_iff_coeff_lifts q).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨q', hq', -, hm⟩ := lifts_and_natDegree_eq_and_monic hl hq
  refine (Valuation.integer.integers v).mem_of_integral ⟨q', hm, ?_⟩
  rw [← hy, ← hq', eval_map]
  rfl

private theorem nested_aeval_eq_map_eval {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (x y : B)
    (G : A[X][X]) : aevalAeval x y G = (G.map (aeval x : A[X] →ₐ[A] B).toRingHom).eval y := by
  have h : ((aevalAeval x y : A[X][X] →ₐ[A] B) : A[X][X] →+* B) =
      (evalRingHom y).comp (mapRingHom (aeval x : A[X] →ₐ[A] B).toRingHom) :=
    ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun φ : A[X][X] →+* B => φ G) h

omit [IsAlgClosed analytic_growth_bound_of_local_estimates] in
theorem DegreePreservingParameter.residue_specialization_of_core (ht : R.DegreePreservingParameter t) (hf : f ∈ valuation_subalgebra k t) (hW : f ∈ R.W) :
    ∃ p : R.base_valuation_subring[X][X], p.Monic ∧ aevalAeval t f p = 0 := by
  classical
  have trace_bound_of_entry_bounds : Transcendental k t := transcendental_of_growth ht.transcendental
  obtain ⟨n, y, hy⟩ := ht.exists_lifted_field_basis
  let _ : Algebra k[X] L := (aeval t : k[X] →ₐ[k] L).toRingHom.toAlgebra
  let _ : Algebra k[X] k⟮t⟯ := (aeval (AdjoinSimple.gen k t) : k[X] →ₐ[k] k⟮t⟯).toRingHom.toAlgebra
  have : IsScalarTower k[X] k⟮t⟯ L := IsScalarTower.of_algebraMap_eq fun q => by
    change aeval t q = algebraMap k⟮t⟯ L (aeval (AdjoinSimple.gen k t) q)
    rw [← aeval_algebraMap_apply]
    rfl
  have : IsFractionRing k[X] k⟮t⟯ :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors k[X])
      (AlgEquiv.ofRingEquiv (f := (RatFunc.algEquivOfTranscendental t trace_bound_of_entry_bounds).toRingEquiv) fun q => by
        change RatFunc.algEquivOfTranscendental t trace_bound_of_entry_bounds (algebraMap k[X] (RatFunc k) q) = _
        rw [RatFunc.algEquivOfTranscendental_algebraMap]
        rfl)
  have hint : IsIntegral k[X] f := by
    let A : Subalgebra k L := (aeval t : k[X] →ₐ[k] L).range
    have htA : t ∈ A := ⟨X, aeval_X t⟩
    obtain ⟨q, hqm, hq⟩ := integral_of_valuation_bounds A (fun P hP => hf P (hP t htA)) ⟨t, htA, trace_bound_of_entry_bounds⟩
    let φ : k[X] →+* A := ((aeval t : k[X] →ₐ[k] L).rangeRestrict : k[X] →+* A)
    have hl : q ∈ lifts φ := (lifts_iff_coeff_lifts q).2 fun i =>
      (aeval t : k[X] →ₐ[k] L).rangeRestrict_surjective (q.coeff i)
    obtain ⟨q', h_loc_2510, -, h_monic_5⟩ := lifts_and_natDegree_eq_and_monic hl hqm
    refine ⟨q', h_monic_5, ?_⟩
    rw [← h_loc_2510, eval₂_map] at hq
    exact hq
  have stable_subspace_of_commuting_span := minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hint
  have hcoeff : ∀ i j, ((minpoly k[X] f).coeff i).coeff j ∈ R.base_valuation_subring := fun i j => by
    have h1 := hy.henselian_comap_finite_extension hW i
    rw [stable_subspace_of_commuting_span, coeff_map] at h1
    have h2 : ((algebraMap k[X] k⟮t⟯ ((minpoly k[X] f).coeff i) : k⟮t⟯) : L) =
        aeval t ((minpoly k[X] f).coeff i) := (IsScalarTower.algebraMap_apply k[X] k⟮t⟯ L _).symm
    rw [h2] at h1
    exact ValuationSubring.mem_comap.mpr (mem_iff_valuation_le_one.mpr
      (((exists_coeff_valuation_eq ht.transcendental _).1 j).trans (mem_iff_valuation_le_one.mp h1)))
  have hl : minpoly k[X] f ∈ lifts (mapRingHom (algebraMap R.base_valuation_subring k)) :=
    (lifts_iff_coeff_lifts _).2 fun i => by
      obtain ⟨c, hc, -⟩ := exists_algebraic_polynomial_lift (hcoeff i)
      exact ⟨c, hc⟩
  obtain ⟨p, h_loc_4767, -, projection_intertwines_matrix⟩ := lifts_and_natDegree_eq_and_monic hl (minpoly.monic hint)
  refine ⟨p, projection_intertwines_matrix, ?_⟩
  have hE : ((aevalAeval t f : R.base_valuation_subring[X][X] →ₐ[R.base_valuation_subring] L) : R.base_valuation_subring[X][X] →+* L) =
      (eval₂RingHom (algebraMap k[X] L) f).comp (mapRingHom (mapRingHom (algebraMap R.base_valuation_subring k))) := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_coe, aevalAeval_C, RingHom.comp_apply, coe_mapRingHom, map_C, coe_eval₂RingHom,
        eval₂_C]
      change _ = aeval t _
      rw [aeval_map_algebraMap]
    · simp
  have h3 := congrArg (fun φ : R.base_valuation_subring[X][X] →+* L => φ p) hE
  simp only [RingHom.coe_coe, RingHom.comp_apply, coe_mapRingHom, coe_eval₂RingHom] at h3
  rw [h3, h_loc_4767, ← aeval_def, minpoly.aeval]

omit [IsAlgClosed analytic_growth_bound_of_local_estimates] in
theorem DegreePreservingParameter.residue_mem_valuation_subalgebra (ht : R.DegreePreservingParameter t) (hf : f ∈ valuation_subalgebra k t) :
    R.exists_surjective_residue_map_1 f ∈ valuation_subalgebra analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t) := by
  by_cases hW : f ∈ R.W
  · obtain ⟨p, projection_intertwines_matrix, hp⟩ := ht.residue_specialization_of_core hf hW
    have h := (residue_bivariate_eval ht.mem hW p).2
    rw [hp, residue_mul_eq_zero] at h
    intro P hP
    rw [nested_aeval_eq_map_eval] at h
    refine valuation_root_monic_le_one P.1 ((projection_intertwines_matrix.map _).map _) (fun i => ?_) h.symm
    rw [coeff_map]
    exact valuation_aeval_le_one_13 P hP _
  · rw [residue_eq_zero_of_not_mem hW]
    exact zero_mem _

omit [IsAlgClosed analytic_growth_bound_of_local_estimates] in
theorem DegreePreservingParameter.eval_mem_weight_filtration (ht : R.DegreePreservingParameter t) (hf : f ∈ valuation_subalgebra k t) (hW : f ∈ R.W) {P : PadicComplexValuation k L}
    (hP : P.1 t ≤ 1) (wed_100 : P.ev t ∈ R.base_valuation_subring) : P.ev f ∈ R.base_valuation_subring := by
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := ht.residue_specialization_of_core hf hW
  obtain ⟨φ, hφ⟩ := P.map_ev
  let ι : k →+* P.1.valuationSubring :=
    (algebraMap k L).codRestrict P.1.valuationSubring fun a => (Valuation.mem_valuationSubring_iff _ _).2 (by
      rcases eq_or_ne a 0 with rfl | h
      · simp
      · exact (P.2.2 a h).le)
  have h_loc_704 : ∀ a, φ (ι a) = a := fun a => (hφ _).trans (P.eval_eq_quadratic_remainder (by simp [ι]))
  let a : R.base_valuation_subring := ⟨P.ev t, wed_100⟩
  let E : R.base_valuation_subring[X][X] →+* P.1.valuationSubring :=
    eval₂RingHom (eval₂RingHom (ι.comp R.base_valuation_subring.subtype) ⟨t, hP⟩) ⟨f, hf P hP⟩
  have hE : ∀ u, (E u : L) = aevalAeval t f u := by
    have h : P.1.valuationSubring.subtype.comp E =
        ((aevalAeval t f : R.base_valuation_subring[X][X] →ₐ[R.base_valuation_subring] L) : R.base_valuation_subring[X][X] →+* L) := by
      refine ringHom_ext (fun b => ?_) (by simp [E])
      simp only [RingHom.comp_apply, E, coe_eval₂RingHom, eval₂_C, RingHom.coe_coe, aevalAeval_C]
      rw [aeval_def, hom_eval₂]
      rfl
    exact fun u => congrArg (fun φ : R.base_valuation_subring[X][X] →+* L => φ u) h
  have h_loc_18430 : φ.comp E = (eval₂RingHom (algebraMap R.base_valuation_subring k) (P.ev f)).comp (mapRingHom (evalRingHom a)) := by
    refine ringHom_ext (fun b => ?_) ?_
    · simp only [RingHom.comp_apply, E, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_C, coe_evalRingHom]
      rw [hom_eval₂]
      have hc : φ.comp (ι.comp R.base_valuation_subring.subtype) = algebraMap R.base_valuation_subring k :=
        RingHom.ext fun c => h_loc_704 c
      rw [hc, hφ]
      exact eval₂_at_apply (algebraMap R.base_valuation_subring k) a
    · simp [E, hφ]
  have h0 : eval₂ (algebraMap R.base_valuation_subring k) (P.ev f) (p.map (evalRingHom a)) = 0 := by
    have h := congrArg (fun g : R.base_valuation_subring[X][X] →+* k => g p) h_loc_18430
    simp only [RingHom.comp_apply, coe_eval₂RingHom, coe_mapRingHom] at h
    rw [← h, hφ, hE, hp]
    exact P.eval_eq_quadratic_remainder (by simp)
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp ⟨_, projection_intertwines_matrix.map _, h0⟩
  rw [← hb]
  exact b.2

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1
