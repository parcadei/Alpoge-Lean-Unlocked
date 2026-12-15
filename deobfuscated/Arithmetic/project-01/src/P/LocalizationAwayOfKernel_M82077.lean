module
public import P.ChartDenPowMemSpanMinors_M19866

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open MvPolynomial w_arith.number_field_valuation_condition_1

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {h' h : R}

private abbrev inclusion_algebra (hle : localization_relation_of_weighted_sum_eq_zero K h' ≤ localization_relation_of_weighted_sum_eq_zero K h) : Algebra (localization_relation_of_weighted_sum_eq_zero K h') (localization_relation_of_weighted_sum_eq_zero K h) :=
  (Subalgebra.inclusion hle).toRingHom.toAlgebra

private theorem localization_away_of_kernel (hle : localization_relation_of_weighted_sum_eq_zero K h' ≤ localization_relation_of_weighted_sum_eq_zero K h)
    [IsLocalization.Away h (localization_relation_of_weighted_sum_eq_zero K h)] :
    letI := inclusion_algebra hle
    IsLocalization.Away (algebraMap R (localization_relation_of_weighted_sum_eq_zero K h') h) (localization_relation_of_weighted_sum_eq_zero K h) := by
  let := inclusion_algebra hle
  have hR (r : R) : algebraMap (localization_relation_of_weighted_sum_eq_zero K h') (localization_relation_of_weighted_sum_eq_zero K h) (algebraMap R _ r) = algebraMap R _ r := rfl
  refine ⟨?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    simpa [hR] using (IsLocalization.Away.algebraMap_isUnit (S := localization_relation_of_weighted_sum_eq_zero K h) h).pow n
  · obtain ⟨⟨r, _, n, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers h) z
    exact ⟨⟨algebraMap R _ r, _, n, rfl⟩, by simpa [hR] using hz⟩
  · simp [Subalgebra.inclusion_injective hle hab]

private theorem generating_point_base_change {A B ι ν : Type} [CommRing A] [CommRing B] [Algebra A K] [Algebra B K]
    {g : ℕ} {y : ι → K} (P : GeneratingPointData A ν g y) (P' : GeneratingPointData B ν g y)
    (hd : ∀ j f, P'.deriv j f = P.deriv j f) (hc : P'.index_eq = P.index_eq)
    (wed_100 : P'.volume = P.volume) (E : Fin g → ν) (j : Fin g) (v : K) :
    P'.field E j v = P.field E j v := by
  simp [GeneratingPointData.field, GeneratingPointData.polynomial_list_entry, hd, hc, wed_100]

theorem multivariate_polynomial_identity_8 : polynomial_family_condition_2 := by
  intro hA hC hP hR hF hN hW hV R K _ _ _ g F i E h hh hdvd
  obtain ⟨hloc, hsub⟩ := hA R K F.injective h hh
  have hle := hsub _ (dvd_of_mul_right_dvd hdvd)
  let := inclusion_algebra hle
  have : IsScalarTower (localization_relation_of_weighted_sum_eq_zero K (F.den i)) (localization_relation_of_weighted_sum_eq_zero K h) K := .of_algebraMap_eq fun _ => rfl
  have := localization_away_of_kernel hle
  set M := Submonoid.powers (algebraMap R (localization_relation_of_weighted_sum_eq_zero K (F.den i)) h)
  obtain ⟨P, hd, hc, wed_100, hm, hf⟩ :=
    hP (localization_relation_of_weighted_sum_eq_zero K (F.den i)) (localization_relation_of_weighted_sum_eq_zero K h) K _ _ M g F.coord (F.polynomial_eq_1 i)
  obtain ⟨l, hl, hs⟩ :=
    hF (localization_relation_of_weighted_sum_eq_zero K (F.den i)) (localization_relation_of_weighted_sum_eq_zero K h) K _ _ M F.coord _ (F.form i) (F.local_polynomial_condition_3 i)
  have hl' (f : F.CommonFormallyEtaleHypersurfaceChart) (t : K) (ht ht') :
      l f ⟨t, ht'⟩ = algebraMap (localization_relation_of_weighted_sum_eq_zero K (F.den i)) (localization_relation_of_weighted_sum_eq_zero K h) (F.form i f ⟨t, ht⟩) := by
    obtain ⟨_, e⟩ := hl f t ht
    exact e
  have hunit : IsUnit (algebraMap R (localization_relation_of_weighted_sum_eq_zero K h) h) := IsLocalization.Away.algebraMap_isUnit h
  have := F.polynomial_instance i
  have : Algebra.FormallySmooth (localization_relation_of_weighted_sum_eq_zero K (F.den i)) (localization_relation_of_weighted_sum_eq_zero K h) := .of_isLocalization M
  refine ⟨{
    base := E
    polynomial_eq_1 := P
    deriv_eq := fun j f => (hd j f).trans (F.local_polynomial_condition_4 i j f)
    eq_trans_2 := hc.trans (F.parameter_condition i)
    residue_value_eq := wed_100.trans (F.mem_chart i)
    scaled_minor_formula := fun E => by rw [hm, F.local_specialization]; rfl
    polynomial_compatibility_7 := by
      rw [hm, F.local_specialization]
      exact (isUnit_of_dvd_unit (map_dvd _ (dvd_of_mul_left_dvd hdvd)) hunit :)
    injective := Subtype.val_injective
    smooth := fun c => (hC (localization_relation_of_weighted_sum_eq_zero K (F.den i)) (localization_relation_of_weighted_sum_eq_zero K h) K _ M F.coord).1 c (F.smooth i c)
    faithful := fun c => hf c (F.faithful i c)
    eventually_filtration_succ_eq := (hR (localization_relation_of_weighted_sum_eq_zero K (F.den i)) (localization_relation_of_weighted_sum_eq_zero K h) K _ M F.coord).2 (F.eventually_filtration_succ_eq i)
    frobenius_lift_approximation := fun T _ _ q m hm => by
      let : Algebra (localization_relation_of_weighted_sum_eq_zero K (F.den i)) T :=
        ((algebraMap (localization_relation_of_weighted_sum_eq_zero K h) T).comp (algebraMap (localization_relation_of_weighted_sum_eq_zero K (F.den i)) (localization_relation_of_weighted_sum_eq_zero K h))).toAlgebra
      rw [evaluation_ideal, (hR (localization_relation_of_weighted_sum_eq_zero K (F.den i)) (localization_relation_of_weighted_sum_eq_zero K h) K _ M F.coord).1, evaluation_ideal,
        Ideal.map_map]
      convert hV _ T _ _ q m (F.frobenius_lift_approximation i T q m hm) using 2
      exact RingHom.ext (map_map _ _)
    rank_le := hN (localization_relation_of_weighted_sum_eq_zero K (F.den i)) (localization_relation_of_weighted_sum_eq_zero K h) K _ M F.coord _ _ Subtype.val_injective
      Subtype.val_injective (F.finrank_eq i)
    form := l
    coefficient_bound_5 := fun f γ => by rw [hl' f _ (monomial_mem_span_1 _ _ _), F.coefficient_bound_5]; rfl
    local_polynomial_condition_3 := hs
    independent := fun A _ x hb => by
      obtain ⟨β, hβ⟩ := F.independent i A (x.comp (algebraMap _ _)) hb
      refine ⟨β, ?_⟩
      convert hβ using 3 with b f
      simp only [RingHom.comp_apply, generating_point_base_change _ _ hd hc wed_100]
      rw [← hl']
    exists_point := fun A _ x => by
      obtain ⟨e, he⟩ := F.exists_point i A (x.comp (algebraMap _ _))
      exact (hC (localization_relation_of_weighted_sum_eq_zero K (F.den i)) (localization_relation_of_weighted_sum_eq_zero K h) K _ M F.coord).2.2 A F.origin x e he
    localization_comp_eq := .comp ℤ (localization_relation_of_weighted_sum_eq_zero K (F.den i)) (localization_relation_of_weighted_sum_eq_zero K h)
    polynomial_instance := .of_isLocalization (Submonoid.powers h)
    univariate_coordinate_grading := fun f => (hW (localization_relation_of_weighted_sum_eq_zero K (F.den i)) (localization_relation_of_weighted_sum_eq_zero K h) _ M _ _ (F.univariate_coordinate_grading i f)).some }, rfl⟩

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
