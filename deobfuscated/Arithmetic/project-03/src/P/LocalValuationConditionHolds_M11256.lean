import P.FrobeniusScalingOfPowMemSubring_M11475

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron_1

namespace local_valuation_condition_holds_2

instance comm_monoid_base_change {R S : Type} [CommRing R] [CommRing S] (e : R →+* S)
    (G : affine_group_type R) [IsCommMonObj G.X] : IsCommMonObj (stable_under_base_changed_endomorphism e G).X :=
  ((Over.pullback (Spec.map (CommRingCat.ofHom e))).mapCommMon.obj (CommMon.mk G.X)).comm

lemma scheme_condition_of_base_change {R S : Type} [CommRing R] [CommRing S] (e : R →+* S)
    (G : affine_group_type R) (h : relative_scheme_condition G.X) : relative_scheme_condition (stable_under_base_changed_endomorphism e G).X := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom _)),
    inferInstanceAs (QuasiCompact (pullback.snd G.X.hom _))⟩

lemma fiber_point_bound (bp : bounded_polynomial_configuration) {R : Type} [CommRing R] (G : affine_group_type R)
    (k : Type) [Field k] (e : R →+* k) (n : ℕ) (hT : finite_geometric_torsion (stable_under_base_changed_endomorphism e G) n)
    (Ω : Type) [Field Ω] (h_loc_16503 : R →+* Ω) (ψ : k →+* Ω) (h : ψ.comp e = h_loc_16503) :
    {P : Over.mk (Spec.map (CommRingCat.ofHom h_loc_16503)) ⟶ G.X | P ^ n = 1}.Finite := by
  subst h
  let := ψ.toAlgebra
  obtain ⟨φ, -⟩ := bp R k e G (Spec (.of Ω)) (Spec.map (CommRingCat.ofHom ψ))
    (Spec.map (CommRingCat.ofHom (ψ.comp e))) (by rw [CommRingCat.ofHom_comp, Spec.map_comp])
  refine ((hT Ω).image φ).subset ?_
  intro P hP
  refine ⟨φ.symm P, ?_, by simp⟩
  simp only [Set.mem_ofPred_eq] at hP ⊢
  rw [← map_pow, hP, map_one]

lemma group_scheme_of_fiber_conditions (bp : bounded_polynomial_configuration) (pt : ideal_galois_type) (exists_common_period_mod_ideal : finite_geometric_torsion_over_finite_field) {K : Type} [Field K]
    [NumberField K] (G : affine_group_type (𝓞 K)) [IsCommMonObj G.X] (hG : relative_scheme_condition G.X)
    (hlo_133 : ∀ (κ : Type) [Field κ] (e : 𝓞 K →+* κ), Surjective e →
      affine_group_height_condition (stable_under_base_changed_endomorphism e G))
    (n : ℕ) (hn : 0 < n) (Ω : Type) [Field Ω] (q : Spec (.of Ω) ⟶ Spec (.of (𝓞 K))) :
    {P : Over.mk q ⟶ G.X | P ^ n = 1}.Finite := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ : 𝓞 K →+* Ω, Spec.map (CommRingCat.ofHom ψ) = q :=
    ⟨(Spec.preimage q).hom, by simp⟩
  by_cases h0 : RingHom.ker ψ = ⊥
  · have hψ : Injective ψ := (RingHom.injective_iff_ker_eq_bot ψ).mpr h0
    refine fiber_point_bound bp G K (algebraMap (𝓞 K) K) n ?_ Ω ψ (IsFractionRing.lift hψ)
      (RingHom.ext fun x => IsFractionRing.lift_algebraMap hψ x)
    exact pt K _ n (scheme_condition_of_base_change _ G hG) (by exact_mod_cast hn.ne')
  · have hmax : (RingHom.ker ψ).IsMaximal := (RingHom.ker_isPrime ψ).isMaximal h0
    let := Ideal.Quotient.field (RingHom.ker ψ)
    let e := Ideal.Quotient.mk (RingHom.ker ψ)
    refine fiber_point_bound bp G (𝓞 K ⧸ RingHom.ker ψ) e n ?_ Ω ψ
      (Ideal.Quotient.lift _ ψ fun a ha => (RingHom.mem_ker).mp ha)
      (Ideal.Quotient.lift_comp_mk (RingHom.ker ψ) ψ _)
    exact exists_common_period_mod_ideal _ _ n (scheme_condition_of_base_change _ G hG) (hlo_133 _ e Ideal.Quotient.mk_surjective)
      hn.ne'

end local_valuation_condition_holds_2

open local_valuation_condition_holds_2 in
theorem local_valuation_condition_holds_2 : local_valuation_condition := by
  intro bp pt exists_common_period_mod_ideal lc qp K _ _ A 𝒩 ⟨law, h_loc_11455, hlo_133⟩
  obtain ⟨hcomm, hgen⟩ := lc K (𝓞 K) A 𝒩 law (IsFractionRing.injective (𝓞 K) K) h_loc_11455
  have hft : relative_scheme_condition (Over.mk 𝒩.hom) := by
    have := 𝒩.smooth
    have := 𝒩.quasi_compact
    exact ⟨inferInstanceAs (LocallyOfFiniteType 𝒩.hom), inferInstanceAs (QuasiCompact 𝒩.hom)⟩
  refine ⟨?_, fun n hn => ⟨(𝟙 (Over.mk 𝒩.hom) ^ n).left, ?_, Over.w _, hgen n⟩⟩
  · have h : (η[Over.mk 𝒩.hom]).left ≫ 𝒩.hom = 𝟙 _ := Over.w η[Over.mk 𝒩.hom]
    have : AlgebraicGeometry.Surjective ((η[Over.mk 𝒩.hom]).left ≫ 𝒩.hom) := by
      rw [h]; infer_instance
    exact AlgebraicGeometry.Surjective.of_comp (η[Over.mk 𝒩.hom]).left 𝒩.hom
  · set f := 𝟙 (Over.mk 𝒩.hom) ^ n
    have hfl : f.left ≫ 𝒩.hom = 𝒩.hom := Over.w f
    refine qp _ _ f.left ?_ ?_
    · have : LocallyOfFiniteType (f.left ≫ 𝒩.hom) := by rw [hfl]; exact hft.1
      exact locallyOfFiniteType_of_comp f.left 𝒩.hom
    intro Ω _ Q
    have hT := group_scheme_of_fiber_conditions bp pt exists_common_period_mod_ideal (Grp.mk (Over.mk 𝒩.hom)) hft hlo_133 n hn Ω (Q ≫ 𝒩.hom)
    by_cases eva_108 : {P | P ≫ f.left = Q}.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp eva_108]; exact Set.finite_empty
    obtain ⟨P₀, hP₀ : P₀ ≫ f.left = Q⟩ := eva_108
    have over_object : ∀ P : Spec (.of Ω) ⟶ 𝒩.left, P ≫ f.left = Q → P ≫ 𝒩.hom = Q ≫ 𝒩.hom :=
      fun P hP => by rw [← hP, Category.assoc, hfl]
    let exists_specialization_aeval_ne_zero : ∀ P : Spec (.of Ω) ⟶ 𝒩.left, P ≫ f.left = Q →
        (Over.mk (Q ≫ 𝒩.hom) ⟶ Over.mk 𝒩.hom) := fun P hP => Over.homMk P (over_object P hP)
    have ten_101 : ∀ P hP, exists_specialization_aeval_ne_zero P hP ^ n = Over.homMk Q rfl := by
      intro P hP
      calc exists_specialization_aeval_ne_zero P hP ^ n = (exists_specialization_aeval_ne_zero P hP ≫ 𝟙 _) ^ n := by rw [Category.comp_id]
        _ = exists_specialization_aeval_ne_zero P hP ≫ f := (MonObj.comp_pow _ _ _).symm
        _ = Over.homMk Q rfl := by ext; simpa [exists_specialization_aeval_ne_zero] using hP
    have := hT.to_subtype
    refine Set.finite_coe_iff.mp (Finite.of_injective
      (fun P : {P | P ≫ f.left = Q} =>
        (⟨exists_specialization_aeval_ne_zero P.1 P.2 / exists_specialization_aeval_ne_zero P₀ hP₀, by
          simp only [Set.mem_ofPred_eq]; rw [div_pow, ten_101 P.1 P.2, ten_101 P₀ hP₀, div_self']⟩ :
          {R : Over.mk (Q ≫ 𝒩.hom) ⟶ (Grp.mk (Over.mk 𝒩.hom)).X | R ^ n = 1})) ?_)
    intro a b hab
    have h := congrArg (fun R => (R.1 * exists_specialization_aeval_ne_zero P₀ hP₀).left) hab
    simp only [div_mul_cancel] at h
    exact Subtype.ext h

end w_arith.AbelianHeights_1.WeierstrassModelHeights
