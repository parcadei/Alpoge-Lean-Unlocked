import P.AlgebraicDescentOfValuationTests_M31692
import P.ScaledBallMeanLeIntegral_M94096

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.dist_le_of_observable_family_close.T
open MvPowerSeries
variable {σ : Type} [Finite σ]

omit [Finite σ] in
theorem exists_lift_of_coeff_mem_range {A S Ω : Type} [CommRing A] [CommRing S] [CommRing Ω] {j : S →+* Ω} (inj : Function.Injective j)
    (g : A →+* MvPowerSeries σ Ω) (h : ∀ a m, coeff m (g a) ∈ j.range) : ∃ g' : A →+* MvPowerSeries σ S, (map j).comp g' = g := by
  choose c e using h
  have k : ∀ a, map j (c a : MvPowerSeries σ S) = g a := fun a => MvPowerSeries.ext (e a)
  have i : Function.Injective (map (σ := σ) j) := fun f f' q => MvPowerSeries.ext fun m => inj (congrArg (coeff m) q)
  exact ⟨⟨⟨⟨fun a => (c a : MvPowerSeries σ S), i (by rw [k, map_one, map_one])⟩, fun a b => i (by rw [map_mul, k, k, k, map_mul])⟩,
    i (by rw [map_zero]; exact (k 0).trans g.map_zero), fun a b => i (by rw [map_add]; exact (k _).trans (by rw [map_add, ← k, ← k]))⟩,
    RingHom.ext k⟩
theorem completion_limit_of_lie_relations {A S Ω : Type} [CommRing A] [CommRing S] [CommRing Ω] {f : A →+* S} (h : f.Etale) {j : S →+* Ω}
    (inj : Function.Injective j) (g : Ω →+* MvPowerSeries σ Ω) (c : ∀ x, constantCoeff (g x) = x)
    (k : ∀ a m, coeff m (g (j (f a))) ∈ j.range) (b : S) (m : σ →₀ ℕ) : coeff m (g (j b)) ∈ j.range := by
  letI := f.toAlgebra
  haveI : Algebra.Etale A S := RingHom.etale_algebraMap.1 h
  obtain ⟨α, e⟩ := exists_lift_of_coeff_mem_range inj (g.comp (j.comp f)) k
  obtain ⟨t, t1, t2⟩ := valuation_growth_sequence_bound (Ideal.span (Set.range X)) α (C : S →+* MvPowerSeries σ S) fun a => constant_of_etale_det_eq_zero (inj (by
    have := congrArg constantCoeff (RingHom.congr_fun e a)
    simp only [RingHom.comp_apply, c, constantCoeff_map] at this
    simp only [map_sub, this, constantCoeff_C, map_zero]; exact sub_self _))
  have := ring_hom_ext_of_agreement (A := A) (Ideal.span (Set.range X)) (g.comp j) ((map j).comp t) (by rw [RingHom.comp_assoc, t1, e]; rfl) fun s =>
    constant_of_etale_det_eq_zero (by have := constant_coeff_eq_zero_of_mem_span_vars (t2 s); simp only [map_sub, constantCoeff_C, sub_eq_zero] at this; simp [c, this])
  exact ⟨_, (congrArg (coeff m) (RingHom.congr_fun this b)).symm⟩
omit [Finite σ] in
theorem map_coeff_eq_zero_of_translate_eq_zero {O k : Type} [CommRing O] [CommRing k] (φ : O →+* k) (c : σ → k) {a : MvPolynomial σ O}
    (h : MvPolynomial.eval₂Hom ((C : k →+* MvPowerSeries σ k).comp φ) (fun i => C (c i) + X i) a = 0) (m : σ →₀ ℕ) :
    φ (a.coeff m) = 0 := by
  have e : MvPolynomial.eval₂Hom ((C : k →+* MvPowerSeries σ k).comp φ) (fun i => C (c i) + X i) =
      MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ) fun i => .C (c i) + .X i) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by simp
  have e' : (MvPolynomial.eval₂Hom MvPolynomial.C fun i => .X i - .C (c i)).comp
      (MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ) fun i => .C (c i) + .X i) = MvPolynomial.map φ :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by simp
  rw [e] at h
  rw [← MvPolynomial.coeff_map, ← e', RingHom.comp_apply, MvPolynomial.coe_eq_zero_iff.1 h]
  simp
omit [Finite σ] in
theorem gradient_eq_fderiv_sum (A Ω : Type) [CommRing A] [IsDomain A] [CharZero A] [Field Ω] [Algebra A Ω] [FaithfulSMul A Ω]
    [Algebra.IsAlgebraic A Ω] : Algebra.FormallyEtale A Ω := by
  letI := FractionRing.liftAlgebra A Ω
  haveI := FractionRing.isScalarTower_liftAlgebra A Ω
  haveI := (IsFractionRing.comap_isAlgebraic_iff (A := A) (K := FractionRing A) (C := Ω)).1 inferInstance
  haveI := Algebra.FormallyEtale.of_isSeparable (FractionRing A) Ω
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := FractionRing A) (nonZeroDivisors A)
  exact .comp A (FractionRing A) Ω
omit [Finite σ] in
theorem localization_relation_of_weighted_sum_eq_zero {B Ω : Type} [CommRing B] [Field Ω] {ι : B →+* Ω} (inj : Function.Injective ι) {t : B} (h : t ≠ 0) :
    ∃ j : Localization.Away t →+* Ω, Function.Injective j ∧ (∀ b, j (algebraMap B _ b) = ι b) ∧
      ∀ x, x ∈ j.range ↔ ∃ (n : ℕ) (b : B), x * ι t ^ n = ι b := by
  have u := (map_ne_zero_iff ι inj).2 h
  have e := IsLocalization.Away.lift_eq (S := Localization.Away t) t u.isUnit
  have i : Function.Injective (IsLocalization.Away.lift (S := Localization.Away t) t u.isUnit) :=
    (IsLocalization.lift_injective_iff _).2 fun x y => ⟨fun q => (e x).symm.trans ((congrArg _ q).trans (e y)), fun q => by rw [inj q]⟩
  generalize IsLocalization.Away.lift (S := Localization.Away t) t u.isUnit = j at e i
  refine ⟨j, i, e, fun x =>
    ⟨?_, fun ⟨n, b, q⟩ => ⟨algebraMap B _ b * IsLocalization.Away.invSelf t ^ n, mul_right_cancel₀ (pow_ne_zero n u) ?_⟩⟩⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨n, b, q⟩ := IsLocalization.Away.surj t x
    exact ⟨n, b, by rw [← e, ← e, ← q, map_mul, map_pow]⟩
  · rw [q, ← e t, ← map_pow, ← map_mul, mul_assoc, ← mul_pow, mul_comm _ (algebraMap B _ t), IsLocalization.Away.mul_invSelf,
      one_pow, mul_one, e]
omit [Finite σ] in
theorem finite_type_of_open_fiber_point {P A : Type} [CommRing P] [CommRing A] {f : P →+* A} {h : A}
    (e : ((algebraMap A (Localization.Away h)).comp f).Etale) (p r : Ideal A) [hp : p.IsPrime] [hr : r.IsPrime] (l : p ≤ r)
    (n : h ∉ r) (k : ∀ a, f a ∈ r → f a ∈ p) : r = p := by
  letI := ((algebraMap A (Localization.Away h)).comp f).toAlgebra
  haveI : Algebra.Etale P (Localization.Away h) := RingHom.etale_algebraMap.1 e
  have d := (Ideal.disjoint_powers_iff_notMem h hr.isRadical).2 n
  have d' := (Ideal.disjoint_powers_iff_notMem h hp.isRadical).2 fun m => n (l m)
  haveI := IsLocalization.isPrime_of_isPrime_disjoint _ (Localization.Away h) r hr d
  haveI := IsLocalization.isPrime_of_isPrime_disjoint _ (Localization.Away h) p hp d'
  have u := IsLocalization.under_map_of_isPrime_disjoint _ (Localization.Away h) hr d
  have u' := IsLocalization.under_map_of_isPrime_disjoint _ (Localization.Away h) hp d'
  rw [← u, ← u', Algebra.QuasiFinite.eq_of_le_of_under_eq (R := P) _ _ (Ideal.map_mono l) (le_antisymm
    (Ideal.comap_mono (Ideal.map_mono l)) fun a m => u'.ge (k a (u.le m)))]

theorem integral_extension_local_lifting {O A B : Type} [CommRing O] [CommRing A] [CommRing B] [IsDomain B] [CharZero A] [Algebra A B] [FaithfulSMul A B]
    [Algebra.IsIntegral A B] (f : O →+* A) (y : σ → A) (h π s : A) (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime]
    (e0 : ((algebraMap A (Localization.Away h)).comp (MvPolynomial.eval₂Hom f y)).Etale)
    (e1 : (Localization.awayMap (algebraMap A B) (π * h)).Etale) (e2 : (Localization.awayMap (algebraMap A B) (s * h)).Etale)
    (h_loc_21154 : π ≠ 0) (s0 : s ≠ 0) (hq : algebraMap A B h ∉ q)
    (sat : ∀ (n k : ℕ) b, algebraMap A B π ^ n ∣ algebraMap A B s ^ k * b → algebraMap A B π ^ n ∣ b)
    (gen : p ≤ Ideal.span (f '' {c | algebraMap A B (f c) ∈ q})) (algebraic_relation_of_cofinite_specializations : ∀ c, algebraMap A B (f c) ∈ q → f c ∈ p) :
    ∃ r : Ideal B, r.IsPrime ∧ r.under A = p ∧ ∀ g : B ≃ₐ[A] B, (∀ b, g b - b ∈ q) → ∀ b, g b - b ∈ r := by
  let Ω := FractionRing B
  have ia := FaithfulSMul.algebraMap_injective A B
  have ib := IsFractionRing.injective B Ω
  haveI := ia.isDomain
  haveI := IsLocalization.isAlgebraic Ω (nonZeroDivisors B)
  haveI := Algebra.IsAlgebraic.trans A B Ω
  haveI := gradient_eq_fderiv_sum A Ω
  have h0 : h ≠ 0 := fun z => hq (by simp [z])
  have exists_ring_maps_with_nilpotent_images := IsScalarTower.algebraMap_apply A B Ω
  obtain ⟨j, -, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := localization_relation_of_weighted_sum_eq_zero (ι := algebraMap A Ω) (ib.comp ia) h0
  letI := ((algebraMap A (Localization.Away h)).comp (MvPolynomial.eval₂Hom f y)).toAlgebra
  haveI : Algebra.Etale (MvPolynomial σ O) (Localization.Away h) := RingHom.etale_algebraMap.1 e0
  obtain ⟨α, h_loc_8021, h_loc_8104⟩ := exists_power_series_lift (MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) fun i : σ => C (.X i) + X i)
    (RingHom.congr_fun (f := constantCoeff.comp _) (g := .id (MvPolynomial σ O))
      (MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by simp)) (Localization.Away h)
  obtain ⟨G, extend_with_witnesses, G2⟩ := valuation_growth_sequence_bound (Ideal.span (Set.range X)) (((map j).comp α).comp (algebraMap A _))
    (C : Ω →+* MvPowerSeries σ Ω) fun a => constant_of_etale_det_eq_zero (by simp [h_loc_8104, derivation_coordinate_eq_sum])
  replace G2 : ∀ x, constantCoeff (G x) = x := fun x => by simpa [sub_eq_zero] using constant_coeff_eq_zero_of_mem_span_vars (G2 x)
  have valuation_specialization_of_integral_generator : ∀ t : A, t ≠ 0 → (Localization.awayMap (algebraMap A B) (t * h)).Etale → ∀ b m, ∃ (n : ℕ) (c : B),
      coeff m (G (algebraMap B Ω b)) * algebraMap A Ω (t * h) ^ n = algebraMap B Ω c := fun t t0 e b m => by
    obtain ⟨i, i0, ist_101, ite_101⟩ := localization_relation_of_weighted_sum_eq_zero ib ((map_ne_zero_iff _ ia).2 (mul_ne_zero t0 h0))
    rw [exists_ring_maps_with_nilpotent_images, ← ite_101, ← ist_101]
    refine completion_limit_of_lie_relations (etale_comp_localization_of_away_map e) i0 G G2 (fun a m => ?_) _ m
    obtain ⟨n, c, u⟩ := (deriv_eq_sub_base_value _).1 ⟨_, (congrArg (coeff m) (RingHom.congr_fun extend_with_witnesses a)).symm⟩
    refine (ite_101 _).2 ⟨n, algebraMap A B (c * t ^ n), ?_⟩
    rw [RingHom.comp_apply, ist_101, ← exists_ring_maps_with_nilpotent_images, ← exists_ring_maps_with_nilpotent_images, ← exists_ring_maps_with_nilpotent_images, map_mul, map_mul, ← u, map_pow, RingHom.comp_apply]; ring
  obtain ⟨i, i0, ist_101, ite_101⟩ := localization_relation_of_weighted_sum_eq_zero ib ((map_ne_zero_iff _ ia).2 h0)
  obtain ⟨τ, h_le_5033⟩ := exists_lift_of_coeff_mem_range i0 (G.comp (algebraMap B Ω)) fun b m => by
    obtain ⟨n, c, u⟩ := valuation_specialization_of_integral_generator π h_loc_21154 e1 b m
    obtain ⟨k, d, v⟩ := valuation_specialization_of_integral_generator s s0 e2 b m
    obtain ⟨c', w⟩ := sat n k (algebraMap A B h ^ k * c) ⟨algebraMap A B h ^ n * d, ib (by
      simp only [map_mul, map_pow, ← exists_ring_maps_with_nilpotent_images, ← u, ← v]; ring)⟩
    refine (ite_101 _).2 ⟨n + k, c', mul_left_cancel₀ (pow_ne_zero n ((map_ne_zero_iff (algebraMap A Ω) (ib.comp ia)).2 h_loc_21154)) ?_⟩
    have := congrArg (algebraMap B Ω) w
    simp only [map_mul, map_pow, ← exists_ring_maps_with_nilpotent_images, ← u] at this
    rw [← this, ← exists_ring_maps_with_nilpotent_images, RingHom.comp_apply]; ring
  have h_le_3396 : ∀ b m, i (coeff m (τ b)) = coeff m (G (algebraMap B Ω b)) := fun b m => congrArg (coeff m) (RingHom.congr_fun h_le_5033 b)
  let ρ := (algebraMap _ (FractionRing (B ⧸ q))).comp (Ideal.Quotient.mk q)
  have family_projection_1 : ∀ b, ρ b = 0 ↔ b ∈ q := fun b =>
    (map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ q) _)).trans Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨ψ, psi_middle_block⟩ : ∃ ψ : Localization.Away (algebraMap A B h) →+* _, ∀ b, ψ (algebraMap B _ b) = ρ b :=
    ⟨_, IsLocalization.Away.lift_eq _ (Ne.isUnit (mt (family_projection_1 _).1 hq))⟩
  have im : Function.Injective (map (σ := σ) i) := fun f f' q => MvPowerSeries.ext fun m => i0 (congrArg (coeff m) q)
  have ev : (((map ψ).comp τ).comp (algebraMap A B)).comp (MvPolynomial.eval₂Hom f y) = MvPolynomial.eval₂Hom
      (C.comp (ρ.comp ((algebraMap A B).comp f))) fun k => C (ρ (algebraMap A B (y k))) + X k := by
    have k := fun a => (RingHom.congr_fun h_le_5033 _).trans ((congrArg G (exists_ring_maps_with_nilpotent_images _).symm).trans ((RingHom.congr_fun extend_with_witnesses
      (MvPolynomial.eval₂Hom f y a)).trans (congrArg (map j) (RingHom.congr_fun h_loc_8021 a))))
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun c => ?_
    · have : τ (algebraMap A B (f c)) = C (algebraMap B _ (algebraMap A B (f c))) := im (by
        simpa [RingHom.algebraMap_toAlgebra, derivation_coordinate_eq_sum, ist_101, exists_ring_maps_with_nilpotent_images] using k (.C c))
      simp [this, psi_middle_block]
    · have : τ (algebraMap A B (y c)) = C (algebraMap B _ (algebraMap A B (y c))) + X c := im (by
        simpa [RingHom.algebraMap_toAlgebra, derivation_coordinate_eq_sum, ist_101, exists_ring_maps_with_nilpotent_images] using k (.X c))
      simp [this, psi_middle_block]
  haveI := NoZeroDivisors.to_isDomain (MvPowerSeries σ (FractionRing (B ⧸ q)))
  haveI := RingHom.ker_isPrime ((map ψ).comp τ)
  refine ⟨RingHom.ker ((map ψ).comp τ), inferInstance, finite_type_of_open_fiber_point e0 _ _ (gen.trans (Ideal.span_le.2 ?_)) (fun z => hq ((family_projection_1 _).1 ?_))
    fun a z => ?_, fun g k b => MvPowerSeries.ext fun m => ?_⟩
  · rintro _ ⟨c, z, rfl⟩
    simpa [(family_projection_1 _).2 z] using RingHom.congr_fun ev (.C c)
  · rw [← psi_middle_block, ← i0 ((h_le_3396 _ 0).trans ((G2 _).trans (ist_101 _).symm))]
    exact congrArg (coeff 0) (show map ψ (τ _) = 0 from z)
  · rw [a.as_sum, map_sum]
    refine sum_mem fun m _ => ?_
    rw [MvPolynomial.eval₂Hom_monomial]
    exact p.mul_mem_right _ (algebraic_relation_of_cofinite_specializations _ ((family_projection_1 _).1 (map_coeff_eq_zero_of_translate_eq_zero _ _ ((RingHom.congr_fun ev a).symm.trans z) m)))
  · let g' := (IsFractionRing.ringEquivOfRingEquiv (K := Ω) (L := Ω) g.toRingEquiv).toRingHom
    have g1 : ∀ b, g' (algebraMap B Ω b) = algebraMap B Ω (g b) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _
    have g2 : g'.comp (algebraMap A Ω) = algebraMap A Ω := RingHom.ext fun a => by rw [RingHom.comp_apply, exists_ring_maps_with_nilpotent_images, g1, g.commutes]
    have lift_compatibility_of_intertwining : g'.comp j = j := IsLocalization.ringHom_ext (.powers h) (RingHom.ext fun a => by
      simp only [RingHom.comp_apply, derivation_coordinate_eq_sum]; exact RingHom.congr_fun g2 a)
    have e := ring_hom_ext_of_agreement (A := A) (Ideal.span (Set.range X)) (G.comp g') ((map g').comp G) (by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, g2, extend_with_witnesses, ← RingHom.comp_assoc, ← RingHom.comp_assoc, ← map_comp, lift_compatibility_of_intertwining]) fun x =>
        constant_of_etale_det_eq_zero (by simp [G2])
    obtain ⟨n, c, u⟩ := IsLocalization.Away.surj (algebraMap A B h) (coeff m (τ b))
    have u' : coeff m (τ (g b)) * algebraMap B _ (algebraMap A B h) ^ n = algebraMap B _ (g c) := i0 (by
      have := congrArg (fun x => g' (i x)) u
      simp only [map_mul, map_pow, ist_101, h_le_3396, g1, g.commutes] at this ⊢
      rw [← this, ← g1]
      exact congrArg (fun x => coeff m x * _) (RingHom.congr_fun e _))
    refine mul_right_cancel₀ (pow_ne_zero n (mt (family_projection_1 _).1 hq)) ?_
    rw [RingHom.comp_apply, coeff_map, map_zero, zero_mul, ← psi_middle_block, ← map_pow, ← map_mul, map_sub, map_sub, sub_mul, u, u', ← map_sub, psi_middle_block]
    exact (family_projection_1 _).2 (k c)

end finite_scale_index.dist_le_of_observable_family_close.T
