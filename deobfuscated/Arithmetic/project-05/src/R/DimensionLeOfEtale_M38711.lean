import Mathlib
import R.SchemeResolutionProperty_M25534
import R.ExistsAlgebraicallyClosedLift_M73645
import R.IdealEqTopOfRestrictEqTop_M66343
import R.EtaleCoordinateChart_M97060
import R.StalkDimensionLeSchemeDimension_M90391
import R.OpenLePreimageTop_M26590
import R.ExistsAffineOpenMem_M62299
import R.StableUnderBaseChangedEndomorphism_M91027
import R.KrullDimensionLtTop_M30102
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

theorem complexity_eq_of_krull_dim_eq {V P : Scheme.{u}}
    (h : topologicalKrullDim ↥V = topologicalKrullDim ↥P) :
    scheme_complexity V = scheme_complexity P := by
  rw [scheme_complexity_eq, scheme_complexity_eq, h]

theorem ring_krull_dim_stalk_open (X : Scheme.{u}) (U : X.Opens) (x : U.toScheme) :
    ringKrullDim (U.toScheme.presheaf.stalk x) = ringKrullDim (X.presheaf.stalk (U.ι.base x)) := by
  have : IsIso (Scheme.Hom.stalkMap U.ι x) := inferInstance
  exact (ringKrullDim_eq_of_ringEquiv
    (asIso (Scheme.Hom.stalkMap U.ι x)).commRingCatIsoToRingEquiv).symm

private theorem is_noetherian_ring_stalk_open {X : Scheme.{u}} (U : X.Opens)
    (y : U.toScheme) (h : IsNoetherianRing (X.presheaf.stalk (U.ι.base y))) :
    IsNoetherianRing (U.toScheme.presheaf.stalk y) := by
  have : IsIso (Scheme.Hom.stalkMap U.ι y) := inferInstance
  have := h
  exact isNoetherianRing_of_ringEquiv _
    (asIso (Scheme.Hom.stalkMap U.ι y)).commRingCatIsoToRingEquiv

theorem stalk_dimension_le_chart_dimension {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsLocallyNoetherian X]
    {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (x : X) (hx : x ∈ U) :
    ringKrullDim (X.presheaf.stalk x) ≤ ((m : ℕ∞) : WithBot ℕ∞) := by
  have := c.scheme_compatibility_2
  have : IsNoetherianRing (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme)) :=
    is_noetherian_ring_stalk_open U _ inferInstance
  have h1 : ringKrullDim (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme))
      ≤ ((m : ℕ∞) : WithBot ℕ∞) :=
    stalk_dimension_bound c.map (⟨x, hx⟩ : U.toScheme)
  rw [ring_krull_dim_stalk_open X U (⟨x, hx⟩ : U.toScheme)] at h1
  exact h1

theorem chart_dimension_le_affine_dimension {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsLocallyNoetherian X]
    {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (hU : IsAffineOpen U)
    (eva_108 : (U : Set ↥X).Nonempty) :
    ((m : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim ↥X := by
  obtain ⟨x, hx, nonvanishing_on_closed_ball_of_frequently⟩ := exists_closed_point_in_open U hU eva_108
  have : IsAffine U.toScheme := hU
  have := c.scheme_compatibility_2
  have : IsNoetherianRing (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme)) :=
    is_noetherian_ring_stalk_open U _ inferInstance
  have h1 : ringKrullDim (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme))
      = ((m : ℕ∞) : WithBot ℕ∞) :=
    etale_closed_point_stalk c.map (⟨x, hx⟩ : U.toScheme) nonvanishing_on_closed_ball_of_frequently
  have h2 := ring_krull_dim_stalk_open X U (⟨x, hx⟩ : U.toScheme)
  have h3 := stalk_dimension_le_scheme_dimension X (U.ι.base (⟨x, hx⟩ : U.toScheme))
  calc ((m : ℕ∞) : WithBot ℕ∞)
      = ringKrullDim (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme)) := h1.symm
    _ = ringKrullDim (X.presheaf.stalk (U.ι.base (⟨x, hx⟩ : U.toScheme))) := h2
    _ ≤ topologicalKrullDim ↥X := h3

private theorem is_field_of_formally_unramified (K : Type v) (D : Type w) [Field K]
    [CommRing D] [IsDomain D] [Algebra K D] [Algebra.EssFiniteType K D]
    [Algebra.FormallyUnramified K D] : IsField D := by
  have : Algebra.FormallyUnramified D (FractionRing D) :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors D)
  have : Algebra.EssFiniteType D (FractionRing D) :=
    Algebra.EssFiniteType.of_isLocalization (FractionRing D) (nonZeroDivisors D)
  have : Algebra.FormallyUnramified K (FractionRing D) :=
    Algebra.FormallyUnramified.comp K D (FractionRing D)
  have : Algebra.EssFiniteType K (FractionRing D) :=
    Algebra.EssFiniteType.comp K D (FractionRing D)
  have : Algebra.IsSeparable K (FractionRing D) :=
    (Algebra.FormallyUnramified.iff_isSeparable K (FractionRing D)).mp inferInstance
  have : Algebra.IsIntegral K D :=
    ⟨fun y => (Algebra.IsSeparable.isIntegral K (algebraMap D (FractionRing D) y)).tower_bot
      (IsFractionRing.injective D (FractionRing D))⟩
  exact isField_of_isIntegral_of_isField' (Field.toIsField K)

private theorem unramified_over_prime_quotient (R : Type v) (D : Type w) [CommRing R]
    [CommRing D] [IsDomain D] [Algebra R D] [Algebra.EssFiniteType R D]
    [Algebra.FormallyUnramified R D]
    (p : Ideal R) (hp : p.IsPrime) (exists_det_difference_representation : ∀ r : R, algebraMap R D r = 0 ↔ r ∈ p)
    (Q : Ideal D) (hQ : Q.IsPrime) (one_sub_commutes_ad : ∀ r : R, algebraMap R D r ∈ Q → r ∈ p) :
    Q = ⊥ := by
  have := hp
  have := hQ
  have : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  obtain ⟨M, h_arg_5284⟩ : ∃ M : Submonoid D, M = Submonoid.map (algebraMap R D) p.primeCompl :=
    ⟨_, rfl⟩
  have h_iff_53 : ∀ r : R, r ∈ p.primeCompl → algebraMap R D r ∈ M := by
    intro r hr
    rw [h_arg_5284]
    exact Submonoid.mem_map.mpr ⟨r, hr, rfl⟩
  have h_le_5587 : M ≤ nonZeroDivisors D := by
    intro z hz
    rw [h_arg_5284] at hz
    obtain ⟨r, hr, rfl⟩ := Submonoid.mem_map.mp hz
    refine mem_nonZeroDivisors_of_ne_zero ?_
    intro h0
    exact hr ((exists_det_difference_representation r).mp h0)
  have : IsDomain (Localization M) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization M) h_le_5587
  have : Algebra.FormallyUnramified D (Localization M) :=
    Algebra.FormallyUnramified.of_isLocalization M
  have : Algebra.EssFiniteType D (Localization M) :=
    Algebra.EssFiniteType.of_isLocalization (Localization M) M
  have : Algebra.FormallyUnramified R (Localization M) :=
    Algebra.FormallyUnramified.comp R D (Localization M)
  have : Algebra.EssFiniteType R (Localization M) :=
    Algebra.EssFiniteType.comp R D (Localization M)
  have house_zero_2 : ∀ a : R, a ∈ p → algebraMap R (Localization M) a = 0 := by
    intro a ha
    rw [IsScalarTower.algebraMap_apply R D (Localization M) a, (exists_det_difference_representation a).mpr ha, map_zero]
  have h_le_4107 : ∀ z : nonZeroDivisors (R ⧸ p),
      IsUnit (Ideal.Quotient.lift p (algebraMap R (Localization M)) house_zero_2 (z : R ⧸ p)) := by
    rintro ⟨z, hz⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    have eva_108 : (Ideal.Quotient.mk p r) ≠ 0 := nonZeroDivisors.ne_zero hz
    have hrp : r ∈ p.primeCompl := fun hmem => eva_108 (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    have h1 : Ideal.Quotient.lift p (algebraMap R (Localization M)) house_zero_2
        (Ideal.Quotient.mk p r) = algebraMap D (Localization M) (algebraMap R D r) := by
      rw [Ideal.Quotient.lift_mk, IsScalarTower.algebraMap_apply R D (Localization M) r]
    rw [h1]
    exact IsLocalization.map_units (Localization M) ⟨algebraMap R D r, h_iff_53 r hrp⟩
  let _ : Algebra (FractionRing (R ⧸ p)) (Localization M) :=
    RingHom.toAlgebra (IsLocalization.lift h_le_4107 : FractionRing (R ⧸ p) →+* Localization M)
  have : IsScalarTower R (FractionRing (R ⧸ p)) (Localization M) := by
    refine IsScalarTower.of_algebraMap_eq (fun r => ?_)
    have h3 : algebraMap R (FractionRing (R ⧸ p)) r
        = algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) (Ideal.Quotient.mk p r) :=
      IsScalarTower.algebraMap_apply R (R ⧸ p) (FractionRing (R ⧸ p)) r
    rw [h3, RingHom.algebraMap_toAlgebra, IsLocalization.lift_eq, Ideal.Quotient.lift_mk]
  have : Algebra.EssFiniteType (FractionRing (R ⧸ p)) (Localization M) :=
    Algebra.EssFiniteType.of_comp R (FractionRing (R ⧸ p)) (Localization M)
  have : Algebra.FormallyUnramified (FractionRing (R ⧸ p)) (Localization M) := by
    apply Algebra.FormallyUnramified.of_restrictScalars (R := R)
  have h_loc_7392 : IsField (Localization M) :=
    is_field_of_formally_unramified (FractionRing (R ⧸ p)) (Localization M)
  by_contra h_ne_zero_983
  obtain ⟨y, h_loc_22216, hy0⟩ : ∃ y ∈ Q, y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h_ne_zero_983 ((Submodule.eq_bot_iff Q).mpr hcon)
  have hdisj : Disjoint (M : Set D) ((Q : Set D)) := by
    rw [Set.disjoint_left]
    intro z h_le_8236 h_loc_12673
    rw [h_arg_5284] at h_le_8236
    obtain ⟨r, hr, rfl⟩ := Submonoid.mem_map.mp h_le_8236
    exact hr (one_sub_commutes_ad r h_loc_12673)
  have hQP : (Q.map (algebraMap D (Localization M))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M (Localization M) Q hQ hdisj
  have hyL : algebraMap D (Localization M) y ≠ 0 := by
    intro h0
    refine hy0 (IsLocalization.injective (Localization M) h_le_5587 ?_)
    rw [h0, map_zero]
  obtain ⟨z, hz⟩ := h_loc_7392.mul_inv_cancel hyL
  have hmem : algebraMap D (Localization M) y ∈ Q.map (algebraMap D (Localization M)) :=
    Ideal.mem_map_of_mem _ h_loc_22216
  have bounded_field_representation_one : (1 : Localization M) ∈ Q.map (algebraMap D (Localization M)) := by
    rw [← hz]
    exact Ideal.mul_mem_right z _ hmem
  exact hQP.ne_top ((Ideal.eq_top_iff_one _).mpr bounded_field_representation_one)

private theorem prime_eq_of_comap_eq (R : Type v) (S : Type w) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    (q q' : Ideal S) (hq : q.IsPrime) (hq' : q'.IsPrime) (hle : q ≤ q')
    (hc : q.comap (algebraMap R S) = q'.comap (algebraMap R S)) : q = q' := by
  have := hq
  have := hq'
  have : IsDomain (S ⧸ q) := Ideal.Quotient.isDomain q
  have : Algebra.FormallyUnramified R (S ⧸ q) :=
    Algebra.FormallyUnramified.of_surjective (Ideal.Quotient.mkₐ R q) Ideal.Quotient.mk_surjective
  have : Algebra.EssFiniteType S (S ⧸ q) :=
    Algebra.EssFiniteType.of_surjective (Ideal.Quotient.mkₐ S q) Ideal.Quotient.mk_surjective
  have : Algebra.EssFiniteType R (S ⧸ q) := Algebra.EssFiniteType.comp R S (S ⧸ q)
  have uniform_intermediate_valuation_condition_1 : ∀ r : R, algebraMap R (S ⧸ q) r = Ideal.Quotient.mk q (algebraMap R S r) :=
    fun r => IsScalarTower.algebraMap_apply R S (S ⧸ q) r
  have hQ : (q'.map (Ideal.Quotient.mk q)).IsPrime := by
    refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
    rw [Ideal.mk_ker]
    exact hle
  have hbot : q'.map (Ideal.Quotient.mk q) = ⊥ := by
    refine unramified_over_prime_quotient R (S ⧸ q) (q.comap (algebraMap R S))
      inferInstance ?_ (q'.map (Ideal.Quotient.mk q)) hQ ?_
    · intro r
      rw [uniform_intermediate_valuation_condition_1 r, Ideal.Quotient.eq_zero_iff_mem]
      exact Iff.rfl
    · intro r hr
      rw [uniform_intermediate_valuation_condition_1 r] at hr
      have hmem : algebraMap R S r ∈ q' := (Ideal.mem_quotient_iff_mem hle).mp hr
      rw [hc]
      exact hmem
  refine le_antisymm hle ?_
  intro z hz
  have h_loc_20426 : Ideal.Quotient.mk q z ∈ q'.map (Ideal.Quotient.mk q) := Ideal.mem_map_of_mem _ hz
  rw [hbot] at h_loc_20426
  exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp h_loc_20426)

private theorem strict_mono_comap_unramified (R : Type v) (S : Type w) [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] :
    StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
  intro a b hab
  have hle : a.asIdeal ≤ b.asIdeal := hab.le
  refine lt_of_le_of_ne ?_ ?_
  · exact Ideal.comap_mono hle
  · intro heq
    refine absurd ?_ (ne_of_lt hab)
    exact PrimeSpectrum.ext (prime_eq_of_comap_eq R S a.asIdeal b.asIdeal a.isPrime b.isPrime hle
      (congrArg PrimeSpectrum.asIdeal heq))

theorem krull_dim_le_of_unramified (R : Type v) (S : Type w)
    [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S]
    [Algebra.FormallyUnramified R S] :
    ringKrullDim S ≤ ringKrullDim R := by
  exact Order.krullDim_le_of_strictMono _ (strict_mono_comap_unramified R S)

private theorem local_dimension_comparison {A B R S : Type u} [CommRing A]
    [CommRing B] [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] (φ : A →+* B) (eventually_eq_chart_transition : A →+* R) (chart_repr_eventually_eq_comp : B →+* S) (ψ : R →+* S)
    (tensor_action_measure_and_linearity : Submonoid A) (admissible_weight : Submonoid B) (hφ : RingHom.Etale φ)
    (h_loc_11739 : @IsLocalization A _ tensor_action_measure_and_linearity R _ eventually_eq_chart_transition.toAlgebra)
    (h_arg_2504 : @IsLocalization B _ admissible_weight S _ chart_repr_eventually_eq_comp.toAlgebra)
    (hcomm : ∀ a : A, ψ (eventually_eq_chart_transition a) = chart_repr_eventually_eq_comp (φ a)) (hlocal : IsLocalHom ψ) :
    ringKrullDim S ≤ ringKrullDim R := by
  let _ : Algebra A B := φ.toAlgebra
  let _ : Algebra A R := eventually_eq_chart_transition.toAlgebra
  let _ : Algebra B S := chart_repr_eventually_eq_comp.toAlgebra
  let _ : Algebra R S := ψ.toAlgebra
  let _ : Algebra A S := (chart_repr_eventually_eq_comp.comp φ).toAlgebra
  have : IsLocalization tensor_action_measure_and_linearity R := h_loc_11739
  have : IsLocalization admissible_weight S := h_arg_2504
  have : Algebra.Etale A B := hφ
  have : IsLocalHom (algebraMap R S) := hlocal
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun a => (hcomm a).symm
  have : Algebra.FormallyUnramified A B := inferInstance
  have : Algebra.FiniteType A B := inferInstance
  have : Algebra.EssFiniteType A B := inferInstance
  have : Algebra.FormallyUnramified B S := Algebra.FormallyUnramified.of_isLocalization (M := admissible_weight)
  have : Algebra.EssFiniteType B S := Algebra.EssFiniteType.of_isLocalization S admissible_weight
  have : Algebra.FormallyUnramified A S := Algebra.FormallyUnramified.comp A B S
  have : Algebra.EssFiniteType A S := Algebra.EssFiniteType.comp A B S
  have : Algebra.FormallyUnramified R S := Algebra.FormallyUnramified.localization_base tensor_action_measure_and_linearity
  have : Algebra.EssFiniteType R S := Algebra.EssFiniteType.of_comp A R S
  exact krull_dim_le_of_unramified R S

theorem stalk_dim_le_of_unramified {Y W : Scheme.{u}} (f : Y ⟶ W)
    [AlgebraicGeometry.Etale f] (y : Y) [IsNoetherianRing (Y.presheaf.stalk y)]
    [IsNoetherianRing (W.presheaf.stalk (f.base y))] :
    ringKrullDim (Y.presheaf.stalk y) ≤ ringKrullDim (W.presheaf.stalk (f.base y)) := by
  have hf : AlgebraicGeometry.Etale f := inferInstance
  obtain ⟨U, hxU, hU⟩ := Scheme.exists_affine_open_neighborhood_1 (X := W) (f.base y)
  obtain ⟨V₀, h_arg_8601, h_ne_zero_1096⟩ := Scheme.exists_affine_open_neighborhood_1 (X := Y) y
  have h_mem_1144 : y ∈ (V₀ ⊓ f ⁻¹ᵁ U : Y.Opens) := ⟨h_arg_8601, hxU⟩
  obtain ⟨g, h_le_472, hyg⟩ :=
    h_ne_zero_1096.exists_basicOpen_le (⟨y, h_mem_1144⟩ : (V₀ ⊓ f ⁻¹ᵁ U : Y.Opens)) h_arg_8601
  have hV : IsAffineOpen (Y.basicOpen g) := h_ne_zero_1096.basicOpen g
  have hVU : Y.basicOpen g ≤ f ⁻¹ᵁ U := le_trans h_le_472 inf_le_right
  have hyV : y ∈ Y.basicOpen g := hyg
  have h_loc_18476 : f.appLE U (Y.basicOpen g) hVU ≫ Y.presheaf.germ (Y.basicOpen g) y hyV
      = W.presheaf.germ U (f.base y) hxU ≫ f.stalkMap y := by
    simp [Scheme.Hom.appLE]
  have h_loc_11860 : RingHom.Etale (f.appLE U (Y.basicOpen g) hVU).hom :=
    AlgebraicGeometry.HasRingHomProperty.appLE (P := @AlgebraicGeometry.Etale) f hf
      ⟨U, hU⟩ ⟨Y.basicOpen g, hV⟩ hVU
  refine local_dimension_comparison (f.appLE U (Y.basicOpen g) hVU).hom
    (W.presheaf.germ U (f.base y) hxU).hom
    (Y.presheaf.germ (Y.basicOpen g) y hyV).hom (f.stalkMap y).hom
    (hU.primeIdealOf ⟨f.base y, hxU⟩).asIdeal.primeCompl
    (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl h_loc_11860
    (hU.isLocalization_stalk ⟨f.base y, hxU⟩)
    (hV.isLocalization_stalk ⟨y, hyV⟩) (fun a => ?_) inferInstance
  exact congrArg (fun t : Γ(W, U) ⟶ Y.presheaf.stalk y => t.hom a) h_loc_18476.symm

theorem open_krull_dim_le {V P : Scheme.{u}} (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] [AlgebraicGeometry.IsLocallyNoetherian P] :
    topologicalKrullDim ↥V ≤ topologicalKrullDim ↥P := by
  have : AlgebraicGeometry.IsLocallyNoetherian V :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  refine krull_dim_le_of_stalk V
    (topologicalKrullDim ↥P) ?_
  intro y
  have : IsNoetherianRing (V.presheaf.stalk y) := inferInstance
  have : IsNoetherianRing (P.presheaf.stalk (f.base y)) := inferInstance
  exact le_trans (stalk_dim_le_of_unramified f y)
    (stalk_dimension_le_scheme_dimension P (f.base y))

theorem dimension_le_of_etale {V P : Scheme.{u}} (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] [AlgebraicGeometry.IsLocallyNoetherian P]
    (hP : topologicalKrullDim ↥P < ⊤) :
    scheme_complexity V ≤ scheme_complexity P :=
  scheme_complexity_mono _ _ (open_krull_dim_le f) hP

private theorem locally_noetherian_of_smooth {k : Type u} [Field k]
    {P : Scheme.{u}} (coordinate_components_invariant_1 : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth coordinate_components_invariant_1] :
    AlgebraicGeometry.IsLocallyNoetherian P := by
  refine ⟨fun U => ?_⟩
  exact @is_noetherian_of_affine_sections k _ _ P coordinate_components_invariant_1 _ U (sections_algebra k coordinate_components_invariant_1 U.1)
    (algebra_map_sections_eq k coordinate_components_invariant_1 U.1)

theorem krull_dim_le_of_etale {k : Type u} [Field k] {V P : Scheme.{u}}
    (coordinate_components_invariant_1 : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth coordinate_components_invariant_1] (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] :
    topologicalKrullDim ↥V ≤ topologicalKrullDim ↥P := by
  have : AlgebraicGeometry.IsLocallyNoetherian P :=
    locally_noetherian_of_smooth coordinate_components_invariant_1
  exact open_krull_dim_le f

theorem scheme_complexity_le_of_etale {k : Type u} [Field k] {V P : Scheme.{u}}
    (coordinate_components_invariant_1 : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth coordinate_components_invariant_1] (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] (hP : topologicalKrullDim ↥P < ⊤) :
    scheme_complexity V ≤ scheme_complexity P :=
  scheme_complexity_mono _ _
    (krull_dim_le_of_etale coordinate_components_invariant_1 f) hP

private theorem krull_dim_le_of_chain_lift (R S : Type u) [CommRing R] [CommRing S]
    (h : ∀ l : LTSeries (PrimeSpectrum R), ∃ l' : LTSeries (PrimeSpectrum S),
      l.length = l'.length) :
    ringKrullDim R ≤ ringKrullDim S := by
  show (⨆ l : LTSeries (PrimeSpectrum R), (l.length : WithBot ℕ∞)) ≤ ringKrullDim S
  refine iSup_le fun l => ?_
  obtain ⟨l', hl'⟩ := h l
  rw [hl']
  exact Order.LTSeries.length_le_krullDim l'

private theorem exists_prime_below_of_going_down (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] (p : PrimeSpectrum R) (Q : PrimeSpectrum S)
    (h : p ≤ PrimeSpectrum.comap (algebraMap R S) Q) :
    ∃ P : PrimeSpectrum S, P ≤ Q ∧ PrimeSpectrum.comap (algebraMap R S) P = p := by
  rcases eq_or_lt_of_le h with heq | hlt
  · exact ⟨Q, le_rfl, heq.symm⟩
  · obtain ⟨hgd⟩ := (inferInstance : Algebra.HasGoingDown R S)
    have hle : p.asIdeal ≤ Ideal.comap (algebraMap R S) Q.asIdeal := by
      have h1 := (PrimeSpectrum.asIdeal_le_asIdeal p
        (PrimeSpectrum.comap (algebraMap R S) Q)).mpr (le_of_lt hlt)
      rwa [PrimeSpectrum.comap_asIdeal] at h1
    have eva_108 : p.asIdeal ≠ Ideal.comap (algebraMap R S) Q.asIdeal := by
      intro h_loc_5482
      have h_loc_10694 : p = PrimeSpectrum.comap (algebraMap R S) Q := by
        apply PrimeSpectrum.ext
        rw [PrimeSpectrum.comap_asIdeal]
        exact h_loc_5482
      exact (ne_of_lt hlt) h_loc_10694
    have hlt' : p.asIdeal < Ideal.under R Q.asIdeal := lt_of_le_of_ne hle eva_108
    obtain ⟨P, hPQ, hPp, h_loc_10913⟩ := hgd Q.asIdeal hlt'
    refine ⟨⟨P, hPp⟩, (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hPQ, ?_⟩
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal]
    exact h_loc_10913.over.symm

private theorem lift_prime_chain (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] :
    ∀ (n : ℕ) (l : LTSeries (PrimeSpectrum R)), l.length = n → ∀ Q : PrimeSpectrum S,
      l.last ≤ PrimeSpectrum.comap (algebraMap R S) Q →
      ∃ l' : LTSeries (PrimeSpectrum S), l'.length = n ∧ l'.last ≤ Q ∧
        PrimeSpectrum.comap (algebraMap R S) l'.last = l.last := by
  intro n
  induction n with
  | zero =>
      intro l _hl Q hQ
      obtain ⟨P, hPQ, hPc⟩ := exists_prime_below_of_going_down R S l.last Q hQ
      exact ⟨RelSeries.singleton _ P, rfl, hPQ, hPc⟩
  | succ n ih =>
      intro l hl Q hQ
      obtain ⟨P, hPQ, hPc⟩ := exists_prime_below_of_going_down R S l.last Q hQ
      have eva_108 : l.length ≠ 0 := by rw [hl]; exact Nat.succ_ne_zero n
      have hlen : l.eraseLast.length = n := by
        have h1 : l.eraseLast.length = l.length - 1 := RelSeries.eraseLast_length l
        omega
      have hlt : l.eraseLast.last < l.last := RelSeries.eraseLast_last_rel_last l eva_108
      have hle : l.eraseLast.last ≤ PrimeSpectrum.comap (algebraMap R S) P := by
        rw [hPc]
        exact le_of_lt hlt
      obtain ⟨l'', h_loc_822, h_loc_15971, combined_constant_le⟩ := ih l.eraseLast hlen P hle
      have hstrict : l''.last < P := by
        refine lt_of_le_of_ne h_loc_15971 ?_
        intro h_loc_5482
        rw [h_loc_5482, hPc] at combined_constant_le
        exact (ne_of_lt hlt) combined_constant_le.symm
      refine ⟨l''.snoc P hstrict, ?_, ?_, ?_⟩
      · rw [RelSeries.snoc_length, h_loc_822]
      · rw [RelSeries.last_snoc]
        exact hPQ
      · rw [RelSeries.last_snoc]
        exact hPc

private theorem krull_dim_le_of_flat_local (R S : Type u) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Module.Flat R S] : ringKrullDim R ≤ ringKrullDim S := by
  have : Algebra.HasGoingDown R S := Algebra.HasGoingDown.of_flat
  refine krull_dim_le_of_chain_lift R S ?_
  intro l
  have h_loc_9444 : (IsLocalRing.maximalIdeal S).IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal S).isPrime
  let Q : PrimeSpectrum S := ⟨IsLocalRing.maximalIdeal S, h_loc_9444⟩
  have h_loc_13933 : l.last.asIdeal ≤ (PrimeSpectrum.comap (algebraMap R S) Q).asIdeal := by
    rw [PrimeSpectrum.comap_asIdeal]
    intro a ha
    rw [Ideal.mem_comap]
    have ha' : a ∈ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top l.last.isPrime) ha
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha'
    show (algebraMap R S) a ∈ IsLocalRing.maximalIdeal S
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact ha' (IsLocalHom.map_nonunit a hu)
  obtain ⟨l', hl', -, -⟩ :=
    lift_prime_chain R S l.length l rfl Q
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp h_loc_13933)
  exact ⟨l', hl'.symm⟩

private theorem stalk_dim_le_of_flat {X Y : Scheme.{u}} (f : Y ⟶ X)
    [AlgebraicGeometry.Smooth f] (y : Y) :
    ringKrullDim (X.presheaf.stalk (f.base y)) ≤ ringKrullDim (Y.presheaf.stalk y) := by
  have exists_chain_preimage : AlgebraicGeometry.Flat f := inferInstance
  let _ : Algebra ↥(X.presheaf.stalk (f.base y)) ↥(Y.presheaf.stalk y) :=
    (Scheme.Hom.stalkMap f y).hom.toAlgebra
  have : Module.Flat ↥(X.presheaf.stalk (f.base y)) ↥(Y.presheaf.stalk y) :=
    AlgebraicGeometry.Flat.stalkMap f y
  have : IsLocalHom
      (algebraMap ↥(X.presheaf.stalk (f.base y)) ↥(Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (Scheme.Hom.stalkMap f y).hom)
  exact krull_dim_le_of_flat_local _ _

theorem scheme_complexity_smooth_surjective {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (f : Y ⟶ X)
    [AlgebraicGeometry.Smooth f] [AlgebraicGeometry.Surjective f]
    [AlgebraicGeometry.IsLocallyNoetherian Y] :
    topologicalKrullDim ↥X ≤ topologicalKrullDim ↥Y := by
  refine krull_dim_le_of_stalk X (topologicalKrullDim ↥Y) ?_
  intro x
  obtain ⟨y, rfl⟩ := f.surjective x
  exact le_trans (stalk_dim_le_of_flat f y)
    (stalk_dimension_le_scheme_dimension Y y)

private theorem surjective_field_base_change_1 {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (f : k →+* K) :
    Function.Surjective (pullback.fst p (spec_map_of_field_hom k K f)).base := by
  have hsq := is_pullback_field_extension p (CommRingCat.ofHom f)
  have hS : AlgebraicGeometry.Surjective (spec_map_of_field_hom k K f) :=
    SchemeGeometry_7.spec_field_map_surjective k K f
  have : AlgebraicGeometry.Surjective (pullback.fst p (spec_map_of_field_hom k K f)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Surjective) hsq hS
  exact Scheme.Hom.surjective _

private theorem dimension_le_of_surjective_base_change {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (hsurj : Function.Surjective (pullback.fst p (Spec.map φ)).base) :
    topologicalKrullDim ↥(pullback p (Spec.map φ)) = topologicalKrullDim ↥X := by
  have : AlgebraicGeometry.IsLocallyNoetherian X :=
    locally_noetherian_of_smooth p
  have : AlgebraicGeometry.IsLocallyNoetherian (pullback p (Spec.map φ)) :=
    locally_noetherian_of_smooth (pullback.snd p (Spec.map φ))
  refine le_antisymm ?_ ?_
  · refine krull_dim_le_of_stalk _ _ ?_
    intro y
    obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := exists_affine_etale_chart p ((pullback.fst p (Spec.map φ)).base y)
    obtain ⟨V, -, c', -, hyV, -⟩ := base_change_point_mem_chart p φ c y hxU
    exact le_trans
      (stalk_dimension_le_chart_dimension (pullback.snd p (Spec.map φ)) c' y hyV)
      (chart_dimension_le_affine_dimension p c hU
        ⟨(pullback.fst p (Spec.map φ)).base y, hxU⟩)
  · refine krull_dim_le_of_stalk _ _ ?_
    intro x
    obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := exists_affine_etale_chart p x
    obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨V, -, c', h_loc_11180, hyV, -⟩ := base_change_point_mem_chart p φ c y hxU
    exact le_trans (stalk_dimension_le_chart_dimension p c _ hxU)
      (chart_dimension_le_affine_dimension (pullback.snd p (Spec.map φ)) c' h_loc_11180 ⟨y, hyV⟩)

theorem krull_dim_field_base_change {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (f : k →+* K) :
    topologicalKrullDim ↥(pullback p (spec_map_of_field_hom k K f)) = topologicalKrullDim ↥X :=
  dimension_le_of_surjective_base_change p (CommRingCat.ofHom f)
    (surjective_field_base_change_1 p f)

theorem SchemeOverField.base_change_dim (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) :
    (T.stable_under_base_changed_endomorphism L f).dim = T.dim := by
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hT.smooth
  have h : topologicalKrullDim ↥(T.stable_under_base_changed_endomorphism L f).scheme = topologicalKrullDim ↥T.scheme :=
    krull_dim_field_base_change T.structure_morphism_to_spec f
  exact complexity_eq_of_krull_dim_eq h

end SchemeGeometry_7
