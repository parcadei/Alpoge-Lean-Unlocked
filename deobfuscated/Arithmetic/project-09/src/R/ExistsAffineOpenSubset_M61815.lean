import Mathlib
import R.ComapSupportComplementEqTop_M17303
import R.IdealSheafPullbackEqComap_M66304
import R.PullbackChart_M53536
import R.CompAppTopApply_M28711
import R.CompAppTopApply_M30696
import R.SmoothCompOfCenterCondition_M40120
import R.LaurentCoefficientBound_M09965
import R.BlowupChartCoordinateApply_M68617
import R.RestrictCoordinateIdeal_M86799
import R.ExistsGeometricBoundOfGenerators_M86160
import R.AppTopCompApply_M67315
import R.ExistsGeometricBoundOfGenerators_M88175
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.IdealBoundaryOfSmoothCenter_M97966
import R.SumSmulDerivationApply_M58578
import R.OpenLePreimageTop_M26590
import R.ExistsAffineOpenNeighborhood_M95754
import R.SmoothPullbackDifferentialIdeal_M29073
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

private theorem presheaf_map_congr_1 {X : Scheme.{u}} {A B : (X.Opens)ᵒᵖ} (f g : A ⟶ B) :
    X.presheaf.map f = X.presheaf.map g := by
  have h : f = g := Quiver.Hom.unop_inj (Subsingleton.elim f.unop g.unop)
  rw [h]

private theorem presheaf_map_comp_congr {X : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C D : (X.Opens)ᵒᵖ} (f : R ⟶ X.presheaf.obj A)
    (g : A ⟶ B) (g' : B ⟶ D) (e : A ⟶ C) (e' : C ⟶ D) :
    (f ≫ X.presheaf.map g) ≫ X.presheaf.map g' = f ≫ X.presheaf.map e ≫ X.presheaf.map e' := by
  rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, presheaf_map_congr_1 (g ≫ g') (e ≫ e')]

private theorem ideal_sheaf_mul_mono {Y : Scheme.{u}} {A B C D : Y.IdealSheafData}
    (h1 : A ≤ B) (h2 : C ≤ D) : A * C ≤ B * D := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_mono (Scheme.IdealSheafData.le_def.mp h1 U)
    (Scheme.IdealSheafData.le_def.mp h2 U)

private theorem ideal_sheaf_mul_le_left_1 {Y : Scheme.{u}} (A B : Y.IdealSheafData) :
    A * B ≤ A := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right _ _ hr

private theorem ideal_sheaf_pow_antitone {Y : Scheme.{u}} (A : Y.IdealSheafData) {i j : ℕ}
    (h : j ≤ i) : A ^ i ≤ A ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  calc A ^ (j + d) = A ^ j * A ^ d := by rw [pow_add]
    _ ≤ A ^ j := ideal_sheaf_mul_le_left_1                  _ _

private theorem bijective_open_inclusion_sections {Y : Scheme.{u}} (V : Y.Opens)
    (e : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V) :
    Function.Bijective (V.ι.appLE V ⊤ e).hom := by
  have h : V.ι.appLE V ⊤ e = V.topIso.inv := by
    simp
    exact presheaf_map_congr_1 _ _
  rw [h]
  exact ConcreteCategory.bijective_of_isIso _

private theorem ideal_eq_of_comap_open_eq {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (V : Y.affineOpens) (h : A.comap (V : Y.Opens).ι = B.comap (V : Y.Opens).ι) :
    A.ideal V = B.ideal V := by
  have : IsAffine (V : Y.Opens).toScheme := V.2
  have e : (⊤ : (V : Y.Opens).toScheme.Opens) ≤ (V : Y.Opens).ι ⁻¹ᵁ (V : Y.Opens) := by simp
  have h1 := A.comap_ideal_affine (V : Y.Opens).ι V ⟨⊤, isAffineOpen_top _⟩ e
  have h2 := B.comap_ideal_affine (V : Y.Opens).ι V ⟨⊤, isAffineOpen_top _⟩ e
  rw [h, h2] at h1
  have hbij := bijective_open_inclusion_sections (V : Y.Opens) e
  have hbot : Ideal.comap ((V : Y.Opens).ι.appLE (V : Y.Opens) ⊤ e).hom
      (⊥ : Ideal Γ((V : Y.Opens).toScheme, ⊤)) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hbij.1
  have h3 := congrArg (Ideal.comap ((V : Y.Opens).ι.appLE (V : Y.Opens) ⊤ e).hom) h1
  rw [Ideal.comap_map_of_surjective _ hbij.2, Ideal.comap_map_of_surjective _ hbij.2, hbot,
    sup_bot_eq, sup_bot_eq] at h3
  exact h3.symm

private theorem exists_affine_open_subset_2 {X : Scheme.{u}} (x : ↥X) (W : X.Opens)
    (hx : x ∈ W) : ∃ V : X.affineOpens, x ∈ V.1 ∧ V.1 ≤ W := by
  obtain ⟨U, hU, hxU, hUW⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hx
  exact ⟨⟨U, hU⟩, hxU, hUW⟩

private theorem exists_pow_mul_mem_of_basic_open {Y : Scheme.{u}} (U : Y.affineOpens)
    (f : Γ(Y, U.1)) (J : Ideal Γ(Y, U.1)) (x : Γ(Y, U.1))
    (hx : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom x ∈
      J.map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom) :
    ∃ n : ℕ, f ^ n * x ∈ J := by
  have := U.2.isLocalization_basicOpen f
  have halg : (algebraMap Γ(Y, U.1) Γ(Y, Y.basicOpen f)) =
      (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom := rfl
  rw [← halg] at hx
  obtain ⟨⟨⟨y, hy⟩, ⟨m, hm⟩⟩, hxy⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) Γ(Y, Y.basicOpen f)).mp hx
  simp only at hxy
  rw [← map_mul] at hxy
  obtain ⟨⟨c, hc⟩, hcc⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(Y, Y.basicOpen f)).mp hxy
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hc
  refine ⟨b + a, ?_⟩
  simp only at hcc
  have h2 : f ^ (b + a) * x = f ^ b * y := by rw [← hcc]; ring
  rw [h2]
  exact J.mul_mem_left _ hy

theorem ideal_le_of_affine_locally_le {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ y : ↥Y, ∃ U : Y.affineOpens, y ∈ U.1 ∧ A.ideal U ≤ B.ideal U) :
    A ≤ B := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  refine of_affine_open_cover (P := fun W : Y.affineOpens => A.ideal W ≤ B.ideal W)
    (fun y : ↥Y => (h y).choose) ?_ U ?_ ?_ ?_
  · rw [eq_top_iff]
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y, (h y).choose_spec.1⟩
  · intro W f hW
    rw [← A.map_ideal_basicOpen W f, ← B.map_ideal_basicOpen W f]
    exact Ideal.map_mono hW
  · intro W s hlo_136 hs x hxA
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (B.ideal W) (s : Set Γ(Y, W.1)) hlo_136 x ?_
    rintro ⟨f, hf⟩
    have hmem : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom x ∈
        (B.ideal W).map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom := by
      rw [B.map_ideal_basicOpen W f]
      refine hs ⟨f, Finset.mem_coe.mp hf⟩ ?_
      rw [← A.map_ideal_basicOpen W f]
      exact Ideal.mem_map_of_mem _ hxA
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_basic_open W f (B.ideal W) x hmem
    exact ⟨n, by simpa [smul_eq_mul] using hn⟩
  · intro y
    exact (h y).choose_spec.2

theorem differential_ideal_pow_succ_mul_le (k : Type u) [Field k] [CharZero k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    (F J : Y.IdealSheafData) (n : ℕ) :
    relative_differential_ideal k q (F ^ (n + 1) * J) ≤ F ^ n * relative_differential_ideal k q J := by
  refine le_trans (differential_ideal_mul_le k q (F ^ (n + 1)) J) (sup_le ?_ ?_)
  · exact ideal_sheaf_mul_mono (ideal_sheaf_pow_antitone F (Nat.le_succ n)) le_rfl
  · calc J * relative_differential_ideal k q (F ^ (n + 1))
        ≤ J * (F ^ n * relative_differential_ideal k q F) :=
          ideal_sheaf_mul_mono le_rfl (differential_ideal_pow_le k q F n)
      _ = F ^ n * (J * relative_differential_ideal k q F) := mul_left_comm _ _ _
      _ ≤ F ^ n * relative_differential_ideal k q J :=
          ideal_sheaf_mul_mono le_rfl
            (le_trans (ideal_sheaf_mul_le_left_1 J (relative_differential_ideal k q F))
              (le_relative_differential_ideal k q J))

theorem iterated_differential_pow_mul_le (k : Type u) [Field k] [CharZero k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    (F J : Y.IdealSheafData) (m j : ℕ) (hj : j ≤ m) :
    iterate_ideal_sheaf_1 k q j (F ^ m * J) ≤ F ^ (m - j) * iterate_ideal_sheaf_1 k q j J := by
  revert hj
  induction j with
  | zero =>
    intro _
    rw [iterate_absolute_ideal_sheaf_zero, iterate_absolute_ideal_sheaf_zero, Nat.sub_zero]
  | succ j ih =>
    intro hj
    have hj' : j ≤ m := Nat.le_of_succ_le hj
    have h1 : m - j = (m - (j + 1)) + 1 := by omega
    rw [iterate_differential_ideal_succ, iterate_differential_ideal_succ]
    refine le_trans (relative_differential_ideal_monotone k q (ih hj')) ?_
    rw [h1]
    exact differential_ideal_pow_succ_mul_le k q F (iterate_ideal_sheaf_1 k q j J) (m - (j + 1))

private theorem iterated_differential_congr_base (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (q q' : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q]
    [LocallyOfFiniteType q'] (hq : q = q') (r : ℕ) (I : X.IdealSheafData) :
    iterate_ideal_sheaf_1 k q r I = iterate_ideal_sheaf_1 k q' r I := by
  subst hq
  rfl

theorem smooth_restriction_of_iso_1 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (W : X.Opens)
    [IsIso (AlgebraicGeometry.morphismRestrict π W)] (x : ↥X₁) (hx : x ∈ π ⁻¹ᵁ W)
    (j : ℕ) (I : X.IdealSheafData) :
    ∃ V : X₁.affineOpens, x ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W ∧
      ((iterate_ideal_sheaf_1 k p j I).comap π).ideal V =
        (iterate_ideal_sheaf_1 k (π ≫ p) j (I.comap π)).ideal V := by
  obtain ⟨V, hxV, hVW⟩ := exists_affine_open_subset_2 x (π ⁻¹ᵁ W) hx
  refine ⟨V, hxV, hVW, ?_⟩
  have hfac : (V : X₁.Opens).ι ≫ π
      = X₁.homOfLE hVW ≫ (AlgebraicGeometry.morphismRestrict π W ≫ W.ι) := by
    rw [morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have : IsOpenImmersion ((V : X₁.Opens).ι ≫ π) := by rw [hfac]; infer_instance
  have : AlgebraicGeometry.Smooth ((V : X₁.Opens).ι ≫ π) := inferInstance
  have hcomp : ∀ A : X.IdealSheafData,
      A.comap ((V : X₁.Opens).ι ≫ π) = (A.comap π).comap (V : X₁.Opens).ι := by
    intro A
    simp [Scheme.IdealSheafData.comap_comp]
  have h_loc_20502 : ((V : X₁.Opens).ι ≫ π) ≫ p = (V : X₁.Opens).ι ≫ (π ≫ p) := Category.assoc _ _ _
  have h1 := smooth_pullback_differential_ideal k p ((V : X₁.Opens).ι ≫ π) j I
  have h2 := smooth_pullback_differential_ideal k (π ≫ p) (V : X₁.Opens).ι j (I.comap π)
  rw [hcomp I] at h1
  rw [iterated_differential_congr_base k (((V : X₁.Opens).ι ≫ π) ≫ p)
      ((V : X₁.Opens).ι ≫ (π ≫ p)) h_loc_20502 j ((I.comap π).comap (V : X₁.Opens).ι)] at h1
  have key : ((iterate_ideal_sheaf_1 k p j I).comap π).comap (V : X₁.Opens).ι
      = (iterate_ideal_sheaf_1 k (π ≫ p) j (I.comap π)).comap (V : X₁.Opens).ι := by
    rw [← hcomp (iterate_ideal_sheaf_1 k p j I), ← h1]
    exact h2
  exact ideal_eq_of_comap_open_eq V key

theorem smooth_blowup_boundary (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (int_109 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (j : ℕ) (hj : j ≤ m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_center_condition int_109 hπ
    (iterate_ideal_sheaf_1 k p j I).comap π ≤
      pullback_ideal_sheaf π Z ^ (m - j) *
        iterate_ideal_sheaf_1 k (π ≫ p) j (controlled_transform π Z I m hπ hI) := by
  have : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_center_condition int_109 hπ
  refine ideal_le_of_affine_locally_le ?_
  intro x
  by_cases hxs : π.base x ∈ Z.support
  · obtain ⟨U, hxU, n, c, a, S, -, -, -, hZU⟩ := int_109.exists_siegel_combination_matrix hxs
    obtain ⟨U₀, h_mem_1962, h_arg_4803⟩ := exists_affine_open_subset_2 (π.base x) U hxU
    have hle : (U₀ : X.Opens) ≤ U := h_arg_4803
    set c₀ := c.exists_algebraically_closed_lift hle with hc₀
    have h_loc_19609 : restrict_ideal_sheaf Z (U₀ : X.Opens) = c₀.coordinate_stratum_ideal_1 S := by
      rw [hc₀]
      exact restrict_coordinate_ideal hle c Z S hZU
    have hx' : x ∈ π ⁻¹ᵁ (U₀ : X.Opens) := h_mem_1962
    obtain ⟨s, hs, hxB⟩ := ideal_morphism_restrict π c₀ S hπ h_loc_19609 x hx'
    set Int_101 := blowup_chart_data π c₀ S hπ h_loc_19609 s hs with hBc
    obtain ⟨V, hxV, h_arg_8065⟩ := exists_affine_open_subset_2 x Int_101.domain hxB
    refine ⟨V, hxV, ?_⟩
    have h_loc_4116 : (V : X₁.Opens) ≤ Int_101.domain := h_arg_8065
    have hVU : (V : X₁.Opens) ≤ π ⁻¹ᵁ (U₀ : X.Opens) := le_trans h_loc_4116 Int_101.domain_le_preimage
    set is_adic_complete_span_singleton := Int_101.exists_chart_for_parameter_fiber.exists_algebraically_closed_lift h_loc_4116 with h_mem_256
    have h_loc_18513 : ∀ i : Fin n,
        is_adic_complete_span_singleton.exists_geometric_bound_of_generators i = (X₁.presheaf.map (homOfLE h_loc_4116).op).hom (Int_101.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i) := by
      intro i
      rw [h_mem_256]
      exact EtaleCoordinateChart.restricted_chart_coordinate_1 Int_101.exists_chart_for_parameter_fiber h_loc_4116 i
    have hE : (pullback_ideal_sheaf π Z).ideal V = Ideal.span {is_adic_complete_span_singleton.exists_geometric_bound_of_generators s} := by
      have h1 : restrict_ideal_sheaf (pullback_ideal_sheaf π Z) (V : X₁.Opens) = is_adic_complete_span_singleton.coordinate_stratum_ideal_1 {s} := by
        rw [h_mem_256]
        exact restrict_coordinate_ideal h_loc_4116 Int_101.exists_chart_for_parameter_fiber (pullback_ideal_sheaf π Z) {s}
          (Int_101.restrict_pullback_eq_stratum_ideal Z hs h_loc_19609)
      have h2 := EtaleCoordinateChart.ideal_eq_span_coordinates is_adic_complete_span_singleton V.2 (pullback_ideal_sheaf π Z) {s} h1
      simpa using h2
    have h_loc_18806 : ∀ (t : ℕ) (C : X₁.IdealSheafData),
        (pullback_ideal_sheaf π Z ^ t * C).ideal V = Ideal.span {is_adic_complete_span_singleton.exists_geometric_bound_of_generators s ^ t} * C.ideal V := by
      intro t C
      rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow]
      show (pullback_ideal_sheaf π Z).ideal V ^ t * C.ideal V
        = Ideal.span {is_adic_complete_span_singleton.exists_geometric_bound_of_generators s ^ t} * C.ideal V
      rw [hE, Ideal.span_singleton_pow]
    let derivation_relation_of_algebraicity : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, (U₀ : X.Opens)) := c₀.algebra
    let h_loc_25023 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X₁, (V : X₁.Opens)) := is_adic_complete_span_singleton.algebra
    let h_loc_11046 : Algebra k Γ(X, (U₀ : X.Opens)) := sections_algebra k p (U₀ : X.Opens)
    let eventually_weighted_matrix_condition : Algebra k Γ(X₁, (V : X₁.Opens)) := sections_algebra k (π ≫ p) (V : X₁.Opens)
    have h_loc_18990 := c₀.etale_chart_is_scalar_tower
    have h_loc_2752 := is_adic_complete_span_singleton.etale_chart_is_scalar_tower
    have h_loc_19463 := c₀.formally_etale_of_affine_chart U₀.2
    have h_loc_5745 := is_adic_complete_span_singleton.formally_etale_of_affine_chart V.2
    let h_loc_7736 : Γ(X, (U₀ : X.Opens)) →ₐ[k] Γ(X₁, (V : X₁.Opens)) :=
      { (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom with
        commutes' := fun a => map_base_section k p π _ _ hVU a }
    have hφ : ∀ y : Γ(X, (U₀ : X.Opens)), h_loc_7736 y
        = (X₁.presheaf.map (homOfLE h_loc_4116).op).hom
            ((π.appLE (U₀ : X.Opens) Int_101.domain Int_101.domain_le_preimage).hom y) := by
      intro y
      show (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom y = _
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
    have is_unit_of_matrix_base_change : ∀ J : Ideal Γ(X, (U₀ : X.Opens)),
        Ideal.map h_loc_7736 J
          = Ideal.map (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom J := fun J => rfl
    have h_loc_22727 : ∀ i : ULift.{u} (Fin n),
        @PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ derivation_relation_of_algebraicity i
          = c₀.exists_geometric_bound_of_generators i.down := by
      rintro ⟨i⟩
      exact c₀.etale_coordinate_ulift i
    have h_loc_25052 : ∀ i : ULift.{u} (Fin n),
        @PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_loc_25023 i
          = is_adic_complete_span_singleton.exists_geometric_bound_of_generators i.down := by
      rintro ⟨i⟩
      exact is_adic_complete_span_singleton.etale_coordinate_ulift i
    have h_loc_9771 :
        @PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_loc_25023
          (ULift.up s) = is_adic_complete_span_singleton.exists_geometric_bound_of_generators s := is_adic_complete_span_singleton.etale_coordinate_ulift s
    have combine_arithmetic_bounds : ∀ i ∈ lifted_coordinate_subset n S, i ≠ (ULift.up s : ULift.{u} (Fin n)) →
        h_loc_7736 (@PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ derivation_relation_of_algebraicity i)
          = @PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_loc_25023 i *
            @PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_loc_25023
              (ULift.up s) := by
      intro i hi his
      have h_ne_234 : i.down ≠ s := fun hh => his (ULift.ext i (ULift.up s) hh)
      have hmem : i.down ∈ S := down_mem_of_mem_lift hi
      rw [h_loc_22727 i, h_loc_25052 i, h_loc_9771]
      rw [hφ, Int_101.blowup_coordinate_mul_pivot i.down hmem h_ne_234, map_mul, h_loc_18513, h_loc_18513]
    have aev_102 : h_loc_7736 (@PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ derivation_relation_of_algebraicity
          (ULift.up s))
        = @PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_loc_25023
            (ULift.up s) := by
      rw [h_loc_22727 (ULift.up s), h_loc_9771]
      rw [hφ, Int_101.chart_iso_preserves_generators, h_loc_18513]
    have hout : ∀ i ∉ lifted_coordinate_subset n S,
        h_loc_7736 (@PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ derivation_relation_of_algebraicity i)
          = @PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_loc_25023 i := by
      intro i hi
      have local_valuation_transfer_of_variable_family : i.down ∉ S := fun hh => hi ((mem_lift_finset_iff S i).mpr hh)
      rw [h_loc_22727 i, h_loc_25052 i]
      rw [hφ, Int_101.blowup_coordinate_pullback i.down local_valuation_transfer_of_variable_family, h_loc_18513]
    have h_loc_23778 : (ULift.up s : ULift.{u} (Fin n)) ∈ lifted_coordinate_subset n S := up_mem_lifted_finset hs
    have hnzd : @PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_loc_25023
        (ULift.up s) ∈ nonZeroDivisors Γ(X₁, (V : X₁.Opens)) := by
      rw [h_loc_9771]
      exact coordinate_mem_non_zero_divisors V.2 is_adic_complete_span_singleton s
    have blo_104 : Ideal.map h_loc_7736 (I.ideal U₀) ≤
        Ideal.span {(@PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_loc_25023
          (ULift.up s)) ^ m} * (controlled_transform π Z I m hπ hI).ideal V := by
      have h1 : Ideal.map (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom (I.ideal U₀)
          ≤ (I.comap π).ideal V :=
        I.map_sections_le_comap π U₀ V hVU
      rw [← exceptional_pow_mul_controlled_transform π Z I m hπ hI,
        h_loc_18806 m (controlled_transform π Z I m hπ hI)] at h1
      rw [h_loc_9771, is_unit_of_matrix_base_change]
      exact h1
    have h_loc_16034 := PolynomialGeometry.chart_change_outside_center k (ULift.{u} (Fin n))
      Γ(X, (U₀ : X.Opens)) Γ(X₁, (V : X₁.Opens)) h_loc_7736 (lifted_coordinate_subset n S) (ULift.up s)
      combine_arithmetic_bounds aev_102 hout h_loc_23778 hnzd (I.ideal U₀) ((controlled_transform π Z I m hπ hI).ideal V) m blo_104 j hj
    rw [h_loc_9771] at h_loc_16034
    rw [(iterate_ideal_sheaf_1 k p j I).comap_ideal_affine π U₀ V hVU,
      iterate_ideal_sheaf_apply,
      h_loc_18806 (m - j) (iterate_ideal_sheaf_1 k (π ≫ p) j (controlled_transform π Z I m hπ hI)),
      iterate_ideal_sheaf_apply, ← is_unit_of_matrix_base_change]
    exact h_loc_16034
  · have : IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl) :=
      scheme_resolution_property_2 X X₁ π Z hπ
    have hx : x ∈ π ⁻¹ᵁ Z.support.compl := by exact hxs
    obtain ⟨V, hxV, hVW, heq⟩ :=
      smooth_restriction_of_iso_1 k p π Z.support.compl x hx j I
    refine ⟨V, hxV, ?_⟩
    rw [heq]
    have h2 := iterated_differential_pow_mul_le k (π ≫ p) (pullback_ideal_sheaf π Z)
      (controlled_transform π Z I m hπ hI) m j hj
    rw [exceptional_pow_mul_controlled_transform π Z I m hπ hI] at h2
    exact Scheme.IdealSheafData.le_def.mp h2 V

theorem boundary_transform_of_le_pow (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z I : X.IdealSheafData) (E : List X.IdealSheafData) (int_109 : boundary_resolution_condition p Z E) (m : ℕ)
    (hI : I ≤ Z ^ m) (j : ℕ) :
    iterate_ideal_sheaf_1 k p j I ≤ Z ^ (m - j) :=
  ideal_boundary_of_smooth_center p Z (iterate_ideal_sheaf_1 k p j I) E int_109 (m - j)
    (Set.Subset.trans (support_subset_order_locus_of_le_pow Z I m hI)
      (order_locus_subset_iterate k p I j m))

end SchemeGeometry_7
