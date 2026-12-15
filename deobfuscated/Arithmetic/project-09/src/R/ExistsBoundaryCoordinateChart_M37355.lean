import Mathlib
import R.ExistsGeometricBoundOfGenerators_M86160
import R.ExistsGeometricBoundOfGenerators_M88175
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.CoordinateIdealSpanRestriction_M33473
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem derivation_obstruction_common_factor {k : Type u} [Field k] {B : Type u} [CommRing B]
    [Algebra k B] (I : Ideal B) (y₁ y₂ f a b : B) (δ₁ δ₂ : Derivation k B B)
    (hf : f ∈ I) (hy₁ : y₁ = a * f) (hy₂ : y₂ = b * f)
    (h_loc_8636 : δ₁ y₁ = 1) (h_loc_20796 : δ₁ y₂ = 0) (frame_difference_ne_zero : δ₂ y₁ = 0) (h_loc_20452 : δ₂ y₂ = 1) :
    (1 : B) ∈ I := by
  have h_loc_3000 : (Ideal.Quotient.mk I) f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have key : ∀ (δ : Derivation k B B) (c : B),
      (Ideal.Quotient.mk I) (δ (c * f)) =
        (Ideal.Quotient.mk I) c * (Ideal.Quotient.mk I) (δ f) := by
    intro δ c
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, h_loc_3000,
      zero_mul, add_zero]
  have h_loc_19233 : (Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₁ f) = 1 := by
    rw [← key δ₁ a, ← hy₁, h_loc_8636, map_one]
  have h_loc_4298 : (Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₂ f) = 0 := by
    rw [← key δ₂ a, ← hy₁, frame_difference_ne_zero, map_zero]
  have h_loc_13977 : (Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₁ f) = 0 := by
    rw [← key δ₁ b, ← hy₂, h_loc_20796, map_zero]
  have h_loc_2840 : (Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₂ f) = 1 := by
    rw [← key δ₂ b, ← hy₂, h_loc_20452, map_one]
  have bounded_field_representation_one : (1 : B ⧸ I) = 0 := by
    calc (1 : B ⧸ I)
        = ((Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₁ f)) *
            ((Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₂ f)) := by
          rw [h_loc_19233, h_loc_2840, one_mul]
      _ = ((Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₂ f)) *
            ((Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₁ f)) := by ring
      _ = 0 := by rw [h_loc_4298, h_loc_13977, mul_zero]
  refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
  rw [map_one]
  exact bounded_field_representation_one

private theorem etale_coordinate_derivations {k : Type u} [Field k] {m : ℕ} {B : Type u} [CommRing B]
    [Algebra (MvPolynomial (ULift.{u} (Fin m)) k) B] [Algebra k B]
    [IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) B]
    [Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) B]
    (I : Ideal B) (h : B) (hI : I = Ideal.span ({h} : Set B))
    (j₁ j₂ : Fin m) (eva_108 : j₁ ≠ j₂)
    (hm1 : PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin m)) B (ULift.up j₁) ∈ I)
    (par_101 : PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin m)) B (ULift.up j₂) ∈ I) :
    (1 : B) ∈ I := by
  have hh : h ∈ I := by
    rw [hI]; exact Ideal.mem_span_singleton_self h
  rw [hI] at hm1 par_101
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hm1
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp par_101
  have hne' : (ULift.up j₁ : ULift.{u} (Fin m)) ≠ ULift.up j₂ := fun hc =>
    eva_108 (congrArg ULift.down hc)
  exact derivation_obstruction_common_factor I _ _ h a b
    (PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin m)) B (ULift.up j₁))
    (PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin m)) B (ULift.up j₂))
    hh ha.symm hb.symm
    (PolynomialGeometry.generator_coordinate_equals_one k (ULift.{u} (Fin m)) B (ULift.up j₁))
    (PolynomialGeometry.coordinate_eval_ne k (ULift.{u} (Fin m)) B _ _ hne')
    (PolynomialGeometry.coordinate_eval_ne k (ULift.{u} (Fin m)) B _ _ hne'.symm)
    (PolynomialGeometry.generator_coordinate_equals_one k (ULift.{u} (Fin m)) B (ULift.up j₂))

private theorem ideal_eq_bot_congr {X : Scheme.{u}} (D : X.IdealSheafData)
    (W₁ W₂ : X.affineOpens) (hW : (W₁ : X.Opens) = (W₂ : X.Opens))
    (h : D.ideal W₁ = ⊥) : D.ideal W₂ = ⊥ := by
  obtain rfl : W₁ = W₂ := Subtype.ext hW
  exact h

private theorem principal_ideal_congr {X : Scheme.{u}} (D : X.IdealSheafData)
    (W₁ W₂ : X.affineOpens) (hW : (W₁ : X.Opens) = (W₂ : X.Opens))
    (h : ∃ f, D.ideal W₂ = Ideal.span ({f} : Set Γ(X, (W₂ : X.Opens)))) :
    ∃ f, D.ideal W₁ = Ideal.span ({f} : Set Γ(X, (W₁ : X.Opens))) := by
  obtain rfl : W₁ = W₂ := Subtype.ext hW
  exact h

theorem exists_boundary_coordinate_chart {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (D : X.IdealSheafData) (hD : ideal_sheaf_over_field_condition p D) (x : X) (hx : x ∈ D.support) :
    ∃ (U : X.Opens) (m : ℕ) (c : EtaleCoordinateChart p U m) (j : Fin m),
      x ∈ U ∧ restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 ({j} : Finset (Fin m)) := by
  rw [smooth_condition_iff] at hD
  obtain ⟨h_loc_21380, eval2_smul_of_is_homogeneous⟩ := hD
  have : AlgebraicGeometry.Smooth (D.subschemeι ≫ p) := eval2_smul_of_is_homogeneous
  obtain ⟨U, m, c, S, hxU, hU, h_loc_16229⟩ := exists_chart_of_smooth_subscheme p D x hx
  have h_loc_13933 : D.ideal ⟨U, hU⟩ = Ideal.span (c.exists_geometric_bound_of_generators '' (S : Set (Fin m))) :=
    c.ideal_eq_span_coordinates hU D S h_loc_16229
  obtain ⟨V, f, hxV, h_arg_14228, h_loc_1837⟩ := h_loc_21380 x
  obtain ⟨g, g', hgg', hxg⟩ := exists_basicOpen_le_affine_inter hU V.2 x ⟨hxU, hxV⟩
  have h_loc_20194 : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have h_loc_3580 : Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
      (D.ideal ⟨U, hU⟩) = D.ideal ⟨X.basicOpen g, h_loc_20194⟩ :=
    D.map_ideal_basicOpen ⟨U, hU⟩ g
  have hlo_136 : D.ideal ⟨X.basicOpen g, h_loc_20194⟩ =
      Ideal.span ((fun j : Fin m =>
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (c.exists_geometric_bound_of_generators j)) ''
          (S : Set (Fin m))) := by
    rw [← h_loc_3580, h_loc_13933, Ideal.map_span, ← Set.image_comp]
    rfl
  have h_mem_579 : x ∈ X.basicOpen g' := hgg' ▸ hxg
  have is_unit_of_matrix_base_change := D.map_ideal_basicOpen V g'
  rw [h_loc_1837, Ideal.map_span, Set.image_singleton] at is_unit_of_matrix_base_change
  have h_loc_22759 : S.Nonempty := by
    rcases Finset.eq_empty_or_nonempty S with rfl | eva_108
    · exfalso
      have h0 : D.ideal ⟨X.basicOpen g, h_loc_20194⟩ = ⊥ := by
        rw [hlo_136]; simp
      have h_loc_23187 : D.ideal (X.affineBasicOpen g') = ⊥ :=
        ideal_eq_bot_congr D ⟨X.basicOpen g, h_loc_20194⟩ (X.affineBasicOpen g') hgg' h0
      have hfzero := Ideal.span_singleton_eq_bot.mp (is_unit_of_matrix_base_change.trans h_loc_23187)
      have h_loc_17160 : IsLocalization.Away g' Γ(X, X.basicOpen g') :=
        V.2.isLocalization_basicOpen g'
      have period_pairing_add_left_1 : algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') f = 0 := hfzero
      obtain ⟨cc, hcc⟩ :=
        (IsLocalization.eq_iff_exists (Submonoid.powers g')
          Γ(X, X.basicOpen g')).mp (show
            algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') f =
              algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') 0 by
            rw [period_pairing_add_left_1, map_zero])
      have hz : (cc : Γ(X, (V : X.Opens))) = 0 :=
        (mem_nonZeroDivisors_iff.mp h_arg_14228).2 _ (by rw [hcc, mul_zero])
      have hunit : IsUnit (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g')
          (cc : Γ(X, (V : X.Opens)))) :=
        IsLocalization.map_units Γ(X, X.basicOpen g') cc
      rw [hz, map_zero] at hunit
      have hei_103 : (0 : Γ(X, X.basicOpen g')) = 1 := isUnit_zero_iff.mp hunit
      have hlo_156 : (0 : X.presheaf.stalk x) = 1 := by
        have hq := congrArg (X.presheaf.germ (X.basicOpen g') x h_mem_579).hom hei_103
        rwa [map_zero, map_one] at hq
      exact zero_ne_one hlo_156
    · exact eva_108
  have h_le_5071 : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂
    by_contra eva_108
    obtain ⟨h, hI⟩ : ∃ h, D.ideal ⟨X.basicOpen g, h_loc_20194⟩ =
        Ideal.span ({h} : Set Γ(X, X.basicOpen g)) :=
      principal_ideal_congr D ⟨X.basicOpen g, h_loc_20194⟩ (X.affineBasicOpen g') hgg'
        ⟨_, is_unit_of_matrix_base_change.symm⟩
    let h_loc_23958 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g) :=
      (((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom).comp c.blowup_chart_map).toAlgebra
    let h_loc_4222 : Algebra k Γ(X, X.basicOpen g) :=
      ((((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom).comp c.blowup_chart_map).comp
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)).toAlgebra
    have h_loc_3208 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k)
        Γ(X, X.basicOpen g) :=
      IsScalarTower.of_algebraMap_eq fun _ => by
        rw [MvPolynomial.algebraMap_eq]
        rfl
    let h_loc_17414 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
    have h_loc_12448 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
      c.formally_etale_of_affine_chart hU
    have h_loc_21910 : IsScalarTower (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)
        Γ(X, X.basicOpen g) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h_prime_11 : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
    have h_loc_18384 : Algebra.FormallyEtale Γ(X, U) Γ(X, X.basicOpen g) :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers g)
    have h_loc_18521 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k)
        Γ(X, X.basicOpen g) :=
      Algebra.FormallyEtale.comp (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)
        Γ(X, X.basicOpen g)
    have h_loc_18213 : ∀ j : Fin m,
        PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j) =
          (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (c.exists_geometric_bound_of_generators j) := by
      intro j
      rw [PolynomialGeometry.chart_coordinate_eq_pullback]
      show (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
          (c.blowup_chart_map (MvPolynomial.X (ULift.up j))) = _
      rw [c.chart_eval_variable]
    have hm1 : PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j₁) ∈
        D.ideal ⟨X.basicOpen g, h_loc_20194⟩ := by
      rw [h_loc_18213, hlo_136]
      exact Ideal.subset_span ⟨j₁, hj₁, rfl⟩
    have par_101 : PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j₂) ∈
        D.ideal ⟨X.basicOpen g, h_loc_20194⟩ := by
      rw [h_loc_18213, hlo_136]
      exact Ideal.subset_span ⟨j₂, hj₂, rfl⟩
    have bounded_field_representation_one : (1 : Γ(X, X.basicOpen g)) ∈ D.ideal ⟨X.basicOpen g, h_loc_20194⟩ :=
      etale_coordinate_derivations (D.ideal ⟨X.basicOpen g, h_loc_20194⟩) h hI j₁ j₂ eva_108 hm1 par_101
    have htop : D.ideal ⟨X.basicOpen g, h_loc_20194⟩ = ⊤ := (Ideal.eq_top_iff_one _).mpr bounded_field_representation_one
    have hle := ideal_le_prime_of_mem_support D h_loc_20194 hxg hx
    rw [htop] at hle
    exact (h_loc_20194.primeIdealOf ⟨x, hxg⟩).isPrime.ne_top (top_le_iff.mp hle)
  obtain ⟨j, hj⟩ :=
    Finset.card_eq_one.mp
      (le_antisymm (Finset.card_le_one.mpr h_le_5071) (Finset.card_pos.mpr h_loc_22759))
  exact ⟨U, m, c, j, hxU, by rw [h_loc_16229, hj]⟩

theorem singleton_boundary_of_ideal_condition {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (D : X.IdealSheafData) (hD : ideal_sheaf_over_field_condition p D) :
    ideal_sheaves_over_field p [D] := by
  rw [boundary_condition_iff]
  refine ⟨?_, fun x => ?_⟩
  · intro D' hD'
    simp only [List.mem_singleton] at hD'
    subst hD'
    exact hD
  · by_cases hx : x ∈ D.support
    · obtain ⟨U, m, c, j, hxU, h_loc_16229⟩ :=
        exists_boundary_coordinate_chart p D hD x hx
      refine ⟨U, hxU, m, c, fun _ => some j, ?_, ?_, ?_⟩
      · intro i hi i' hi' t _ _
        simp only [List.length_singleton] at hi hi'
        omega
      · intro i hi hnone
        simp at hnone
      · intro i hi t ht
        have integral_polynomial_relation_holds : t = j := (Option.some.inj ht).symm
        subst integral_polynomial_relation_holds
        have mul_vec_mem_kernel : i = 0 := by
          simp only [List.length_singleton] at hi
          omega
        subst mul_vec_mem_kernel
        simpa using h_loc_16229
    · obtain ⟨U, m, hxU, hUW, h_loc_14748, hc⟩ :=
        exists_affine_etale_chart_1 p x
          (⟨((D.support : Set X))ᶜ, D.support.2.isOpen_compl⟩ : X.Opens) hx
      obtain ⟨c⟩ := hc
      have hbot : (D.comap U.ι).support = ⊥ := by
        rw [Scheme.IdealSheafData.support_comap]
        refine le_antisymm ?_ bot_le
        intro y hy
        have h1 : U.ι.base y ∈ D.support := hy
        have h2 : U.ι.base y ∈ (U : Set ↥X) := by
          rw [← Scheme.Opens.range_ι U]
          exact Set.mem_range_self y
        exact absurd h1 (hUW h2)
      have htop : restrict_ideal_sheaf D U = ⊤ := by
        rw [restrict_ideal_sheaf_eq_comap_1]
        exact (Scheme.IdealSheafData.support_eq_bot_iff _).mp hbot
      refine ⟨U, hxU, m, c, fun _ => none, ?_, ?_, ?_⟩
      · intro i hi i' hi' t ht _
        simp at ht
      · intro i hi _
        have mul_vec_mem_kernel : i = 0 := by
          simp only [List.length_singleton] at hi
          omega
        subst mul_vec_mem_kernel
        simpa using htop
      · intro i hi t ht
        simp at ht

end SchemeGeometry_7
