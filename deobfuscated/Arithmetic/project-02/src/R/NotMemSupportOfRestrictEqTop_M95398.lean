import Mathlib
import R.FormallySmoothResidueFieldProperty_M03138
import R.RestrictCoordinateIdeal_M86799
import R.ExistsGeometricBoundOfGenerators_M86160
import R.AppTopCompApply_M67315
import R.ExistsGeometricBoundOfGenerators_M88175
import R.ExistsAlgebraicallyClosedLift_M73645
import R.DifferentialBasisOfUnitDet_M51147
import R.EtaleCoordinateChart_M97060
import R.IdealSpanRestrict_M32175
import R.CoordinateIdealSpanRestriction_M33473
import R.OpenLePreimageTop_M26590
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem etale_chart_algebra_compatibility {X₁ : Scheme.{u}} {k₁ : Type u} [Field k₁]
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {U₁ : X₁.Opens} {m₁ : ℕ}
    [Algebra k₁ Γ(X₁, U₁)]
    (hk : algebraMap k₁ Γ(X₁, U₁) = base_to_sections_map_1 k₁ p₁ U₁)
    (hU : IsAffineOpen U₁) (c : EtaleCoordinateChart p₁ U₁ m₁) :
    Algebra.FormallySmooth k₁ Γ(X₁, U₁) := by
  let h_loc_16102 : Algebra (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) := c.algebra
  have instT : IsScalarTower k₁ (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [hk, MvPolynomial.algebraMap_eq]
      exact (c.blowup_chart_map_constant a).symm
  have h_loc_15402 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) :=
    c.formally_etale_of_affine_chart hU
  exact Algebra.FormallySmooth.comp k₁ (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁)

private theorem app_top_inclusion {Y : Scheme.{u}} {V₁ W₁ : Y.Opens} (h : W₁ ≤ V₁) :
    Scheme.Hom.appTop (Y.homOfLE h) ≫ W₁.topIso.hom =
      V₁.topIso.hom ≫ Y.presheaf.map (homOfLE h).op := by
  have h_loc_24305 : ∀ {A B : (Y.Opens)ᵒᵖ} (g₁ g₂ : A ⟶ B),
      Y.presheaf.map g₁ = Y.presheaf.map g₂ := fun g₁ g₂ =>
    AlgebraicGeometry.Scheme.presheaf_map_congr_2 ..
  simp
  exact (Y.presheaf.map_comp _ _).symm.trans
    ((h_loc_24305 _ _).trans (Y.presheaf.map_comp _ _))

private theorem not_mem_support_of_restrict_eq_top {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {U : Y.Opens} (h : restrict_ideal_sheaf I U = ⊤) {y : Y} (hyU : y ∈ U) : y ∉ I.support := by
  intro hy
  have h1 : (⟨y, hyU⟩ : ↥U) ∈ (I.comap U.ι).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    exact hy
  rw [← restrict_ideal_sheaf_eq_comap_1, h, AlgebraicGeometry.Scheme.IdealSheafData.support_top] at h1
  have h2 : (⟨y, hyU⟩ : ↥U) ∈ ((⊥ : TopologicalSpace.Closeds ↥U) : Set ↥U) := h1
  simp at h2

private theorem exists_unit_mul_of_span_eq {R : Type*} [CommRing R] {y z : R}
    (hy : y ∈ nonZeroDivisors R) (commuting_matrix_polynomial_relation : Ideal.span {z} = Ideal.span {y}) :
    ∃ u : R, IsUnit u ∧ z = u * y := by
  have hz : z ∈ Ideal.span {y} := by
    rw [← commuting_matrix_polynomial_relation]
    exact Ideal.mem_span_singleton_self z
  have hy' : y ∈ Ideal.span {z} := by
    rw [commuting_matrix_polynomial_relation]
    exact Ideal.mem_span_singleton_self y
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hy'
  have hsub : (b * u - 1) * y = 0 := by
    rw [sub_mul, one_mul, mul_assoc, hu, hb, sub_self]
  have h_loc_16477 : ∀ w : R, w * y = 0 → w = 0 := (mem_nonZeroDivisors_iff.mp hy).2
  have h1 : b * u - 1 = 0 := h_loc_16477 _ hsub
  have h2 : b * u = 1 := by
    rw [sub_eq_zero] at h1
    exact h1
  have h3 : u * b = 1 := by
    rw [mul_comm]
    exact h2
  exact ⟨u, ⟨⟨u, b, h3, h2⟩, rfl⟩, hu.symm⟩

private theorem repr_sum_smul_basis {ι₀ : Type*} [Fintype ι₀]
    {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (b : Module.Basis ι₀ R M) (cc : ι₀ → R) (i : ι₀) :
    b.repr (∑ j : ι₀, cc j • b j) i = cc i := by
  rw [Module.Basis.repr_sum_self]

private theorem polynomial_algebra_comparison (k₀ : Type*) [CommRing k₀] (ι₀ : Type*) [Fintype ι₀]
    [DecidableEq ι₀] (S : Type*) [CommRing S] (S' : Type*) [CommRing S']
    [Algebra k₀ S] [Algebra k₀ S'] [Algebra (MvPolynomial ι₀ k₀) S]
    [Algebra (MvPolynomial ι₀ k₀) S'] [Algebra S S']
    [IsScalarTower k₀ (MvPolynomial ι₀ k₀) S] [IsScalarTower k₀ (MvPolynomial ι₀ k₀) S']
    [IsScalarTower k₀ S S'] [IsScalarTower (MvPolynomial ι₀ k₀) S S']
    [Algebra.FormallyEtale (MvPolynomial ι₀ k₀) S]
    [Algebra.FormallyEtale (MvPolynomial ι₀ k₀) S']
    (ω : KaehlerDifferential k₀ S) (i : ι₀) :
    (PolynomialGeometry.kaehler_differential_basis k₀ ι₀ S').repr (KaehlerDifferential.map k₀ k₀ S S' ω) i
      = algebraMap S S' ((PolynomialGeometry.kaehler_differential_basis k₀ ι₀ S).repr ω i) := by
  have hb : ∀ j : ι₀,
      KaehlerDifferential.map k₀ k₀ S S' (PolynomialGeometry.kaehler_differential_basis k₀ ι₀ S j)
        = PolynomialGeometry.kaehler_differential_basis k₀ ι₀ S' j := by
    intro j
    simp only [PolynomialGeometry.kaehler_basis_eq_differential, KaehlerDifferential.map_D,
      PolynomialGeometry.algebra_map_coordinate]
  have hω : ω = ∑ j : ι₀, (PolynomialGeometry.kaehler_differential_basis k₀ ι₀ S).repr ω j •
      PolynomialGeometry.kaehler_differential_basis k₀ ι₀ S j :=
    ((PolynomialGeometry.kaehler_differential_basis k₀ ι₀ S).sum_repr ω).symm
  have key : KaehlerDifferential.map k₀ k₀ S S' ω
      = ∑ j : ι₀, algebraMap S S' ((PolynomialGeometry.kaehler_differential_basis k₀ ι₀ S).repr ω j) •
        PolynomialGeometry.kaehler_differential_basis k₀ ι₀ S' j := by
    conv_lhs => rw [hω]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [map_smul, hb j]
    exact algebra_compatible_smul S' ((PolynomialGeometry.kaehler_differential_basis k₀ ι₀ S).repr ω j)
      (PolynomialGeometry.kaehler_differential_basis k₀ ι₀ S' j)
  rw [key]
  exact repr_sum_smul_basis (PolynomialGeometry.kaehler_differential_basis k₀ ι₀ S')
    (fun j => algebraMap S S' ((PolynomialGeometry.kaehler_differential_basis k₀ ι₀ S).repr ω j)) i

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  [AlgebraicGeometry.Smooth p] {V : X.Opens} {n : ℕ}

theorem etale_chart_sections (hV : IsAffineOpen V)
    (c : EtaleCoordinateChart p V n) (w : ULift.{u} (Fin n) → Γ(X, V)) :
    letI : Algebra k Γ(X, V) := sections_algebra k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.etale_chart_is_scalar_tower
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.formally_etale_of_affine_chart hV
    IsUnit ((PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) →
      ∃ c' : EtaleCoordinateChart p V n, ∀ j : Fin n, c'.exists_geometric_bound_of_generators j = w (ULift.up j) := by
  intro h_loc_2247
  let h_loc_6061 : Algebra k Γ(X, V) := sections_algebra k p V
  let h_loc_16102 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.etale_chart_is_scalar_tower
  have h_loc_15402 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.formally_etale_of_affine_chart hV
  have hk : algebraMap k Γ(X, V) = base_to_sections_map_1 k p V := algebra_map_sections_eq k p V
  have h_loc_5182 : Algebra.FormallySmooth k Γ(X, V) := etale_chart_algebra_compatibility hk hV c
  have dif_105 : IsUnit ((PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) := h_loc_2247
  obtain ⟨f, hfC, hfX, h_arg_8636⟩ :
      ∃ f : MvPolynomial (ULift.{u} (Fin n)) k →+* Γ(X, V),
        (∀ a : k, f (MvPolynomial.C a) = base_to_sections_map_1 k p V a) ∧
        (∀ i : ULift.{u} (Fin n), f (MvPolynomial.X i) = w i) ∧
        @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) _ _
          f.toAlgebra := by
    refine ⟨(MvPolynomial.aeval (R := k) w).toRingHom, fun a => ?_, fun i => ?_, ?_⟩
    · show MvPolynomial.aeval w (MvPolynomial.C a) = base_to_sections_map_1 k p V a
      rw [MvPolynomial.aeval_C, hk]
    · show MvPolynomial.aeval w (MvPolynomial.X i) = w i
      rw [MvPolynomial.aeval_X]
    · exact PolynomialGeometry.differential_basis_of_unit_det_1
        (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, V)) w dif_105
  exact polynomial_section_map_ext p hV w f hfC hfX
    (polynomial_map_on_constants p hV f hfC h_arg_8636)

theorem local_coordinate_sections
    (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n) {x : X} (hx : x ∈ V)
    (w : ULift.{u} (Fin n) → Γ(X, V)) :
    letI : Algebra k Γ(X, V) := sections_algebra k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.etale_chart_is_scalar_tower
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.formally_etale_of_affine_chart hV
    ((PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal →
      ∃ (V' : X.Opens) (_ : IsAffineOpen V') (h_le_4693 : V' ≤ V) (_ : x ∈ V')
        (c' : EtaleCoordinateChart p V' n),
        ∀ j : Fin n,
          c'.exists_geometric_bound_of_generators j = (X.presheaf.map (homOfLE h_le_4693).op).hom (w (ULift.up j)) := by
  intro hg0
  let h_loc_6061 : Algebra k Γ(X, V) := sections_algebra k p V
  let h_loc_16102 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.etale_chart_is_scalar_tower
  have h_loc_15402 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.formally_etale_of_affine_chart hV
  obtain ⟨g, hgd⟩ : ∃ g : Γ(X, V),
      g = (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i) := ⟨_, rfl⟩
  have hg : g ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [hgd]
    exact hg0
  have hle : X.basicOpen g ≤ V := X.basicOpen_le g
  have h_loc_3394 : IsAffineOpen (X.basicOpen g) := hV.basicOpen g
  have hxg : x ∈ X.basicOpen g := mem_basic_open_of_not_mem_prime hV hx g hg
  let h_loc_6134 : Algebra k Γ(X, X.basicOpen g) := sections_algebra k p (X.basicOpen g)
  let h_loc_15082 : Algebra Γ(X, V) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE hle).op).hom.toAlgebra
  have halg : ∀ z : Γ(X, V),
      algebraMap Γ(X, V) Γ(X, X.basicOpen g) z =
        (X.presheaf.map (homOfLE hle).op).hom z := fun _ => rfl
  have h_loc_20112 : IsScalarTower k Γ(X, V) Γ(X, X.basicOpen g) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [halg]
      exact (SchemeGeometry_7.restrict_base_scalar k p hle a).symm
  have h_prime_11 : IsLocalization (Submonoid.powers g) Γ(X, X.basicOpen g) :=
    hV.isLocalization_basicOpen g
  have hunit : IsUnit (algebraMap Γ(X, V) Γ(X, X.basicOpen g)
      ((PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i))) := by
    rw [← hgd]
    exact IsLocalization.map_units (M := Submonoid.powers g) Γ(X, X.basicOpen g)
      ⟨g, Submonoid.mem_powers g⟩
  obtain ⟨e, he⟩ := formally_etale_coordinate_change (k := k)
    (S' := Γ(X, X.basicOpen g)) (Submonoid.powers g) w hunit
  have h_loc_5182 : Algebra.FormallySmooth k Γ(X, X.basicOpen g) :=
    etale_chart_algebra_compatibility (algebra_map_sections_eq k p (X.basicOpen g)) h_loc_3394
      (c.exists_algebraically_closed_lift hle)
  obtain ⟨f, hfC, hfX, h_arg_8636⟩ :
      ∃ f : MvPolynomial (ULift.{u} (Fin n)) k →+* Γ(X, X.basicOpen g),
        (∀ a : k, f (MvPolynomial.C a) = base_to_sections_map_1 k p (X.basicOpen g) a) ∧
        (∀ i : ULift.{u} (Fin n), f (MvPolynomial.X i) =
          algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) ∧
        @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen g) _ _
          f.toAlgebra := by
    refine ⟨(MvPolynomial.aeval (R := k)
      (fun i : ULift.{u} (Fin n) =>
        algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))).toRingHom,
      fun a => ?_, fun i => ?_, ?_⟩
    · show MvPolynomial.aeval
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))
        (MvPolynomial.C a) = base_to_sections_map_1 k p (X.basicOpen g) a
      rw [MvPolynomial.aeval_C, algebra_map_sections_eq k p (X.basicOpen g)]
    · show MvPolynomial.aeval
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))
        (MvPolynomial.X i) = algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)
      rw [MvPolynomial.aeval_X]
    · exact PolynomialGeometry.differential_basis_of_unit_det_1 e
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) he
  obtain ⟨c', hc'⟩ := polynomial_section_map_ext p h_loc_3394
    (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) f hfC hfX
    (polynomial_map_on_constants p h_loc_3394 f hfC h_arg_8636)
  exact ⟨X.basicOpen g, h_loc_3394, hle, hxg, c', fun j => (hc' j).trans (halg _)⟩

theorem chart_generators_eq (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n)
    (j₁ j₂ : Fin n) (hj : j₁ ≠ j₂) (t : k) :
    ∃ c' : EtaleCoordinateChart p V n,
      c'.exists_geometric_bound_of_generators j₂ = c.exists_geometric_bound_of_generators j₂ + base_to_sections_map_1 k p V t * c.exists_geometric_bound_of_generators j₁ ∧
        ∀ j : Fin n, j ≠ j₂ → c'.exists_geometric_bound_of_generators j = c.exists_geometric_bound_of_generators j := by
  let h_loc_6061 : Algebra k Γ(X, V) := sections_algebra k p V
  let h_loc_16102 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.etale_chart_is_scalar_tower
  have h_loc_15402 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.formally_etale_of_affine_chart hV
  have hk : algebraMap k Γ(X, V) = base_to_sections_map_1 k p V := algebra_map_sections_eq k p V
  have h_loc_16502 : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) = c.blowup_chart_map :=
    c.chart_algebra_map_eq
  have h_loc_18213 : ∀ j : Fin n,
      PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) = c.exists_geometric_bound_of_generators j :=
    fun j => c.etale_coordinate_ulift j
  have h1 : PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.exists_geometric_bound_of_generators j₂) = 1 := by
    rw [← h_loc_18213 j₂]
    exact PolynomialGeometry.generator_coordinate_equals_one k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
  have h2 : PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.exists_geometric_bound_of_generators j₁) = 0 := by
    rw [← h_loc_18213 j₁]
    refine PolynomialGeometry.coordinate_eval_ne k (ULift.{u} (Fin n)) Γ(X, V)
      (ULift.up j₂) (ULift.up j₁) ?_
    intro hcon
    exact hj (congrArg ULift.down hcon).symm
  have h3 : PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (base_to_sections_map_1 k p V t) = 0 := by
    rw [← hk]
    simp
  have hpd : PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.exists_geometric_bound_of_generators j₂ + base_to_sections_map_1 k p V t * c.exists_geometric_bound_of_generators j₁) = 1 := by
    simp [Derivation.leibniz, h1, h2, h3]
  obtain ⟨w, h_loc_4901, h_loc_7145, h_arg_6708⟩ : ∃ w : ULift.{u} (Fin n) → Γ(X, V),
      w (ULift.up j₂) = c.exists_geometric_bound_of_generators j₂ + base_to_sections_map_1 k p V t * c.exists_geometric_bound_of_generators j₁ ∧
      (∀ j : Fin n, j ≠ j₂ → w (ULift.up j) = c.exists_geometric_bound_of_generators j) ∧
      (fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) =
        Function.update (⇑(PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, V)))
          (ULift.up j₂)
          (KaehlerDifferential.D k Γ(X, V)
            (c.exists_geometric_bound_of_generators j₂ + base_to_sections_map_1 k p V t * c.exists_geometric_bound_of_generators j₁)) := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin n) => c.exists_geometric_bound_of_generators i.down) (ULift.up j₂)
      (c.exists_geometric_bound_of_generators j₂ + base_to_sections_map_1 k p V t * c.exists_geometric_bound_of_generators j₁), ?_, fun j h_loc_18113 => ?_, ?_⟩
    · rw [Function.update_apply]
      exact if_pos rfl
    · rw [Function.update_apply]
      exact if_neg (fun hcon : ULift.up j = ULift.up j₂ => h_loc_18113 (congrArg ULift.down hcon))
    · funext i
      rw [Function.update_apply, Function.update_apply]
      by_cases hi : i = ULift.up j₂
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi]
        exact (etale_chart_scalar_tower c hk h_loc_16502 i.down).symm
  have dif_105 : IsUnit ((PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) := by
    rw [h_arg_6708, det_update_eq_repr, ← PolynomialGeometry.partial_eq_differential_coordinate, hpd]
    exact isUnit_one
  obtain ⟨c', hc'⟩ := etale_chart_sections hV c w dif_105
  refine ⟨c', ?_, fun j h_loc_18113 => ?_⟩
  · rw [hc' j₂, h_loc_4901]
  · rw [hc' j, h_loc_7145 j h_loc_18113]

theorem chart_coordinate_replacement
    (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n) {x : X} (hx : x ∈ V) (j₁ : Fin n)
    (x' : Γ(X, V)) :
    letI : Algebra k Γ(X, V) := sections_algebra k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.etale_chart_is_scalar_tower
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.formally_etale_of_affine_chart hV
    PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₁) x' ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal →
      ∃ (V' : X.Opens) (_ : IsAffineOpen V') (h_le_4693 : V' ≤ V) (_ : x ∈ V')
        (c' : EtaleCoordinateChart p V' n),
        c'.exists_geometric_bound_of_generators j₁ = (X.presheaf.map (homOfLE h_le_4693).op).hom x' ∧
          ∀ j : Fin n, j ≠ j₁ →
            c'.exists_geometric_bound_of_generators j = (X.presheaf.map (homOfLE h_le_4693).op).hom (c.exists_geometric_bound_of_generators j) := by
  intro h_loc_10581
  let h_loc_6061 : Algebra k Γ(X, V) := sections_algebra k p V
  let h_loc_16102 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.etale_chart_is_scalar_tower
  have h_loc_15402 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.formally_etale_of_affine_chart hV
  have hpd : PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₁) x' ∉
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal := h_loc_10581
  have hk : algebraMap k Γ(X, V) = base_to_sections_map_1 k p V := algebra_map_sections_eq k p V
  have h_loc_16502 : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) = c.blowup_chart_map :=
    c.chart_algebra_map_eq
  obtain ⟨w, h_loc_4901, h_loc_7145, h_arg_6708⟩ : ∃ w : ULift.{u} (Fin n) → Γ(X, V),
      w (ULift.up j₁) = x' ∧
      (∀ j : Fin n, j ≠ j₁ → w (ULift.up j) = c.exists_geometric_bound_of_generators j) ∧
      (fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) =
        Function.update (⇑(PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, V)))
          (ULift.up j₁) (KaehlerDifferential.D k Γ(X, V) x') := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin n) => c.exists_geometric_bound_of_generators i.down) (ULift.up j₁) x',
      ?_, fun j h_loc_18113 => ?_, ?_⟩
    · rw [Function.update_apply]
      exact if_pos rfl
    · rw [Function.update_apply]
      exact if_neg (fun hcon : ULift.up j = ULift.up j₁ => h_loc_18113 (congrArg ULift.down hcon))
    · funext i
      rw [Function.update_apply, Function.update_apply]
      by_cases hi : i = ULift.up j₁
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi]
        exact (etale_chart_scalar_tower c hk h_loc_16502 i.down).symm
  have dif_105 : ((PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [h_arg_6708, det_update_eq_repr, ← PolynomialGeometry.partial_eq_differential_coordinate]
    exact hpd
  obtain ⟨V', h_loc_8681, hle, h_mem_206, c', hc'⟩ :=
    local_coordinate_sections hV c hx w dif_105
  refine ⟨V', h_loc_8681, hle, h_mem_206, c', ?_, fun j h_loc_18113 => ?_⟩
  · rw [hc' j₁, h_loc_4901]
  · rw [hc' j, h_loc_7145 j h_loc_18113]

def etale_partial_derivative (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n) (j : Fin n)
    (f : Γ(X, V)) : Γ(X, V) :=
  letI h_arg_11064 : Algebra k Γ(X, V) := sections_algebra k p V
  letI h_arg_4486 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  haveI h_arg_5479 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.etale_chart_is_scalar_tower
  haveI h_arg_7601 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.formally_etale_of_affine_chart hV
  PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) f

omit [AlgebraicGeometry.Smooth p] in
theorem coordinate_derivative_restrict (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n) (j : Fin n)
    (f : Γ(X, V)) :
    letI : Algebra k Γ(X, V) := sections_algebra k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.etale_chart_is_scalar_tower
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.formally_etale_of_affine_chart hV
    etale_partial_derivative hV c j f =
      PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) f :=
  rfl

private theorem finset_sum_derivations_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (D : ι → Derivation R A A) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      simp [ih]

omit [AlgebraicGeometry.Smooth p] in
private theorem etale_partial_chain_rule {W : X.Opens} (hW : IsAffineOpen W) {n₁ n₂ : ℕ}
    (c₁ : EtaleCoordinateChart p W n₁) (c₂ : EtaleCoordinateChart p W n₂) (j : Fin n₂) (f : Γ(X, W)) :
    etale_partial_derivative hW c₂ j f =
      ∑ i : Fin n₁, etale_partial_derivative hW c₂ j (c₁.exists_geometric_bound_of_generators i) * etale_partial_derivative hW c₁ i f := by
  classical
  let h_loc_6061 : Algebra k Γ(X, W) := sections_algebra k p W
  obtain ⟨D, hD⟩ : ∃ D : Derivation k Γ(X, W) Γ(X, W),
      ∀ z : Γ(X, W), D z = etale_partial_derivative hW c₂ j z := by
    let h_loc_9293 : Algebra (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) := c₂.algebra
    have h_loc_9195 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) :=
      c₂.etale_chart_is_scalar_tower
    have h_loc_19527 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) :=
      c₂.formally_etale_of_affine_chart hW
    exact ⟨PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n₂)) Γ(X, W) (ULift.up j),
      fun _ => rfl⟩
  let h_loc_14489 : Algebra (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) := c₁.algebra
  have h_loc_18352 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) :=
    c₁.etale_chart_is_scalar_tower
  have h_loc_2503 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) :=
    c₁.formally_etale_of_affine_chart hW
  have h_loc_18213 : ∀ i : ULift.{u} (Fin n₁),
      PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin n₁)) Γ(X, W) i = c₁.exists_geometric_bound_of_generators i.down := by
    rintro ⟨i⟩
    exact c₁.etale_coordinate_ulift i
  have hpd : ∀ i : ULift.{u} (Fin n₁),
      PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n₁)) Γ(X, W) i f =
        etale_partial_derivative hW c₁ i.down f := by
    rintro ⟨i⟩
    rfl
  have hsum := PolynomialGeometry.derivation_eq_sum_coordinate_derivations k (ULift.{u} (Fin n₁)) Γ(X, W) D
  have happ : D f = ∑ i : ULift.{u} (Fin n₁),
      D (PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin n₁)) Γ(X, W) i) *
        PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n₁)) Γ(X, W) i f := by
    conv_lhs => rw [hsum]
    rw [finset_sum_derivations_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hbij : Function.Bijective (fun i : ULift.{u} (Fin n₁) => i.down) := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ hab
      exact congrArg ULift.up hab
    · intro b
      exact ⟨ULift.up b, rfl⟩
  rw [← hD f, happ]
  refine Fintype.sum_bijective (fun i : ULift.{u} (Fin n₁) => i.down) hbij _ _ ?_
  intro i
  rw [h_loc_18213 i, hpd i, hD]

omit [AlgebraicGeometry.Smooth p] in
private theorem etale_partial_coord_self (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n)
    (j : Fin n) : etale_partial_derivative hV c j (c.exists_geometric_bound_of_generators j) = 1 := by
  let h_loc_6061 : Algebra k Γ(X, V) := sections_algebra k p V
  let h_loc_16102 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.etale_chart_is_scalar_tower
  have h_loc_15402 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.formally_etale_of_affine_chart hV
  have h_loc_18213 : PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) = c.exists_geometric_bound_of_generators j :=
    c.etale_coordinate_ulift j
  show PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (c.exists_geometric_bound_of_generators j) = 1
  rw [← h_loc_18213]
  exact PolynomialGeometry.generator_coordinate_equals_one k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)

omit [AlgebraicGeometry.Smooth p] in
private theorem etale_partial_coord_ne (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n)
    (j i : Fin n) (h : j ≠ i) : etale_partial_derivative hV c j (c.exists_geometric_bound_of_generators i) = 0 := by
  let h_loc_6061 : Algebra k Γ(X, V) := sections_algebra k p V
  let h_loc_16102 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.etale_chart_is_scalar_tower
  have h_loc_15402 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.formally_etale_of_affine_chart hV
  have h_loc_18213 : PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up i) = c.exists_geometric_bound_of_generators i :=
    c.etale_coordinate_ulift i
  show PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (c.exists_geometric_bound_of_generators i) = 0
  rw [← h_loc_18213]
  refine PolynomialGeometry.coordinate_eval_ne k (ULift.{u} (Fin n)) Γ(X, V)
    (ULift.up j) (ULift.up i) ?_
  intro hcon
  exact h (congrArg ULift.down hcon)

omit [AlgebraicGeometry.Smooth p] in
private theorem coordinate_derivation_apply (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n)
    (j i : Fin n) :
    etale_partial_derivative hV c j (c.exists_geometric_bound_of_generators i) = if i = j then (1 : Γ(X, V)) else 0 := by
  by_cases h : i = j
  · rw [if_pos h, ← h]
    exact etale_partial_coord_self hV c i
  · rw [if_neg h]
    exact etale_partial_coord_ne hV c j i (fun hc => h hc.symm)

omit [AlgebraicGeometry.Smooth p] in
private theorem etale_partial_add_smul (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n)
    (j : Fin n) (a b : Γ(X, V)) (t : k) :
    etale_partial_derivative hV c j (a + base_to_sections_map_1 k p V t * b) =
      etale_partial_derivative hV c j a + base_to_sections_map_1 k p V t * etale_partial_derivative hV c j b := by
  let h_loc_6061 : Algebra k Γ(X, V) := sections_algebra k p V
  let h_loc_16102 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.etale_chart_is_scalar_tower
  have h_loc_15402 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.formally_etale_of_affine_chart hV
  have hk : algebraMap k Γ(X, V) = base_to_sections_map_1 k p V := algebra_map_sections_eq k p V
  have h3 : PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)
      (base_to_sections_map_1 k p V t) = 0 := by
    rw [← hk]
    simp
  show PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)
      (a + base_to_sections_map_1 k p V t * b)
    = PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) a
      + base_to_sections_map_1 k p V t *
        PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) b
  simp [Derivation.leibniz, h3]

omit [AlgebraicGeometry.Smooth p] in
private theorem etale_partial_mul (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n) (j : Fin n)
    (a b : Γ(X, V)) :
    etale_partial_derivative hV c j (a * b) =
      a * etale_partial_derivative hV c j b + b * etale_partial_derivative hV c j a := by
  let h_loc_6061 : Algebra k Γ(X, V) := sections_algebra k p V
  let h_loc_16102 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.etale_chart_is_scalar_tower
  have h_loc_15402 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.formally_etale_of_affine_chart hV
  show PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (a * b)
    = a * PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) b
      + b * PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) a
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

omit [AlgebraicGeometry.Smooth p] in
private theorem etale_partial_change_of_chart (hV : IsAffineOpen V)
    (c c' : EtaleCoordinateChart p V n) (j : Fin n) (f : Γ(X, V)) :
    etale_partial_derivative hV c' j f =
      ∑ i : Fin n, etale_partial_derivative hV c' j (c.exists_geometric_bound_of_generators i) * etale_partial_derivative hV c i f :=
  etale_partial_chain_rule hV c c' j f

theorem exists_chart_change_coordinate (hV : IsAffineOpen V)
    (c : EtaleCoordinateChart p V n) (j₁ j₂ : Fin n) (hj : j₁ ≠ j₂) (t : k) :
    ∃ c' : EtaleCoordinateChart p V n,
      c'.exists_geometric_bound_of_generators j₂ = c.exists_geometric_bound_of_generators j₂ + base_to_sections_map_1 k p V t * c.exists_geometric_bound_of_generators j₁ ∧
      (∀ j : Fin n, j ≠ j₂ → c'.exists_geometric_bound_of_generators j = c.exists_geometric_bound_of_generators j) ∧
      (∀ f : Γ(X, V),
        etale_partial_derivative hV c' j₁ f =
          etale_partial_derivative hV c j₁ f -
            base_to_sections_map_1 k p V t * etale_partial_derivative hV c j₂ f) ∧
      (∀ (j : Fin n) (f : Γ(X, V)), j ≠ j₁ →
        etale_partial_derivative hV c' j f = etale_partial_derivative hV c j f) := by
  classical
  obtain ⟨c', h1, h2⟩ := chart_generators_eq hV c j₁ j₂ hj t
  have hc1 : c'.exists_geometric_bound_of_generators j₁ = c.exists_geometric_bound_of_generators j₁ := h2 j₁ hj
  have hB : ∀ j : Fin n, etale_partial_derivative hV c' j (c.exists_geometric_bound_of_generators j₂) =
      etale_partial_derivative hV c' j (c'.exists_geometric_bound_of_generators j₂) -
        base_to_sections_map_1 k p V t * etale_partial_derivative hV c' j (c.exists_geometric_bound_of_generators j₁) := by
    intro j
    have happ : etale_partial_derivative hV c' j (c'.exists_geometric_bound_of_generators j₂) =
        etale_partial_derivative hV c' j (c.exists_geometric_bound_of_generators j₂) +
          base_to_sections_map_1 k p V t * etale_partial_derivative hV c' j (c.exists_geometric_bound_of_generators j₁) := by
      rw [h1]
      exact etale_partial_add_smul hV c' j (c.exists_geometric_bound_of_generators j₂) (c.exists_geometric_bound_of_generators j₁) t
    exact eq_sub_of_add_eq happ.symm
  have hgen : ∀ j i : Fin n, etale_partial_derivative hV c' j (c.exists_geometric_bound_of_generators i) =
      (if i = j then (1 : Γ(X, V)) else 0) -
        (if i = j₂ then (if j = j₁ then base_to_sections_map_1 k p V t else 0) else 0) := by
    intro j i
    by_cases hi : i = j₂
    · rw [hi, hB j, ← hc1, coordinate_derivation_apply hV c' j j₂, coordinate_derivation_apply hV c' j j₁]
      by_cases h_loc_15441 : j = j₁
      · simp [h_loc_15441]
      · simp [h_loc_15441, Ne.symm h_loc_15441]
    · rw [← h2 i hi, coordinate_derivation_apply hV c' j i, if_neg hi, sub_zero]
  refine ⟨c', h1, h2, ?_, ?_⟩
  · intro f
    rw [etale_partial_change_of_chart hV c c' j₁ f]
    have h_loc_5629 : ∀ i : Fin n,
        etale_partial_derivative hV c' j₁ (c.exists_geometric_bound_of_generators i) * etale_partial_derivative hV c i f =
          (if i = j₁ then etale_partial_derivative hV c j₁ f else 0) +
            (if i = j₂ then
              -(base_to_sections_map_1 k p V t * etale_partial_derivative hV c j₂ f) else 0) := by
      intro i
      rw [hgen j₁ i]
      by_cases hi1 : i = j₁
      · simp [hi1, hj]
      · by_cases norm_inv_two_mul_i_le_one : i = j₂
        · simp [norm_inv_two_mul_i_le_one, Ne.symm hj]
        · simp [hi1, norm_inv_two_mul_i_le_one]
    simp only [h_loc_5629]
    simp [Finset.sum_add_distrib, sub_eq_add_neg]
  · intro j f h_loc_18113
    rw [etale_partial_change_of_chart hV c c' j f]
    have h_loc_5629 : ∀ i : Fin n,
        etale_partial_derivative hV c' j (c.exists_geometric_bound_of_generators i) * etale_partial_derivative hV c i f =
          (if i = j then etale_partial_derivative hV c j f else 0) := by
      intro i
      rw [hgen j i, if_neg h_loc_18113, ite_self, sub_zero]
      by_cases hi : i = j
      · simp [hi]
      · simp [hi]
    simp only [h_loc_5629]
    simp

omit [AlgebraicGeometry.Smooth p] in
private theorem restrict_chart_map_2 (c : EtaleCoordinateChart p V n) {W : X.Opens}
    (hWV : W ≤ V) :
    (c.exists_algebraically_closed_lift hWV).blowup_chart_map =
      ((X.presheaf.map (homOfLE hWV).op).hom).comp c.blowup_chart_map := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · rw [RingHom.comp_apply, EtaleCoordinateChart.blowup_chart_map_constant, EtaleCoordinateChart.blowup_chart_map_constant,
      SchemeGeometry_7.restrict_base_scalar]
  · obtain ⟨i⟩ := i
    rw [RingHom.comp_apply, EtaleCoordinateChart.chart_eval_variable, EtaleCoordinateChart.chart_eval_variable]
    exact SchemeGeometry_7.EtaleCoordinateChart.restricted_chart_coordinate_1 c hWV i

omit [AlgebraicGeometry.Smooth p] in
private theorem etale_partial_restrict (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n)
    {W : X.Opens} (hW : IsAffineOpen W) (hWV : W ≤ V) (j : Fin n) (f : Γ(X, V)) :
    (X.presheaf.map (homOfLE hWV).op).hom (etale_partial_derivative hV c j f)
      = etale_partial_derivative hW (c.exists_algebraically_closed_lift hWV) j
          ((X.presheaf.map (homOfLE hWV).op).hom f) := by
  let h_loc_7386 : Algebra k Γ(X, V) := sections_algebra k p V
  let h_loc_21338 : Algebra k Γ(X, W) := sections_algebra k p W
  let h_loc_5193 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  let h_loc_16440 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.exists_algebraically_closed_lift hWV).algebra
  let h_loc_16699 : Algebra Γ(X, V) Γ(X, W) :=
    (X.presheaf.map (homOfLE hWV).op).hom.toAlgebra
  have h_loc_16704 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.etale_chart_is_scalar_tower
  have h_loc_3187 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.exists_algebraically_closed_lift hWV).etale_chart_is_scalar_tower
  have h_loc_10934 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.formally_etale_of_affine_chart hV
  have h_loc_23583 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.exists_algebraically_closed_lift hWV).formally_etale_of_affine_chart hW
  have halg : ∀ z : Γ(X, V),
      algebraMap Γ(X, V) Γ(X, W) z = (X.presheaf.map (homOfLE hWV).op).hom z := fun _ => rfl
  have h_loc_22304 : IsScalarTower k Γ(X, V) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [halg]
      exact (SchemeGeometry_7.restrict_base_scalar k p hWV a).symm
  have h_loc_7139 : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun z => by
      rw [halg]
      show (c.exists_algebraically_closed_lift hWV).blowup_chart_map z
        = (X.presheaf.map (homOfLE hWV).op).hom (c.blowup_chart_map z)
      rw [restrict_chart_map_2 c hWV]
      rfl
  have key : algebraMap Γ(X, V) Γ(X, W)
      ((PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, V)).repr
        (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j))
      = (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, W)).repr
        (KaehlerDifferential.D k Γ(X, W) (algebraMap Γ(X, V) Γ(X, W) f)) (ULift.up j) := by
    rw [← KaehlerDifferential.map_D k k Γ(X, V) Γ(X, W)]
    exact (polynomial_algebra_comparison k (ULift.{u} (Fin n)) Γ(X, V) Γ(X, W)
      (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j)).symm
  have hl : etale_partial_derivative hV c j f
      = (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, V)).repr
        (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j) := rfl
  have hr : etale_partial_derivative hW (c.exists_algebraically_closed_lift hWV) j
      ((X.presheaf.map (homOfLE hWV).op).hom f)
      = (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(X, W)).repr
        (KaehlerDifferential.D k Γ(X, W) ((X.presheaf.map (homOfLE hWV).op).hom f))
        (ULift.up j) := rfl
  rw [hl, hr, ← halg]
  exact key

private theorem restrict_mem_prime {V₁ W₁ : X.Opens} (hV₁ : IsAffineOpen V₁)
    (hW₁ : IsAffineOpen W₁) (hle : W₁ ≤ V₁) {y : X} (hyV : y ∈ V₁) (h_loc_1835 : y ∈ W₁)
    (f : Γ(X, V₁)) (hf : f ∈ (hV₁.primeIdealOf ⟨y, hyV⟩).asIdeal) :
    (X.presheaf.map (homOfLE hle).op).hom f ∈ (hW₁.primeIdealOf ⟨y, h_loc_1835⟩).asIdeal := by
  by_contra hcon
  have h1 : y ∈ X.basicOpen ((X.presheaf.map (homOfLE hle).op).hom f) :=
    mem_basic_open_of_not_mem_prime hW₁ h_loc_1835 _ hcon
  have h_loc_18476 : (X.presheaf.germ W₁ y h_loc_1835).hom ((X.presheaf.map (homOfLE hle).op).hom f)
      = (X.presheaf.germ V₁ y hyV).hom f := by
    simp
  have h2 : y ∈ X.basicOpen f := by
    rw [X.mem_basicOpen f y hyV, ← h_loc_18476]
    exact (X.mem_basicOpen _ y h_loc_1835).mp h1
  exact not_mem_basic_open_of_mem_prime hV₁ hyV f hf h2

omit [AlgebraicGeometry.Smooth p] in
theorem boundary_coordinate_section
    (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n) {x : X} (hx : x ∈ V)
    (N : List X.IdealSheafData) (γ : ℕ → Option (Fin n)) (H : X.IdealSheafData)
    (g : Γ(X, V)) (hγ : boundary_coordinate_condition c γ N) (h_arg_950 : coordinate_selection_condition γ N.length)
    (h_loc_23664 : local_ideal_sheaf_condition p (H :: N) x) (hg : H.ideal ⟨V, hV⟩ = Ideal.span {g})
    (hxH : x ∈ H.support)
    (h_loc_6434 : ∀ i : ℕ, ∀ hi : i < N.length, ∀ j : Fin n,
      γ i = some j → x ∈ (N[i]'hi).support) :
    letI : Algebra k Γ(X, V) := sections_algebra k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.etale_chart_is_scalar_tower
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.formally_etale_of_affine_chart hV
    ∃ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) ∧
      PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) g ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  classical
  show ∃ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) ∧
      etale_partial_derivative hV c j g ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  by_contra hcon
  have szp_100 : ∀ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) →
      etale_partial_derivative hV c j g ∈ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    by_contra hm
    exact hcon ⟨j, hj, hm⟩
  obtain ⟨U, hxU, m, c₂, h_arg_14324, hainj, h_arg_3233, h_arg_2763⟩ := h_loc_23664.exists_siegel_combination_matrix
  have hlen0 : 0 < (H :: N).length := by
    rw [List.length_cons]
    omega
  have h_loc_6900 : (H :: N)[0]'hlen0 = H := rfl
  obtain ⟨t, hat⟩ : ∃ t : Fin m, h_arg_14324 0 = some t := by
    rcases h_loc_20420 : h_arg_14324 0 with _ | t
    · exfalso
      have htop : restrict_ideal_sheaf ((H :: N)[0]'hlen0) U = ⊤ := h_arg_3233 0 hlen0 h_loc_20420
      rw [h_loc_6900] at htop
      exact (not_mem_support_of_restrict_eq_top H htop hxU) hxH
    · exact ⟨t, rfl⟩
  have h_le_936 : restrict_ideal_sheaf H U = c₂.coordinate_stratum_ideal_1 {t} := by
    have h1 := h_arg_2763 0 hlen0 t hat
    rwa [h_loc_6900] at h1
  have h_mem_1941 : x ∈ (U ⊓ V : X.Opens) := ⟨hxU, hx⟩
  obtain ⟨h_loc_5420, h_arg_9359, h_arg_853⟩ := hV.exists_basicOpen_le (⟨x, h_mem_1941⟩ : (U ⊓ V : X.Opens)) hx
  obtain ⟨W, h_loc_20194, hWV, hWU, hxW⟩ :
      ∃ W : X.Opens, IsAffineOpen W ∧ W ≤ V ∧ W ≤ U ∧ x ∈ W :=
    ⟨X.basicOpen h_loc_5420, hV.basicOpen h_loc_5420, X.basicOpen_le h_loc_5420,
      le_trans h_arg_9359 inf_le_left, h_arg_853⟩
  have h_le_4621 : restrict_ideal_sheaf H W = (c₂.exists_algebraically_closed_lift hWU).coordinate_stratum_ideal_1 {t} :=
    restrict_coordinate_ideal hWU c₂ H {t} h_le_936
  have h_loc_10660 : H.ideal ⟨W, h_loc_20194⟩ = Ideal.span {(c₂.exists_algebraically_closed_lift hWU).exists_geometric_bound_of_generators t} := by
    have h1 := (c₂.exists_algebraically_closed_lift hWU).ideal_eq_span_coordinates h_loc_20194 H {t} h_le_4621
    rwa [Finset.coe_singleton, Set.image_singleton] at h1
  have h_mem_530 : H.ideal ⟨W, h_loc_20194⟩
      = Ideal.span {(X.presheaf.map (homOfLE hWV).op).hom g} := by
    have h1 := ideal_span_restrict H hV h_loc_20194 hWV {g} hg
    rwa [Set.image_singleton] at h1
  obtain ⟨u, hu, hgu⟩ := exists_unit_mul_of_span_eq
    (coordinate_mem_non_zero_divisors h_loc_20194 (c₂.exists_algebraically_closed_lift hWU) t) (h_mem_530.symm.trans h_loc_10660)
  have polynomial_descent_of_dehomogenization : (c₂.exists_algebraically_closed_lift hWU).exists_geometric_bound_of_generators t ∈ (h_loc_20194.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    refine ideal_le_prime_of_mem_support H h_loc_20194 hxW hxH ?_
    rw [h_loc_10660]
    exact Ideal.mem_span_singleton_self _
  have h_loc_24752 : ∀ j : Fin n, (∃ i : ℕ, i < N.length ∧ γ i = some j) →
      etale_partial_derivative h_loc_20194 (c₂.exists_algebraically_closed_lift hWU) t ((c.exists_algebraically_closed_lift hWV).exists_geometric_bound_of_generators j) ∈
        (h_loc_20194.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    rintro j ⟨i, hi, h_loc_4694⟩
    have h_loc_19944 : restrict_ideal_sheaf (N[i]'hi) V = c.coordinate_stratum_ideal_1 {j} := (hγ i hi).2 j h_loc_4694
    have h_loc_12515 : restrict_ideal_sheaf (N[i]'hi) W = (c.exists_algebraically_closed_lift hWV).coordinate_stratum_ideal_1 {j} :=
      restrict_coordinate_ideal hWV c (N[i]'hi) {j} h_loc_19944
    have h_loc_15739 : (N[i]'hi).ideal ⟨W, h_loc_20194⟩
        = Ideal.span {(c.exists_algebraically_closed_lift hWV).exists_geometric_bound_of_generators j} := by
      have h1 := (c.exists_algebraically_closed_lift hWV).ideal_eq_span_coordinates h_loc_20194 (N[i]'hi) {j} h_loc_12515
      rwa [Finset.coe_singleton, Set.image_singleton] at h1
    have h_lt_288 : i + 1 < (H :: N).length := by
      rw [List.length_cons]
      omega
    have h_loc_4805 : (H :: N)[i + 1]'h_lt_288 = N[i]'hi := rfl
    obtain ⟨s, is_unit_of_invertible_change⟩ : ∃ s : Fin m, h_arg_14324 (i + 1) = some s := by
      rcases h_loc_20420 : h_arg_14324 (i + 1) with _ | s
      · exfalso
        have htop := h_arg_3233 (i + 1) h_lt_288 h_loc_20420
        rw [h_loc_4805] at htop
        exact (not_mem_support_of_restrict_eq_top (N[i]'hi) htop hxU) (h_loc_6434 i hi j h_loc_4694)
      · exact ⟨s, rfl⟩
    have hst : s ≠ t := by
      intro heq
      have h0 : (0 : ℕ) = i + 1 :=
        hainj 0 hlen0 (i + 1) h_lt_288 t hat (by rw [is_unit_of_invertible_change, heq])
      omega
    have h_loc_17169 : restrict_ideal_sheaf (N[i]'hi) U = c₂.coordinate_stratum_ideal_1 {s} := by
      have h1 := h_arg_2763 (i + 1) h_lt_288 s is_unit_of_invertible_change
      rwa [h_loc_4805] at h1
    have h_loc_1792 : restrict_ideal_sheaf (N[i]'hi) W = (c₂.exists_algebraically_closed_lift hWU).coordinate_stratum_ideal_1 {s} :=
      restrict_coordinate_ideal hWU c₂ (N[i]'hi) {s} h_loc_17169
    have h_loc_5596 : (N[i]'hi).ideal ⟨W, h_loc_20194⟩
        = Ideal.span {(c₂.exists_algebraically_closed_lift hWU).exists_geometric_bound_of_generators s} := by
      have h1 := (c₂.exists_algebraically_closed_lift hWU).ideal_eq_span_coordinates h_loc_20194 (N[i]'hi) {s} h_loc_1792
      rwa [Finset.coe_singleton, Set.image_singleton] at h1
    obtain ⟨v, _, h_loc_9170⟩ := exists_unit_mul_of_span_eq
      (coordinate_mem_non_zero_divisors h_loc_20194 (c₂.exists_algebraically_closed_lift hWU) s) (h_loc_15739.symm.trans h_loc_5596)
    have hsq : (c₂.exists_algebraically_closed_lift hWU).exists_geometric_bound_of_generators s ∈ (h_loc_20194.primeIdealOf ⟨x, hxW⟩).asIdeal := by
      refine ideal_le_prime_of_mem_support (N[i]'hi) h_loc_20194 hxW (h_loc_6434 i hi j h_loc_4694) ?_
      rw [h_loc_5596]
      exact Ideal.mem_span_singleton_self _
    rw [h_loc_9170, etale_partial_mul,
      etale_partial_coord_ne h_loc_20194 (c₂.exists_algebraically_closed_lift hWU) t s (Ne.symm hst),
      mul_zero, zero_add]
    exact Ideal.mul_mem_right _ _ hsq
  have h_loc_6992 := etale_partial_chain_rule h_loc_20194 (c.exists_algebraically_closed_lift hWV) (c₂.exists_algebraically_closed_lift hWU) t
    ((X.presheaf.map (homOfLE hWV).op).hom g)
  have hsum : etale_partial_derivative h_loc_20194 (c₂.exists_algebraically_closed_lift hWU) t
      ((X.presheaf.map (homOfLE hWV).op).hom g)
      ∈ (h_loc_20194.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    rw [h_loc_6992]
    refine Ideal.sum_mem _ fun i _ => ?_
    by_cases outside_exceptional_primes : ∃ l : ℕ, l < N.length ∧ γ l = some i
    · exact Ideal.mul_mem_right _ _ (h_loc_24752 i outside_exceptional_primes)
    · refine Ideal.mul_mem_left _ _ ?_
      have h_loc_19505 : ∀ l : ℕ, l < N.length → γ l ≠ some i := by
        intro l hl h_mem_1556
        exact outside_exceptional_primes ⟨l, hl, h_mem_1556⟩
      have h1 := szp_100 i h_loc_19505
      have h2 := restrict_mem_prime hV h_loc_20194 hWV hx hxW _ h1
      rw [etale_partial_restrict hV c h_loc_20194 hWV i g] at h2
      exact h2
  have hgt : etale_partial_derivative h_loc_20194 (c₂.exists_algebraically_closed_lift hWU) t
      ((X.presheaf.map (homOfLE hWV).op).hom g)
      = u * 1 + (c₂.exists_algebraically_closed_lift hWU).exists_geometric_bound_of_generators t *
        etale_partial_derivative h_loc_20194 (c₂.exists_algebraically_closed_lift hWU) t u := by
    rw [hgu, etale_partial_mul, etale_partial_coord_self]
  rw [hgt] at hsum
  have h_mem_1813 : u ∈ (h_loc_20194.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    have h2 : (c₂.exists_algebraically_closed_lift hWU).exists_geometric_bound_of_generators t *
        etale_partial_derivative h_loc_20194 (c₂.exists_algebraically_closed_lift hWU) t u
        ∈ (h_loc_20194.primeIdealOf ⟨x, hxW⟩).asIdeal := Ideal.mul_mem_right _ _ polynomial_descent_of_dehomogenization
    have h3 := Ideal.sub_mem _ hsum h2
    rwa [add_sub_cancel_right, mul_one] at h3
  exact (h_loc_20194.primeIdealOf ⟨x, hxW⟩).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ h_mem_1813 hu)

end SchemeGeometry_7
