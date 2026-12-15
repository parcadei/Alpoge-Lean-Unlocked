import Mathlib
import R.ReesConstantLocalization_M20593
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.IdealSheafPullbackEqComap_M66304
import R.PullbackChart_M53536
import R.CoordinateHyperplaneIdeal_M00076
import R.BlowupChartCoordinateApply_M68617
import R.ExistsGeometricBoundOfGenerators_M86160
import R.ExistsGeometricBoundOfGenerators_M88175
import R.EtaleCoordinateChart_M97060
import R.OpenLePreimageTop_M26590
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace PullbackChart

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : EtaleCoordinateChart p U m} {S : Finset (Fin m)} {s : Fin m}

private theorem ring_comp_hom_apply {R₁ R₂ R₃ : CommRingCat.{u}} (a : R₁ ⟶ R₂)
    (b : R₂ ⟶ R₃) (x : R₁) : (a ≫ b).hom x = b.hom (a.hom x) := rfl

private theorem comp_app_top_apply {A B C : Scheme.{u}} (φ : A ⟶ B) (ψ : B ⟶ C)
    (t : Γ(C, ⊤)) :
    ((φ ≫ ψ).appTop).hom t = (φ.appTop).hom ((ψ.appTop).hom t) := rfl

private theorem presheaf_map_eq {T : Type u} [TopologicalSpace T]
    (F : (TopologicalSpace.Opens T)ᵒᵖ ⥤ CommRingCat.{u})
    {A B : (TopologicalSpace.Opens T)ᵒᵖ} (α β : A ⟶ B) : F.map α = F.map β := by
  rw [Quiver.Hom.unop_inj (Subsingleton.elim α.unop β.unop)]

private theorem map_comp_eq_map {T : Type u} [TopologicalSpace T]
    (F : (TopologicalSpace.Opens T)ᵒᵖ ⥤ CommRingCat.{u})
    {A B C : (TopologicalSpace.Opens T)ᵒᵖ} (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C) :
    F.map a ≫ F.map b = F.map c := by
  rw [← F.map_comp]
  exact presheaf_map_eq F _ c

private theorem top_le_preimage_inclusion {Y : Scheme.{u}} (W : Y.Opens) :
    (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ W := by
  intro x _
  exact x.2

private theorem top_le_preimage_top {Y Y₁ : Scheme.{u}} (g : Y₁ ⟶ Y) :
    (⊤ : Y₁.Opens) ≤ g ⁻¹ᵁ (⊤ : Y.Opens) := by
  simp

private theorem top_iso_inv_eq_app {Y : Scheme.{u}} (W : Y.Opens) :
    W.topIso.inv = W.ι.appLE W ⊤ (top_le_preimage_inclusion W) := by
  simp [Scheme.Hom.appLE]
  exact (map_comp_eq_map Y.presheaf _ _ _).symm

private theorem app_le_congr_2 {Y Y₁ : Scheme.{u}} (g₁ g₂ : Y₁ ⟶ Y) (h : g₁ = g₂)
    (W : Y.Opens) (V : Y₁.Opens) (e₁ : V ≤ g₁ ⁻¹ᵁ W) (e₂ : V ≤ g₂ ⁻¹ᵁ W) :
    g₁.appLE W V e₁ = g₂.appLE W V e₂ := by
  subst h
  rfl

private theorem app_le_top_iso_inv {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) :
    f.appLE W V hV ≫ V.topIso.inv = W.topIso.inv ≫ (f.resLE W V hV).appTop := by
  have happ : (f.resLE W V hV).appTop
      = (f.resLE W V hV).appLE ⊤ ⊤ (top_le_preimage_top (f.resLE W V hV)) :=
    (Scheme.Hom.appLE_eq_app (f.resLE W V hV)).symm
  rw [top_iso_inv_eq_app, top_iso_inv_eq_app, happ,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact app_le_congr_2 (V.ι ≫ f) (f.resLE W V hV ≫ W.ι) (by simp) W ⊤ _ _

private theorem top_iso_comp_app_le {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) :
    W.topIso.hom ≫ f.appLE W V hV = (f.resLE W V hV).appTop ≫ V.topIso.hom := by
  have h := app_le_top_iso_inv f W V hV
  calc W.topIso.hom ≫ f.appLE W V hV
      = W.topIso.hom ≫ (f.appLE W V hV ≫ V.topIso.inv) ≫ V.topIso.hom := by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = W.topIso.hom ≫ (W.topIso.inv ≫ (f.resLE W V hV).appTop) ≫ V.topIso.hom := by rw [h]
    _ = (f.resLE W V hV).appTop ≫ V.topIso.hom := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem app_le_top_iso_1 {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) (y : Γ(W.toScheme, ⊤)) :
    (f.appLE W V hV).hom (W.topIso.hom.hom y)
      = V.topIso.hom.hom ((f.resLE W V hV).appTop.hom y) := by
  have h2 : (W.topIso.hom ≫ f.appLE W V hV).hom y
      = ((f.resLE W V hV).appTop ≫ V.topIso.hom).hom y := by
    rw [top_iso_comp_app_le f W V hV]
  rw [ring_comp_hom_apply, ring_comp_hom_apply] at h2
  exact h2

private theorem top_iso_inv_app_le_apply {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y) (W : Y.Opens)
    (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) (a : Γ(Y, W)) :
    V.topIso.inv.hom ((f.appLE W V hV).hom a)
      = ((f.resLE W V hV).appTop).hom (W.topIso.inv.hom a) := by
  have h := app_le_top_iso_inv f W V hV
  have h2 := congrArg (fun φ : Γ(Y, W) ⟶ Γ(V.toScheme, ⊤) => CommRingCat.Hom.hom φ a) h
  rw [ring_comp_hom_apply, ring_comp_hom_apply] at h2
  exact h2

theorem restrict_comap_ideal (B : PullbackChart π c S s) (D : X.IdealSheafData) :
    restrict_ideal_sheaf (D.comap π) B.domain =
      (restrict_ideal_sheaf D U).comap (π.resLE U B.domain B.domain_le_preimage) := by
  rw [restrict_ideal_sheaf_eq_comap_1, restrict_ideal_sheaf_eq_comap_1,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    AlgebraicGeometry.Scheme.Hom.resLE_comp_ι]

theorem restrict_pullback_eq_stratum_ideal (B : PullbackChart π c S s)
    (Z : X.IdealSheafData) (hs : s ∈ S) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) :
    restrict_ideal_sheaf (pullback_ideal_sheaf π Z) B.domain = B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {s} := by
  have h1 := restrict_comap_ideal B Z
  rw [ideal_sheaf_pullback_eq_comap, h1, int_109]
  exact etale_chart_stratum_transform c B.exists_chart_for_parameter_fiber (π.resLE U B.domain B.domain_le_preimage) B.comm hs

theorem boundary_transform_eq_coordinate_product (B : PullbackChart π c S s)
    (D : X.IdealSheafData) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s)
    (hD : restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j}) :
    restrict_ideal_sheaf (D.comap π) B.domain =
      B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {j} * B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {s} := by
  rw [restrict_comap_ideal B D, hD]
  exact etale_chart_coordinate_transform c B.exists_chart_for_parameter_fiber
    (π.resLE U B.domain B.domain_le_preimage) B.comm j hj hjs

theorem comap_boundary_eq_coordinate (B : PullbackChart π c S s)
    (D : X.IdealSheafData) (hD : restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {s}) :
    restrict_ideal_sheaf (D.comap π) B.domain = B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {s} := by
  rw [restrict_comap_ideal B D, hD]
  exact etale_chart_pivot_transform c B.exists_chart_for_parameter_fiber
    (π.resLE U B.domain B.domain_le_preimage) B.comm

theorem restrict_comap_coordinate_divisor (B : PullbackChart π c S s)
    (D : X.IdealSheafData) (j : Fin m) (hj : j ∉ S)
    (hD : restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j}) :
    restrict_ideal_sheaf (D.comap π) B.domain = B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {j} := by
  rw [restrict_comap_ideal B D, hD]
  exact etale_chart_external_transform c B.exists_chart_for_parameter_fiber
    (π.resLE U B.domain B.domain_le_preimage) B.comm j hj

theorem restrict_comap_top (B : PullbackChart π c S s)
    (D : X.IdealSheafData) (hD : restrict_ideal_sheaf D U = ⊤) :
    restrict_ideal_sheaf (D.comap π) B.domain = ⊤ := by
  rw [restrict_comap_ideal B D, hD, Scheme.IdealSheafData.comap_top]

theorem blowup_coordinate_mul_pivot (B : PullbackChart π c S s) (i : Fin m)
    (hi : i ∈ S) (his : i ≠ s) :
    (π.appLE U B.domain B.domain_le_preimage).hom (c.exists_geometric_bound_of_generators i) =
      B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i * B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s := by
  have h0 : ((B.exists_chart_for_parameter_fiber.map ≫ affine_chart_endomorphism_1 k m S s).appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))
      = ((π.resLE U B.domain B.domain_le_preimage ≫ c.map).appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))) :=
    congrArg (fun φ : B.domain.toScheme ⟶ coordinate_space k m =>
      (φ.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))) B.comm
  rw [comp_app_top_apply, comp_app_top_apply,
    chart_endomorphism_coord k m S s i hi his, map_mul] at h0
  have hlo_102 := h0.symm
  rw [EtaleCoordinateChart.chart_coordinate_eq_pullback c i, EtaleCoordinateChart.chart_coordinate_eq_pullback B.exists_chart_for_parameter_fiber i, EtaleCoordinateChart.chart_coordinate_eq_pullback B.exists_chart_for_parameter_fiber s,
    app_le_top_iso_1 π U B.domain B.domain_le_preimage, hlo_102, map_mul]

theorem chart_iso_preserves_generators (B : PullbackChart π c S s) :
    (π.appLE U B.domain B.domain_le_preimage).hom (c.exists_geometric_bound_of_generators s) = B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s := by
  have h1 : (affine_chart_endomorphism_1 k m S s).appTop ≫ B.exists_chart_for_parameter_fiber.map.appTop
      = c.map.appTop ≫ (π.resLE U B.domain B.domain_le_preimage).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : B.domain.toScheme ⟶ coordinate_space k m => (φ.appTop).hom z) B.comm
  have h2 : B.exists_chart_for_parameter_fiber.map.appTop.hom
        ((affine_chart_endomorphism_1 k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m))))
      = (π.resLE U B.domain B.domain_le_preimage).appTop.hom
          (c.map.appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m)))) := by
    have h3 : ((affine_chart_endomorphism_1 k m S s).appTop ≫ B.exists_chart_for_parameter_fiber.map.appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m)))
        = (c.map.appTop ≫ (π.resLE U B.domain B.domain_le_preimage).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m))) := by
      rw [h1]
    exact h3
  rw [chart_pullback_pivot] at h2
  rw [EtaleCoordinateChart.chart_coordinate_eq_pullback c s, EtaleCoordinateChart.chart_coordinate_eq_pullback B.exists_chart_for_parameter_fiber s, h2]
  exact app_le_top_iso_1 π U B.domain B.domain_le_preimage _

theorem blowup_coordinate_pullback (B : PullbackChart π c S s) (i : Fin m) (hi : i ∉ S) :
    (π.appLE U B.domain B.domain_le_preimage).hom (c.exists_geometric_bound_of_generators i) = B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i := by
  have hcomm : (affine_chart_endomorphism_1 k m S s).appTop ≫ (B.exists_chart_for_parameter_fiber.map).appTop
      = (c.map).appTop ≫ (π.resLE U B.domain B.domain_le_preimage).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : B.domain.toScheme ⟶ coordinate_space k m => (φ.appTop).hom z) B.comm
  have hx : (B.exists_chart_for_parameter_fiber.map).appTop.hom
        ((affine_chart_endomorphism_1 k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))))
      = (π.resLE U B.domain B.domain_le_preimage).appTop.hom
        ((c.map).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))) := by
    have h2 : ((affine_chart_endomorphism_1 k m S s).appTop ≫ (B.exists_chart_for_parameter_fiber.map).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))
        = ((c.map).appTop ≫ (π.resLE U B.domain B.domain_le_preimage).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))) := by
      rw [hcomm]
    rw [ring_comp_hom_apply, ring_comp_hom_apply] at h2
    exact h2
  rw [affine_coord_pullback k m S s i hi] at hx
  simp only [EtaleCoordinateChart.chart_coordinate_eq_pullback]
  rw [hx]
  exact app_le_top_iso_1 π U B.domain B.domain_le_preimage _

theorem fiber_generator_by_cases (B : PullbackChart π c S s) (i : Fin m) :
    (π.appLE U B.domain B.domain_le_preimage).hom (c.exists_geometric_bound_of_generators i) =
      if i ∈ S ∧ i ≠ s then B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i * B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s else B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i := by
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h]
    exact B.blowup_coordinate_mul_pivot i h.1 h.2
  · rw [if_neg h]
    by_cases hi : i ∈ S
    · have h_loc_23211 : i = s := by
        by_contra eva_108
        exact h ⟨hi, eva_108⟩
      rw [h_loc_23211]
      exact B.chart_iso_preserves_generators
    · exact B.blowup_coordinate_pullback i hi

theorem chart_coordinate_ite (B : PullbackChart π c S s) (i : Fin m) :
    (π.appLE U B.domain B.domain_le_preimage).hom
        (c.blowup_chart_map (MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)))) =
      if i ∈ S ∧ i ≠ s then B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i * B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s else B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i := by
  rw [EtaleCoordinateChart.chart_eval_variable]
  exact B.fiber_generator_by_cases i

def chart_evaluation_map (B : PullbackChart π c S s) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) →+* Γ(X₁, B.domain) :=
  MvPolynomial.eval₂Hom (π.appLE U B.domain B.domain_le_preimage).hom
    (fun i : ULift.{u} (Fin m) => B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i.down)

theorem chart_coordinate_ulift (B : PullbackChart π c S s) :
    B.chart_evaluation_map = MvPolynomial.eval₂Hom (π.appLE U B.domain B.domain_le_preimage).hom
      (fun i : ULift.{u} (Fin m) => B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i.down) := rfl

theorem chart_eval_constant_2 (B : PullbackChart π c S s) (a : Γ(X, U)) :
    B.chart_evaluation_map (MvPolynomial.C a) = (π.appLE U B.domain B.domain_le_preimage).hom a := by
  simp [chart_evaluation_map]

theorem chart_eval_variable_1 (B : PullbackChart π c S s) (i : Fin m) :
    B.chart_evaluation_map (MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) = B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i := by
  simp [chart_evaluation_map]

def pullback_coordinate_polynomial (_B : PullbackChart π c S s) (i : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) :=
  (if i ∈ S ∧ i ≠ s then
      MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)) *
        MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
    else MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) - MvPolynomial.C (c.exists_geometric_bound_of_generators i)

theorem coordinate_polynomial_mul (B : PullbackChart π c S s) (i : Fin m) :
    B.pullback_coordinate_polynomial i =
      (if i ∈ S ∧ i ≠ s then
          MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)) *
            MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
        else MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) -
        MvPolynomial.C (c.exists_geometric_bound_of_generators i) := rfl

theorem chart_eval_coordinate_relation (B : PullbackChart π c S s) (i : Fin m) :
    B.chart_evaluation_map (B.pullback_coordinate_polynomial i) = 0 := by
  rw [coordinate_polynomial_mul]
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h, map_sub, map_mul, chart_eval_variable_1, chart_eval_variable_1, chart_eval_constant_2, B.fiber_generator_by_cases i,
      if_pos h, sub_self]
  · rw [if_neg h, map_sub, chart_eval_variable_1, chart_eval_constant_2, B.fiber_generator_by_cases i, if_neg h, sub_self]

theorem eval_eq_zero_of_mem_coordinate_span (B : PullbackChart π c S s)
    (a : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U))
    (ha : a ∈ Ideal.span (Set.range B.pullback_coordinate_polynomial)) : B.chart_evaluation_map a = 0 := by
  have h : Ideal.span (Set.range B.pullback_coordinate_polynomial) ≤ RingHom.ker B.chart_evaluation_map := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (B.chart_eval_coordinate_relation i)
  exact RingHom.mem_ker.mp (h ha)

def pullback_chart_quotient_hom (B : PullbackChart π c S s) :
    (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.pullback_coordinate_polynomial)) →+*
      Γ(X₁, B.domain) :=
  Ideal.Quotient.lift (Ideal.span (Set.range B.pullback_coordinate_polynomial)) B.chart_evaluation_map
    B.eval_eq_zero_of_mem_coordinate_span

theorem chart_quotient_map_mk_1 (B : PullbackChart π c S s)
    (a : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U)) :
    B.pullback_chart_quotient_hom (Ideal.Quotient.mk (Ideal.span (Set.range B.pullback_coordinate_polynomial)) a) = B.chart_evaluation_map a := rfl

private theorem ring_iso_inv_hom_apply {R T : CommRingCat.{u}} (e : R ≅ T) (x : R) :
    e.inv.hom (e.hom.hom x) = x := by
  have h := congrArg (fun φ : R ⟶ R => CommRingCat.Hom.hom φ x) e.hom_inv_id
  simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] using h

private theorem hom_inv_apply_1 {R T : CommRingCat.{u}} (e : R ≅ T) (x : T) :
    e.hom.hom (e.inv.hom x) = x := by
  have h := congrArg (fun φ : T ⟶ T => CommRingCat.Hom.hom φ x) e.inv_hom_id
  simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] using h

private def coordinate_sections_iso (k : Type u) [Field k] (m : ℕ) :
    CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k) ≅ Γ(coordinate_space k m, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).symm ≪≫
    Scheme.Γ.mapIso (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).op

private theorem coordinate_iso_hom_apply (k : Type u) [Field k] (m : ℕ)
    (x : MvPolynomial (ULift.{u} (Fin m)) k) :
    (coordinate_sections_iso k m).hom.hom x = polynomial_to_global_sections k m x := rfl

private theorem affine_sections_iso_variable (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u} (Fin m)) :
    (coordinate_sections_iso k m).hom.hom (MvPolynomial.X i)
      = AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  have h_loc_16477 : ∀ x : Γ(coordinate_space k m, ⊤),
      ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom
        (((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv.appTop).hom x) = x := by
    intro x
    exact hom_inv_apply_1
      (Scheme.Γ.mapIso (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).op) x
  have h := AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of k) i
  have h2 : (coordinate_sections_iso k m).hom.hom (MvPolynomial.X i)
      = ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv).hom
          (MvPolynomial.X i)) := rfl
  rw [h2, ← h, h_loc_16477]

private theorem spec_map_constants_eq_structure (k : Type u) [Field k] (m : ℕ) :
    (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) =
      structure_morphism k m := by
  have h : (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv ≫
      structure_morphism k m =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) := by
    simp
  rw [← h, Iso.hom_inv_id_assoc]

private theorem app_top_base_scalar (k : Type u) [Field k] (m : ℕ) (a : k) :
    (coordinate_sections_iso k m).hom.hom (MvPolynomial.C a)
      = ((structure_morphism k m).appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom a) := by
  have h0 : (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k))).appTop ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop
      = (structure_morphism k m).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : coordinate_space k m ⟶ Spec (CommRingCat.of k) =>
      (φ.appTop).hom z) (spec_map_constants_eq_structure k m)
  have key : (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop
      = (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (structure_morphism k m).appTop := by
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc, h0]
  have e1 : (coordinate_sections_iso k m).hom.hom (MvPolynomial.C a)
      = ((CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
            (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom a := rfl
  rw [e1, key]
  rfl

private theorem hom_agree_base_sections (k : Type u) [Field k] (m : ℕ) {T : CommRingCat.{u}}
    (u v : Γ(coordinate_space k m, ⊤) ⟶ T)
    (hτ : ∀ t : Γ(Spec (CommRingCat.of k), ⊤),
      u.hom (((structure_morphism k m).appTop).hom t)
        = v.hom (((structure_morphism k m).appTop).hom t))
    (hc : ∀ j : Fin m,
      u.hom (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
        = v.hom (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) :
    u = v := by
  have key : ∀ w : MvPolynomial (ULift.{u} (Fin m)) k,
      u.hom ((coordinate_sections_iso k m).hom.hom w) = v.hom ((coordinate_sections_iso k m).hom.hom w) := by
    intro w
    refine MvPolynomial.induction_on
      (motive := fun z : MvPolynomial (ULift.{u} (Fin m)) k =>
        u.hom ((coordinate_sections_iso k m).hom.hom z) = v.hom ((coordinate_sections_iso k m).hom.hom z))
      w (fun a => ?_) (fun q r hq hr => ?_) (fun q i hq => ?_)
    · rw [app_top_base_scalar]
      exact hτ _
    · simp only [map_add]
      rw [hq, hr]
    · obtain ⟨j⟩ := i
      simp only [map_mul]
      rw [hq, affine_sections_iso_variable, hc j]
  refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
  have h := key ((coordinate_sections_iso k m).inv.hom z)
  rwa [hom_inv_apply_1] at h

private theorem hom_fix_base_sections (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    ((affine_chart_endomorphism_1 k m S s).appTop).hom (((structure_morphism k m).appTop).hom t)
      = ((structure_morphism k m).appTop).hom t := by
  have h : ((affine_chart_endomorphism_1 k m S s ≫ structure_morphism k m).appTop).hom t
      = ((structure_morphism k m).appTop).hom t :=
    congrArg (fun φ : coordinate_space k m ⟶ Spec (CommRingCat.of k) => (φ.appTop).hom t)
      (chart_endomorphism_over_base k m S s)
  rw [comp_app_top_apply] at h
  exact h

private theorem chart_pullback_app_top (B : PullbackChart π c S s) (z : Γ(coordinate_space k m, ⊤)) :
    (B.exists_chart_for_parameter_fiber.map.appTop).hom (((affine_chart_endomorphism_1 k m S s).appTop).hom z)
      = ((π.resLE U B.domain B.domain_le_preimage).appTop).hom ((c.map.appTop).hom z) := by
  have h : ((B.exists_chart_for_parameter_fiber.map ≫ affine_chart_endomorphism_1 k m S s).appTop).hom z
      = ((π.resLE U B.domain B.domain_le_preimage ≫ c.map).appTop).hom z :=
    congrArg (fun φ : B.domain.toScheme ⟶ coordinate_space k m => (φ.appTop).hom z) B.comm
  rw [comp_app_top_apply, comp_app_top_apply] at h
  exact h

private theorem map_structure_section {Y : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of k)}
    {W : Y.Opens} (d : EtaleCoordinateChart q W m) (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    W.topIso.hom.hom ((d.map.appTop).hom (((structure_morphism k m).appTop).hom t))
      = base_to_sections_map_1 k q W (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t) := by
  have ha : polynomial_to_global_sections k m
      (MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t))
      = ((structure_morphism k m).appTop).hom t := by
    rw [← coordinate_iso_hom_apply k m, app_top_base_scalar, ring_iso_inv_hom_apply]
  rw [← ha]
  exact EtaleCoordinateChart.blowup_chart_map_constant d _

private def chart_coefficient_map_1 (B : PullbackChart π c S s) :
    Γ(X, U) →+*
      (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.pullback_coordinate_polynomial)) :=
  (Ideal.Quotient.mk (Ideal.span (Set.range B.pullback_coordinate_polynomial))).comp MvPolynomial.C

private theorem chart_quotient_constant (B : PullbackChart π c S s) (y : Γ(X, U)) :
    chart_coefficient_map_1 B y = Ideal.Quotient.mk (Ideal.span (Set.range B.pullback_coordinate_polynomial)) (MvPolynomial.C y) := rfl

private theorem chart_eval_constant_1 (B : PullbackChart π c S s) (y : Γ(X, U)) :
    B.pullback_chart_quotient_hom (chart_coefficient_map_1 B y) = (π.appLE U B.domain B.domain_le_preimage).hom y := by
  rw [chart_quotient_constant, chart_quotient_map_mk_1, chart_eval_constant_2]

private def coordinate_quotient_ring (B : PullbackChart π c S s) :
    Γ(coordinate_space k m, ⊤) ⟶
      CommRingCat.of
        (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.pullback_coordinate_polynomial)) :=
  CommRingCat.ofHom
    ((MvPolynomial.eval₂Hom ((chart_coefficient_map_1 B).comp (base_to_sections_map_1 k p U))
        (fun i : ULift.{u} (Fin m) =>
          Ideal.Quotient.mk (Ideal.span (Set.range B.pullback_coordinate_polynomial)) (MvPolynomial.X i))).comp
      (coordinate_sections_iso k m).inv.hom)

private def chart_coordinate_quotient (B : PullbackChart π c S s) :
    Γ(U.toScheme, ⊤) ⟶
      CommRingCat.of
        (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.pullback_coordinate_polynomial)) :=
  CommRingCat.ofHom ((chart_coefficient_map_1 B).comp (U.topIso.hom.hom))

private theorem chart_map_apply (B : PullbackChart π c S s) (y : Γ(U.toScheme, ⊤)) :
    (chart_coordinate_quotient B).hom y
      = Ideal.Quotient.mk (Ideal.span (Set.range B.pullback_coordinate_polynomial))
        (MvPolynomial.C (U.topIso.hom.hom y)) := rfl

private theorem quotient_coordinate_eq (B : PullbackChart π c S s) (j : Fin m) :
    (coordinate_quotient_ring B).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.pullback_coordinate_polynomial))
        (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) := by
  have h : (coordinate_sections_iso k m).inv.hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = MvPolynomial.X (ULift.up j : ULift.{u} (Fin m)) := by
    rw [← affine_sections_iso_variable k m (ULift.up j : ULift.{u} (Fin m)), ring_iso_inv_hom_apply]
  have h2 : (coordinate_quotient_ring B).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = (MvPolynomial.eval₂Hom ((chart_coefficient_map_1 B).comp (base_to_sections_map_1 k p U))
          (fun i : ULift.{u} (Fin m) =>
            Ideal.Quotient.mk (Ideal.span (Set.range B.pullback_coordinate_polynomial)) (MvPolynomial.X i)))
        ((coordinate_sections_iso k m).inv.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) := rfl
  rw [h2, h, MvPolynomial.eval₂Hom_X']

private theorem chart_map_base_section (B : PullbackChart π c S s)
    (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    (coordinate_quotient_ring B).hom (((structure_morphism k m).appTop).hom t)
      = chart_coefficient_map_1 B (base_to_sections_map_1 k p U
          (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t)) := by
  have ha : (coordinate_sections_iso k m).hom.hom
      (MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t))
      = ((structure_morphism k m).appTop).hom t := by
    rw [app_top_base_scalar, ring_iso_inv_hom_apply]
  have h : (coordinate_sections_iso k m).inv.hom (((structure_morphism k m).appTop).hom t)
      = MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t) := by
    rw [← ha, ring_iso_inv_hom_apply]
  have h2 : (coordinate_quotient_ring B).hom (((structure_morphism k m).appTop).hom t)
      = (MvPolynomial.eval₂Hom ((chart_coefficient_map_1 B).comp (base_to_sections_map_1 k p U))
          (fun i : ULift.{u} (Fin m) =>
            Ideal.Quotient.mk (Ideal.span (Set.range B.pullback_coordinate_polynomial)) (MvPolynomial.X i)))
        ((coordinate_sections_iso k m).inv.hom (((structure_morphism k m).appTop).hom t)) := rfl
  rw [h2, h, MvPolynomial.eval₂Hom_C]
  rfl

private theorem chart_quotient_map_eq (B : PullbackChart π c S s) (j : Fin m) :
    (chart_coordinate_quotient B).hom
        ((c.map.appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.pullback_coordinate_polynomial))
        (MvPolynomial.C (c.exists_geometric_bound_of_generators j)) := by
  rw [chart_map_apply, ← EtaleCoordinateChart.chart_coordinate_eq_pullback c j]

private theorem coordinate_product_formula_2 (B : PullbackChart π c S s) (j : Fin m) :
    Ideal.Quotient.mk (Ideal.span (Set.range B.pullback_coordinate_polynomial))
        ((if j ∈ S ∧ j ≠ s then
            MvPolynomial.X (ULift.up j : ULift.{u} (Fin m)) *
              MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
          else MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) :
            MvPolynomial (ULift.{u} (Fin m)) Γ(X, U))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.pullback_coordinate_polynomial))
        (MvPolynomial.C (c.exists_geometric_bound_of_generators j)) := by
  have h : Ideal.Quotient.mk (Ideal.span (Set.range B.pullback_coordinate_polynomial)) (B.pullback_coordinate_polynomial j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  rw [coordinate_polynomial_mul, map_sub, sub_eq_zero] at h
  exact h

private theorem chart_app_top_commutes (B : PullbackChart π c S s) :
    (affine_chart_endomorphism_1 k m S s).appTop ≫ coordinate_quotient_ring B = c.map.appTop ≫ chart_coordinate_quotient B := by
  refine hom_agree_base_sections k m _ _ (fun t => ?_) (fun j => ?_)
  · rw [ring_comp_hom_apply, ring_comp_hom_apply, hom_fix_base_sections,
      chart_map_base_section, chart_map_apply, map_structure_section c t]
    rfl
  · rw [ring_comp_hom_apply, ring_comp_hom_apply, chart_quotient_map_eq]
    by_cases h_mem_2158 : j ∈ S
    · by_cases hjs : j = s
      · subst hjs
        rw [chart_pullback_pivot, quotient_coordinate_eq]
        have hrel := coordinate_product_formula_2 B j
        rw [if_neg (by simp)] at hrel
        exact hrel
      · rw [chart_endomorphism_coord k m S s j h_mem_2158 hjs, map_mul, quotient_coordinate_eq,
          quotient_coordinate_eq, ← map_mul]
        have hrel := coordinate_product_formula_2 B j
        rw [if_pos ⟨h_mem_2158, hjs⟩] at hrel
        exact hrel
    · rw [affine_coord_pullback k m S s j h_mem_2158, quotient_coordinate_eq]
      have hrel := coordinate_product_formula_2 B j
      rw [if_neg (by tauto)] at hrel
      exact hrel

private theorem chart_map_bijective (B : PullbackChart π c S s)
    (hU : IsAffineOpen U)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map) :
    Function.Bijective B.pullback_chart_quotient_hom := by
  have h_loc_14748 : IsAffine U.toScheme := hU
  have h_loc_25050 : IsAffine (CategoryTheory.Limits.pullback (affine_chart_endomorphism_1 k m S s) c.map) :=
    inferInstance
  have h_loc_15710 : IsAffine B.domain.toScheme := IsAffine.of_isIso hB.isoPullback.hom
  have HP : IsPushout (affine_chart_endomorphism_1 k m S s).appTop c.map.appTop B.exists_chart_for_parameter_fiber.map.appTop
      (π.resLE U B.domain B.domain_le_preimage).appTop :=
    AlgebraicGeometry.isPushout_appTop_of_isPullback hB
  obtain ⟨Δ, hinl, hinr⟩ :
      ∃ Δ : Γ(B.domain.toScheme, ⊤) ⟶
          CommRingCat.of
            (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.pullback_coordinate_polynomial)),
        B.exists_chart_for_parameter_fiber.map.appTop ≫ Δ = coordinate_quotient_ring B ∧
          (π.resLE U B.domain B.domain_le_preimage).appTop ≫ Δ = chart_coordinate_quotient B :=
    ⟨HP.desc (coordinate_quotient_ring B) (chart_coordinate_quotient B) (chart_app_top_commutes B),
      HP.inl_desc _ _ _, HP.inr_desc _ _ _⟩
  have h_loc_24856 : ∀ z, Δ.hom ((B.exists_chart_for_parameter_fiber.map.appTop).hom z) = (coordinate_quotient_ring B).hom z := by
    intro z
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ z) hinl
    rw [ring_comp_hom_apply] at h
    exact h
  have h_loc_19306 : ∀ y, Δ.hom (((π.resLE U B.domain B.domain_le_preimage).appTop).hom y)
      = (chart_coordinate_quotient B).hom y := by
    intro y
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ y) hinr
    rw [ring_comp_hom_apply] at h
    exact h
  have h_le_4699 : Δ ≫ CommRingCat.ofHom B.pullback_chart_quotient_hom = B.domain.topIso.hom := by
    refine HP.hom_ext ?_ ?_
    · rw [← Category.assoc, hinl]
      refine hom_agree_base_sections k m _ _ (fun t => ?_) (fun j => ?_)
      · rw [ring_comp_hom_apply, ring_comp_hom_apply, chart_map_base_section,
          ← map_structure_section c t, CommRingCat.hom_ofHom, chart_eval_constant_1,
          app_le_top_iso_1 π U B.domain B.domain_le_preimage,
          ← chart_pullback_app_top B (((structure_morphism k m).appTop).hom t),
          hom_fix_base_sections]
      · rw [ring_comp_hom_apply, ring_comp_hom_apply, quotient_coordinate_eq,
          CommRingCat.hom_ofHom, chart_quotient_map_mk_1, chart_eval_variable_1, EtaleCoordinateChart.chart_coordinate_eq_pullback B.exists_chart_for_parameter_fiber j]
    · rw [← Category.assoc, hinr]
      refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
      rw [ring_comp_hom_apply, ring_comp_hom_apply, CommRingCat.hom_ofHom,
        chart_map_apply, chart_quotient_map_mk_1, chart_eval_constant_2,
        app_le_top_iso_1 π U B.domain B.domain_le_preimage]
  have h_loc_5858 : ∀ z, B.pullback_chart_quotient_hom (Δ.hom z) = B.domain.topIso.hom.hom z := by
    intro z
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ z) h_le_4699
    rw [ring_comp_hom_apply] at h
    exact h
  have h_loc_16034 : (Δ.hom).comp ((B.domain.topIso.inv.hom).comp B.pullback_chart_quotient_hom)
      = RingHom.id _ := by
    refine Ideal.Quotient.ringHom_ext ?_
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [chart_quotient_map_mk_1, chart_eval_constant_2, top_iso_inv_app_le_apply, h_loc_19306, chart_map_apply,
        hom_inv_apply_1]
    · obtain ⟨j⟩ := i
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [chart_quotient_map_mk_1, chart_eval_variable_1, EtaleCoordinateChart.chart_coordinate_eq_pullback B.exists_chart_for_parameter_fiber j, ring_iso_inv_hom_apply,
        h_loc_24856, quotient_coordinate_eq]
  have h_loc_14035 : ∀ q, Δ.hom (B.domain.topIso.inv.hom (B.pullback_chart_quotient_hom q)) = q := by
    intro q
    have h := RingHom.congr_fun h_loc_16034 q
    simpa only [RingHom.comp_apply, RingHom.id_apply] using h
  refine ⟨fun x y hxy => ?_, fun y => ⟨Δ.hom (B.domain.topIso.inv.hom y), ?_⟩⟩
  · rw [← h_loc_14035 x, ← h_loc_14035 y, hxy]
  · rw [h_loc_5858, hom_inv_apply_1]

theorem chart_eval_surjective (B : PullbackChart π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map) :
    Function.Surjective B.chart_evaluation_map := by
  intro y
  obtain ⟨q, hq⟩ := (chart_map_bijective B hU hB).2 y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨a, hq⟩

theorem ker_chart_map_eq_span (B : PullbackChart π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map) :
    RingHom.ker B.chart_evaluation_map = Ideal.span (Set.range B.pullback_coordinate_polynomial) := by
  refine le_antisymm ?_ ?_
  · intro a ha
    have h0 : B.pullback_chart_quotient_hom (Ideal.Quotient.mk (Ideal.span (Set.range B.pullback_coordinate_polynomial)) a) = 0 := by
      rw [chart_quotient_map_mk_1]
      exact RingHom.mem_ker.mp ha
    have h1 : Ideal.Quotient.mk (Ideal.span (Set.range B.pullback_coordinate_polynomial)) a = 0 :=
      (chart_map_bijective B hU hB).1 (by rw [h0, map_zero])
    exact (Ideal.Quotient.eq_zero_iff_mem).mp h1
  · intro a ha
    exact RingHom.mem_ker.mpr (B.eval_eq_zero_of_mem_coordinate_span a ha)

theorem chart_map_bijective_1 (B : PullbackChart π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map) :
    Function.Bijective B.pullback_chart_quotient_hom :=
  chart_map_bijective B hU hB

end PullbackChart

end SchemeGeometry_7

end
