import Mathlib
import R.ExistsCommonNumberField_M94334
import R.IdealSheafPullbackEqComap_M66304
import R.PullbackChart_M53536
import R.CompAppTopApply_M28711
import R.CoordinateHyperplaneIdeal_M00076
import R.BlowupChartCoordinateApply_M68617
import R.ExistsGeometricBoundOfGenerators_M86160
import R.EtaleCoordinateChart_M97060
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : EtaleCoordinateChart p U m} {S : Finset (Fin m)} {s : Fin m}

theorem coordinate_mem_center_ideal (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (i : Fin m) (hi : i ∈ S) :
    c.exists_geometric_bound_of_generators i ∈ Z.ideal ⟨U, hU⟩ := by
  rw [EtaleCoordinateChart.ideal_eq_span_coordinates c hU Z S int_109]
  exact Ideal.subset_span (Set.mem_image_of_mem c.exists_geometric_bound_of_generators (Finset.mem_coe.mpr hi))

theorem quotient_generator_eq_zero (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (i : Fin m) (hi : i ∈ S) :
    (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.exists_geometric_bound_of_generators i) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact coordinate_mem_center_ideal hU Z int_109 i hi

theorem blowup_chart_domain_affine (hU : IsAffineOpen U) (B : PullbackChart π c S s)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map) :
    IsAffineOpen B.domain := by
  have h_loc_14748 : IsAffine U.toScheme := hU
  have hA : IsAffine (coordinate_space k m) := inferInstance
  have hP : IsAffine (Limits.pullback (affine_chart_endomorphism_1 k m S s) c.map) := inferInstance
  exact IsAffine.of_isIso hB.isoPullback.hom

private theorem chart_localization_comp (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) :
    ∀ a ∈ Z.ideal ⟨U, hU⟩,
      ((Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s})).comp
          (π.appLE U B.domain B.domain_le_preimage).hom) a = 0 := by
  have key : Ideal.span (c.exists_geometric_bound_of_generators '' (S : Set (Fin m))) ≤
      Ideal.comap (π.appLE U B.domain B.domain_le_preimage).hom
        (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}) := by
    rw [Ideal.span_le]
    rintro x ⟨i, hi, rfl⟩
    have hmem : (π.appLE U B.domain B.domain_le_preimage).hom (c.exists_geometric_bound_of_generators i) ∈
        Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s} := by
      by_cases his : i = s
      · subst his
        rw [PullbackChart.chart_iso_preserves_generators B]
        exact Ideal.mem_span_singleton_self _
      · rw [PullbackChart.blowup_coordinate_mul_pivot B i (Finset.mem_coe.mp hi) his]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    exact hmem
  intro a ha
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  rw [EtaleCoordinateChart.ideal_eq_span_coordinates c hU Z S int_109] at ha
  exact Ideal.mem_comap.mp (key ha)

def parameter_fiber_coordinate_map (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (_hs : s ∈ S) :
    (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+* (Γ(X₁, B.domain) ⧸ Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}) :=
  Ideal.Quotient.lift (Z.ideal ⟨U, hU⟩)
    ((Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s})).comp
      (π.appLE U B.domain B.domain_le_preimage).hom)
    (chart_localization_comp hU Z int_109 B)

theorem quotient_map_mk_1 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S)
    (a : Γ(X, U)) :
    parameter_fiber_coordinate_map hU Z int_109 B hs ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) =
      (Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}))
        ((π.appLE U B.domain B.domain_le_preimage).hom a) :=
  rfl

def chart_quotient_map (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S) :
    MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+*
      (Γ(X₁, B.domain) ⧸ Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}) :=
  MvPolynomial.eval₂Hom (parameter_fiber_coordinate_map hU Z int_109 B hs)
    (fun t => (Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s})) (B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators t.1))

theorem polynomial_quotient_map_const (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S)
    (r : Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :
    chart_quotient_map hU Z int_109 B hs (MvPolynomial.C r) = parameter_fiber_coordinate_map hU Z int_109 B hs r :=
  MvPolynomial.eval₂Hom_C _ _ r

theorem fiber_map_variable (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S)
    (t : ↥(S.erase s)) :
    chart_quotient_map hU Z int_109 B hs (MvPolynomial.X t) =
      (Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s})) (B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators t.1) :=
  MvPolynomial.eval₂Hom_X' _ _ t

private def exceptional_chart_polynomial (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : EtaleCoordinateChart p U m) (rel_101 : Finset (Fin m)) (is_semisimple_ad_of_commuting : Fin m) (j : Fin m) :
    MvPolynomial ↥(rel_101.erase is_semisimple_ad_of_commuting) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  if h : j ∈ rel_101.erase is_semisimple_ad_of_commuting then MvPolynomial.X ⟨j, h⟩
  else MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (cc.exists_geometric_bound_of_generators j))

private theorem coordinate_map_variable_1 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : EtaleCoordinateChart p U m) (rel_101 : Finset (Fin m)) (is_semisimple_ad_of_commuting : Fin m) (j : Fin m)
    (h : j ∈ rel_101.erase is_semisimple_ad_of_commuting) :
    exceptional_chart_polynomial hU Z cc rel_101 is_semisimple_ad_of_commuting j = MvPolynomial.X ⟨j, h⟩ :=
  dif_pos h

private theorem chart_relation_eq_const (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : EtaleCoordinateChart p U m) (rel_101 : Finset (Fin m)) (is_semisimple_ad_of_commuting : Fin m) (j : Fin m)
    (h : j ∉ rel_101.erase is_semisimple_ad_of_commuting) :
    exceptional_chart_polynomial hU Z cc rel_101 is_semisimple_ad_of_commuting j =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (cc.exists_geometric_bound_of_generators j)) :=
  dif_neg h

private def chart_polynomial_hom (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : EtaleCoordinateChart p U m) (rel_101 : Finset (Fin m)) (is_semisimple_ad_of_commuting : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) →+*
      MvPolynomial ↥(rel_101.erase is_semisimple_ad_of_commuting) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.C : (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+*
        MvPolynomial ↥(rel_101.erase is_semisimple_ad_of_commuting) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)).comp
      (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)))
    (fun i => exceptional_chart_polynomial hU Z cc rel_101 is_semisimple_ad_of_commuting i.down)

private theorem map_const_eq_quotient_const (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : EtaleCoordinateChart p U m) (rel_101 : Finset (Fin m)) (is_semisimple_ad_of_commuting : Fin m) (a : Γ(X, U)) :
    chart_polynomial_hom hU Z cc rel_101 is_semisimple_ad_of_commuting (MvPolynomial.C a) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
  MvPolynomial.eval₂Hom_C _ _ a

private theorem exceptional_chart_variable (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : EtaleCoordinateChart p U m) (rel_101 : Finset (Fin m)) (is_semisimple_ad_of_commuting : Fin m) (j : Fin m) :
    chart_polynomial_hom hU Z cc rel_101 is_semisimple_ad_of_commuting (MvPolynomial.X (ULift.up j)) = exceptional_chart_polynomial hU Z cc rel_101 is_semisimple_ad_of_commuting j :=
  MvPolynomial.eval₂Hom_X' _ _ (ULift.up j)

private theorem localization_eval_coordinate_relation (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S)
    (i : Fin m) :
    chart_polynomial_hom hU Z c S s (B.pullback_coordinate_polynomial i) = 0 := by
  have hpr : B.pullback_coordinate_polynomial i =
      (if i ∈ S ∧ i ≠ s then
          MvPolynomial.X (ULift.up i) * MvPolynomial.X (ULift.up s)
        else MvPolynomial.X (ULift.up i)) - MvPolynomial.C (c.exists_geometric_bound_of_generators i) := rfl
  have h_loc_746 : s ∉ S.erase s := fun hc => (Finset.mem_erase.mp hc).1 rfl
  rw [hpr]
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h, map_sub, map_mul, exceptional_chart_variable, exceptional_chart_variable, map_const_eq_quotient_const,
      chart_relation_eq_const hU Z c S s s h_loc_746,
      quotient_generator_eq_zero hU Z int_109 s hs, quotient_generator_eq_zero hU Z int_109 i h.1, map_zero,
      mul_zero, sub_zero]
  · have hnot : i ∉ S.erase s := fun hc =>
      h ⟨(Finset.mem_erase.mp hc).2, (Finset.mem_erase.mp hc).1⟩
    rw [if_neg h, map_sub, exceptional_chart_variable, map_const_eq_quotient_const,
      chart_relation_eq_const hU Z c S s i hnot, sub_self]

private theorem chart_eval_coordinate_span (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S) :
    ∀ a ∈ Ideal.span (Set.range B.pullback_coordinate_polynomial), chart_polynomial_hom hU Z c S s a = 0 := by
  have hsub : Ideal.span (Set.range B.pullback_coordinate_polynomial) ≤ RingHom.ker (chart_polynomial_hom hU Z c S s) := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    exact localization_eval_coordinate_relation hU Z int_109 B hs i
  intro a ha
  exact RingHom.mem_ker.mp (hsub ha)

private def blowup_chart_section (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map) :
    Γ(X₁, B.domain) →+* MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  (Ideal.Quotient.lift (Ideal.span (Set.range B.pullback_coordinate_polynomial)) (chart_polynomial_hom hU Z c S s)
      (chart_eval_coordinate_span hU Z int_109 B hs)).comp
    (RingEquiv.ofBijective B.pullback_chart_quotient_hom (B.chart_map_bijective_1 hU hB)).symm.toRingHom

private theorem chart_pullback_polynomial (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map)
    (f : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U)) :
    blowup_chart_section hU Z int_109 B hs hB (B.chart_evaluation_map f) = chart_polynomial_hom hU Z c S s f := by
  have h1 : (RingEquiv.ofBijective B.pullback_chart_quotient_hom (B.chart_map_bijective_1 hU hB)).symm
      (B.chart_evaluation_map f) = (Ideal.Quotient.mk (Ideal.span (Set.range B.pullback_coordinate_polynomial))) f := by
    apply (RingEquiv.ofBijective B.pullback_chart_quotient_hom (B.chart_map_bijective_1 hU hB)).injective
    rw [RingEquiv.apply_symm_apply]
    exact (PullbackChart.chart_quotient_map_mk_1 B f).symm
  have h2 : blowup_chart_section hU Z int_109 B hs hB (B.chart_evaluation_map f)
      = (Ideal.Quotient.lift (Ideal.span (Set.range B.pullback_coordinate_polynomial)) (chart_polynomial_hom hU Z c S s)
          (chart_eval_coordinate_span hU Z int_109 B hs))
          ((RingEquiv.ofBijective B.pullback_chart_quotient_hom (B.chart_map_bijective_1 hU hB)).symm
            (B.chart_evaluation_map f)) := rfl
  simp only [h2, h1, Ideal.Quotient.lift_mk]

private theorem chart_pullback_variable (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map)
    (i : Fin m) :
    blowup_chart_section hU Z int_109 B hs hB (B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i) = exceptional_chart_polynomial hU Z c S s i := by
  rw [← PullbackChart.chart_eval_variable_1 B i, chart_pullback_polynomial, exceptional_chart_variable]

private theorem chart_quotient_map_spec (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map) :
    blowup_chart_section hU Z int_109 B hs hB (B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s) = 0 := by
  rw [chart_pullback_variable hU Z int_109 B hs hB s,
    chart_relation_eq_const hU Z c S s s (fun hc => (Finset.mem_erase.mp hc).1 rfl),
    quotient_generator_eq_zero hU Z int_109 s hs, map_zero]

private def chart_sections_equiv (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map) :
    (Γ(X₁, B.domain) ⧸ Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}) →+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  Ideal.Quotient.lift (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}) (blowup_chart_section hU Z int_109 B hs hB)
    (by
      intro a ha
      obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, chart_quotient_map_spec hU Z int_109 B hs hB, mul_zero])

private theorem chart_domain_section_map (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map)
    (a : Γ(X₁, B.domain)) :
    chart_sections_equiv hU Z int_109 B hs hB ((Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s})) a)
      = blowup_chart_section hU Z int_109 B hs hB a :=
  rfl

theorem chart_quotient_map_bijective (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map) :
    Function.Bijective (chart_quotient_map hU Z int_109 B hs) := by
  have hcomp : (chart_quotient_map hU Z int_109 B hs).comp (chart_polynomial_hom hU Z c S s)
      = (Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s})).comp B.chart_evaluation_map := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro a
      simp only [RingHom.comp_apply]
      rw [map_const_eq_quotient_const, PullbackChart.chart_eval_constant_2 B a, polynomial_quotient_map_const, quotient_map_mk_1]
    · rintro ⟨i⟩
      simp only [RingHom.comp_apply]
      rw [exceptional_chart_variable, PullbackChart.chart_eval_variable_1 B i]
      by_cases h : i ∈ S.erase s
      · rw [coordinate_map_variable_1 hU Z c S s i h, fiber_map_variable]
      · have h_loc_5482 : (π.appLE U B.domain B.domain_le_preimage).hom (c.exists_geometric_bound_of_generators i) = B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i := by
          by_cases his : i = s
          · subst his
            exact PullbackChart.chart_iso_preserves_generators B
          · exact PullbackChart.blowup_coordinate_pullback B i
              (fun hi => h (Finset.mem_erase.mpr ⟨his, hi⟩))
        rw [chart_relation_eq_const hU Z c S s i h, polynomial_quotient_map_const, quotient_map_mk_1, h_loc_5482]
  constructor
  · have hleft : (chart_sections_equiv hU Z int_109 B hs hB).comp (chart_quotient_map hU Z int_109 B hs)
        = RingHom.id (MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)) := by
      refine MvPolynomial.ringHom_ext ?_ ?_
      · intro r
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [polynomial_quotient_map_const, quotient_map_mk_1, chart_domain_section_map, ← PullbackChart.chart_eval_constant_2 B a,
          chart_pullback_polynomial, map_const_eq_quotient_const]
      · intro t
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [fiber_map_variable, chart_domain_section_map, chart_pullback_variable]
        exact coordinate_map_variable_1 hU Z c S s t.1 t.2
    intro x y hxy
    have hx : chart_sections_equiv hU Z int_109 B hs hB ((chart_quotient_map hU Z int_109 B hs) x) = x :=
      DFunLike.congr_fun hleft x
    have hy : chart_sections_equiv hU Z int_109 B hs hB ((chart_quotient_map hU Z int_109 B hs) y) = y :=
      DFunLike.congr_fun hleft y
    rw [← hx, ← hy, hxy]
  · intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, rfl⟩ := B.chart_eval_surjective hU hB b
    exact ⟨chart_polynomial_hom hU Z c S s f, DFunLike.congr_fun hcomp f⟩

def chart_section_map (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map) :
    (Γ(X₁, B.domain) ⧸ Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}) ≃+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  (RingEquiv.ofBijective (chart_quotient_map hU Z int_109 B hs) (chart_quotient_map_bijective hU Z int_109 B hs hB)).symm

theorem chart_polynomial_compatibility (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map)
    (f : MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)) :
    (chart_section_map hU Z int_109 B hs hB).symm f = chart_quotient_map hU Z int_109 B hs f :=
  rfl

theorem chart_base_section_map (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map)
    (a : Γ(X, U)) :
    chart_section_map hU Z int_109 B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}))
          ((π.appLE U B.domain B.domain_le_preimage).hom a)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) := by
  apply (chart_section_map hU Z int_109 B hs hB).symm.injective
  rw [RingEquiv.symm_apply_apply, chart_polynomial_compatibility, polynomial_quotient_map_const, quotient_map_mk_1]

theorem chart_map_selected_coordinate (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map)
    (i : Fin m) (hi : i ∈ S) (his : i ≠ s) :
    chart_section_map hU Z int_109 B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s})) (B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i)) =
      MvPolynomial.X ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩ := by
  apply (chart_section_map hU Z int_109 B hs hB).symm.injective
  rw [RingEquiv.symm_apply_apply, chart_polynomial_compatibility]
  exact (fiber_map_variable hU Z int_109 B hs ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩).symm

theorem chart_inverse_comp (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map) :
    chart_section_map hU Z int_109 B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s})) (B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s)) = 0 := by
  have h : (Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s})) (B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  rw [h, map_zero]

theorem chart_inverse_selected_coordinate (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (B : PullbackChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map)
    (i : Fin m) (hi : i ∉ S) :
    chart_section_map hU Z int_109 B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s})) (B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.exists_geometric_bound_of_generators i)) := by
  have h : B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i = (π.appLE U B.domain B.domain_le_preimage).hom (c.exists_geometric_bound_of_generators i) :=
    (PullbackChart.blowup_coordinate_pullback B i hi).symm
  rw [h]
  exact chart_base_section_map hU Z int_109 B hs hB (c.exists_geometric_bound_of_generators i)

theorem chart_domain_eq (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : ideal_morphism_condition π Z) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (hs : s ∈ S) :
    IsAffineOpen (blowup_chart_data π c S hπ int_109 s hs).domain :=
  blowup_chart_domain_affine hU (blowup_chart_data π c S hπ int_109 s hs)
    (ideal_morphism_restrict_1 π c S hπ int_109 s hs)

def blowup_chart_coordinate (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : ideal_morphism_condition π Z) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (hs : s ∈ S) :
    (Γ(X₁, (blowup_chart_data π c S hπ int_109 s hs).domain) ⧸
        Ideal.span {(blowup_chart_data π c S hπ int_109 s hs).exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}) ≃+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  chart_section_map hU Z int_109 (blowup_chart_data π c S hπ int_109 s hs) hs
    (ideal_morphism_restrict_1 π c S hπ int_109 s hs)

theorem chart_quotient_mk_constant (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : ideal_morphism_condition π Z) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (hs : s ∈ S)
    (a : Γ(X, U)) :
    blowup_chart_coordinate hU hπ int_109 hs
        ((Ideal.Quotient.mk
            (Ideal.span {(blowup_chart_data π c S hπ int_109 s hs).exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}))
          ((π.appLE U (blowup_chart_data π c S hπ int_109 s hs).domain
            (blowup_chart_data π c S hπ int_109 s hs).domain_le_preimage).hom a)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
  chart_base_section_map hU Z int_109 (blowup_chart_data π c S hπ int_109 s hs) hs
    (ideal_morphism_restrict_1 π c S hπ int_109 s hs) a

theorem chart_quotient_mk_variable (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : ideal_morphism_condition π Z) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (hs : s ∈ S)
    (i : Fin m) (hi : i ∈ S) (his : i ≠ s) :
    blowup_chart_coordinate hU hπ int_109 hs
        ((Ideal.Quotient.mk
            (Ideal.span {(blowup_chart_data π c S hπ int_109 s hs).exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}))
          ((blowup_chart_data π c S hπ int_109 s hs).exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i)) =
      MvPolynomial.X ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩ :=
  chart_map_selected_coordinate hU Z int_109 (blowup_chart_data π c S hπ int_109 s hs) hs
    (ideal_morphism_restrict_1 π c S hπ int_109 s hs) i hi his

theorem stratum_chart_coordinate (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : ideal_morphism_condition π Z) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (hs : s ∈ S) :
    blowup_chart_coordinate hU hπ int_109 hs
        ((Ideal.Quotient.mk
            (Ideal.span {(blowup_chart_data π c S hπ int_109 s hs).exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}))
          ((blowup_chart_data π c S hπ int_109 s hs).exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s)) = 0 :=
  chart_inverse_comp hU Z int_109 (blowup_chart_data π c S hπ int_109 s hs) hs
    (ideal_morphism_restrict_1 π c S hπ int_109 s hs)

theorem stratum_chart_quotient_apply (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : ideal_morphism_condition π Z) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (hs : s ∈ S)
    (i : Fin m) (hi : i ∉ S) :
    blowup_chart_coordinate hU hπ int_109 hs
        ((Ideal.Quotient.mk
            (Ideal.span {(blowup_chart_data π c S hπ int_109 s hs).exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}))
          ((blowup_chart_data π c S hπ int_109 s hs).exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.exists_geometric_bound_of_generators i)) :=
  chart_inverse_selected_coordinate hU Z int_109 (blowup_chart_data π c S hπ int_109 s hs) hs
    (ideal_morphism_restrict_1 π c S hπ int_109 s hs) i hi

theorem exceptional_ideal_on_chart (hU : IsAffineOpen U)
    {Z : X.IdealSheafData} (hπ : ideal_morphism_condition π Z)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (hs : s ∈ S) :
    (pullback_ideal_sheaf π Z).ideal
        ⟨(blowup_chart_data π c S hπ int_109 s hs).domain,
          chart_domain_eq hU hπ int_109 hs⟩ =
      Ideal.span {(blowup_chart_data π c S hπ int_109 s hs).exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s} := by
  rw [EtaleCoordinateChart.ideal_eq_span_coordinates (blowup_chart_data π c S hπ int_109 s hs).exists_chart_for_parameter_fiber
      (chart_domain_eq hU hπ int_109 hs) (pullback_ideal_sheaf π Z) {s}
      (PullbackChart.restrict_pullback_eq_stratum_ideal (blowup_chart_data π c S hπ int_109 s hs) Z hs int_109),
    Finset.coe_singleton, Set.image_singleton]

end SchemeGeometry_7

end
