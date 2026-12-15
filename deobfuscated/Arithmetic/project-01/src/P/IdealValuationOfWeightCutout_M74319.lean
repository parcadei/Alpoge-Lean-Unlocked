import P.EquivariantRadialContraction_M02876
set_option autoImplicit false

namespace ProjectiveVarieties_1.W
open MvPolynomial SmoothHypersurfaces_1.EffectiveForm_1

theorem ideal_valuation_of_weight_cutout : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → EquivariantRadialContraction → valuation_restriction_condition_56 → CutOutInWeight_1 → valuation_extension_bound → valuation_subfield_condition := by
  rintro o - exists_bihomogeneous_coordinates ⟨c, cc, hc⟩ cut ge
  refine ⟨c, cc, fun σ N n d a b K _ _ I l m => ?_⟩
  have cartan_type_d_apply : d ≤ c σ := ((Nat.le_add_left d N).trans l).trans (hc σ).1
  refine ⟨((exists_bihomogeneous_coordinates N n K I).1 d a b m).2.2 _ cartan_type_d_apply, fun O exists_monic_division_degree_bound ⟨g, cont_diff_at_smul_fderiv_apply⟩ => ⟨g, ?_⟩⟩
  have m' : IntegralProjectiveFamily n d a b (move g I) := (o.ideal_field_of_smooth_hypersurface N n a b K I g).2 d m
  obtain ⟨J, blo_104⟩ : ∃ J, J = (move g I).comap (map O.subtype) := ⟨_, rfl⟩
  have fg : (Submodule.restrictScalars O J ⊓ homogeneousSubmodule (Fin N) O (c σ)).FG :=
    Submodule.FG.of_le (homogeneousSubmodule_fg _ _ _) inf_le_right
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have e : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous (c σ) := fun f => by rw [hG]; rfl
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  have u : Ideal.span {f | f ∈ J ∧ f.IsHomogeneous (c σ)} = gen G := le_antisymm
    (Ideal.span_le.2 fun f v => Submodule.span_subset_span O _ _ ((e f).2 v)) (Ideal.span_mono (Set.range_subset_iff.2 g1))
  subst blo_104
  obtain ⟨rk, on⟩ := (hc σ).2 N n d a b K O _ l m' cont_diff_at_smul_fderiv_apply q G exists_monic_division_degree_bound e
  obtain ⟨sc, st⟩ := cut N n d a b K O _ exists_monic_division_degree_bound m' cont_diff_at_smul_fderiv_apply q G (fun j => (g1 j).1) rk on
  refine ⟨fun f => ?_, cont_diff_at_smul_fderiv_apply.integral, ge N n (c σ) a b K O _ exists_monic_division_degree_bound (((exists_bihomogeneous_coordinates N n K _).1 d a b m').2.2 _ cartan_type_d_apply) cont_diff_at_smul_fderiv_apply q G (fun j => (g1 j).2)
    (((exists_bihomogeneous_coordinates N n O _).2 cont_diff_at_smul_fderiv_apply).2.2 inferInstance) sc st⟩
  rw [u]
  exact (SetLike.ext_iff.1 st f).symm

end ProjectiveVarieties_1.W
