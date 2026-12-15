import P.ChartIdealMorphismOfSpan_M30476
import P.AmbientFibreLeLiftedFibre_M97044

noncomputable section

open CategoryTheory AlgebraicGeometry w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.IdealLocus

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}} {Y : ProjectiveImageCriterion k K}

def parameter_chart_morphism (ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X) (G : CompatiblePairingCone Y)
    (j : Fin (G.lifted_constraint_subspace.M + 1)) : Spec (CommRingCat.of (G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (G.ambient_fibre_le_lifted_fibre j)).toRingHom) ≫ ι (G.ambient_index j)

theorem pairing_coefficient_ne_zero (G : CompatiblePairingCone Y) (i : Fin (Y.M + 1)) (l : Fin (G.R + 1)) : G.a i l ≠ 0 := fun h =>
  G.modular_entry_ne_zero i l (by rw [h]; rfl)

theorem ideal_sheaf_comap_chart {J : X.IdealSheafData}
    (ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X) (G : CompatiblePairingCone Y)
    (hG : ∀ b, chart_vanishing_ideal_1 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.lifted_constraint_subspace.M + 1)) : SchemeGeometry_7.ideal_sheaf_condition_3 (J.comap (parameter_chart_morphism ι G j)) := by
  refine chart_generator_localization J (ι (G.ambient_index j)) (G.a (G.ambient_index j)) (hG _) _
    (G.lifted_constraint_index j) ?_ ?_
  · intro h
    apply G.modular_entry_ne_zero (G.ambient_index j) (G.lifted_constraint_index j)
    have := congrArg Subtype.val h
    simpa using this
  · intro m
    refine ⟨⟨G.g m / G.g (G.lifted_constraint_index j), G.mapped_coordinate_mem_chart j m⟩, Subtype.ext ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion,
      MulMemClass.coe_mul]
    rw [mul_comm]
    exact (G.coordinate_mul_eval_eq_eval _ _ _).symm

def blowup_chart_coordinate_1 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemeGeometry_7.ideal_morphism_condition π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X) (G : CompatiblePairingCone Y)
    (hG : ∀ b, chart_vanishing_ideal_1 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.lifted_constraint_subspace.M + 1)) : Spec (CommRingCat.of (G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j)) ⟶ X' :=
  (hπ.2 _ (parameter_chart_morphism ι G j) (ideal_sheaf_comap_chart ι G hG j)).exists.choose

theorem vanishing_ideal_coordinate_relation {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemeGeometry_7.ideal_morphism_condition π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X) (G : CompatiblePairingCone Y)
    (hG : ∀ b, chart_vanishing_ideal_1 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.lifted_constraint_subspace.M + 1)) : blowup_chart_coordinate_1 hπ ι G hG j ≫ π = parameter_chart_morphism ι G j :=
  (hπ.2 _ (parameter_chart_morphism ι G j) (ideal_sheaf_comap_chart ι G hG j)).exists.choose_spec

theorem ideal_morphism_chart_criterion {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : SchemeGeometry_7.ideal_morphism_condition π J) (ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (G : CompatiblePairingCone Y)
    (hG : ∀ b, chart_vanishing_ideal_1 J (ι b) = Ideal.span (Set.range (G.a b))) (j : Fin (G.lifted_constraint_subspace.M + 1)) :
    IsOpenImmersion (blowup_chart_coordinate_1 hπ ι G hG j) := by
  have := hopen (G.ambient_index j)
  exact chart_generators_under_ideal_morphism hπ (G.ambient_fibre_le_lifted_fibre j) (hG _) (fun m => G.g m / G.g (G.lifted_constraint_index j))
    (G.mapped_coordinate_mem_chart j) (G.lifted_constraint_index j) (fun m => G.coordinate_mul_eval_eq_eval _ _ _) (G.adjoin_chart_ratios j)
    (pairing_coefficient_ne_zero G _ _) (vanishing_ideal_coordinate_relation hπ ι G hG j)

theorem compatible_cone_gluing {J : X.IdealSheafData}
    (ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.exists_chart_for_parameter_fiber b).val.toRingHom) ≫ ι b = η)
    (G : CompatiblePairingCone Y) (hG : ∀ b, chart_vanishing_ideal_1 J (ι b) = Ideal.span (Set.range (G.a b))) :
    SchemeGeometry_7.ideal_sheaf_condition_3 (J.comap η) := by
  rw [← hη 0]
  refine chart_generator_localization J (ι 0) (G.a 0) (hG 0) _ 0 (G.modular_entry_ne_zero 0 0) ?_
  intro m
  exact (isUnit_iff_ne_zero.mpr (G.modular_entry_ne_zero 0 0)).dvd

theorem ideal_morphism_chart_compatibility {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemeGeometry_7.ideal_morphism_condition π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.exists_chart_for_parameter_fiber b).val.toRingHom) ≫ ι b = η)
    (G : CompatiblePairingCone Y) (hG : ∀ b, chart_vanishing_ideal_1 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.lifted_constraint_subspace.M + 1)) :
    Spec.map (CommRingCat.ofHom (G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j).val.toRingHom) ≫ blowup_chart_coordinate_1 hπ ι G hG j =
      Spec.map (CommRingCat.ofHom (G.lifted_constraint_subspace.exists_chart_for_parameter_fiber 0).val.toRingHom) ≫
        blowup_chart_coordinate_1 hπ ι G hG 0 := by
  have key : ∀ j, (Spec.map (CommRingCat.ofHom (G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j).val.toRingHom) ≫
      blowup_chart_coordinate_1 hπ ι G hG j) ≫ π = η := by
    intro j
    rw [Category.assoc, vanishing_ideal_coordinate_relation, parameter_chart_morphism, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    exact hη (G.ambient_index j)
  exact extension_hom_ext hπ (compatible_cone_gluing ι η hη G hG) (key j) (key 0)

theorem chart_factorization_of_span {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemeGeometry_7.ideal_morphism_condition π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X) (G : CompatiblePairingCone Y)
    (hG : ∀ b, chart_vanishing_ideal_1 J (ι b) = Ideal.span (Set.range (G.a b)))
    {f : X ⟶ Spec (CommRingCat.of k)}
    (hf : ∀ b, ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.exists_chart_for_parameter_fiber b))))
    (j : Fin (G.lifted_constraint_subspace.M + 1)) :
    blowup_chart_coordinate_1 hπ ι G hG j ≫ π ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k (G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j))) := by
  rw [← Category.assoc, vanishing_ideal_coordinate_relation, parameter_chart_morphism, Category.assoc, hf, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  rfl

theorem open_chart_ideal_criterion {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemeGeometry_7.ideal_morphism_condition π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X) (hopen : ∀ b, IsOpenImmersion (ι b))
    (G : CompatiblePairingCone Y) (hG : ∀ b, chart_vanishing_ideal_1 J (ι b) = Ideal.span (Set.range (G.a b)))
    (hcov : ∀ x : X, ∃ b q, (ι b).base q = x) (x' : X') :
    ∃ j q, (blowup_chart_coordinate_1 hπ ι G hG j).base q = x' := by
  have : ∀ b, IsOpenImmersion (ι b) := hopen
  obtain ⟨i, q, hq⟩ := hcov (π.base x')
  have hx : x' ∈ π ⁻¹ᵁ (ι i ''ᵁ ⊤) := ⟨q, trivial, hq⟩
  obtain ⟨l, W, h_analytic_53, hW, hxW, hC, -⟩ := chart_vanishing_of_span_generators hπ (hG i) hx
  have tr : ∀ (i' : Fin (Y.M + 1)) (l' : Fin (G.R + 1)) (j : Fin (G.lifted_constraint_subspace.M + 1))
      (_ : G.ambient_index j = i') (_ : G.lifted_constraint_index j = l') (hW' : W ≤ π ⁻¹ᵁ (ι i' ''ᵁ ⊤)),
      is_regular_common_divisor_on_open π (ι i') (G.a i') l' W hW' → ∃ q, (blowup_chart_coordinate_1 hπ ι G hG j).base q = x' := by
    intro i' l' j hj1 hj2 hW' hC'
    subst hj1 hj2
    exact ⟨_, (chart_vanishing_ideal_criterion hπ (G.ambient_fibre_le_lifted_fibre j) (hG _) _ (G.mapped_coordinate_mem_chart j) _
      (fun m => G.coordinate_mul_eval_eq_eval _ _ _) (G.adjoin_chart_ratios j) (pairing_coefficient_ne_zero G _ _)
      (vanishing_ideal_coordinate_relation hπ ι G hG j) h_analytic_53 hW' hC' hxW).choose_spec⟩
  exact ⟨_, tr i l (G.index (i, l)) (by simp) (by simp) hW hC⟩

end w_arith.Hyperbolic_1.IdealLocus
