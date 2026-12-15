import P.WeightedFramePolynomials_M56032
import P.NormalizedAevalMemChart_M25376

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.IdealSubspace

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K)

lemma mem_projective_image_pow_one {v : K} (wed_100 : v ∈ projective_image_submodule Y) : v ∈ projective_image_submodule Y ^ 1 := by
  rwa [pow_one]

lemma homogeneous_power_mem_generator_span {w : K} (hw : w ∈ projective_image_submodule Y) (h : w ∈ projective_image_submodule Y ^ 1) :
    DirectSum.of (fun d => ↥(projective_image_submodule Y ^ d)) 1 ⟨w, h⟩ ∈
      Ideal.span (Set.range (exists_geometric_bound_of_generators Y)) := by
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Ideal.subset_span ⟨i, rfl⟩
  | zero =>
    rw [show (⟨0, h⟩ : ↥(projective_image_submodule Y ^ 1)) = 0 from rfl, map_zero]
    exact zero_mem _
  | add x y hx hy h1 h2 =>
    rw [show (⟨x + y, h⟩ : ↥(projective_image_submodule Y ^ 1)) =
      ⟨x, mem_projective_image_pow_one Y hx⟩ + ⟨y, mem_projective_image_pow_one Y hy⟩ from rfl, map_add]
    exact add_mem (h1 _) (h2 _)
  | smul c x hx h1 =>
    rw [show (⟨c • x, h⟩ : ↥(projective_image_submodule Y ^ 1)) = c • ⟨x, mem_projective_image_pow_one Y hx⟩ from rfl,
      ← DirectSum.lof_eq_of k, LinearMap.map_smul, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (h1 _)

lemma mem_projective_image_pow_succ {n : ℕ} {v : K} (wed_100 : v ∈ projective_image_submodule Y ^ n * projective_image_submodule Y) :
    v ∈ projective_image_submodule Y ^ (n + 1) := by
  rwa [pow_succ]

lemma homogeneous_element_mem_generator_span (n : ℕ) {v : K} (wed_100 : v ∈ projective_image_submodule Y ^ (n + 1)) :
    DirectSum.of (fun d => ↥(projective_image_submodule Y ^ d)) (n + 1) ⟨v, wed_100⟩ ∈
      Ideal.span (Set.range (exists_geometric_bound_of_generators Y)) := by
  have hv' : v ∈ projective_image_submodule Y ^ n * projective_image_submodule Y := by rwa [← pow_succ]
  refine Submodule.mul_induction_on' (C := fun v wed_100 =>
    DirectSum.of (fun d => ↥(projective_image_submodule Y ^ d)) (n + 1) ⟨v, mem_projective_image_pow_succ Y wed_100⟩ ∈
      Ideal.span (Set.range (exists_geometric_bound_of_generators Y))) ?_ ?_ hv'
  · intro u hu w hw
    have e : DirectSum.of (fun d => ↥(projective_image_submodule Y ^ d)) (n + 1)
        ⟨u * w, mem_projective_image_pow_succ Y (Submodule.mul_mem_mul hu hw)⟩ =
        DirectSum.of _ n ⟨u, hu⟩ * DirectSum.of _ 1 ⟨w, mem_projective_image_pow_one Y hw⟩ := by
      rw [DirectSum.of_mul_of]
      rfl
    rw [e]
    exact Ideal.mul_mem_left _ _ (homogeneous_power_mem_generator_span Y hw _)
  · intro x hx y hy h1 h2
    rw [show (⟨x + y, mem_projective_image_pow_succ Y (add_mem hx hy)⟩ : ↥(projective_image_submodule Y ^ (n + 1))) =
      ⟨x, mem_projective_image_pow_succ Y hx⟩ + ⟨y, mem_projective_image_pow_succ Y hy⟩ from rfl, map_add]
    exact add_mem h1 h2

lemma irrelevant_ideal_le_generator_span :
    (HomogeneousIdeal.irrelevant (exists_adjoint_grading Y)).toIdeal ≤ Ideal.span (Set.range (exists_geometric_bound_of_generators Y)) := by
  classical
  intro a ha
  have ha' := (HomogeneousIdeal.mem_irrelevant_iff _ _).mp ha
  rw [GradedRing.proj_apply] at ha'
  rw [← DirectSum.sum_support_decompose (exists_adjoint_grading Y) a]
  refine Ideal.sum_mem _ fun i _ => ?_
  cases i with
  | zero => rw [ha']; exact zero_mem _
  | succ n =>
    obtain ⟨v, wed_100⟩ := exists_direct_sum_of_mem_grading Y (DirectSum.decompose (exists_adjoint_grading Y) a (n + 1)).2
    rw [wed_100]
    exact homogeneous_element_mem_generator_span Y n v.2

def padic_embedding : Proj (exists_adjoint_grading Y) ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (exists_adjoint_grading Y) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (exists_adjoint_grading Y 0)))

def chart_to_proj (b : Fin (Y.M + 1)) : Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ Proj (exists_adjoint_grading Y) :=
  Spec.map (CommRingCat.ofHom (homogeneous_chart_equiv_mv_polynomial Y b).toRingHom) ≫
    Proj.awayι (exists_adjoint_grading Y) (exists_geometric_bound_of_generators Y b) (coeff_mem_of_mem_span Y b) one_pos

instance (b : Fin (Y.M + 1)) : IsIso (Spec.map (CommRingCat.ofHom (homogeneous_chart_equiv_mv_polynomial Y b).toRingHom)) := by
  have : IsIso (CommRingCat.ofHom (homogeneous_chart_equiv_mv_polynomial Y b).toRingHom) :=
    (homogeneous_chart_equiv_mv_polynomial Y b).toCommRingCatIso.isIso_hom
  infer_instance

lemma chart_map_from_degree_zero {f : projective_image_space Y} (h0 : value_1 Y f ≠ 0) (a : exists_adjoint_grading Y 0) :
    integer_matrix_to_field Y h0 (fromZeroRingHom (exists_adjoint_grading Y) _ a) = value_1 Y a := by
  rw [integer_matrix_to_field, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  have : (fromZeroRingHom (exists_adjoint_grading Y) (Submonoid.powers f) a).val =
      algebraMap (projective_image_space Y) (Localization.Away f) a := by
    rw [← Localization.mk_one_eq_algebraMap]
    rfl
  rw [this, IsLocalization.lift_eq]
  rfl

lemma chart_denominator_image (b : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (Y.exists_chart_for_parameter_fiber b).val.toRingHom) ≫ chart_to_proj Y b =
      Spec.map (CommRingCat.ofHom (localization_to_function_field Y b)) ≫
        Proj.awayι (exists_adjoint_grading Y) (exists_geometric_bound_of_generators Y b) (coeff_mem_of_mem_span Y b) one_pos := by
  rw [chart_to_proj, ← Category.assoc, ← Spec.map_comp]
  rfl

lemma chart_generator_product_ne_zero (b c : Fin (Y.M + 1)) : value_1 Y (exists_geometric_bound_of_generators Y b * exists_geometric_bound_of_generators Y c) ≠ 0 := by
  rw [map_mul]
  exact mul_ne_zero (generator_value_ne_zero Y b) (generator_value_ne_zero Y c)

lemma chart_generator_image (b c : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (localization_to_function_field Y b)) ≫
        Proj.awayι (exists_adjoint_grading Y) (exists_geometric_bound_of_generators Y b) (coeff_mem_of_mem_span Y b) one_pos =
      Spec.map (CommRingCat.ofHom (localization_to_function_field Y c)) ≫
        Proj.awayι (exists_adjoint_grading Y) (exists_geometric_bound_of_generators Y c) (coeff_mem_of_mem_span Y c) one_pos := by
  have e1 := away_map_comp_to_field Y (coeff_mem_of_mem_span Y b) (coeff_mem_of_mem_span Y c) rfl (generator_value_ne_zero Y b)
    (chart_generator_product_ne_zero Y b c)
  have e2 := away_map_comp_to_field Y (coeff_mem_of_mem_span Y c) (coeff_mem_of_mem_span Y b) (mul_comm _ _)
    (generator_value_ne_zero Y c)
    (chart_generator_product_ne_zero Y b c)
  rw [show localization_to_function_field Y b = _ from e1.symm, show localization_to_function_field Y c = _ from e2.symm,
    CommRingCat.ofHom_comp,
    CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

lemma chart_fraction_eq_coordinate_ratio (b c : Fin (Y.M + 1)) :
    homogeneous_chart_equiv_mv_polynomial Y b (Away.isLocalizationElem (coeff_mem_of_mem_span Y b) (coeff_mem_of_mem_span Y c)) =
      ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ := by
  apply Subtype.ext
  rw [chart_equiv_coe_eq_localization, map_away_mk]
  simp

theorem associated_ring_ideal_property : GaloisRestrictionWitness Y (padic_embedding Y) := by
  refine ⟨chart_to_proj Y, Spec.map (CommRingCat.ofHom (localization_to_function_field Y 0)) ≫
    Proj.awayι (exists_adjoint_grading Y) (exists_geometric_bound_of_generators Y 0) (coeff_mem_of_mem_span Y 0) one_pos, fun b => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [chart_to_proj]
    infer_instance
  · rw [chart_to_proj, padic_embedding, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
      ← Spec.map_comp]
    congr 1
    ext r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, chart_equiv_coe_eq_localization, chart_map_from_degree_zero, Subalgebra.coe_algebraMap]
    rw [SetLike.GradeZero.coe_algebraMap, AlgHom.commutes]
  · rw [chart_denominator_image, chart_generator_image Y b 0]
  · intro z
    have hz : z ∈ ⨆ b, Proj.basicOpen (exists_adjoint_grading Y) (exists_geometric_bound_of_generators Y b) := by
      rw [Proj.iSup_basicOpen_eq_top _ _ (irrelevant_ideal_le_generator_span Y)]
      trivial
    obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    rw [← Proj.opensRange_awayι _ _ (coeff_mem_of_mem_span Y b) one_pos] at hb
    obtain ⟨p, rfl⟩ := hb
    obtain ⟨q, rfl⟩ :=
      (Spec.map (CommRingCat.ofHom (homogeneous_chart_equiv_mv_polynomial Y b).toRingHom)).homeomorph.surjective p
    exact ⟨b, q, rfl⟩
  · intro b c q
    have hr : Set.range (chart_to_proj Y c).base =
        (Proj.basicOpen (exists_adjoint_grading Y) (exists_geometric_bound_of_generators Y c) : Set (Proj (exists_adjoint_grading Y))) := by
      ext y
      constructor
      · rintro ⟨q', rfl⟩
        rw [← Proj.opensRange_awayι _ _ (coeff_mem_of_mem_span Y c) one_pos]
        exact ⟨_, rfl⟩
      · intro hy
        rw [← Proj.opensRange_awayι _ _ (coeff_mem_of_mem_span Y c) one_pos] at hy
        obtain ⟨p, rfl⟩ := hy
        obtain ⟨q', rfl⟩ :=
          (Spec.map (CommRingCat.ofHom (homogeneous_chart_equiv_mv_polynomial Y c).toRingHom)).homeomorph.surjective p
        exact ⟨q', rfl⟩
    have key := SetLike.ext_iff.mp (Proj.awayι_preimage_basicOpen (exists_adjoint_grading Y) (coeff_mem_of_mem_span Y b) one_pos
      (coeff_mem_of_mem_span Y c) one_pos) ((Spec.map (CommRingCat.ofHom (homogeneous_chart_equiv_mv_polynomial Y b).toRingHom)).base q)
    change (chart_to_proj Y b).base q ∈ Set.range (chart_to_proj Y c).base ↔ _
    rw [hr, ← chart_fraction_eq_coordinate_ratio]
    exact key.trans ((PrimeSpectrum.mem_basicOpen _ _).trans Iff.rfl)

end w_arith.Hyperbolic_1.IdealSubspace

namespace w_arith.Hyperbolic_1

theorem scheme_field_result : bombieri_lang_condition_5 := fun _ _ _ _ _ Y =>
  ⟨_, IdealSubspace.padic_embedding Y, IdealSubspace.associated_ring_ideal_property Y⟩

end w_arith.Hyperbolic_1
