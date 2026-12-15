import P.MeasureEstimateOfContinuousGraph_M74162
import P.CompareCompatibleMatrixImages_M23895

set_option autoImplicit false
namespace TorsionPoints_1.P.SchemeMorphism_1
open AbelianSetting_1 CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative Limits MonoidalCategory
open NumberFieldEmbeddings_1 (Com_100 polynomial_map_family_condition preserves_translated_thresholds_1)
variable {K : Ground_1} {A B : AbelianVariety_1 K} {e : Algebraic_1 →+* ℂ} {g g' : ℕ} {F : Com_100 (measure_estimate_of_continuous_graph A) e g} {F' : Com_100 (measure_estimate_of_continuous_graph B) e g'}
  {φ : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A) →+ Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph B)} {a : Matrix (polynomial_map_family_condition g') (polynomial_map_family_condition g) ℤ}

theorem inj (A : AbelianVariety_1 K) (e : Algebraic_1 →+* ℂ) : Function.Injective (Eff_100.WittCoordinateLift.map (measure_estimate_of_continuous_graph A) e rfl : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A) →+ _) :=
  PairedCoreHypotheses.point_map_injective ⟨A.X, A.grp, A.proper, A.integral⟩ e rfl
theorem tor (h : represents_uniformized_map F F' φ a) (n : ℕ+) (m : polynomial_map_family_condition g → ℤ) : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n :=
  inj B e (by
    rw [h _ (fun i => m i / n) ((F.map_torsion _).trans (by simp)), F'.map_torsion]
    congr 2
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc])
theorem local_bound_matrix_image (h : represents_uniformized_map F F' φ a) {n : ℕ} (i : point_set_degree_condition a n) {P : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A)} (z : φ P = 0) : n • P = 0 := by
  obtain ⟨-, b, hb⟩ := i
  obtain ⟨w, hw⟩ := F.exp_parameter_spec.surj (Eff_100.WittCoordinateLift.map (measure_estimate_of_continuous_graph A) e rfl P)
  obtain ⟨x, rfl⟩ := F.flat_graded_frame.2.2 w
  obtain ⟨m, hm⟩ := (F'.kernel _).1 ((h P x hw.symm).symm.trans (by rw [z, _root_.map_zero]))
  have e1 : local_parameter ℝ a *ᵥ x = fun i => (m i : ℝ) := F'.flat_graded_frame.2.1 (hm.trans (by simp))
  have e2 : local_parameter ℝ b * local_parameter ℝ a = n • 1 := by
    have := congrArg (Int.castRingHom ℝ).mapMatrix hb
    rw [map_nsmul, _root_.map_one] at this
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans this
  have spe_100 := congrArg (local_parameter ℝ b *ᵥ ·) e1
  simp only [mulVec_mulVec, e2, smul_mulVec, one_mulVec] at spe_100
  refine inj A e ?_
  rw [map_nsmul, ← hw, ← map_nsmul, _root_.map_zero, F.kernel]
  refine ⟨b *ᵥ m, (mulVec_smul _ n _).symm.trans (congrArg _ (funext fun i => ?_))⟩
  simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun spe_100 i)
theorem spec_map_id_1 : specMap_1 (RingHom.id Algebraic_1) = 𝟙 _ := by simp [specMap_1]
theorem scheme_point_criterion_of_finite_type {X : CategoryTheory.Over (Spec (.of Algebraic_1))} (h1 : LocallyOfFiniteType X.hom) (h2 : AlgebraicGeometry.IsReduced X.left) (f f' : X ⟶ (disjoint_average_norm_dist_bounds B).X)
    (h : ∀ P : CategoryTheory.Over.mk (specMap_1 (RingHom.id Algebraic_1)) ⟶ X, P ≫ f = P ≫ f') : f = f' := by
  have := B.proper
  have : IsSeparated (disjoint_average_norm_dist_bounds B).X.hom := (inferInstance : IsSeparated (pullback.snd B.X.hom (specMap_1 (algebraMap K Algebraic_1))))
  exact CategoryTheory.Over.OverMorphism.ext (PairedCoreHypotheses.maximal_valuation_difference.morphism_ext_of_sections X.hom (disjoint_average_norm_dist_bounds B).X.hom ((CategoryTheory.Over.w f).trans (CategoryTheory.Over.w f').symm) fun s hs =>
    congrArg (fun z : CategoryTheory.Over.mk (specMap_1 (RingHom.id Algebraic_1)) ⟶ (disjoint_average_norm_dist_bounds B).X => z.left) (h (CategoryTheory.Over.homMk s (hs.trans spec_map_id_1.symm))))
theorem reduced_pullback_finite_type {X S : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ S) (s : Spec (.of k) ⟶ S) (h1 : IsProper f) (h2 : GeometricallyIntegral f) :
    (LocallyOfFiniteType (pullback.snd f s) ∧ AlgebraicGeometry.IsReduced (pullback f s)) ∧
      LocallyOfFiniteType (pullback.fst (pullback.snd f s) (pullback.snd f s) ≫ pullback.snd f s) ∧
        AlgebraicGeometry.IsReduced (pullback (pullback.snd f s) (pullback.snd f s)) := by
  have : AlgebraicGeometry.IsIntegral (pullback f s) := GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  have : AlgebraicGeometry.IsIntegral (pullback (pullback.snd f s) (pullback.snd f s)) := inferInstance
  exact ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩
theorem dist_le_of_rare_residue_error (A : AbelianVariety_1 K) : (LocallyOfFiniteType (disjoint_average_norm_dist_bounds A).X.hom ∧ AlgebraicGeometry.IsReduced (disjoint_average_norm_dist_bounds A).X.left) ∧
    LocallyOfFiniteType ((disjoint_average_norm_dist_bounds A).X ⊗ (disjoint_average_norm_dist_bounds A).X).hom ∧ AlgebraicGeometry.IsReduced ((disjoint_average_norm_dist_bounds A).X ⊗ (disjoint_average_norm_dist_bounds A).X).left :=
  reduced_pullback_finite_type A.X.hom (specMap_1 (algebraMap K Algebraic_1)) A.proper A.integral
section
variable (u : TranslatedThresholdFamily A ≃* TorusCoordinateRealization (RingHom.id _) (disjoint_average_norm_dist_bounds A))
noncomputable def det_rename_update_eq_update_row (P : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A)) : TorusCoordinateRealization (RingHom.id _) (disjoint_average_norm_dist_bounds A) := u P.hom
theorem update_add_span_eq_add_multiple (P Q : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A)) : det_rename_update_eq_update_row u (P + Q) = det_rename_update_eq_update_row u P * det_rename_update_eq_update_row u Q := _root_.map_mul u P.hom Q.hom
theorem eval_nsmul_eq_pow_1 (n : ℕ) (P : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A)) : det_rename_update_eq_update_row u (n • P) = det_rename_update_eq_update_row u P ^ n := _root_.map_pow u P.hom n
theorem presentation_map_zero : det_rename_update_eq_update_row u 0 = 1 := _root_.map_one u
theorem det_rename_update_bijective : Function.Bijective (det_rename_update_eq_update_row u) := u.bijective
theorem coordinate_section_comp_snd (P : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A)) : (det_rename_update_eq_update_row u P).left ≫ pullback.snd A.X.hom (specMap_1 (algebraMap K Algebraic_1)) = 𝟙 _ :=
  (CategoryTheory.Over.w (det_rename_update_eq_update_row u P)).trans spec_map_id_1
end
variable {u : TranslatedThresholdFamily A ≃* TorusCoordinateRealization (RingHom.id _) (disjoint_average_norm_dist_bounds A)} {u' : TranslatedThresholdFamily B ≃* TorusCoordinateRealization (RingHom.id _) (disjoint_average_norm_dist_bounds B)} (hu : torus_realization_condition u) (hu' : torus_realization_condition u')
include hu hu'
theorem derivation_compatibility_of_realizations (h : preserves_translated_thresholds_1 φ) : ∃ f : disjoint_average_norm_dist_bounds A ⟶ disjoint_average_norm_dist_bounds B, ∀ P, det_rename_update_eq_update_row u P ≫ f.hom.hom = det_rename_update_eq_update_row u' (φ P) := by
  obtain ⟨m, h1, h2⟩ := h
  obtain ⟨f, hf⟩ : ∃ f : (disjoint_average_norm_dist_bounds A).X ⟶ (disjoint_average_norm_dist_bounds B).X, f.left ≫ pullback.fst B.X.hom (specMap_1 (algebraMap K Algebraic_1)) = m :=
    ⟨CategoryTheory.Over.homMk (pullback.lift m (pullback.snd _ _) h1) (pullback.lift_snd _ _ _), pullback.lift_fst _ _ _⟩
  subst hf
  have k : ∀ P, det_rename_update_eq_update_row u P ≫ f = det_rename_update_eq_update_row u' (φ P) := fun P => CategoryTheory.Over.OverMorphism.ext (pullback.hom_ext
    ((Category.assoc _ _ _).trans ((h2 P (det_rename_update_eq_update_row u P).left (hu P.hom) (coordinate_section_comp_snd u P)).symm.trans (hu' (φ P).hom).symm))
    ((CategoryTheory.Over.w (det_rename_update_eq_update_row u P ≫ f)).trans (CategoryTheory.Over.w (det_rename_update_eq_update_row u' (φ P))).symm))
  obtain ⟨f', rfl⟩ := compare_compatible_matrix_images (CategoryTheory.Over.mk (specMap_1 (RingHom.id Algebraic_1))) f
    (scheme_point_criterion_of_finite_type (inferInstance : LocallyOfFiniteType (𝟙 (Spec (.of Algebraic_1)))) (inferInstance : AlgebraicGeometry.IsReduced (Spec (.of Algebraic_1))))
    (scheme_point_criterion_of_finite_type (dist_le_of_rare_residue_error A).2.1 (dist_le_of_rare_residue_error A).2.2) fun P Q => by
      obtain ⟨P, rfl⟩ := (det_rename_update_bijective u).2 P
      obtain ⟨Q, rfl⟩ := (det_rename_update_bijective u).2 Q
      rw [← update_add_span_eq_add_multiple, k, k, k, _root_.map_add, update_add_span_eq_add_multiple]
  exact ⟨f', k⟩
theorem hypersurface_bound_of_jacobian (f : disjoint_average_norm_dist_bounds A ⟶ disjoint_average_norm_dist_bounds B) : ∃ φ : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A) →+ Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph B), preserves_translated_thresholds_1 φ ∧ ∀ P, det_rename_update_eq_update_row u P ≫ f.hom.hom = det_rename_update_eq_update_row u' (φ P) := by
  choose ψ k using fun P => (det_rename_update_bijective u').2 (det_rename_update_eq_update_row u P ≫ f.hom.hom)
  refine ⟨AddMonoidHom.mk' ψ fun P Q => (det_rename_update_bijective u').1 (by rw [update_add_span_eq_add_multiple, k, k, k, update_add_span_eq_add_multiple, mul_comp_group_hom]),
    ⟨f.hom.hom.left ≫ pullback.fst B.X.hom (specMap_1 (algebraMap K Algebraic_1)), ?_, fun P s s1 s2 => ?_⟩, fun P => (k P).symm⟩
  · have w : f.hom.hom.left ≫ pullback.snd B.X.hom (specMap_1 (algebraMap K Algebraic_1)) =
        pullback.snd A.X.hom (specMap_1 (algebraMap K Algebraic_1)) := CategoryTheory.Over.w f.hom.hom
    exact (Category.assoc _ _ _).trans ((whisker_eq _ pullback.condition).trans ((Category.assoc _ _ _).symm.trans (eq_whisker w _)))
  · obtain rfl : s = (det_rename_update_eq_update_row u P).left := pullback.hom_ext (s1.trans (hu (Eff_100.WittCoordinateLift.hom (A := measure_estimate_of_continuous_graph A) P)).symm) (s2.trans (coordinate_section_comp_snd u P).symm)
    exact (hu' (ψ P).hom).symm.trans ((eq_whisker (congrArg (fun z : TorusCoordinateRealization (RingHom.id _) (disjoint_average_norm_dist_bounds B) => z.left) (k P)) _).trans
      (Category.assoc _ _ _))
end TorsionPoints_1.P.SchemeMorphism_1

open CategoryTheory MonObj Matrix Multiplicative TorsionPoints_1.P.SchemeMorphism_1 in
theorem TorsionPoints_1.P.geometric_field_of_intermediate_field_polynomial (lin : TorsionPoints_1.intermediate_field_elimination_condition_1) : TorsionPoints_1.geometric_field_hypothesis := by
  rintro K _ A B e g g' Φ Φ' u u' ⟨F, j, -, t⟩ ⟨F', j', -, t'⟩ hu hu'
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := lin K A B e g g' F F'
  have homogeneous_relation_matrix : ∀ {f : disjoint_average_norm_dist_bounds A ⟶ disjoint_average_norm_dist_bounds B} {φ : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A) →+ Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph B)} {a}, (∀ P, det_rename_update_eq_update_row u P ≫ f.hom.hom = det_rename_update_eq_update_row u' (φ P)) →
      represents_uniformized_map F F' φ a → InvolutionPreservingRepresentation (Φ.up u) (Φ'.up u') f a := fun {f φ a} h r n p => by
    obtain ⟨m, rfl⟩ := (ZMod.intCast_surjective (n := n)).comp_left p
    have : local_parameter (ZMod n) a *ᵥ (fun i => (m i : ZMod n)) = fun i => ((a *ᵥ m) i : ZMod n) := funext fun i => by simp [mulVec, dotProduct]
    show u (Φ.t n (ofAdd fun i => (m i : ZMod n))) ≫ f.hom.hom = u' (Φ'.t n (ofAdd (local_parameter (ZMod n) a *ᵥ fun i => (m i : ZMod n))))
    rw [this, t, t', ← tor r]
    exact h _
  refine ⟨fun f => ?_, fun a m => ?_, fun f f' a h h' => ?_, fun f f' => ?_⟩
  · obtain ⟨φ, p, h⟩ := hypersurface_bound_of_jacobian hu hu' f
    obtain ⟨a, c, r⟩ := exists_square_decomposition_of_quartic φ p
    refine ⟨a, ⟨by rw [j, j']; exact c, fun s m => by
      rw [Subgroup.mem_bot.1 m, _root_.map_one, _root_.map_one, Matrix.mul_one, Matrix.one_mul]⟩, homogeneous_relation_matrix h r, fun n i P z => ?_⟩
    obtain ⟨P, rfl⟩ := (det_rename_update_bijective u).2 P
    rw [← eval_nsmul_eq_pow_1, local_bound_matrix_image r i ((det_rename_update_bijective u').1 (((h P).symm.trans z).trans (presentation_map_zero u').symm)), presentation_map_zero]
  · obtain ⟨φ, p, r⟩ := l1 a (by rw [← j, ← j']; exact m.1)
    obtain ⟨f, h⟩ := derivation_compatibility_of_realizations hu hu' p
    exact ⟨f, homogeneous_relation_matrix h r⟩
  · obtain ⟨φ, p, k⟩ := hypersurface_bound_of_jacobian hu hu' f
    obtain ⟨φ', p', k'⟩ := hypersurface_bound_of_jacobian hu hu' f'
    have q : ∀ P : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A), IsOfFinAddOrder P → φ P = φ' P := fun P o => by
      obtain ⟨n, n0, z⟩ := o.exists_nsmul_eq_zero
      obtain ⟨x, hx⟩ := ((Φ.exists_intertwining_endomorphism ⟨n, n0⟩).2 P.hom).2 z
      have : u (Φ.t ⟨n, n0⟩ x) ≫ f.hom.hom = u (Φ.t ⟨n, n0⟩ x) ≫ f'.hom.hom := (h ⟨n, n0⟩ x.toAdd).trans (h' ⟨n, n0⟩ x.toAdd).symm
      rw [hx] at this
      exact (det_rename_update_bijective u').1 ((k P).symm.trans (this.trans (k' P)))
    obtain rfl : φ = φ' := NumberFieldEmbeddings_1.eq_of_agree_on_torsion p p' q
    refine ring_hom_ext_of_surjective_mod (scheme_point_criterion_of_finite_type (dist_le_of_rare_residue_error A).1.1 (dist_le_of_rare_residue_error A).1.2 _ _ fun P => ?_)
    obtain ⟨P, rfl⟩ := (det_rename_update_bijective u).2 P
    exact (k P).trans (k' P).symm
  · obtain ⟨φ, p, k⟩ := hypersurface_bound_of_jacobian hu hu' f
    obtain ⟨φ', p', k'⟩ := hypersurface_bound_of_jacobian hu hu' f'
    obtain ⟨f'', h⟩ := derivation_compatibility_of_realizations hu hu' (φ := φ + φ') (PairedCoreHypotheses.CommutingLefschetzData.add p p')
    refine ⟨f'', scheme_point_criterion_of_finite_type (dist_le_of_rare_residue_error A).1.1 (dist_le_of_rare_residue_error A).1.2 _ _ fun P => ?_⟩
    obtain ⟨P, rfl⟩ := (det_rename_update_bijective u).2 P
    rw [MonObj.comp_mul, h, k, k', AddMonoidHom.add_apply, update_add_span_eq_add_multiple]
