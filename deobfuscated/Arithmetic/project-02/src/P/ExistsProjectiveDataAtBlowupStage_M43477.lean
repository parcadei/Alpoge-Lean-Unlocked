import P.ModelLiftingPrinciples_M91906
import P.IdealSheafLiftingCriterion_M82129

noncomputable section

open CategoryTheory AlgebraicGeometry w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1

namespace SchemeGeometry_6

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem scheme_condition_of_iso {Y : ProjectiveImageCriterion k K} {X X' : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X} (g : X' ⟶ X) [IsIso g]
    (h : projective_chart_overlap_condition Y f η) : projective_chart_overlap_condition Y (g ≫ f) (η ≫ inv g) := by
  obtain ⟨ι, hι, hcov, hiff⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hgi : ∀ y, (inv g).base (g.base y) = y := fun y => by
    simpa using Scheme.hom_inv_apply (asIso g) y
  have hinj : Function.Injective (inv g).base := fun a a' e => by
    simpa [← Scheme.Hom.comp_apply] using congrArg g.base e
  refine ⟨fun b => ι b ≫ inv g, fun b => ⟨by dsimp only; infer_instance, ?_, ?_⟩,
    fun x => ?_, fun b c q => ?_⟩
  · simp [(hι b).2.1]
  · rw [← Category.assoc, (hι b).2.2]
  · obtain ⟨b, q, hq⟩ := hcov (g.base x)
    exact ⟨b, q, by simp only [Scheme.Hom.comp_base, TopCat.comp_app, hq, hgi]⟩
  · rw [← hiff b c q]
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    exact ⟨fun ⟨q', e⟩ => ⟨q', hinj e⟩, fun ⟨q', e⟩ => ⟨q', by rw [e]; rfl⟩⟩

theorem initial_blowup_map_is_iso {X : Scheme.{0}} (t : SchemeGeometry_7.BlowupSequence_1 X) :
    IsIso (t.structure_morphism_to_spec 0) := by
  have hd : t.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le 0) = 𝟙 _ := by
    rw [SchemeGeometry_7.BlowupSequence_1.exists_prime_le_of_derivative_det_not_mem, show (homOfLE (Nat.zero_le 0)).op = 𝟙 (Opposite.op 0) from
      Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
  rw [SchemeGeometry_7.BlowupSequence_1.structure_morphism_to_spec, hd]
  infer_instance

theorem exists_projective_data_at_blowup_stage (hle_120 : bombieri_lang_conjecture_9) {Y : ProjectiveImageCriterion k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    (t : SchemeGeometry_7.BlowupSequence_1 X) (hY : projective_chart_overlap_condition Y f η) (htop : Nonempty t.top) :
    ∀ i, i ≤ t.length → ∃ (Y' : ProjectiveImageCriterion k K) (η' : Spec (CommRingCat.of K) ⟶ t.extend_by_product i),
      projective_chart_overlap_condition Y' (t.structure_morphism_to_spec i ≫ f) η' ∧ η' ≫ t.structure_morphism_to_spec i = η ∧
        ∀ b', ∃ b, Y.exists_chart_for_parameter_fiber b ≤ Y'.exists_chart_for_parameter_fiber b' := by
  intro i
  induction i with
  | zero =>
    intro _
    have := initial_blowup_map_is_iso t
    exact ⟨Y, η ≫ inv (t.structure_morphism_to_spec 0), scheme_condition_of_iso _ hY, by simp,
      fun b' => ⟨b', le_rfl⟩⟩
  | succ i ih =>
    intro hi
    obtain ⟨h_arg_6373, h_arg_9276, h_le_3682, h_mem_2276, hle⟩ := ih (Nat.le_of_succ_le hi)
    have eva_108 : Nonempty (t.extend_by_product (i + 1)) := ⟨(t.exists_prime_le_of_derivative_det_not_mem hi).base htop.some⟩
    obtain ⟨Y', η', hY', complex_coordinates, hle'⟩ := ideal_sheaf_lifting_criterion hle_120 h_arg_6373 (t.structure_morphism_to_spec i ≫ f) h_arg_9276
      (t.transition_map i) (t.center i) h_le_3682 (t.boundary_lt_eq i hi) eva_108
    have hs : t.transition_map i ≫ t.structure_morphism_to_spec i = t.structure_morphism_to_spec (i + 1) :=
      t.transition_comp_structure_morphism (Nat.le_succ i)
    refine ⟨Y', η', ?_, ?_, fun b' => ?_⟩
    · rw [← hs, Category.assoc]
      exact hY'
    · rw [← hs, ← Category.assoc, complex_coordinates, h_mem_2276]
    · obtain ⟨b, hb⟩ := hle' b'
      obtain ⟨b₀, hb₀⟩ := hle b
      exact ⟨b₀, hb₀.trans hb⟩

end SchemeGeometry_6

theorem finiteness_condition_holds : bombieri_lang_height_of_conjecture := by
  intro hle_120 k K _ _ _ Y X f η t hY htop
  exact SchemeGeometry_6.exists_projective_data_at_blowup_stage hle_120 t hY htop t.length le_rfl

end w_arith.Hyperbolic_1.Log_1
