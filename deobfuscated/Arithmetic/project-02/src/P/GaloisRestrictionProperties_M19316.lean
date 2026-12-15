import P.NumberFieldHeightBoundCondition_M45419

noncomputable section

open CategoryTheory AlgebraicGeometry w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1

namespace ReducedSchemes

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem galois_restriction_properties {Y : ProjectiveImageCriterion k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    (h : GaloisRestrictionWitness Y f) :
    LocallyOfFiniteType f ∧ QuasiCompact f ∧ IsReduced X ∧ Nonempty X := by
  obtain ⟨ι, η, hι, hcov, -⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers (Fin (Y.M + 1))
    (fun b => Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))) ι hcov
  have : Finite 𝒰.I₀ := inferInstanceAs (Finite (Fin (Y.M + 1)))
  have : ∀ b, IsReduced (𝒰.X b) := fun b =>
    inferInstanceAs (IsReduced (Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))))
  have : ∀ b, CompactSpace (𝒰.X b) := fun b =>
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{0})
        (Q := RingHom.FiniteType)
    refine IsZariskiLocalAtSource.of_openCover 𝒰 fun b => ?_
    change LocallyOfFiniteType (ι b ≫ f)
    rw [(hι b).2.1, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr
      (Algebra.FiniteType.adjoin_of_finite (Set.finite_range _))
  · have := 𝒰.compactSpace
    infer_instance
  · exact IsReduced.of_openCover _ 𝒰
  · exact ⟨(ι 0).base (Classical.arbitrary _)⟩

theorem galois_restriction_comp_iso {Y : ProjectiveImageCriterion k K} {X X' : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    (g : X' ⟶ X) [IsIso g] (h : GaloisRestrictionWitness Y f) : GaloisRestrictionWitness Y (g ≫ f) := by
  obtain ⟨ι, η, hι, hcov, hiff⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hgi : ∀ y, (inv g).base (g.base y) = y := fun y => by
    simpa using Scheme.hom_inv_apply (asIso g) y
  have hinj : Function.Injective (inv g).base := fun a a' e => by
    simpa [← Scheme.Hom.comp_apply] using congrArg g.base e
  refine ⟨fun b => ι b ≫ inv g, η ≫ inv g, fun b => ⟨by dsimp only; infer_instance, ?_, ?_⟩,
    fun x => ?_, fun b c q => ?_⟩
  · simp [(hι b).2.1]
  · rw [← Category.assoc, (hι b).2.2]
  · obtain ⟨b, q, hq⟩ := hcov (g.base x)
    exact ⟨b, q, by simp only [Scheme.Hom.comp_base, TopCat.comp_app, hq, hgi]⟩
  · rw [← hiff b c q]
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    exact ⟨fun ⟨q', e⟩ => ⟨q', hinj e⟩, fun ⟨q', e⟩ => ⟨q', by rw [e]; rfl⟩⟩

end ReducedSchemes

theorem scheme_auxiliary_of_local
    (resolution : ∃ R : SchemeGeometry_7.scheme_family.{0}, SchemeGeometry_7.scheme_ring_condition_2 R) :
    auxiliary_condition_34 := by
  intro hS hB k K _ _ _ _ ⟨Y₀⟩
  obtain ⟨R, hR⟩ := resolution
  obtain ⟨X, f, h_mem_2286⟩ := hS k K Y₀
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ReducedSchemes.galois_restriction_properties h_mem_2286
  obtain ⟨eval2_smul_of_is_homogeneous, -, hiso, -, -, -⟩ := hR k X f
  obtain ⟨p, hp⟩ := (f.dense_smoothLocus_of_perfectField).nonempty
  have htop : Nonempty (R k X f).top :=
    ⟨(Scheme.Opens.ι _).base ((inv ((R k X f).terminal_tower_map ∣_ f.smoothLocus)).base ⟨p, hp⟩)⟩
  have key : ∀ i, i ≤ (R k X f).length →
      ∃ Y : ProjectiveImageCriterion k K, GaloisRestrictionWitness Y ((R k X f).structure_morphism_to_spec i ≫ f) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hd : (R k X f).exists_prime_le_of_derivative_det_not_mem (Nat.zero_le 0) = 𝟙 _ := by
        rw [SchemeGeometry_7.BlowupSequence_1.exists_prime_le_of_derivative_det_not_mem, show (homOfLE (Nat.zero_le 0)).op = 𝟙 (Opposite.op 0) from
          Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
      have : IsIso ((R k X f).structure_morphism_to_spec 0) := by
        rw [SchemeGeometry_7.BlowupSequence_1.structure_morphism_to_spec, hd]
        infer_instance
      exact ⟨Y₀, ReducedSchemes.galois_restriction_comp_iso _ h_mem_2286⟩
    | succ i ih =>
      intro hi
      obtain ⟨h_arg_6373, h_le_3682⟩ := ih (Nat.le_of_succ_le hi)
      have eva_108 : Nonempty ((R k X f).extend_by_product (i + 1)) := ⟨((R k X f).exists_prime_le_of_derivative_det_not_mem hi).base htop.some⟩
      obtain ⟨Y', hY'⟩ := hB k K h_arg_6373 _ _ _ ((R k X f).transition_map i) ((R k X f).center i) h_le_3682
        ((R k X f).boundary_lt_eq i hi) eva_108
      refine ⟨Y', ?_⟩
      rw [← (R k X f).transition_comp_structure_morphism (Nat.le_succ i), Category.assoc]
      exact hY'
  obtain ⟨Y, hY⟩ := key _ le_rfl
  refine ⟨Y, fun b => ?_⟩
  obtain ⟨ι, _, hι, _, _⟩ := hY
  have := (hι b).1
  have : Smooth ((R k X f).structure_morphism_to_spec (R k X f).length ≫ f) := eval2_smul_of_is_homogeneous
  have hs : Smooth (ι b ≫ (R k X f).structure_morphism_to_spec (R k X f).length ≫ f) := inferInstance
  rw [(hι b).2.1, HasRingHomProperty.Spec_iff (P := @Smooth)] at hs
  exact RingHom.smooth_algebraMap.mp hs

end w_arith.Hyperbolic_1
