import Mathlib
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.IsNoetherianOfAffineSections_M62918
import R.MemOrderAtLeastLocus_M29553
import R.SchemeHypothesis_M88821
import R.MemSupportComapOfMemSupport_M17658
import R.ComponentEqOfCommonPoint_M65300
import R.SupportComapEqPreimage_M12810
import R.CompBaseApply_M60657
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.CubicSplittingHeightTransfer_M17238
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StageStructureEq_M75610
import R.StageStructureEq_M37177
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StageMorphismEqSubschemeInclusion_M80076

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem range_subscheme_inclusion_eq_support {X : Scheme.{u}} (I : X.IdealSheafData) :
    Set.range ⇑I.subschemeι.base = ((I.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  rw [Scheme.IdealSheafData.range_subschemeι]

private theorem mem_of_mem_vanishing_support {W : Scheme.{u}} (Z : TopologicalSpace.Closeds ↥W)
    (x : ↥W) (hx : x ∈ (Scheme.IdealSheafData.vanishingIdeal Z).support) : x ∈ (Z : Set ↥W) := by
  have h2 : x ∈ (((Scheme.IdealSheafData.vanishingIdeal Z).support :
      TopologicalSpace.Closeds ↥W) : Set ↥W) := hx
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h2
  exact h2

private theorem closure_range_of_kernel_le {A W : Scheme.{u}} (f : A ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsReduced A]
    (K : TopologicalSpace.Closeds ↥W)
    (hK : (K : Set ↥W) = closure (Set.range ⇑f.base))
    (hle : Scheme.Hom.ker f ≤ Scheme.IdealSheafData.vanishingIdeal K) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal K).subscheme ≅ A,
      e.hom ≫ f = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι := by
  have hrange : Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base
      = (K : Set ↥W) := by
    rw [range_subscheme_inclusion_eq_support, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hle' : Scheme.Hom.ker f
      ≤ Scheme.Hom.ker (Scheme.IdealSheafData.vanishingIdeal K).subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact hle
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Scheme.IdealSheafData.vanishingIdeal K).subscheme ⟶ A,
      ψ ≫ f = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι :=
    ⟨IsClosedImmersion.lift f (Scheme.IdealSheafData.vanishingIdeal K).subschemeι hle',
      IsClosedImmersion.lift_fac _ _ hle'⟩
  have h_loc_24691 : ∀ x, f.base (ψ.base x)
      = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base x := by
    intro x
    show (ψ ≫ f).base x = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base x
    rw [hψ]
  have hinj : Function.Injective ⇑f.base := f.isEmbedding.injective
  have hsurj : Function.Surjective ⇑ψ.base := by
    intro a
    have h1 : f.base a ∈ (K : Set ↥W) := by
      rw [hK]
      exact subset_closure (Set.mem_range_self a)
    rw [← hrange] at h1
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, hinj (by rw [h_loc_24691 y]; exact hy)⟩
  have h_loc_16199 : Set.range ⇑ψ.base = (Set.univ : Set ↥A) := hsurj.range_eq
  have : IsPreimmersion (ψ ≫ f) := by rw [hψ]; infer_instance
  have : IsPreimmersion ψ := IsPreimmersion.of_comp ψ f
  have : IsClosedImmersion ψ :=
    IsClosedImmersion.of_isPreimmersion ψ (by rw [h_loc_16199]; exact isClosed_univ)
  have exists_det_difference_representation : Scheme.Hom.ker ψ = ⊥ := by
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    refine TopologicalSpace.Closeds.ext ?_
    rw [Scheme.Hom.support_ker, h_loc_16199, closure_univ]
    simp
  have : IsIso ψ := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr exists_det_difference_representation
  exact ⟨asIso ψ, hψ⟩

theorem reduced_closed_immersion_of_range_eq {A B W : Scheme.{u}} (f : A ⟶ W) (g : B ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    [AlgebraicGeometry.IsReduced A] [AlgebraicGeometry.IsReduced B]
    (h : Set.range ⇑f.base = Set.range ⇑g.base) :
    ∃ e : A ≅ B, e.hom ≫ g = f := by
  have hA : ((Scheme.Hom.ker f).support : Set ↥W) = closure (Set.range ⇑f.base) :=
    Scheme.Hom.support_ker f
  have hB : ((Scheme.Hom.ker f).support : Set ↥W) = closure (Set.range ⇑g.base) := by
    rw [Scheme.Hom.support_ker f, h]
  have h_loc_5 : (Scheme.Hom.ker g).support = (Scheme.Hom.ker f).support :=
    TopologicalSpace.Closeds.ext (by rw [Scheme.Hom.support_ker g, hB])
  obtain ⟨e₁, he₁⟩ := closure_range_of_kernel_le f (Scheme.Hom.ker f).support hA
    (by rw [Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.le_radical _)
  obtain ⟨e₂, he₂⟩ := closure_range_of_kernel_le g (Scheme.Hom.ker f).support hB
    (by rw [← h_loc_5, Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.le_radical _)
  refine ⟨e₁.symm ≪≫ e₂, ?_⟩
  have hcomp : (e₁.symm ≪≫ e₂).hom = e₁.inv ≫ e₂.hom := rfl
  rw [hcomp, Category.assoc, he₂, ← he₁, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem affine_embedding_of_scheme_data_1 (A : scheme_data_type.{u})
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] :
    ∀ i ≤ (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).sum_nat_abs_coeff_le,
      AlgebraicGeometry.IsNoetherian ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).hom_congruence_of_trace_nondegenerate i) := by
  intro i hi
  have h := AffineSchemeModel.stage_is_noetherian
    (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).assemble_scheme_data i hi
  rw [AffineEmbeddingData.assemble_stage_morphism] at h
  exact h

private theorem support_subset_of_nonneg_le {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (x : ↥X) (hx : x ∈ J.support) : x ∈ I.support :=
  (order_one_locus_iff_support I x).mp
    (order_locus_antitone_1 h 1 ((order_one_locus_iff_support J x).mpr hx))

private theorem mem_support_mul_iff {X : Scheme.{u}} (I J : X.IdealSheafData) (x : ↥X) :
    x ∈ (I * J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  have h : (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ((I.support : TopologicalSpace.Closeds ↥X) : Set ↥X)
        ∪ ((J.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
    simp
  constructor
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [h]
      exact hx
    exact h2

private theorem mem_support_comap_of_mem_support {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData) (x : ↥X) :
    x ∈ (I.comap f).support ↔ ⇑f.base x ∈ I.support := by
  constructor
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [support_comap_eq_preimage_3] at h
    exact h
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [support_comap_eq_preimage_3]
      exact hx
    exact h

private theorem irreducible_subset_finite_closed_union {α : Type*} [TopologicalSpace α] {ι : Type*}
    {s : Set α} (hs : IsIrreducible s) (g : ι → Set α) :
    ∀ L : List ι, (∀ t ∈ L, IsClosed (g t)) → s ⊆ (⋃ t ∈ L, g t) → ∃ t ∈ L, s ⊆ g t := by
  intro L
  induction L with
  | nil =>
      intro _ hsub
      obtain ⟨x, hx⟩ := hs.nonempty
      obtain ⟨t, ht, -⟩ := Set.mem_iUnion₂.mp (hsub hx)
      simp at ht
  | cons a L ih =>
      intro nonvanishing_on_closed_ball_of_frequently hsub
      have h_loc_2927 : s ⊆ g a ∪ ⋃ t ∈ L, g t := by
        intro z hz
        obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.mp (hsub hz)
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inl hzt
        · exact Or.inr (Set.mem_biUnion ht' hzt)
      have h_loc_9826 : IsClosed (g a) := nonvanishing_on_closed_ball_of_frequently a (List.mem_cons.mpr (Or.inl rfl))
      have h_mem_692 : IsClosed (⋃ t ∈ L, g t) :=
        Set.Finite.isClosed_biUnion L.finite_toSet
          (fun t ht => nonvanishing_on_closed_ball_of_frequently t (List.mem_cons.mpr (Or.inr ht)))
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hs.2 _ _ h_loc_9826 h_mem_692 h_loc_2927 with h | h
      · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), h⟩
      · obtain ⟨t, ht, polynomial_criterion_of_level_bounds⟩ := ih (fun t ht => nonvanishing_on_closed_ball_of_frequently t (List.mem_cons.mpr (Or.inr ht))) h
        exact ⟨t, List.mem_cons.mpr (Or.inr ht), polynomial_criterion_of_level_bounds⟩

private theorem quasi_compact_transform_map {X' X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace ↥X'] (π : X' ⟶ X) (Z J : X.IdealSheafData) :
    AlgebraicGeometry.QuasiCompact (transform_inclusion π Z J) := by
  have : AlgebraicGeometry.IsPreimmersion (transform_inclusion π Z J) := by
    rw [transform_inclusion_eq_comp]
    infer_instance
  refine ⟨fun U _ _ => ?_⟩
  refine ((transform_inclusion π Z J).isEmbedding.isInducing.isCompact_iff).mpr ?_
  exact TopologicalSpace.NoetherianSpace.isCompact _

private theorem mem_transform_support_off_center {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z J : X.IdealSheafData)
    (hqc : AlgebraicGeometry.QuasiCompact (transform_inclusion π Z J)) (x : ↥X')
    (h1 : ⇑π.base x ∈ J.support) (h2 : ⇑π.base x ∉ Z.support) :
    x ∈ (transform_ideal_sheaf π Z J).support := by
  have := hqc
  have hxr : x ∈ Set.range ⇑(J.comap π).subschemeι.base := by
    rw [range_subscheme_inclusion_eq_support]
    exact (mem_support_comap_of_mem_support π J x).mpr h1
  obtain ⟨y, hy⟩ := hxr
  have h3 : ⇑(J.comap π).subschemeι.base y ∉ (Z.comap π).support := by
    intro hc
    have h5 := (mem_support_comap_of_mem_support π Z _).mp hc
    rw [hy] at h5
    exact h2 h5
  have hyo : y ∈ transform_open π Z J := by
    rw [transform_open_eq_preimage]
    have h4 : ⇑(J.comap π).subschemeι.base y
        ∉ ((((Z.comap π)).support : TopologicalSpace.Closeds ↥X') : Set ↥X') := h3
    exact h4
  have hyr : y ∈ Set.range ⇑(transform_open π Z J).ι.base := by
    have h_loc_18782 : Set.range ⇑(transform_open π Z J).ι.base
        = ((transform_open π Z J : (J.comap π).subscheme.Opens) :
            Set ↥(J.comap π).subscheme) := (transform_open π Z J).range_ι
    rw [h_loc_18782]
    exact hyo
  obtain ⟨y', hy'⟩ := hyr
  have hcomp : ⇑(transform_inclusion π Z J).base y' = x := by
    rw [transform_inclusion_eq_comp]
    show ⇑(J.comap π).subschemeι.base (⇑(transform_open π Z J).ι.base y') = x
    rw [hy', hy]
  have hfin : x ∈ ((((transform_ideal_sheaf π Z J)).support : TopologicalSpace.Closeds ↥X')
      : Set ↥X') := by
    rw [transform_eq_kernel, Scheme.Hom.support_ker]
    exact subset_closure ⟨y', hcomp⟩
  exact hfin

private def affine_stage_map {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) (j : ℕ) :
    (S.hom_congruence_of_trace_nondegenerate j).IdealSheafData :=
  S.initial_embedded_data.ideal j

private theorem affine_embedding_boundary_at_index {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) (j : ℕ)
    (hj : j < S.sum_nat_abs_coeff_le) :
    pullback_ideal_sheaf (S.transition_morphism j) (S.stage_ideal_sheaf_2 j) * affine_stage_map S (j + 1)
      = (affine_stage_map S j).comap (S.transition_morphism j) :=
  S.initial_embedded_data.boundary_index_lt_1 j hj

private theorem affine_embedding_ideal_at_index {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) (j : ℕ)
    (hj : j < S.sum_nat_abs_coeff_le) : affine_stage_map S j ≤ S.stage_ideal_sheaf_2 j :=
  (ideal_inclusion_iff_le _ _).mp (S.initial_embedded_data.center_admissible j hj)

private theorem affine_embedding_stage_property_2 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) (j : ℕ)
    (hj : j < S.sum_nat_abs_coeff_le) :
    S.boundary_1 (j + 1)
      = List.map (transform_ideal_sheaf (S.transition_morphism j) (S.stage_ideal_sheaf_2 j)) (S.boundary_1 j)
        ++ [pullback_ideal_sheaf (S.transition_morphism j) (S.stage_ideal_sheaf_2 j)] :=
  S.initial_embedded_data.local_index_lt j hj

private theorem affine_embedding_stage_point {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) (j : ℕ)
    (x : ↥(S.hom_congruence_of_trace_nondegenerate j)) :
    x ∈ Set.range ⇑(S.stage_morphism j).base ↔ x ∈ (S.stage_ideal_sheaf_3 j).support := by
  have h : Set.range ⇑(S.stage_morphism j).base
      = (((S.stage_ideal_sheaf_3 j).support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate j))
          : Set ↥(S.hom_congruence_of_trace_nondegenerate j)) := by
    rw [S.stage_morphism_eq_subscheme_inclusion j]
    exact range_subscheme_inclusion_eq_support _
  constructor
  · intro hx
    have h2 : x ∈ Set.range ⇑(S.stage_morphism j).base := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((S.stage_ideal_sheaf_3 j).support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate j))
        : Set ↥(S.hom_congruence_of_trace_nondegenerate j)) := hx
    rw [← h] at h2
    exact h2

private theorem affine_embedding_of_uniform_bound {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex)
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j))
    (hbase : ∀ x : ↥(S.hom_congruence_of_trace_nondegenerate 0), x ∈ (affine_stage_map S 0).support →
      x ∈ Set.range ⇑(S.stage_morphism 0).base) :
    ∀ j ≤ S.sum_nat_abs_coeff_le, ∀ x : ↥(S.hom_congruence_of_trace_nondegenerate j), x ∈ (affine_stage_map S j).support →
      x ∈ Set.range ⇑(S.stage_morphism j).base ∨ ∃ E ∈ S.boundary_1 j, x ∈ E.support := by
  intro j
  induction j with
  | zero =>
      intro _ x hx
      exact Or.inl (hbase x hx)
  | succ j ih =>
      intro hj x hx
      have h_lt_447 : j < S.sum_nat_abs_coeff_le := hj
      have h_mem_1729 : AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate (j + 1)) := hN (j + 1) hj
      have h_loc_6941 : TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate (j + 1)) := inferInstance
      have hxp : x ∈ (pullback_ideal_sheaf (S.transition_morphism j) (S.stage_ideal_sheaf_2 j)
          * affine_stage_map S (j + 1)).support :=
        (mem_support_mul_iff (pullback_ideal_sheaf (S.transition_morphism j) (S.stage_ideal_sheaf_2 j))
          (affine_stage_map S (j + 1)) x).mpr (Or.inr hx)
      rw [affine_embedding_boundary_at_index S j h_lt_447] at hxp
      have hx1 : ⇑(S.transition_morphism j).base x ∈ (affine_stage_map S j).support :=
        (mem_support_comap_of_mem_support (S.transition_morphism j) (affine_stage_map S j) x).mp hxp
      by_cases h_loc_16384 : x ∈ (pullback_ideal_sheaf (S.transition_morphism j) (S.stage_ideal_sheaf_2 j)).support
      · have h_mem_1612 : pullback_ideal_sheaf (S.transition_morphism j) (S.stage_ideal_sheaf_2 j) ∈ S.boundary_1 (j + 1) := by
          rw [affine_embedding_stage_property_2 S j h_lt_447]
          simp
        exact Or.inr ⟨_, h_mem_1612, h_loc_16384⟩
      · have hnc : ⇑(S.transition_morphism j).base x ∉ (S.stage_ideal_sheaf_2 j).support := by
          intro hc
          apply h_loc_16384
          have abv_100 : x ∈ ((S.stage_ideal_sheaf_2 j).comap (S.transition_morphism j)).support :=
            (mem_support_comap_of_mem_support (S.transition_morphism j) (S.stage_ideal_sheaf_2 j) x).mpr hc
          rw [ideal_sheaf_pullback_eq_comap]
          exact abv_100
        rcases ih (le_of_lt h_lt_447) (⇑(S.transition_morphism j).base x) hx1 with hA | ⟨E, hE, hxE⟩
        · refine Or.inl ?_
          have h1 : ⇑(S.transition_morphism j).base x ∈ (S.stage_ideal_sheaf_3 j).support :=
            (affine_embedding_stage_point S j _).mp hA
          have h2 := mem_transform_support_off_center (S.transition_morphism j) (S.stage_ideal_sheaf_2 j)
            (S.stage_ideal_sheaf_3 j)
            (quasi_compact_transform_map (S.transition_morphism j) (S.stage_ideal_sheaf_2 j)
              (S.stage_ideal_sheaf_3 j)) x h1 hnc
          refine (affine_embedding_stage_point S (j + 1) x).mpr ?_
          rw [S.stage_ideal_succ_1 j]
          exact h2
        · have h_mem_1612 : transform_ideal_sheaf (S.transition_morphism j) (S.stage_ideal_sheaf_2 j) E
              ∈ S.boundary_1 (j + 1) := by
            rw [affine_embedding_stage_property_2 S j h_lt_447]
            simp only [List.mem_append, List.mem_map]
            exact Or.inl ⟨E, hE, rfl⟩
          have h_mem_378 := mem_transform_support_off_center (S.transition_morphism j) (S.stage_ideal_sheaf_2 j) E
            (quasi_compact_transform_map (S.transition_morphism j) (S.stage_ideal_sheaf_2 j) E) x hxE hnc
          exact Or.inr ⟨_, h_mem_1612, h_mem_378⟩

private theorem affine_embedding_resolution_of_bound {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex)
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j))
    (hsupp : ∀ j ≤ S.sum_nat_abs_coeff_le, ∀ x : ↥(S.hom_congruence_of_trace_nondegenerate j), x ∈ (affine_stage_map S j).support →
      x ∈ Set.range ⇑(S.stage_morphism j).base ∨ ∃ E ∈ S.boundary_1 j, x ∈ E.support)
    (uniform_intermediate_valuation_condition_1 : ∀ j ≤ S.sum_nat_abs_coeff_le, ∀ C ∈ irreducibleComponents ↥(S.indexed_scheme j), ∀ E ∈ S.boundary_1 j,
      ¬ (⇑(S.stage_morphism j).base '' C ⊆
        ((E.support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate j)) : Set ↥(S.hom_congruence_of_trace_nondegenerate j)))) :
    S.global_resolution_property := by
  intro i hi
  have h_loc_11437 : AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate i) := hN i hi.le
  have h_loc_24046 : TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate i) := inferInstance
  have h_mem_1609 : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i) :=
    S.indexed_scheme_noetherian i h_loc_24046
  have h_le_761 : AlgebraicGeometry.Smooth
      ((S.stage_ideal_sheaf_2 i).subschemeι ≫ S.stage_structure_morphism i) := S.initial_embedded_data.smooth_tower_center i hi
  have h_loc_863 : AlgebraicGeometry.IsReduced (S.stage_ideal_sheaf_2 i).subscheme :=
    is_reduced_of_smooth_over_field ((S.stage_ideal_sheaf_2 i).subschemeι ≫ S.stage_structure_morphism i) h_le_761
  have h_loc_12515 : TopologicalSpace.NoetherianSpace ↥(S.stage_ideal_sheaf_2 i).subscheme := inferInstance
  have h_loc_4367 : Set.range ⇑(S.stage_morphism i).base
      = (((S.stage_ideal_sheaf_3 i).support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i))
          : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
    rw [S.stage_morphism_eq_subscheme_inclusion i]
    exact range_subscheme_inclusion_eq_support _
  have h_loc_6643 : Set.range ⇑((S.stage_ideal_sheaf_2 i).subschemeι).base
      = (((S.stage_ideal_sheaf_2 i).support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i))
          : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) :=
    range_subscheme_inclusion_eq_support _
  have hdom : ∀ x : ↥(S.stage_ideal_sheaf_2 i).subscheme,
      IsDomain (((S.stage_ideal_sheaf_2 i).subscheme).presheaf.stalk x) := fun x =>
    stalk_is_domain_of_smooth_1 ((S.stage_ideal_sheaf_2 i).subschemeι ≫ S.stage_structure_morphism i) h_le_761 x
  have h_loc_7582 : ⇑(S.stage_morphism i).base '' S.indexed_scheme_locus i
      ⊆ Set.range ⇑((S.stage_ideal_sheaf_2 i).subschemeι).base := by
    rw [h_loc_6643]
    exact S.stage_locus_subset_support i
  have h_loc_21191 : IsClosed (Set.range ⇑(S.stage_morphism i).base ∪
      ⋃ E ∈ S.boundary_1 i,
        ((E.support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i)) : Set ↥(S.hom_congruence_of_trace_nondegenerate i))) := by
    refine IsClosed.union ?_ ?_
    · rw [h_loc_4367]
      exact ((S.stage_ideal_sheaf_3 i).support).2
    · exact Set.Finite.isClosed_biUnion (S.boundary_1 i).finite_toSet (fun E _ => (E.support).2)
  have hcomp : ∀ C ∈ S.stage_subsets i,
      ⇑((S.stage_ideal_sheaf_2 i).subschemeι).base ⁻¹' (⇑(S.stage_morphism i).base '' C)
        ∈ irreducibleComponents ↥(S.stage_ideal_sheaf_2 i).subscheme := by
    intro C hC
    obtain ⟨h_loc_24457, h_subset_78⟩ := (S.center_image_subset_support i C).mp hC
    have h_loc_2541 : IsIrreducible (⇑(S.stage_morphism i).base '' C) :=
      h_loc_24457.1.image _ ((S.stage_morphism i).continuous).continuousOn
    have h_loc_23299 : ⇑(S.stage_morphism i).base '' C
        ⊆ Set.range ⇑((S.stage_ideal_sheaf_2 i).subschemeι).base := by
      rw [h_loc_6643]
      exact h_subset_78
    refine ⟨irreducible_preimage_of_embedding
      ((S.stage_ideal_sheaf_2 i).subschemeι.isEmbedding) h_loc_2541 h_loc_23299, ?_⟩
    intro s hs hKs
    have h_le_8500 : ⇑((S.stage_ideal_sheaf_2 i).subschemeι).base ''
        (⇑((S.stage_ideal_sheaf_2 i).subschemeι).base ⁻¹' (⇑(S.stage_morphism i).base '' C))
        = ⇑(S.stage_morphism i).base '' C := Set.image_preimage_eq_of_subset h_loc_23299
    have h_irred_44 : IsIrreducible (closure (⇑((S.stage_ideal_sheaf_2 i).subschemeι).base '' s)) :=
      (hs.image _ (((S.stage_ideal_sheaf_2 i).subschemeι).continuous).continuousOn).closure
    have h_loc_4409 : ⇑(S.stage_morphism i).base '' C
        ⊆ closure (⇑((S.stage_ideal_sheaf_2 i).subschemeι).base '' s) := by
      rw [← h_le_8500]
      exact (Set.image_mono hKs).trans subset_closure
    have h_loc_4131 : ⇑((S.stage_ideal_sheaf_2 i).subschemeι).base '' s
        ⊆ Set.range ⇑(S.stage_morphism i).base ∪
          ⋃ E ∈ S.boundary_1 i,
            ((E.support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i)) : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
      intro z hz
      obtain ⟨w, -, rfl⟩ := hz
      have h1 : ⇑((S.stage_ideal_sheaf_2 i).subschemeι).base w ∈ (S.stage_ideal_sheaf_2 i).support := by
        have h0 : ⇑((S.stage_ideal_sheaf_2 i).subschemeι).base w
            ∈ (((S.stage_ideal_sheaf_2 i).support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i))
                : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
          rw [← h_loc_6643]
          exact Set.mem_range_self w
        exact h0
      have h2 : ⇑((S.stage_ideal_sheaf_2 i).subschemeι).base w ∈ (affine_stage_map S i).support :=
        support_subset_of_nonneg_le (affine_embedding_ideal_at_index S i hi) _ h1
      rcases hsupp i hi.le _ h2 with hA | ⟨E, hE, hxE⟩
      · exact Or.inl hA
      · exact Or.inr (Set.mem_biUnion hE hxE)
    have h_loc_4425 : closure (⇑((S.stage_ideal_sheaf_2 i).subschemeι).base '' s)
        ⊆ Set.range ⇑(S.stage_morphism i).base ∪
          ⋃ E ∈ S.boundary_1 i,
            ((E.support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i)) : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) :=
      (IsClosed.closure_subset_iff h_loc_21191).mpr h_loc_4131
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp h_irred_44.2 _ _
        (by rw [h_loc_4367]; exact ((S.stage_ideal_sheaf_3 i).support).2)
        (Set.Finite.isClosed_biUnion (S.boundary_1 i).finite_toSet (fun E _ => (E.support).2))
        h_loc_4425 with h_mem_2233 | h_mem_2233
    · have hG := h_loc_24457.2
        (irreducible_preimage_of_embedding ((S.stage_morphism i).isEmbedding) h_irred_44 h_mem_2233)
        (fun z hz => h_loc_4409 (Set.mem_image_of_mem _ hz))
      have h_mem_2065 : closure (⇑((S.stage_ideal_sheaf_2 i).subschemeι).base '' s)
          ⊆ ⇑(S.stage_morphism i).base '' C := by
        rw [← Set.image_preimage_eq_of_subset h_mem_2233]
        exact Set.image_mono hG
      intro z hz
      exact h_mem_2065 (subset_closure (Set.mem_image_of_mem _ hz))
    · obtain ⟨E, hE, hFE⟩ := irreducible_subset_finite_closed_union h_irred_44
        (fun E : (S.hom_congruence_of_trace_nondegenerate i).IdealSheafData =>
          ((E.support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i)) : Set ↥(S.hom_congruence_of_trace_nondegenerate i)))
        (S.boundary_1 i) (fun E _ => (E.support).2) h_mem_2233
      exact ((uniform_intermediate_valuation_condition_1 i hi.le C h_loc_24457 E hE) (h_loc_4409.trans hFE)).elim
  have h_loc_16014 : ⇑((S.stage_ideal_sheaf_2 i).subschemeι).base ⁻¹'
      (⇑(S.stage_morphism i).base '' S.indexed_scheme_locus i)
      = ⋃₀ ((fun C : Set ↥(S.indexed_scheme i) =>
          ⇑((S.stage_ideal_sheaf_2 i).subschemeι).base ⁻¹' (⇑(S.stage_morphism i).base '' C))
            '' S.stage_subsets i) := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ := hz
      rw [S.indexed_locus_eq_union i] at hw
      obtain ⟨C, hC, h_loc_23529⟩ := hw
      exact ⟨_, ⟨C, hC, rfl⟩, ⟨w, h_loc_23529, hwz⟩⟩
    · intro hz
      obtain ⟨t, ⟨C, hC, rfl⟩, hzt⟩ := hz
      obtain ⟨w, h_loc_23529, hwz⟩ := hzt
      refine ⟨w, ?_, hwz⟩
      rw [S.indexed_locus_eq_union i]
      exact ⟨C, hC, h_loc_23529⟩
  have h_loc_6690 : IsOpen (⇑((S.stage_ideal_sheaf_2 i).subschemeι).base ⁻¹'
      (⇑(S.stage_morphism i).base '' S.indexed_scheme_locus i)) := by
    rw [h_loc_16014]
    refine open_union_disjoint_components _ ?_
    · intro integral_matrix_candidates h_le_7113 W hW h_arg_12120
      obtain ⟨C, hC, rfl⟩ := h_le_7113
      rw [Set.disjoint_left]
      intro z coordinate_height_bound_one hz2
      have h_loc_1868 := component_eq_of_common_point _ hdom (hcomp C hC) hW coordinate_height_bound_one hz2
      refine h_arg_12120 ?_
      rw [← h_loc_1868]
      exact ⟨C, hC, rfl⟩
  have h_loc_18108 : Topology.IsClosedEmbedding ⇑(S.stage_morphism i).base := by
    refine ⟨(S.stage_morphism i).isEmbedding, ?_⟩
    rw [h_loc_4367]
    exact ((S.stage_ideal_sheaf_3 i).support).2
  have h_loc_363 : IsClosed (⇑((S.stage_ideal_sheaf_2 i).subschemeι).base ⁻¹'
      (⇑(S.stage_morphism i).base '' S.indexed_scheme_locus i)) :=
    (h_loc_18108.isClosedMap _ (S.is_closed_stage_locus i)).preimage
      ((S.stage_ideal_sheaf_2 i).subschemeι).continuous
  obtain ⟨U, h_loc_18489⟩ : ∃ U : ((S.stage_ideal_sheaf_2 i).subscheme).Opens,
      (U : Set ↥(S.stage_ideal_sheaf_2 i).subscheme)
        = ⇑((S.stage_ideal_sheaf_2 i).subschemeι).base ⁻¹'
          (⇑(S.stage_morphism i).base '' S.indexed_scheme_locus i) :=
    ⟨⟨_, h_loc_6690⟩, rfl⟩
  have h_mem_692 : IsClosed ((U : Set ↥(S.stage_ideal_sheaf_2 i).subscheme)) := by
    rw [h_loc_18489]
    exact h_loc_363
  have : AlgebraicGeometry.IsClosedImmersion U.ι :=
    Scheme.Opens.closed_immersion_of_clopen U h_mem_692
  have : AlgebraicGeometry.IsReduced (S.stage_ideal_3 i).subscheme := by
    rw [S.stage_ideal_eq_vanishing_ideal i]
    exact Scheme.IdealSheafData.vanishing_subscheme_reduced _ _
  have h_loc_17683 : Set.range ⇑(S.stage_structure_map_1 i).base = S.indexed_scheme_locus i := by
    have h1 : Set.range ⇑(S.stage_structure_map_1 i).base
        = (((S.stage_ideal_3 i).support : TopologicalSpace.Closeds ↥(S.indexed_scheme i))
            : Set ↥(S.indexed_scheme i)) := range_subscheme_inclusion_eq_support _
    rw [h1, S.stage_ideal_eq_vanishing_ideal i, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      S.closed_locus_coe i]
  have hrf : Set.range ⇑(S.stage_structure_map_1 i ≫ S.stage_morphism i).base
      = ⇑(S.stage_morphism i).base '' S.indexed_scheme_locus i := by
    rw [Scheme.Hom.range_comp_base_1, h_loc_17683]
  have h_loc_5218 : Set.range ⇑U.ι.base = (U : Set ↥(S.stage_ideal_sheaf_2 i).subscheme) := U.range_ι
  have h_loc_21209 : Set.range ⇑(U.ι ≫ (S.stage_ideal_sheaf_2 i).subschemeι).base
      = ⇑(S.stage_morphism i).base '' S.indexed_scheme_locus i := by
    rw [Scheme.Hom.range_comp_base_1, h_loc_5218, h_loc_18489]
    exact Set.image_preimage_eq_of_subset h_loc_7582
  obtain ⟨e, he⟩ := reduced_closed_immersion_of_range_eq (S.stage_structure_map_1 i ≫ S.stage_morphism i)
    (U.ι ≫ (S.stage_ideal_sheaf_2 i).subschemeι) (hrf.trans h_loc_21209.symm)
  exact ⟨U, h_mem_692, e, he⟩

private theorem affine_model_of_reduced_scheme (A : scheme_data_type.{u})
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] :
    (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).global_resolution_property := by
  have hN := affine_embedding_of_scheme_data_1 A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex
  have h_lt_482 :
      IsClosed (Set.range ⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_morphism 0).base) := by
    rw [(AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_morphism_eq_subscheme_inclusion 0, range_subscheme_inclusion_eq_support]
    exact (((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_ideal_sheaf_3 0).support).2
  have heq : affine_stage_map (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) 0
      = Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range ⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_morphism 0).base, h_lt_482⟩ :
          TopologicalSpace.Closeds ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).hom_congruence_of_trace_nondegenerate 0)) :=
    dual_number_valuation_condition.initial_ideal_eq_vanishing
      (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) A h_lt_482
  have hbase : ∀ x : ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).hom_congruence_of_trace_nondegenerate 0),
      x ∈ (affine_stage_map (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) 0).support →
        x ∈ Set.range ⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_morphism 0).base := by
    intro x hx
    rw [heq] at hx
    exact mem_of_mem_vanishing_support _ x hx
  refine affine_embedding_resolution_of_bound _ hN (affine_embedding_of_uniform_bound _ hN hbase) ?_
  intro j hj C hC E hE
  exact dual_number_valuation_condition.assembled_model_component_boundary
    (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) A j hj C hC E hE

theorem smoothness_criterion (A : scheme_data_type.{u})
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) :
    scheme_invariance_condition A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _ i hi
  obtain ⟨T, h_mem_910, e, he⟩ := affine_model_of_reduced_scheme A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex i hi
  have h_loc_10494 : AlgebraicGeometry.Smooth
      (((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_ideal_sheaf_2 i).subschemeι
        ≫ (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_morphism i) :=
    (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).initial_embedded_data.smooth_tower_center i hi
  have : AlgebraicGeometry.IsClosedImmersion T.ι :=
    Scheme.Opens.closed_immersion_of_clopen T h_mem_910
  have key := congrArg
    (fun m => m ≫ (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_morphism i) he
  simp only [Category.assoc] at key
  rw [← key]
  infer_instance

theorem smooth_locus_condition (A : scheme_data_type.{u})
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) :
    scheme_invariance_criterion A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _
  exact affine_model_of_reduced_scheme A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex

end SchemeGeometry_7

end
