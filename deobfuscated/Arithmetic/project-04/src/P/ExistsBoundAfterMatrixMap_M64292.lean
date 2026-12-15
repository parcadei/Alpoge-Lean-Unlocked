import R.SchemeSectionProperty_M68094
import P.PolynomialRelationCondition_M53518

noncomputable section

open CategoryTheory AlgebraicGeometry SchemeGeometry_7

namespace w_arith.Hyperbolic_1.Log_1

theorem iterate_syzygy_pair_preserves_predicate : height_growth_condition := by
  obtain ⟨R, hR, -, -⟩ := scheme_section_property.{0}
  exact ⟨R, hR⟩

namespace SchemeMorphism_2

def ideal_sheaf_condition {X : Scheme.{0}} (Q : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ V : X.affineOpens, x ∈ V.1 ∧ ∃ g : Γ(X, V.1), Q.ideal V = Ideal.span {g}

theorem exists_affine_open_subset_1 {X : Scheme.{0}} {x : X} {O : X.Opens} (hx : x ∈ O) :
    ∃ W : X.affineOpens, x ∈ W.1 ∧ W.1 ≤ O := by
  obtain ⟨U, hU, hxU, h_mem_1740⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X) hx
  exact ⟨⟨U, hU⟩, hxU, h_mem_1740⟩

theorem principal_ideal_restrict {X : Scheme.{0}} (Q : X.IdealSheafData) {V W : X.affineOpens}
    (h : W.1 ≤ V.1) {g : Γ(X, V.1)} (hg : Q.ideal V = Ideal.span {g}) :
    ∃ g' : Γ(X, W.1), Q.ideal W = Ideal.span {g'} := by
  have e := Scheme.IdealSheafData.comap_ideal_affine Q (𝟙 X) V W h
  rw [Scheme.IdealSheafData.comap_id, hg, Ideal.map_span, Set.image_singleton] at e
  exact ⟨_, e⟩

theorem top_ideal_sheaf_condition_1 (X : Scheme.{0}) : ideal_sheaf_condition (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨V, hV⟩ := Scheme.exists_affine_open_mem x
  exact ⟨V, hV, 1, by rw [Ideal.span_singleton_one, Scheme.IdealSheafData.ideal_top]; rfl⟩

theorem ideal_sheaf_condition_of_local_condition {X : Scheme.{0}} {Q : X.IdealSheafData}
    (h : ideal_sheaf_condition_3 Q) : ideal_sheaf_condition Q := by
  intro x
  obtain ⟨U, f, hx, -, hf⟩ := h x
  exact ⟨U, hx, f, hf⟩

theorem ideal_sheaf_condition.mul {X : Scheme.{0}} {Q R : X.IdealSheafData} (hQ : ideal_sheaf_condition Q)
    (hR : ideal_sheaf_condition R) : ideal_sheaf_condition (Q * R) := by
  intro x
  obtain ⟨V₁, hx₁, g₁, h₁⟩ := hQ x
  obtain ⟨V₂, hx₂, g₂, h₂⟩ := hR x
  obtain ⟨W, hxW, hW⟩ := exists_affine_open_subset_1 (show x ∈ V₁.1 ⊓ V₂.1 from ⟨hx₁, hx₂⟩)
  obtain ⟨a, ha⟩ := principal_ideal_restrict Q (hW.trans inf_le_left) h₁
  obtain ⟨b, hb⟩ := principal_ideal_restrict R (hW.trans inf_le_right) h₂
  refine ⟨W, hxW, a * b, ?_⟩
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ha, hb,
    Ideal.span_singleton_mul_span_singleton]

theorem ideal_sheaf_condition.exi_108 {X Y : Scheme.{0}} {Q : Y.IdealSheafData} (hQ : ideal_sheaf_condition Q)
    (f : X ⟶ Y) : ideal_sheaf_condition (Q.comap f) := by
  intro x
  obtain ⟨V, hxV, g, hg⟩ := hQ (f x)
  obtain ⟨W, hxW, hW⟩ := exists_affine_open_subset_1 (show x ∈ f ⁻¹ᵁ V.1 from hxV)
  have e := Scheme.IdealSheafData.comap_ideal_affine Q f V W hW
  rw [hg, Ideal.map_span, Set.image_singleton] at e
  exact ⟨W, hxW, _, e⟩

theorem local_condition_of_admissible_center {X : Scheme.{0}} [IsReduced X] {Q : X.IdealSheafData}
    (hQ : ideal_sheaf_condition Q) (hnz : is_admissible_center Q) : ideal_sheaf_condition_3 Q := by
  intro x
  obtain ⟨V, hxV, g, hg⟩ := hQ x
  refine ⟨V, g, hxV, ?_, hg⟩
  have key : ∀ h : Γ(X, V.1), h * g = 0 → h = 0 := by
    intro h hh
    rw [← AlgebraicGeometry.basicOpen_eq_bot_iff]
    by_contra eva_108
    obtain ⟨y, hy⟩ : ∃ y, y ∈ X.basicOpen h := by
      by_contra hc
      apply eva_108
      ext z
      exact ⟨fun hz => (hc ⟨z, hz⟩).elim, fun hz => hz.elim⟩
    have hsub : ((X.basicOpen h : X.Opens) : Set X) ⊆ (Q.support : Set X) := by
      intro z hz
      have hzV : z ∈ V.1 := X.basicOpen_le h hz
      rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem hzV, hg,
        Scheme.mem_zeroLocus_iff]
      intro f hf hzf
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hf
      rw [Scheme.basicOpen_mul] at hzf
      have h1 : z ∈ X.basicOpen (h * g) := by
        rw [Scheme.basicOpen_mul]
        exact ⟨hz, hzf.2⟩
      rw [hh, Scheme.basicOpen_zero] at h1
      exact h1
    have hC := irreducibleComponent_mem_irreducibleComponents y
    apply hnz _ hC
    intro c hc
    by_contra h_loc_16318
    obtain ⟨z, -, h_mem_1253, h_loc_12673⟩ := hC.1.isPreirreducible _ _ (X.basicOpen h).isOpen
      (Q.support.isClosed.isOpen_compl) ⟨y, mem_irreducibleComponent, hy⟩ ⟨c, hc, h_loc_16318⟩
    exact h_loc_12673 (hsub h_mem_1253)
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun h hh => key h (by rw [mul_comm]; exact hh), key⟩

theorem preimage_support_subset_transform_union_center {X X₁ : Scheme.{0}} [IsNoetherian X₁] (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    π ⁻¹' (D.support : Set X) ⊆
      ((transform_ideal_sheaf π Z D).support : Set X₁) ∪ ((Z.comap π).support : Set X₁) := by
  intro y hy
  by_cases h_loc_17408 : y ∈ (Z.comap π).support
  · exact Or.inr h_loc_17408
  · left
    have hyU : y ∈ ideal_preimage_open π Z := by
      rw [← SetLike.mem_coe, ideal_preimage_open_carrier]
      exact h_loc_17408
    have h1 : (⟨y, hyU⟩ : (ideal_preimage_open π Z).toScheme) ∈
        ((D.comap π).comap (ideal_preimage_open π Z).ι).support := by
      exact Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr
        (Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr hy)
    rw [← comap_open_restriction π Z D] at h1
    exact Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp h1

theorem support_prod_eq_union {X : Scheme.{0}} (L : List X.IdealSheafData) :
    (L.prod.support : Set X) = ⋃ D ∈ L, (D.support : Set X) := by
  induction L with
  | nil =>
      simp [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
  | cons D L ih =>
      rw [List.prod_cons, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup, ih]
      simp

theorem radical_condition_of_comap {W Y : Scheme.{0}} (φ : Y ⟶ W) [IsIso φ] (D : W.IdealSheafData)
    (h : ideal_sheaf_condition_2 (D.comap φ).radical) : ideal_sheaf_condition_2 D.radical := by
  have e : D.radical.comap φ = (D.comap φ).radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := D),
      comap_vanishing_ideal,
      ← Scheme.IdealSheafData.vanishingIdeal_support (I := D.comap φ)]
    congr 1
    apply SetLike.ext'
    ext z
    rw [coe_closed_preimage]
    exact Scheme.IdealSheafData.mem_support_comap_of_mem_support.symm
  refine ideal_sheaf_condition_2.ideal_sheaf_condition_of_open_cover _ (fun _ : PUnit.{1} => Y) (fun _ => φ)
    (fun _ => inferInstance) ?_ (fun _ => by rw [e]; exact h)
  intro x
  refine ⟨PUnit.unit, (inv φ) x, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
  rfl

theorem radical_condition_of_boundary_product {k : Type} [Field k] {W : Scheme.{0}} (p : W ⟶ Spec (CommRingCat.of k))
    [Smooth p] (E : List W.IdealSheafData) (hE : ideal_sheaves_over_field p E) : ideal_sheaf_condition_2 E.prod.radical := by
  have int_109 : boundary_resolution_condition p (⊥ : W.IdealSheafData) E := by
    intro x _
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.2 x
    refine ⟨U, hxU, m, c, a, ∅, h1, h2, h3, ?_⟩
    rw [restrict_ideal_sheaf_eq_comap_1, EtaleCoordinateChart.coordinate_ideal_eq_comap, coordinate_ideal_sheaf_empty]
    simp
  haveI : IsIso (⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι := by
    rw [← Scheme.topIso_hom]
    infer_instance
  have hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents
      ↥(⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).toScheme,
      ¬ (((⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι ≫
        (⊥ : W.IdealSheafData).subschemeι).base '' C ⊆ (D.support : Set W)) := by
    intro D hD C hC h_loc_2541
    have hc : ideal_sheaf_condition_3 (D.comap (asIso ((⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι ≫
        (⊥ : W.IdealSheafData).subschemeι)).hom) :=
      (hE.1 D hD).1.marked_ideal_transform_iso _
    apply hc.irreducible_component_not_subset_support hC
    intro c h_loc_19548
    exact Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr (h_loc_2541 ⟨c, h_loc_19548, rfl⟩)
  have h := scheme_ideal_sheaf_criterion k W p E ⊥ hE int_109 ⊤
    (by rw [TopologicalSpace.Opens.coe_top]; exact isClosed_univ) hcomp
  exact radical_condition_of_comap _ _ h

end SchemeMorphism_2

open SchemeMorphism_2 in
theorem ideal_character_condition_holds : ideal_character_condition := by
  intro k _ _ X f _ _ _ J blo_104
  haveI : IsNoetherian X := noetherian_of_quasi_compact_locally_finite_type f
  have h_loc_3793 : (J.support : Set X) ≠ Set.univ := by
    intro h
    apply blo_104
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    exact SetLike.ext' (by rw [h, TopologicalSpace.Closeds.coe_top])
  have hnz : is_admissible_center J := admissible_center_of_support_ne_univ J h_loc_3793
  have hE : ideal_sheaves_over_field f ([] : List X.IdealSheafData) := ideal_sheaves_nil_of_smooth_1 f
  let s := base_scheme_2.{0} k X f J hnz [] hE
  have htop : s.ideal s.length = ⊤ :=
    smooth_pushforward_base.final_ideal_eq_top k X f J hnz [] hE
  let U₀ : X.Opens := J.support.compl
  have inv : ∀ i, i ≤ s.length → ∃ Q : (s.extend_by_product i).IdealSheafData,
      J.comap (s.structure_morphism_to_spec i) = Q * s.ideal i ∧ ideal_sheaf_condition Q ∧
      is_admissible_center (J.comap (s.structure_morphism_to_spec i)) ∧
      (Q.support : Set (s.extend_by_product i)) ⊆ ⋃ D ∈ s.boundary i, (D.support : Set (s.extend_by_product i)) ∧
      (⋃ D ∈ s.boundary i, (D.support : Set (s.extend_by_product i))) ⊆
        (s.structure_morphism_to_spec i) ⁻¹' (J.support : Set X) ∧
      ∃ g : U₀.toScheme ⟶ s.extend_by_product i, g ≫ s.structure_morphism_to_spec i = U₀.ι := by
    intro i
    induction i with
    | zero =>
        intro _
        refine ⟨⊤, ?_, top_ideal_sheaf_condition_1 _, ?_, ?_, ?_, ?_⟩
        · rw [s.eq_zero_of_pderiv_closed, Scheme.IdealSheafData.top_mul]
        · rw [BlowupSequence_1.structure_morphism_zero]
          exact admissible_center_comap_iso s.isoZero J hnz
        · simp [Scheme.IdealSheafData.support_top]
        · rw [s.boundary_zero]
          simp
        · refine ⟨U₀.ι ≫ s.isoZero.inv, ?_⟩
          rw [BlowupSequence_1.structure_morphism_zero, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    | succ i ih =>
        intro hi
        have hlt : i < s.length := hi
        obtain ⟨Q, hQ, h_arg_4406, h_arg_10561, h_loc_7348, h_loc_13168, g, hg⟩ := ih hlt.le
        haveI : IsNoetherian (s.extend_by_product (i + 1)) := s.is_noetherian_extend_by_product (i + 1) hi
        have hb : ideal_morphism_condition (s.transition_map i) (s.center i) := s.toBlowupSequence_1.transition_is_blowup i hlt
        have hcomp : J.comap (s.structure_morphism_to_spec (i + 1)) =
            (J.comap (s.structure_morphism_to_spec i)).comap (s.transition_map i) := by
          rw [BlowupSequence_1.structure_morphism_succ_1, Scheme.IdealSheafData.comap_comp]
        have h_loc_19782 : ((s.center i).support : Set (s.extend_by_product i)) ⊆
            (s.structure_morphism_to_spec i) ⁻¹' (J.support : Set X) := by
          intro y hy
          have h1 : y ∈ (s.ideal i).support :=
            Scheme.IdealSheafData.support_antitone (s.center_admissible i hlt) hy
          have h2 : y ∈ (J.comap (s.structure_morphism_to_spec i)).support := by
            rw [hQ, ← SetLike.mem_coe, Scheme.IdealSheafData.support_mul,
              TopologicalSpace.Closeds.coe_sup]
            exact Or.inr h1
          exact Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp h2
        refine ⟨Q.comap (s.transition_map i) * pullback_ideal_sheaf (s.transition_map i) (s.center i),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hcomp, hQ, Scheme.IdealSheafData.ideal_sheaf_comap_mul, ← s.boundary_index_lt_1 i hlt, mul_assoc]
        · exact (h_arg_4406.exi_108 _).mul
            (ideal_sheaf_condition_of_local_condition (pullback_ideal_sheaf_condition hb))
        · rw [hcomp]
          exact admissible_transform_of_factorization scheme_ideal_principle
            (s.transition_map i) (s.center i) hb 0 _ _ (by rw [pow_zero, one_mul]) h_arg_10561
        · intro y hy
          rw [SetLike.mem_coe, ← SetLike.mem_coe, Scheme.IdealSheafData.support_mul,
            TopologicalSpace.Closeds.coe_sup, Set.mem_union] at hy
          rw [s.local_index_lt i hlt]
          have h_loc_16384 : pullback_ideal_sheaf (s.transition_map i) (s.center i) ∈
              (s.boundary i).map (transform_ideal_sheaf (s.transition_map i) (s.center i)) ++
                [pullback_ideal_sheaf (s.transition_map i) (s.center i)] :=
            List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
          rcases hy with hy | hy
          · have hy' : s.transition_map i y ∈ ⋃ D ∈ s.boundary i, (D.support : Set (s.extend_by_product i)) :=
              h_loc_7348 (Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp hy)
            obtain ⟨D, hD, h_mem_1263⟩ := Set.mem_iUnion₂.mp hy'
            rcases preimage_support_subset_transform_union_center (s.transition_map i) (s.center i) D h_mem_1263 with h | h
            · exact Set.mem_iUnion₂.mpr ⟨_, List.mem_append.mpr
                (Or.inl (List.mem_map.mpr ⟨D, hD, rfl⟩)), h⟩
            · exact Set.mem_iUnion₂.mpr ⟨_, h_loc_16384, h⟩
          · exact Set.mem_iUnion₂.mpr ⟨_, h_loc_16384, hy⟩
        · rw [s.local_index_lt i hlt]
          intro y hy
          obtain ⟨D', hD', h_lt_582⟩ := Set.mem_iUnion₂.mp hy
          rw [BlowupSequence_1.structure_morphism_succ_1, Set.mem_preimage, Scheme.Hom.comp_apply]
          rcases List.mem_append.mp hD' with hD' | hD'
          · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hD'
            have h1 := IdealSheafTower.transform_support_subset_preimage (s.transition_map i)
              (s.center i) D h_lt_582
            exact h_loc_13168 (Set.mem_iUnion₂.mpr ⟨D, hD, h1⟩)
          · rw [List.mem_singleton] at hD'
            subst hD'
            rw [ideal_sheaf_pullback_eq_comap] at h_lt_582
            exact h_loc_19782 (Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp h_lt_582)
        · have h_loc_15986 : (s.center i).comap g = ⊤ := by
            rw [Scheme.IdealSheafData.eq_top_iff_support_empty]
            ext u
            simp only [Set.mem_empty_iff_false, iff_false]
            intro hu
            have h1 := h_loc_19782 (Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp hu)
            have h2 : s.structure_morphism_to_spec i (g u) = U₀.ι u := by
              rw [← Scheme.Hom.comp_apply, hg]
            rw [Set.mem_preimage, h2] at h1
            exact u.2 h1
          have h_loc_21380 : ideal_sheaf_condition_3 ((s.center i).comap g) := by
            rw [h_loc_15986]
            exact top_ideal_sheaf_condition _
          obtain ⟨h', hh', -⟩ := hb.2 U₀.toScheme g h_loc_21380
          refine ⟨h', ?_⟩
          rw [BlowupSequence_1.structure_morphism_succ_1, ← Category.assoc, hh', hg]
  obtain ⟨Q, hQ, h_arg_4406, h_arg_1889, h_loc_7348, h_loc_13168, g, -⟩ := inv s.length le_rfl
  rw [htop, Scheme.IdealSheafData.mul_top] at hQ
  have eval2_smul_of_is_homogeneous : Smooth (s.toBlowupSequence_1.terminal_tower_map ≫ f) := by
    have := s.smooth_blowup_stage s.length le_rfl
    rwa [MarkedBlowupSequence.structure_map_eq_comp, ← BlowupSequence_1.terminal_tower_map_eq_structure_morphism] at this
  haveI : IsReduced s.toBlowupSequence_1.top := is_reduced_of_smooth_over_field _ eval2_smul_of_is_homogeneous
  have hB : ideal_sheaves_over_field (s.toBlowupSequence_1.terminal_tower_map ≫ f) (s.boundary s.length) := by
    have := s.boundary_over_field_at_each_step hE s.length le_rfl
    rwa [MarkedBlowupSequence.structure_map_eq_comp, ← BlowupSequence_1.terminal_tower_map_eq_structure_morphism] at this
  refine ⟨s.toBlowupSequence_1, ?_, eval2_smul_of_is_homogeneous, ?_, ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x : X, x ∉ (J.support : Set X) := by
      by_contra hc
      push_neg at hc
      exact h_loc_3793 (Set.eq_univ_of_forall hc)
    exact ⟨g ⟨x, hx⟩⟩
  · rw [BlowupSequence_1.terminal_tower_map_eq_structure_morphism, hQ]
    refine local_condition_of_admissible_center h_arg_4406 ?_
    rw [← hQ]
    exact h_arg_1889
  · have hsupp : (((s.boundary s.length).prod).support : Set s.toBlowupSequence_1.top) =
        s.toBlowupSequence_1.terminal_tower_map ⁻¹' (J.support : Set X) := by
      rw [support_prod_eq_union, BlowupSequence_1.terminal_tower_map_eq_structure_morphism]
      refine Set.Subset.antisymm h_loc_13168 ?_
      intro y hy
      apply h_loc_7348
      have h1 : y ∈ (J.comap (s.structure_morphism_to_spec s.length)).support :=
        Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr hy
      rwa [hQ] at h1
    rw [preimage_ideal_eq_radical _ _ _ hsupp]
    exact radical_condition_of_boundary_product _ _ hB

end w_arith.Hyperbolic_1.Log_1
