import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.OrderLocusSubsetSupport_M99909
import R.NonemptyOrderLocus_M10459
import R.IdealSheafMulMono_M23363
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsAlgebraicallyClosedLift_M67285
import R.MarkedTransformMono_M09352
import R.MarkedIdealReductionOfTwoLe_M44920
import R.EventuallySiegelFamilyEstimate_M44529
import R.AdmissibleNonemptyCenter_M37079
import R.EventuallySiegelFamilyEstimate_M11996
import R.CubicSplittingHeightTransfer_M17238
import R.FiniteTypeSchemeReduction_M23214
import R.ProjectionLocallyOfFiniteType_M62783
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.EmptyOrderLocusComap_M47902
import R.ProperCenterCondition_M47130
import R.MarkedSchemePrinciple_M19093
import R.ProperCenterBoundaryCompatibility_M89651
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem marked_ideal_reduction_congr {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N N' : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z Z' : W.IdealSheafData} (hp : p = p') (hN : N = N') (int_109 : Z = Z')
    (h : MarkedIdealReduction W p N μ Mem Z) : MarkedIdealReduction W p' N' μ Mem Z' := by
  subst hp
  subst hN
  subst int_109
  exact h

private theorem marked_transform_congr_mult {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m m' : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (hm : m = m') (h : MarkedIdealTransform W p I m Mem Z) :
    MarkedIdealTransform W p I m' Mem Z := by
  subst hm
  exact h

private theorem tower_boundary_member {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealSheafTowerWithProjections p I m E) (i : ℕ) (J : (s.obj i).IdealSheafData)
    (blo_104 : J ∈ s.boundary i) (x : ↥(s.obj i))
    (hx : x ∈ (J.support : Set ↥(s.obj i))) : x ∈ (s.exp_bound_of_based_comparison i).marked_scheme_locus := by
  refine (MarkedScheme.mem_boundary_iff_exists (s.exp_bound_of_based_comparison i) x).2 ⟨J, ?_, hx⟩
  rw [IdealSheafTowerWithProjections.stage_boundary]
  exact blo_104

private theorem get_zero_of_cons {α : Type _} (l : List α) (a : α) (L : List α)
    (hl : l = a :: L) (h0 : 0 < l.length) : l.get ⟨0, h0⟩ = a := by
  subst hl
  rfl

private theorem get_mem_tail_of_ne_zero {α : Type _} (l : List α) (a : α) (L : List α)
    (hl : l = a :: L) (idx : Fin l.length) (hidx : (idx : ℕ) ≠ 0) : l.get idx ∈ L := by
  subst hl
  obtain ⟨n, hn⟩ := idx
  cases n with
  | zero => exact absurd rfl hidx
  | succ m =>
      have hm : m < L.length := by simpa using hn
      show L.get ⟨m, hm⟩ ∈ L
      simp

private theorem boundary_sequence_congr {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealBoundarySequence p I m E) (I' : X.IdealSheafData) (m' : ℕ)
    (hI : I' = I) (hm : m' = m) (i : ℕ) (hi : i ≤ s.length) :
    (SchemeTowerOver.to_scheme_tower s.toBlowupSequence_1).ideal_transform_tower I' m' i = s.ideal i := by
  subst hI
  subst hm
  exact IdealSheafTowerWithProjections.compatible_tower_step s i hi

private theorem marked_ideal_data_congr_1 {k : Type u} [Field k] {X : Scheme.{u}}
    (p p' : X ⟶ Spec (CommRingCat.of k))
    (hfp : LocallyOfFiniteType p) (h_finite_100 : LocallyOfFiniteType p')
    {A A' H H' : X.IdealSheafData} {μ μ' : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H') (hμ : μ = μ')
    (hyp : @ideal_sheaf_order_condition_1 k _ X p hfp A μ H) :
    @ideal_sheaf_order_condition_1 k _ X p' h_finite_100 A' μ' H' := by
  subst hp
  subst hA
  subst hH
  subst hμ
  exact hyp

private theorem relative_filtration_one {k : Type u} [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (hfp : LocallyOfFiniteType p)
    (I : X.IdealSheafData) (m : ℕ) (hm : m = 1) :
    @SchemeGeometry_7.relative_ideal_filtration k _ _ X p hfp I m = I := by
  subst hm
  exact SchemeGeometry_7.relative_ideal_filtration_one k p I

private theorem bounded_order_one_boundary (h_loc_6437 : ProperCenterCondition.{u}) (S : SchemeOverField.{u})
    (wed_100 : S.theta_value_entry_nonvanishing) [LocallyOfFiniteType S.structure_morphism_to_spec]
    (h_loc_11950 : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ ((S.mult : ℕ) : ℕ∞)) (hm1 : S.mult = 1)
    (H : S.scheme.IdealSheafData)
    (hH : ideal_sheaf_order_condition_1 S.base S.structure_morphism_to_spec S.ideal S.mult H)
    (u : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary) (t : ℕ) (ht : t ≤ u.length)
    (h_arg_6177 : LocallyOfFiniteType (u.proj t ≫ S.structure_morphism_to_spec))
    (h_arg_6277 : Smooth (u.proj t ≫ S.structure_morphism_to_spec))
    (h_arg_9061 : CharZero S.base) :
    ((u.ideal t).support : Set ↥(u.obj t))
      ⊆ ((u.toSchemeTowerOver.eventually_siegel_family_estimate t H).support : Set ↥(u.obj t)) := by
  have := h_arg_6177
  have := h_arg_6277
  have := h_arg_9061
  have hadm := proper_center_boundary_compatibility h_loc_6437 S wed_100 h_loc_11950 H hH u t ht
  have hsub := hadm.order_locus_subset_support (le_of_eq hm1.symm)
  rw [BlowupSequence_2.iterated_transform_eq_tower u H t] at hsub
  intro x hx
  apply hsub
  rw [SchemeGeometry_7.mem_order_at_least_locus]
  have hcoe : ((S.mult : ℕ) : ℕ∞) = 1 := by simp [hm1]
  rw [hcoe]
  exact (SchemeGeometry_7.one_le_ideal_order_iff_mem_support (u.ideal t) x).2 hx

private theorem ideal_over_field_transform {k : Type u} [Field k] {W : Scheme.{u}}
    (combine_arithmetic_bounds : IdealRestrictionRules k) (p : W ⟶ Spec (CommRingCat.of k))
    (N : W.IdealSheafData) (Mem : Set ↥W) (Z : W.IdealSheafData) (Isr_100 : W.IdealSheafData)
    (h_loc_5713 : ideal_sheaf_over_field_condition p Isr_100)
    (h_loc_1383 : (↑N.support : Set ↥W) ⊆ (↑Isr_100.support : Set ↥W))
    (h_arg_3038 : (↑Z.support : Set ↥W) ⊆ (↑Isr_100.support : Set ↥W))
    (h_mem_2233 : IsOpen (⇑Isr_100.subschemeι ⁻¹' (↑Z.support : Set ↥W)) ∨
      ∃ J : Isr_100.subscheme.IdealSheafData, is_admissible_center J ∧
        (∀ x : ↥Isr_100.subscheme, Isr_100.subschemeι x ∉ Mem →
          ∃ V : Isr_100.subscheme.Opens, x ∈ V ∧
            J.comap V.ι = (N.comap Isr_100.subschemeι).comap V.ι) ∧
        MarkedIdealTransform Isr_100.subscheme (Isr_100.subschemeι ≫ p) J 1 (⇑Isr_100.subschemeι ⁻¹' Mem)
          (Z.comap Isr_100.subschemeι)) :
    MarkedIdealReduction W p N 1 Mem Z := by
  have h_loc_16264 : IsOpenImmersion (comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) :=
    combine_arithmetic_bounds.open_immersion_ideal_condition_1 _ _
  have hlo_102 : ∀ x : ↥(Isr_100.comap (⊤ : W.Opens).ι).subscheme,
      (⊤ : W.Opens).ι ((Isr_100.comap (⊤ : W.Opens).ι).subschemeι x)
        = Isr_100.subschemeι ((comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) x) := by
    intro x
    have hc := comap_subscheme_morphism_comp (⊤ : W.Opens).ι Isr_100
    have h2 := congrArg
      (fun f : (Isr_100.comap (⊤ : W.Opens).ι).subscheme ⟶ W => f.base x) hc
    simpa using h2.symm
  have h_mem_2291 : ∀ y, y ∈ (N.comap (⊤ : W.Opens).ι).support →
      y ∈ (Isr_100.comap (⊤ : W.Opens).ι).support := by
    intro y hy
    rw [SchemeGeometry_7.mem_comap_support_iff] at hy ⊢
    exact h_loc_1383 hy
  have h_mem_1627 : ∀ y, y ∈ (Z.comap (⊤ : W.Opens).ι).support →
      y ∈ (Isr_100.comap (⊤ : W.Opens).ι).support := by
    intro y hy
    rw [SchemeGeometry_7.mem_comap_support_iff] at hy ⊢
    exact h_arg_3038 hy
  rcases h_mem_2233 with pri_108 | ⟨J, h_arg_6783, h_mem_581, h_arg_5887⟩
  · refine MarkedIdealReduction.ten_variable_degree_induction (fun _ _ => ⊤) (fun _ _ => trivial)
      (fun _ _ => Isr_100.comap (⊤ : W.Opens).ι)
      (fun _ _ => combine_arithmetic_bounds.open_immersion_compatibility _ p Isr_100 h_loc_5713)
      (fun _ _ => h_mem_2291) (fun _ _ => h_mem_1627)
      (fun _ _ => none) ?_ ?_ ?_ ?_
    · intro _ _ _
      have key : IsOpen (⇑(comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) ⁻¹'
          (⇑Isr_100.subschemeι ⁻¹' (↑Z.support : Set ↥W))) :=
        ((comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) ⁻¹ᵁ
          (⟨_, pri_108⟩ : Isr_100.subscheme.Opens)).isOpen
      convert key using 1
      ext x
      simp only [Set.mem_preimage]
      rw [← hlo_102 x]
      exact SchemeGeometry_7.mem_comap_support_iff (⊤ : W.Opens).ι Z _
    · intro _ _ _ h_loc_7022; exact absurd h_loc_7022 (by simp)
    · intro _ _ _ h_loc_7022; exact absurd h_loc_7022 (by simp)
    · intro _ _ _ h_loc_7022; exact absurd h_loc_7022 (by simp)
  · refine MarkedIdealReduction.ten_variable_degree_induction (fun _ _ => ⊤) (fun _ _ => trivial)
      (fun _ _ => Isr_100.comap (⊤ : W.Opens).ι)
      (fun _ _ => combine_arithmetic_bounds.open_immersion_compatibility _ p Isr_100 h_loc_5713)
      (fun _ _ => h_mem_2291) (fun _ _ => h_mem_1627)
      (fun _ _ => some (J.comap (comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100))) ?_ ?_ ?_ ?_
    · intro _ _ hcon; exact absurd hcon (by simp)
    · intro _ _ ControlledLocalParameters h_loc_7022
      obtain rfl : ControlledLocalParameters = J.comap (comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) := by simpa using h_loc_7022.symm
      exact combine_arithmetic_bounds.open_immersion_ideal_condition _ J h_arg_6783
    · intro _ _ ControlledLocalParameters h_loc_7022 x hx
      obtain rfl : ControlledLocalParameters = J.comap (comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) := by simpa using h_loc_7022.symm
      have hx' : Isr_100.subschemeι ((comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) x) ∉ Mem := by
        intro hc
        apply hx
        have hkx := hlo_102 x
        simpa [hkx] using hc
      obtain ⟨V, hV, h_loc_21031⟩ := h_mem_581 _ hx'
      refine ⟨(comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) ⁻¹ᵁ V, hV, ?_⟩
      have e1 : ((comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) ⁻¹ᵁ V).ι
            ≫ comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100
          = Scheme.Hom.resLE (comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) V
              ((comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) ⁻¹ᵁ V) le_rfl ≫ V.ι :=
        (Scheme.Hom.resLE_comp_ι _ _).symm
      calc (J.comap (comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100)).comap
              ((comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) ⁻¹ᵁ V).ι
          = J.comap (((comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) ⁻¹ᵁ V).ι
              ≫ comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) :=
              (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = J.comap (Scheme.Hom.resLE (comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) V
              ((comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) ⁻¹ᵁ V) le_rfl ≫ V.ι) := by rw [e1]
        _ = (J.comap V.ι).comap (Scheme.Hom.resLE (comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) V
              ((comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) ⁻¹ᵁ V) le_rfl) :=
              Scheme.IdealSheafData.comap_comp _ _ _
        _ = ((N.comap Isr_100.subschemeι).comap V.ι).comap
              (Scheme.Hom.resLE (comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) V
                ((comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) ⁻¹ᵁ V) le_rfl) := by rw [h_loc_21031]
        _ = (N.comap Isr_100.subschemeι).comap
              (Scheme.Hom.resLE (comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) V
                ((comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) ⁻¹ᵁ V) le_rfl ≫ V.ι) :=
              (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = (N.comap Isr_100.subschemeι).comap
              (((comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) ⁻¹ᵁ V).ι
                ≫ comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) := by rw [e1]
        _ = ((N.comap Isr_100.subschemeι).comap (comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100)).comap
              ((comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) ⁻¹ᵁ V).ι :=
              Scheme.IdealSheafData.comap_comp _ _ _
        _ = (N.comap (comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100 ≫ Isr_100.subschemeι)).comap
              ((comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) ⁻¹ᵁ V).ι := by
              rw [Scheme.IdealSheafData.comap_comp]
        _ = (N.comap ((Isr_100.comap (⊤ : W.Opens).ι).subschemeι ≫ (⊤ : W.Opens).ι)).comap
              ((comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) ⁻¹ᵁ V).ι := by
              rw [comap_subscheme_morphism_comp]
        _ = ((N.comap (⊤ : W.Opens).ι).comap (Isr_100.comap (⊤ : W.Opens).ι).subschemeι).comap
              ((comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) ⁻¹ᵁ V).ι := by
              rw [Scheme.IdealSheafData.comap_comp]
    · intro _ _ ControlledLocalParameters h_loc_7022
      obtain rfl : ControlledLocalParameters = J.comap (comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) := by simpa using h_loc_7022.symm
      have hpc := MarkedIdealTransform.marked_transform_pullback combine_arithmetic_bounds h_arg_5887
        (comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100)
      have e2 : comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100 ≫ (Isr_100.subschemeι ≫ p)
          = (Isr_100.comap (⊤ : W.Opens).ι).subschemeι ≫ ((⊤ : W.Opens).ι ≫ p) :=
        comap_subscheme_morphism_comp_assoc _ _ _
      have spe_100 : (⇑(comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100) ⁻¹' (⇑Isr_100.subschemeι ⁻¹' Mem))
          = ⇑((Isr_100.comap (⊤ : W.Opens).ι).subschemeι ≫ (⊤ : W.Opens).ι) ⁻¹' Mem := by
        ext x
        simp only [Set.mem_preimage]
        rw [← hlo_102 x]
        simp
      have finite_prime_condition_of_max_valuation_diff : (Z.comap Isr_100.subschemeι).comap (comap_subscheme_morphism (⊤ : W.Opens).ι Isr_100)
          = (Z.comap (⊤ : W.Opens).ι).comap (Isr_100.comap (⊤ : W.Opens).ι).subschemeι := by
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
          comap_subscheme_morphism_comp]
      rw [e2, spe_100, finite_prime_condition_of_max_valuation_diff] at hpc
      exact hpc

namespace BlowupSequence_2

theorem boundary_base_change_family (h_loc_6437 : ProperCenterCondition.{u})
    (hopen : ∀ (k : Type u) [Field k], IdealRestrictionRules k)
    (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → scheme_parameter_type.{u})
    (B : scheme_parameter_type.{u}) (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T : SchemeOverField.{u}) (h : SchemeConstructions_1.CubicSplittingHeightData P T) (h_loc_2456 : T.mult = 1) :
    height_data_compatibility hinv A P T h := by
  intro hft uniform_intermediate_valuation_condition_1 i hi
  have h_finite_32 : LocallyOfFiniteType ((transformed_ideal_sheaf_tower T h.valid hinv A).proj
      (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
      (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec) := hft
  have h_mem_2400 : (SchemeAlgebra.scheme_transform T h.valid).theta_value_entry_nonvanishing := gap_ideal_center_admissibility h_loc_6437 P T h
  have h_mem_2040 : ∀ x : ↥(SchemeAlgebra.scheme_transform T h.valid).scheme,
      ideal_order_at (SchemeAlgebra.scheme_transform T h.valid).ideal x
        ≤ (((SchemeAlgebra.scheme_transform T h.valid).mult : ℕ) : ℕ∞) :=
    transform_order_le_mult h_loc_6437 P T h
  have hS1 : (SchemeAlgebra.scheme_transform T h.valid).mult = 1 := by
    simp [SchemeAlgebra.scheme_transform_mult, SchemeAlgebra.boundary_length_1, h_loc_2456, SchemeGeometry_7.multiplicity_bound_one]
  have h_loc_22687 : 1 ≤ (SchemeAlgebra.scheme_transform T h.valid).mult := le_of_eq hS1.symm
  have hcz : CharZero (SchemeAlgebra.scheme_transform T h.valid).base := h_mem_2400.charZero
  have h_le_2947 : Smooth ((transformed_ideal_sheaf_tower T h.valid hinv A).proj
      (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
      (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec) :=
    smooth_tower_stages h_loc_6437 (SchemeAlgebra.scheme_transform T h.valid) h_mem_2400
      (transformed_ideal_sheaf_tower T h.valid hinv A) (transformed_ideal_sheaf_tower T h.valid hinv A).length le_rfl
  have h_loc_13732 := gap_basis_membership h_loc_6437 P T h
  have h_loc_3398 := proper_center_boundary_compatibility h_loc_6437
    (SchemeAlgebra.scheme_transform T h.valid) h_mem_2400 h_mem_2040 (SchemeAlgebra.normalized_gap_ideal T h.valid)
    h_loc_13732 (transformed_ideal_sheaf_tower T h.valid hinv A) (transformed_ideal_sheaf_tower T h.valid hinv A).length le_rfl
  have h_loc_10268 : SchemeGeometry_1.iterated_ideal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
      (SchemeAlgebra.normalized_gap_ideal T h.valid) (transformed_ideal_sheaf_tower T h.valid hinv A).length
      = SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid) :=
    (SchemeGeometry_1.terminal_transform_eq_iterate _ _).symm
  have h_loc_13485 : ideal_sheaf_order_condition_1 (SchemeAlgebra.scheme_transform T h.valid).base
      ((transformed_ideal_sheaf_tower T h.valid hinv A).proj (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
        (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec)
      ((transformed_ideal_sheaf_tower T h.valid hinv A).ideal (transformed_ideal_sheaf_tower T h.valid hinv A).length)
      (SchemeAlgebra.scheme_transform T h.valid).mult
      (SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)) :=
    marked_ideal_data_congr_1
      ((transformed_ideal_sheaf_tower T h.valid hinv A).proj (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
        (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec)
      ((transformed_ideal_sheaf_tower T h.valid hinv A).proj (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
        (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec)
      h_finite_32 h_finite_32 rfl rfl h_loc_10268 rfl h_loc_3398
  obtain ⟨_, hV2, hP2, _, _, _⟩ := splitting_height_specialization h_loc_6437 hinv P hmono A B hspec T h
  have hV' : (finite_type_blowup_projection T h.valid hinv A hft).theta_value_entry_nonvanishing := hV2
  have hP' : P (finite_type_blowup_projection T h.valid hinv A hft).dim := hP2
  have h_finite_37 : LocallyOfFiniteType (finite_type_blowup_projection T h.valid hinv A hft).structure_morphism_to_spec := by
    rw [SchemeAlgebra.terminal_scheme_property]; exact hft
  have h_loc_9038 : CharZero (finite_type_blowup_projection T h.valid hinv A hft).base := hV'.charZero
  have h_mem_1786 : (finite_type_blowup_projection T h.valid hinv A hft).admissible_scheme_with_ideal :=
    SchemeConstructions.normalized_scheme_center h_loc_6437 (SchemeAlgebra.scheme_transform T h.valid) h_mem_2400 h_loc_22687 h_mem_2040
      (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length hV'
  have h_loc_16078 : (finite_type_blowup_projection T h.valid hinv A hft).finite_type_ideal_condition h_finite_37 :=
    SchemeConstructions.boundary_sequence_finite_type_criterion h_loc_6437 (SchemeAlgebra.scheme_transform T h.valid) h_mem_2400 h_loc_22687 h_mem_2040
      (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length hV'
  have noe_100 : (finite_type_blowup_projection T h.valid hinv A hft).boundary
      = SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
          (SchemeAlgebra.normalized_gap_ideal T h.valid)
        :: List.drop (SchemeAlgebra.scheme_transform T h.valid).boundary.length
            ((transformed_ideal_sheaf_tower T h.valid hinv A).boundary
              (transformed_ideal_sheaf_tower T h.valid hinv A).length) :=
    SchemeAlgebra.terminal_boundary_bound _ _ _ _ _
  have h_lt_1348 : 0 < (finite_type_blowup_projection T h.valid hinv A hft).boundary.length := by
    rw [noe_100]; simp
  obtain ⟨D, b, h_loc_5713, hD0, h_loc_1476, h_arg_12140, h_arg_10026, h_arg_7308, h_arg_9135⟩ :=
    (hspec 0).shape (finite_type_blowup_projection T h.valid hinv A hft) hV' hP' h_mem_1786 h_loc_16078 h_lt_1348
  have h_loc_24055 : SchemeGeometry_7.multiplicity_bound (SchemeAlgebra.scheme_transform T h.valid).mult
      = (finite_type_blowup_projection T h.valid hinv A hft).mult :=
    (SchemeAlgebra.tower_finite_type_reduction _ _ _ _ _).symm
  have h_loc_4213 : ((transformed_ideal_sheaf_tower T h.valid hinv A).proj
      (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
      (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec)
      = (finite_type_blowup_projection T h.valid hinv A hft).structure_morphism_to_spec :=
    (SchemeAlgebra.terminal_scheme_property _ _ _ _ _).symm
  have htm : SchemeGeometry_7.multiplicity_bound (SchemeAlgebra.scheme_transform T h.valid).mult = 1 := by
    rw [hS1]; exact SchemeGeometry_7.multiplicity_bound_one
  have h_loc_6056 : (finite_type_blowup_projection T h.valid hinv A hft).mult = 1 := h_loc_24055.symm.trans htm
  have h_loc_3244 : (finite_type_blowup_projection T h.valid hinv A hft).ideal
      = SchemeConstructions.terminal_ideal_sheaf_1 (SchemeAlgebra.scheme_transform T h.valid)
        (transformed_ideal_sheaf_tower T h.valid hinv A) hft :=
    SchemeConstructions.terminal_scheme_with_extra_boundary _ _ hft _ _
  have h_loc_9551 : SchemeConstructions.terminal_ideal_sheaf_1 (SchemeAlgebra.scheme_transform T h.valid)
        (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      = SchemeGeometry_7.relative_ideal_filtration (SchemeAlgebra.scheme_transform T h.valid).base
        ((transformed_ideal_sheaf_tower T h.valid hinv A).proj (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
          (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec)
        ((transformed_ideal_sheaf_tower T h.valid hinv A).ideal (transformed_ideal_sheaf_tower T h.valid hinv A).length)
        (SchemeAlgebra.scheme_transform T h.valid).mult :=
    SchemeConstructions.terminal_ideal_eq_1 _ _ hft
  have h_loc_8205 : (finite_type_blowup_projection T h.valid hinv A hft).ideal
      = (transformed_ideal_sheaf_tower T h.valid hinv A).ideal (transformed_ideal_sheaf_tower T h.valid hinv A).length :=
    (h_loc_3244.trans h_loc_9551).trans
      (relative_filtration_one
        ((transformed_ideal_sheaf_tower T h.valid hinv A).proj
          (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
          (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec)
        h_finite_32
        ((transformed_ideal_sheaf_tower T h.valid hinv A).ideal (transformed_ideal_sheaf_tower T h.valid hinv A).length)
        (SchemeAlgebra.scheme_transform T h.valid).mult hS1)
  have h_loc_4528 : ∀ x : ↥(finite_type_blowup_projection T h.valid hinv A hft).scheme,
      ideal_order_at (finite_type_blowup_projection T h.valid hinv A hft).ideal x
        ≤ (((finite_type_blowup_projection T h.valid hinv A hft).mult : ℕ) : ℕ∞) :=
    (SchemeOverField.order_bound_iff _).1 h_mem_1786
  have h_loc_11950 : ∀ x : ↥((transformed_ideal_sheaf_tower T h.valid hinv A).obj
      (transformed_ideal_sheaf_tower T h.valid hinv A).length),
      ideal_order_at ((transformed_ideal_sheaf_tower T h.valid hinv A).ideal
        (transformed_ideal_sheaf_tower T h.valid hinv A).length) x
        ≤ (((SchemeAlgebra.scheme_transform T h.valid).mult : ℕ) : ℕ∞) :=
    SchemeConstructions.terminal_ideal_order_bound h_loc_6437 (SchemeAlgebra.scheme_transform T h.valid) h_mem_2400 h_mem_2040
      (transformed_ideal_sheaf_tower T h.valid hinv A)
  have key := positive_mark_ideal_resolution h_loc_6437 (SchemeAlgebra.scheme_transform T h.valid).base
    ((transformed_ideal_sheaf_tower T h.valid hinv A).proj (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
      (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec)
    ((transformed_ideal_sheaf_tower T h.valid hinv A).ideal (transformed_ideal_sheaf_tower T h.valid hinv A).length)
    (SchemeAlgebra.scheme_transform T h.valid).mult h_loc_22687 h_loc_11950
    (SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
      (SchemeAlgebra.normalized_gap_ideal T h.valid)) h_loc_13485
  have h_loc_24257 : ideal_sheaf_order_condition_1 (finite_type_blowup_projection T h.valid hinv A hft).base
      (finite_type_blowup_projection T h.valid hinv A hft).structure_morphism_to_spec
      (finite_type_blowup_projection T h.valid hinv A hft).ideal
      (finite_type_blowup_projection T h.valid hinv A hft).mult
      (SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)) :=
    marked_ideal_data_congr_1
      ((transformed_ideal_sheaf_tower T h.valid hinv A).proj (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
        (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec)
      (finite_type_blowup_projection T h.valid hinv A hft).structure_morphism_to_spec h_finite_32 h_finite_37 h_loc_4213
      (h_loc_3244.trans h_loc_9551).symm rfl h_loc_24055 key
  have h_loc_20041 : ∀ t, t ≤ (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).length →
      IsLocallyNoetherian ((SchemeTowerOver.to_scheme_tower
        (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).obj t) := fun t ht =>
    terminal_boundary_extension_1 h_loc_6437 (SchemeAlgebra.scheme_transform T h.valid) h_mem_2400
      (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length hV'
      (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) t ht
  have analytic_polynomial_condition_of_special_linear : (finite_type_blowup_projection T h.valid hinv A hft).boundary.get ⟨0, h_lt_1348⟩
      = SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid) :=
    get_zero_of_cons _ _ _ noe_100 h_lt_1348
  have hi' : i ≤ (IdealSheafTowerWithProjections.compatible_tower_of_centers
      (A 0 (finite_type_blowup_projection T h.valid hinv A hft))).length := by
    rw [IdealSheafTowerWithProjections.compatible_tower_length]
    exact le_of_lt hi
  have hK0 : D 0 = (SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
      (SchemeAlgebra.normalized_gap_ideal T h.valid)).comap
      (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).isoZero.hom :=
    hD0.trans (congrArg (fun J => J.comap
      (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).isoZero.hom) analytic_polynomial_condition_of_special_linear)
  have h_lt_52 : ∀ t < (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).length,
      D (t + 1) = transform_ideal_sheaf ((A 0 (finite_type_blowup_projection T h.valid hinv A hft)).transition_map t)
          ((A 0 (finite_type_blowup_projection T h.valid hinv A hft)).center t) (D t)
        ∨ D (t + 1) = (D t).comap
          ((A 0 (finite_type_blowup_projection T h.valid hinv A hft)).transition_map t) := by
    intro t h_le_1053
    by_cases hbc : b = true ∧ t = 0
    · obtain ⟨hbt, exc_101⟩ := hbc
      subst exc_101
      exact Or.inr (h_arg_12140 hbt).2.2
    · exact Or.inl (h_arg_10026 t h_le_1053 hbc)
  have h_loc_21682 : (↑((A 0 (finite_type_blowup_projection T h.valid hinv A hft)).ideal i).support :
        Set ↥((A 0 (finite_type_blowup_projection T h.valid hinv A hft)).extend_by_product i))
      ⊆ ↑(D i).support := by
    intro x hx
    have h1 := bounded_order_one_boundary h_loc_6437 (finite_type_blowup_projection T h.valid hinv A hft) hV'
      h_loc_4528 h_loc_6056
      (SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)) h_loc_24257
      (IdealSheafTowerWithProjections.compatible_tower_of_centers (A 0 (finite_type_blowup_projection T h.valid hinv A hft))) i hi'
      (projection_locally_of_finite_type h_loc_6437 (finite_type_blowup_projection T h.valid hinv A hft) hV'
        (IdealSheafTowerWithProjections.compatible_tower_of_centers (A 0 (finite_type_blowup_projection T h.valid hinv A hft))) i hi')
      (smooth_tower_stages h_loc_6437 (finite_type_blowup_projection T h.valid hinv A hft) hV'
        (IdealSheafTowerWithProjections.compatible_tower_of_centers (A 0 (finite_type_blowup_projection T h.valid hinv A hft))) i hi')
      h_loc_9038 hx
    exact SchemeTowerOver.square_parameters_at_initial_stage
      (IdealSheafTowerWithProjections.compatible_tower_of_centers (A 0 (finite_type_blowup_projection T h.valid hinv A hft))).toSchemeTowerOver
      h_loc_20041
      (SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)) D hK0 h_lt_52 i hi' h1
  have h_loc_13786 : (SchemeTowerOver.to_scheme_tower
      (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).ideal_transform_tower
      ((transformed_ideal_sheaf_tower T h.valid hinv A).ideal (transformed_ideal_sheaf_tower T h.valid hinv A).length)
      (SchemeAlgebra.scheme_transform T h.valid).mult i
      = (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).ideal i :=
    boundary_sequence_congr (A 0 (finite_type_blowup_projection T h.valid hinv A hft))
      ((transformed_ideal_sheaf_tower T h.valid hinv A).ideal (transformed_ideal_sheaf_tower T h.valid hinv A).length)
      (SchemeAlgebra.scheme_transform T h.valid).mult h_loc_8205.symm (hS1.trans h_loc_6056.symm) i (le_of_lt hi)
  have h_loc_1110 : (terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
        (transformed_ideal_sheaf_tower T h.valid hinv A) hft
        [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
          (SchemeAlgebra.normalized_gap_ideal T h.valid)]
        (SchemeAlgebra.scheme_transform T h.valid).boundary.length
        (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1).ideal_transform_tower
      ((transformed_ideal_sheaf_tower T h.valid hinv A).ideal (transformed_ideal_sheaf_tower T h.valid hinv A).length)
      (SchemeAlgebra.scheme_transform T h.valid).mult i
      = (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).ideal i := h_loc_13786
  have h_loc_13428 : (terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
      (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length
      (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1).ideal i
      = (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).ideal i :=
    (IdealSheafTowerWithProjections.ideal_transform_eq_stage_ideal
      (terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
        (transformed_ideal_sheaf_tower T h.valid hinv A) hft
        [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
          (SchemeAlgebra.normalized_gap_ideal T h.valid)]
        (SchemeAlgebra.scheme_transform T h.valid).boundary.length
        (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1) i (le_of_lt hi)).symm.trans h_loc_1110
  have local_valuation_transfer_of_variable_family : ((terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
      (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length
      (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1).exp_bound_of_based_comparison i).ideal
      = (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).ideal i :=
    (IdealSheafTowerWithProjections.stage_ideal_1
      (terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
        (transformed_ideal_sheaf_tower T h.valid hinv A) hft
        [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
          (SchemeAlgebra.normalized_gap_ideal T h.valid)]
        (SchemeAlgebra.scheme_transform T h.valid).boundary.length
        (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1) i).trans h_loc_13428
  have h_loc_2505 : (terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
      (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length
      (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1).center i
      = (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).center i :=
    SchemeTowerOver.to_scheme_tower_center (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1 i
  have hce : ((terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
      (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length
      (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1).exp_bound_of_based_comparison i).center
      = (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).center i :=
    (IdealSheafTowerWithProjections.stage_center
      (terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
        (transformed_ideal_sheaf_tower T h.valid hinv A) hft
        [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
          (SchemeAlgebra.normalized_gap_ideal T h.valid)]
        (SchemeAlgebra.scheme_transform T h.valid).boundary.length
        (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1) i).trans h_loc_2505
  have h_loc_12751 : (terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
      (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length
      (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1).proj i
      = (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).structure_morphism_to_spec i :=
    SchemeTowerOver.to_tower_proj_eq (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1 i
  have h_loc_8523 : ((terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
      (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length
      (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1).exp_bound_of_based_comparison i).structure_morphism_to_spec
      = IdealBoundarySequence.boundary_structure_morphism (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) i :=
    ((IdealSheafTowerWithProjections.stage_structure_map_2
      (terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
        (transformed_ideal_sheaf_tower T h.valid hinv A) hft
        [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
          (SchemeAlgebra.normalized_gap_ideal T h.valid)]
        (SchemeAlgebra.scheme_transform T h.valid).boundary.length
        (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1) i).trans
      (congrArg (fun f => f ≫ ((transformed_ideal_sheaf_tower T h.valid hinv A).proj
        (transformed_ideal_sheaf_tower T h.valid hinv A).length ≫
        (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec)) h_loc_12751)).trans
      ((congrArg (fun g => (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).structure_morphism_to_spec i ≫ g)
            h_loc_4213).trans
        (IdealBoundarySequence.boundary_structure_map_eq (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) i).symm)
  have h_loc_23078 : (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).boundary i
      = (SchemeTowerOver.to_scheme_tower (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).transform_ideal_list_2
          (finite_type_blowup_projection T h.valid hinv A hft).boundary i :=
    (IdealSheafTowerWithProjections.compatible_tower_center_1 (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) i
      (le_of_lt hi)).symm
  have h_loc_13460 : (SchemeTowerOver.to_scheme_tower
        (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).transform_ideal_list_2
        (finite_type_blowup_projection T h.valid hinv A hft).boundary i
      = (SchemeTowerOver.to_scheme_tower (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).transform_ideal_list_2
          (SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
            (SchemeAlgebra.normalized_gap_ideal T h.valid)
            :: List.drop (SchemeAlgebra.scheme_transform T h.valid).boundary.length
              ((transformed_ideal_sheaf_tower T h.valid hinv A).boundary
                (transformed_ideal_sheaf_tower T h.valid hinv A).length)) i :=
    congrArg (fun E => (SchemeTowerOver.to_scheme_tower
      (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).transform_ideal_list_2 E i) noe_100
  have h_loc_6660 : (SchemeTowerOver.to_scheme_tower
        (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).transform_ideal_list_2
        (SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
          (SchemeAlgebra.normalized_gap_ideal T h.valid)
          :: List.drop (SchemeAlgebra.scheme_transform T h.valid).boundary.length
            ((transformed_ideal_sheaf_tower T h.valid hinv A).boundary
              (transformed_ideal_sheaf_tower T h.valid hinv A).length)) i
      = (SchemeTowerOver.to_scheme_tower
          (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).eventually_siegel_family_estimate i
          (SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
            (SchemeAlgebra.normalized_gap_ideal T h.valid))
        :: (SchemeTowerOver.to_scheme_tower (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).transform_ideal_list_2
            (List.drop (SchemeAlgebra.scheme_transform T h.valid).boundary.length
              ((transformed_ideal_sheaf_tower T h.valid hinv A).boundary
                (transformed_ideal_sheaf_tower T h.valid hinv A).length)) i :=
    SchemeTowerOver.transform_list_cons _ _ _ i
  have h_loc_24129 : (SchemeTowerOver.to_scheme_tower
        (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).transform_ideal_list_2
        (List.drop (SchemeAlgebra.scheme_transform T h.valid).boundary.length
          ((transformed_ideal_sheaf_tower T h.valid hinv A).boundary
            (transformed_ideal_sheaf_tower T h.valid hinv A).length)) i
      = List.map ((SchemeTowerOver.to_scheme_tower
            (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).eventually_siegel_family_estimate i)
          (List.drop (SchemeAlgebra.scheme_transform T h.valid).boundary.length
            ((transformed_ideal_sheaf_tower T h.valid hinv A).boundary
              (transformed_ideal_sheaf_tower T h.valid hinv A).length))
        ++ (SchemeTowerOver.to_scheme_tower
            (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).transform_ideal_list_2 [] i :=
    SchemeTowerOver.tower_transform_list_eq_append _ _ i
  have h_loc_21156 : (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).boundary i
      = (SchemeTowerOver.to_scheme_tower
          (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).eventually_siegel_family_estimate i
          (SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
            (SchemeAlgebra.normalized_gap_ideal T h.valid))
        :: (List.map ((SchemeTowerOver.to_scheme_tower
              (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).eventually_siegel_family_estimate i)
            (List.drop (SchemeAlgebra.scheme_transform T h.valid).boundary.length
              ((transformed_ideal_sheaf_tower T h.valid hinv A).boundary
                (transformed_ideal_sheaf_tower T h.valid hinv A).length))
          ++ (SchemeTowerOver.to_scheme_tower
              (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).transform_ideal_list_2 [] i) :=
    (h_loc_23078.trans h_loc_13460).trans (h_loc_6660.trans (congrArg (fun l =>
      (SchemeTowerOver.to_scheme_tower (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).eventually_siegel_family_estimate i
        (SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
          (SchemeAlgebra.normalized_gap_ideal T h.valid)) :: l) h_loc_24129))
  have hRb : (terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
      (transformed_ideal_sheaf_tower T h.valid hinv A) hft
      [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
        (SchemeAlgebra.normalized_gap_ideal T h.valid)]
      (SchemeAlgebra.scheme_transform T h.valid).boundary.length
      (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1).boundary i
      = List.map ((SchemeTowerOver.to_scheme_tower
            (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).eventually_siegel_family_estimate i)
          ((transformed_ideal_sheaf_tower T h.valid hinv A).boundary
            (transformed_ideal_sheaf_tower T h.valid hinv A).length)
        ++ (SchemeTowerOver.to_scheme_tower
            (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1).transform_ideal_list_2 [] i :=
    (IdealSheafTowerWithProjections.transform_ideal_list_eq_boundary
      (terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
        (transformed_ideal_sheaf_tower T h.valid hinv A) hft
        [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
          (SchemeAlgebra.normalized_gap_ideal T h.valid)]
        (SchemeAlgebra.scheme_transform T h.valid).boundary.length
        (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1) i (le_of_lt hi)).symm.trans
      (SchemeTowerOver.tower_transform_list_eq_append
        (SchemeTowerOver.to_scheme_tower (A 0 (finite_type_blowup_projection T h.valid hinv A hft)).toBlowupSequence_1)
        ((transformed_ideal_sheaf_tower T h.valid hinv A).boundary
          (transformed_ideal_sheaf_tower T h.valid hinv A).length) i)
  have h_loc_23979 : IdealBoundarySequence.boundary_stage_locus
      (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) 0 i
      ⊆ ((terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
          (transformed_ideal_sheaf_tower T h.valid hinv A) hft
          [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
            (SchemeAlgebra.normalized_gap_ideal T h.valid)]
          (SchemeAlgebra.scheme_transform T h.valid).boundary.length
          (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1).exp_bound_of_based_comparison i).marked_scheme_locus := by
    intro x hx
    obtain ⟨idx, hidx, hxs⟩ :=
      (IdealBoundarySequence.exists_other_boundary_index
        (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) 0 i x).1 hx
    have hmem := get_mem_tail_of_ne_zero _ _ _ h_loc_21156 idx hidx
    have h_mem_378 : ((A 0 (finite_type_blowup_projection T h.valid hinv A hft)).boundary i).get idx
        ∈ (terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
            (transformed_ideal_sheaf_tower T h.valid hinv A) hft
            [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
              (SchemeAlgebra.normalized_gap_ideal T h.valid)]
            (SchemeAlgebra.scheme_transform T h.valid).boundary.length
            (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1).boundary i := by
      rw [hRb]
      rcases List.mem_append.1 hmem with h1 | h2
      · obtain ⟨y, hy, hfy⟩ := List.mem_map.1 h1
        exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨y, List.mem_of_mem_drop hy, hfy⟩))
      · exact List.mem_append.2 (Or.inr h2)
    exact tower_boundary_member _ i _ h_mem_378 x hxs
  have h_loc_3471 : MarkedIdealReduction ((A 0 (finite_type_blowup_projection T h.valid hinv A hft)).extend_by_product i)
      (IdealBoundarySequence.boundary_structure_morphism (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) i)
      ((A 0 (finite_type_blowup_projection T h.valid hinv A hft)).ideal i) 1
      ((terminal_tower_data (SchemeAlgebra.scheme_transform T h.valid)
          (transformed_ideal_sheaf_tower T h.valid hinv A) hft
          [SchemeGeometry_1.terminal_transform (transformed_ideal_sheaf_tower T h.valid hinv A)
            (SchemeAlgebra.normalized_gap_ideal T h.valid)]
          (SchemeAlgebra.scheme_transform T h.valid).boundary.length
          (A 0 (finite_type_blowup_projection T h.valid hinv A hft)) uniform_intermediate_valuation_condition_1).exp_bound_of_based_comparison i).marked_scheme_locus
      ((A 0 (finite_type_blowup_projection T h.valid hinv A hft)).center i) := by
    refine ideal_over_field_transform (hopen (finite_type_blowup_projection T h.valid hinv A hft).base) _ _ _ _ (D i)
      (h_loc_5713 i (le_of_lt hi)) h_loc_21682 (h_loc_1476 i hi) ?_
    by_cases hbc : b = true ∧ i = 0
    · left
      obtain ⟨hbt, mul_vec_mem_kernel⟩ := hbc
      subst mul_vec_mem_kernel
      exact (h_arg_12140 hbt).2.1
    · right
      obtain ⟨J, h_arg_6783, h_loc_1392, h_mem_999⟩ := h_arg_9135 i hi hbc
      refine ⟨J, h_arg_6783, ?_, ?_⟩
      · intro x hxm
        exact h_loc_1392 x (fun hc => hxm (h_loc_23979 hc))
      · exact marked_transform_mono_1 (Set.preimage_mono h_loc_23979)
          (marked_transform_congr_mult h_loc_6056 h_mem_999)
  exact marked_ideal_reduction_congr h_loc_8523.symm local_valuation_transfer_of_variable_family.symm hce.symm h_loc_3471

theorem boundary_compatibility_induction (h_loc_6437 : ProperCenterCondition.{u})
    (hopen : ∀ (k : Type u) [Field k], IdealRestrictionRules k)
    (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → scheme_parameter_type.{u})
    (B : scheme_parameter_type.{u}) (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T : SchemeOverField.{u}) (h : SchemeConstructions_1.CubicSplittingHeightData P T) (h_loc_2456 : T.mult = 1) (t : ℕ)
    (ht : t <
      (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (SchemeConstructions_1.specialization_by_dimension A T)).length) :
    MarkedIdealReduction
      ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv
        (SchemeConstructions_1.specialization_by_dimension A T)).boundary_tower_of_maximal.extend_by_product t)
      ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv
          (SchemeConstructions_1.specialization_by_dimension A T)).boundary_tower_of_maximal.structure_morphism_to_spec t ≫
        (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec)
      ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv
        (SchemeConstructions_1.specialization_by_dimension A T)).boundary_tower_of_maximal.ideal t) 1
      ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv
        (SchemeConstructions_1.specialization_by_dimension A T)).boundary_tower_of_maximal.product_extension_locus t)
      ((SchemeAlgebra.transformed_ideal_tower T h.valid hinv
        (SchemeConstructions_1.specialization_by_dimension A T)).boundary_tower_of_maximal.center t) :=
  proper_center_reduction h_loc_6437 hinv P hmono A B hspec T h
    (boundary_base_change_family h_loc_6437 hopen hinv P hmono A B hspec T h h_loc_2456) h_loc_2456 t ht

end BlowupSequence_2

end SchemeGeometry_7

end
