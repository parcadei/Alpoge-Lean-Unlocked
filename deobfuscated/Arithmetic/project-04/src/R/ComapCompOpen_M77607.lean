import Mathlib
import R.CompBaseApply_M43690
import R.EtaleCoordinateChart_M97060
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.SmoothPullbackDifferentialIdeal_M29073
import R.OrderLocusSubsetSupport_M99909
import R.MatrixMeasureMulLe_M80962
import R.ChartCoordinateConditionIff_M88869
import R.IdealLeOfAffineRestriction_M79230
import R.LocalIdealComparisonData_M80012
import R.OpenImmersionAppLeTop_M62566
import R.RestrictEqOfStalkEq_M85184

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem comap_comp_eq_of_comap_eq {A B C : Scheme.{u}} (ι : A ⟶ B) (F G : B ⟶ C)
    (I J : C.IdealSheafData) (h : (I.comap F).comap ι = (J.comap G).comap ι) :
    I.comap (ι ≫ F) = J.comap (ι ≫ G) := by
  have hF : I.comap (ι ≫ F) = (I.comap F).comap ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  have hG : J.comap (ι ≫ G) = (J.comap G).comap ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [hF, hG]
  exact h

private theorem comap_comp_open {Y Z : Scheme.{u}} (J : Y.IdealSheafData)
    (U : Y.Opens) (g : Z ⟶ U.toScheme) : J.comap (g ≫ U.ι) = (restrict_ideal_sheaf J U).comap g := by
  show J.comap (g ≫ U.ι) = (J.comap U.ι).comap g
  simp [Scheme.IdealSheafData.comap_comp]

private theorem exists_subscheme_comap_map {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) :
    ∃ θ : (I.comap f).subscheme ⟶ I.subscheme,
      θ ≫ I.subschemeι = (I.comap f).subschemeι ≫ f := by
  have h2 : Scheme.Hom.ker I.subschemeι ≤
      Scheme.Hom.ker ((I.comap f).subschemeι ≫ f) := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.le_map_comap I f
  exact ⟨AlgebraicGeometry.IsClosedImmersion.lift I.subschemeι _ h2,
    AlgebraicGeometry.IsClosedImmersion.lift_fac I.subschemeι _ h2⟩

private theorem range_subset_of_factor {T W Z S : Scheme.{u}} (h_loc_24997 : T ⟶ W) (h_loc_15661 : W ⟶ Z)
    (θ : T ⟶ S) (σ : S ⟶ Z) (hθ : θ ≫ σ = h_loc_24997 ≫ h_loc_15661) (h_arg_12751 : Z.Opens)
    (hsub : Set.range ⇑h_loc_15661.base ⊆ (h_arg_12751 : Set ↥Z)) :
    Set.range ⇑θ.base ⊆ Set.range ⇑((σ ⁻¹ᵁ h_arg_12751).ι).base := by
  rw [Scheme.Opens.range_ι]
  rintro z ⟨y, rfl⟩
  show σ.base (θ.base y) ∈ h_arg_12751
  have hb : (θ ≫ σ).base y = (h_loc_24997 ≫ h_loc_15661).base y := by rw [hθ]
  have hb2 : σ.base (θ.base y) = h_loc_15661.base (h_loc_24997.base y) := hb
  rw [hb2]
  exact hsub ⟨h_loc_24997.base y, rfl⟩

private theorem comp_eq_of_factor {T W Z S S' Q : Scheme.{u}}
    (h_loc_24997 : T ⟶ W) (h_loc_15661 : W ⟶ Z) (σ : S ⟶ Z) (j : S' ⟶ S) (θ : T ⟶ S) (δ : T ⟶ S')
    (F G : Z ⟶ Q) (hθ : θ ≫ σ = h_loc_24997 ≫ h_loc_15661) (hδ : δ ≫ j = θ)
    (heq : j ≫ σ ≫ F = j ≫ σ ≫ G) :
    h_loc_24997 ≫ h_loc_15661 ≫ F = h_loc_24997 ≫ h_loc_15661 ≫ G := by
  have h1 : h_loc_24997 ≫ h_loc_15661 ≫ F = δ ≫ j ≫ σ ≫ F := by
    rw [← Category.assoc h_loc_24997 h_loc_15661 F, ← hθ, ← hδ]
    simp only [Category.assoc]
  have h2 : h_loc_24997 ≫ h_loc_15661 ≫ G = δ ≫ j ≫ σ ≫ G := by
    rw [← Category.assoc h_loc_24997 h_loc_15661 G, ← hθ, ← hδ]
    simp only [Category.assoc]
  rw [h1, h2, heq]

theorem order_invariance_boundary (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (A : P.IdealSheafData) {μ : ℕ} (hμ : 1 ≤ μ) (hinv : ideal_multiplicity_condition k p A μ)
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (h_loc_17962 : ideal_sheaves_over_field p (H₁ :: N)) (h_loc_13015 : ideal_sheaves_over_field p (H₂ :: N))
    (hadm₁ : ideal_sheaf_order_condition_1 k p A μ H₁)
    (hadm₂ : ideal_sheaf_order_condition_1 k p A μ H₂)
    (pt : P) (exists_ad_nilpotent_eigenvector_of_row_pairings : pt ∈ order_at_least_locus A μ) :
    Nonempty (LocalIdealComparisonData k p A μ N H₁ H₂ pt) := by
  obtain ⟨V, h_loc_11180, h_mem_2227, n, c₁, c₂, γ, j₀, hH₁, hH₂, h_arg_2190, h_arg_12026, h_le_3330, h_le_6870, co_mul_vec_eq_map_of_real_mul_vec, h_loc_17859,
      _, h_ne_zero_287⟩ :=
    admissible_ideal_comparison A hμ N H₁ H₂ h_loc_17962 h_loc_13015 hadm₁ hadm₂ pt exists_ad_nilpotent_eigenvector_of_row_pairings
  have h_finite_65 : LocallyOfFiniteType (chart_overlap_to_base c₁ c₂ ≫ p) := inferInstance
  have h_loc_6001 : IsLocallyNoetherian (chart_overlap c₁ c₂) :=
    LocallyOfFiniteType.isLocallyNoetherian (f := chart_overlap_to_base c₁ c₂ ≫ p)
  have h_loc_3591 : IsLocallyNoetherian
      ((ideal_sheaf_transform k p A μ).comap (chart_overlap_to_base c₁ c₂)).subscheme := by
    have : LocallyOfFiniteType
        (((ideal_sheaf_transform k p A μ).comap (chart_overlap_to_base c₁ c₂)).subschemeι ≫
          (chart_overlap_to_base c₁ c₂ ≫ p)) := inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian
      (f := ((ideal_sheaf_transform k p A μ).comap (chart_overlap_to_base c₁ c₂)).subschemeι ≫
        (chart_overlap_to_base c₁ c₂ ≫ p))
  obtain ⟨h_loc_19329, h_arg_12751, h_arg_10488, h_loc_4605, _, h_arg_1486, h_arg_4771, h_arg_6502⟩ :=
    marked_ideal_local_invariance k p A hμ hinv h_loc_11180 c₁ c₂ j₀
      (fun i hi => (co_mul_vec_eq_map_of_real_mul_vec i hi).symm) pt h_mem_2227
      ((chart_coordinate_condition_iff k p A μ h_loc_11180 c₁ j₀).mp h_arg_2190)
      ((chart_coordinate_condition_iff k p A μ h_loc_11180 c₂ j₀).mp h_arg_12026)
      h_le_3330 h_le_6870 (order_locus_subset_transform_support k p A hμ exists_ad_nilpotent_eigenvector_of_row_pairings)
  obtain ⟨threshold_subspace_1, h_loc_10578⟩ : ∃ threshold_subspace_1 : (chart_overlap c₁ c₂).affineOpens,
      chart_overlap_point c₁ c₂ pt h_mem_2227 h_loc_19329 ∈ threshold_subspace_1.1 := by
    have hx : chart_overlap_point c₁ c₂ pt h_mem_2227 h_loc_19329 ∈
        (⨆ U : (chart_overlap c₁ c₂).affineOpens, (U : (chart_overlap c₁ c₂).Opens)) := by
      rw [AlgebraicGeometry.iSup_affineOpens_eq_top (chart_overlap c₁ c₂)]
      trivial
    obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨U, hU⟩
  obtain ⟨g, h_le_472, h_arg_12598⟩ :=
    threshold_subspace_1.2.exists_basicOpen_le (⟨chart_overlap_point c₁ c₂ pt h_mem_2227 h_loc_19329, h_arg_10488⟩ : h_arg_12751) h_loc_10578
  have h_loc_16376 : IsAffineOpen ((chart_overlap c₁ c₂).basicOpen g) :=
    ((chart_overlap c₁ c₂).affineBasicOpen g).2
  have h_loc_23823 : AlgebraicGeometry.Etale
      (((chart_overlap c₁ c₂).basicOpen g).ι ≫ chart_overlap_to_base c₁ c₂) := inferInstance
  have h_loc_21561 : AlgebraicGeometry.Etale
      (((chart_overlap c₁ c₂).basicOpen g).ι ≫ chart_overlap_map c₁ c₂) := inferInstance
  have h_loc_18697 : AlgebraicGeometry.Smooth
      (((chart_overlap c₁ c₂).basicOpen g).ι ≫ chart_overlap_to_base c₁ c₂) := inferInstance
  have h_finite_120 : LocallyOfFiniteType
      ((((chart_overlap c₁ c₂).basicOpen g).ι ≫ chart_overlap_to_base c₁ c₂) ≫ p) := inferInstance
  have e1 : H₁.comap (chart_overlap_to_base c₁ c₂)
      = (c₁.coordinate_stratum_ideal_1 {j₀}).comap (Limits.pullback.fst c₁.map c₂.map) :=
    (comap_comp_open H₁ V (Limits.pullback.fst c₁.map c₂.map)).trans
      (congrArg (fun K : V.toScheme.IdealSheafData =>
        K.comap (Limits.pullback.fst c₁.map c₂.map)) hH₁)
  have e2 : H₂.comap (chart_overlap_map c₁ c₂)
      = (c₂.coordinate_stratum_ideal_1 {j₀}).comap (Limits.pullback.snd c₁.map c₂.map) :=
    (comap_comp_open H₂ V (Limits.pullback.snd c₁.map c₂.map)).trans
      (congrArg (fun K : V.toScheme.IdealSheafData =>
        K.comap (Limits.pullback.snd c₁.map c₂.map)) hH₂)
  have spe_100 : H₁.comap (chart_overlap_to_base c₁ c₂) = H₂.comap (chart_overlap_map c₁ c₂) :=
    e1.trans (h_arg_4771.trans e2.symm)
  refine ⟨{ W := ((chart_overlap c₁ c₂).basicOpen g).toScheme
          , f₁ := ((chart_overlap c₁ c₂).basicOpen g).ι ≫ chart_overlap_to_base c₁ c₂
          , f₂ := ((chart_overlap c₁ c₂).basicOpen g).ι ≫ chart_overlap_map c₁ c₂
          , w := ⟨chart_overlap_point c₁ c₂ pt h_mem_2227 h_loc_19329, h_arg_12598⟩
          , is_affine_open_1 := h_loc_16376
          , h_arg_8640 := h_loc_23823
          , h_arg_4834 := h_loc_21561
          , h_arg_11380 := h_finite_120
          , left_map_point := ?_
          , right_map_point := ?_
          , comap_eq_1 := ?_
          , hypersurface_comap_eq := ?_
          , family_comap_eq := ?_
          , comp_p := ?_
          , subscheme_comp_eq := ?_ }⟩
  · exact chart_overlap_point_base c₁ c₂ pt h_mem_2227 h_loc_19329
  · exact chart_overlap_point_maps_to c₁ c₂ pt h_mem_2227 h_loc_19329
  · refine comap_comp_eq_of_comap_eq ((chart_overlap c₁ c₂).basicOpen g).ι (chart_overlap_to_base c₁ c₂)
      (chart_overlap_map c₁ c₂) A A ?_
    exact restrict_eq_of_stalk_eq _ _ ((chart_overlap c₁ c₂).basicOpen g)
      (fun y hy => h_loc_4605 y (h_le_472 hy))
  · refine comap_comp_eq_of_comap_eq ((chart_overlap c₁ c₂).basicOpen g).ι (chart_overlap_to_base c₁ c₂)
      (chart_overlap_map c₁ c₂) H₁ H₂ ?_
    exact congrArg (fun J : (chart_overlap c₁ c₂).IdealSheafData =>
      J.comap ((chart_overlap c₁ c₂).basicOpen g).ι) spe_100
  · intro J blo_104
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp blo_104
    have key : (N[i]'hi).comap (chart_overlap_to_base c₁ c₂) = (N[i]'hi).comap (chart_overlap_map c₁ c₂) := by
      obtain ⟨hnone, hsome⟩ := h_loc_17859 i hi
      have h_loc_906 : (N[i]'hi).comap (chart_overlap_to_base c₁ c₂)
          = (restrict_ideal_sheaf (N[i]'hi) V).comap (Limits.pullback.fst c₁.map c₂.map) :=
        comap_comp_open _ V _
      have h_loc_2623 : (N[i]'hi).comap (chart_overlap_map c₁ c₂)
          = (restrict_ideal_sheaf (N[i]'hi) V).comap (Limits.pullback.snd c₁.map c₂.map) :=
        comap_comp_open _ V _
      rw [h_loc_906, h_loc_2623]
      cases hγ : γ i with
      | none =>
        rw [hnone hγ, Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.comap_top]
      | some sec_103 =>
        have h_loc_15441 : sec_103 ≠ j₀ := by
          intro h
          exact h_ne_zero_287 i (by rw [hγ, h])
        have h_loc_20896 : j₀ ∉ ({sec_103} : Finset (Fin n)) := by
          simp only [Finset.mem_singleton]
          exact fun h => h_loc_15441 h.symm
        rw [hsome sec_103 hγ, coordinate_stratum_comap_eq c₁ c₂ {sec_103}, h_arg_6502 {sec_103} h_loc_20896]
    refine comap_comp_eq_of_comap_eq ((chart_overlap c₁ c₂).basicOpen g).ι (chart_overlap_to_base c₁ c₂)
      (chart_overlap_map c₁ c₂) (N[i]'hi) (N[i]'hi) ?_
    exact congrArg (fun J : (chart_overlap c₁ c₂).IdealSheafData =>
      J.comap ((chart_overlap c₁ c₂).basicOpen g).ι) key
  · have hcs := chart_overlap_over_base c₁ c₂
    simp only [Category.assoc] at hcs ⊢
    rw [hcs]
  · have h_loc_18919 : ideal_sheaf_transform k
          ((((chart_overlap c₁ c₂).basicOpen g).ι ≫ chart_overlap_to_base c₁ c₂) ≫ p)
          (A.comap (((chart_overlap c₁ c₂).basicOpen g).ι ≫ chart_overlap_to_base c₁ c₂)) μ
        = ((ideal_sheaf_transform k p A μ).comap (chart_overlap_to_base c₁ c₂)).comap
            ((chart_overlap c₁ c₂).basicOpen g).ι := by
      simp only [ideal_transform_eq_iterate]
      rw [smooth_pullback_differential_ideal k p
        (((chart_overlap c₁ c₂).basicOpen g).ι ≫ chart_overlap_to_base c₁ c₂) (μ - 1) A]
      simp [Scheme.IdealSheafData.comap_comp]
    rw [h_loc_18919]
    obtain ⟨θ, hθ⟩ :=
      exists_subscheme_comap_map ((chart_overlap c₁ c₂).basicOpen g).ι
        ((ideal_sheaf_transform k p A μ).comap (chart_overlap_to_base c₁ c₂))
    have hsub : Set.range ⇑(((chart_overlap c₁ c₂).basicOpen g).ι).base ⊆
        (h_arg_12751 : Set ↥(chart_overlap c₁ c₂)) := by
      rw [Scheme.Opens.range_ι]
      intro z hz
      exact h_le_472 hz
    have hrange := range_subset_of_factor
      ((((ideal_sheaf_transform k p A μ).comap (chart_overlap_to_base c₁ c₂)).comap
        ((chart_overlap c₁ c₂).basicOpen g).ι).subschemeι)
      ((chart_overlap c₁ c₂).basicOpen g).ι θ
      (((ideal_sheaf_transform k p A μ).comap (chart_overlap_to_base c₁ c₂)).subschemeι) hθ h_arg_12751 hsub
    exact comp_eq_of_factor _ _ _
      ((((ideal_sheaf_transform k p A μ).comap (chart_overlap_to_base c₁ c₂)).subschemeι ⁻¹ᵁ h_arg_12751).ι)
      θ (IsOpenImmersion.lift _ θ hrange) (chart_overlap_to_base c₁ c₂) (chart_overlap_map c₁ c₂)
      hθ (IsOpenImmersion.lift_fac _ θ hrange) h_arg_1486

theorem ideal_invariant_positive_multiplicity (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p]
    (A : P.IdealSheafData) {μ : ℕ} (hμ : 1 ≤ μ) (hinv : ideal_multiplicity_condition k p A μ)
    (h_arg_2614 : ∀ x : P, ideal_order_at A x ≤ (μ : ℕ∞))
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (h_loc_17962 : ideal_sheaves_over_field p (H₁ :: N)) (h_loc_13015 : ideal_sheaves_over_field p (H₂ :: N))
    (hadm₁ : ideal_sheaf_order_condition_1 k p A μ H₁)
    (hadm₂ : ideal_sheaf_order_condition_1 k p A μ H₂) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (h_finite_134 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      order_at_least_locus A μ ⊆ Set.range ⇑g₁.base ∧
      order_at_least_locus A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@ideal_sheaf_transform k _ _ V (g₁ ≫ p) h_finite_134 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@ideal_sheaf_transform k _ _ V (g₁ ≫ p) h_finite_134 (A.comap g₁) μ).subschemeι ≫ g₂ :=
  boundary_order_comparison k p A μ N H₁ H₂
    (fun pt exists_ad_nilpotent_eigenvector_of_row_pairings =>
      order_invariance_boundary k p A hμ hinv N H₁ H₂ h_loc_17962 h_loc_13015 hadm₁ hadm₂ pt exists_ad_nilpotent_eigenvector_of_row_pairings)

end SchemeGeometry_7
