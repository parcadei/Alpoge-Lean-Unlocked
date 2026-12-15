import Mathlib
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.MemOrderAtLeastLocus_M29553
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.ExistsBoundAfterMatrixMap_M56247
import R.CompatibleTowerOfCenters_M23342
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.NoetherianSchemeCondition_M87560
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem map_comap_id (X : Scheme.{u}) (E : List X.IdealSheafData) :
    E.map (fun D => D.comap (𝟙 X)) = E := by
  induction E with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, Scheme.IdealSheafData.comap_id, ih]

theorem boundary_eq_comap_identity {X : Scheme.{u}} (E₁ E₂ : List X.IdealSheafData) (j₁ j₂ : ℕ)
    (hj₁ : j₁ < E₁.length) (hj₂ : j₂ < E₂.length)
    (heq : E₁.get ⟨j₁, hj₁⟩ = E₂.get ⟨j₂, hj₂⟩) :
    E₂.get ⟨j₂, hj₂⟩ = (E₁.get ⟨j₁, hj₁⟩).comap (𝟙 X) := by
  rw [Scheme.IdealSheafData.comap_id, heq]

private theorem eq_comap_id_of_eq {X : Scheme.{u}} {A B : X.IdealSheafData} (h : A = B) :
    A = B.comap (𝟙 X) := by
  rw [Scheme.IdealSheafData.comap_id]; exact h

private theorem boundary_relation_map_comap_id {X : Scheme.{u}} {A B : List X.IdealSheafData}
    (h : SchemeOverField.boundary_list_relation A B) :
    SchemeOverField.boundary_list_relation A (B.map fun D => D.comap (𝟙 X)) := by
  rw [map_comap_id]; exact h

private theorem get_append_cons_length {X : Scheme.{u}} (E₁ : List X.IdealSheafData)
    (D : X.IdealSheafData) (E₂ : List X.IdealSheafData)
    (h : E₁.length < (E₁ ++ D :: E₂).length) :
    (E₁ ++ D :: E₂).get ⟨E₁.length, h⟩ = D := by
  induction E₁ with
  | nil => rfl
  | cons a l ih => exact ih _

private theorem erase_idx_append_cons_length {X : Scheme.{u}} (E₁ : List X.IdealSheafData)
    (D : X.IdealSheafData) (E₂ : List X.IdealSheafData) :
    (E₁ ++ D :: E₂).eraseIdx E₁.length = E₁ ++ E₂ := by
  induction E₁ with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem blowup_compatible_of_identity {X : Scheme.{u}} (A B : BlowupSequence_1 X)
    (h : scheme_data_compatible (𝟙 X) A B) : A.isomorphic_blowup_sequences B := by
  unfold scheme_data_compatible at h
  obtain ⟨hlen, σ, h0, hpb, hc⟩ := h
  have hiso : ∀ (i : ℕ) (hi : i ≤ A.length), IsIso (σ i hi) := by
    intro i
    induction i with
    | zero =>
        intro hi
        have hh : σ 0 hi = A.isoZero.hom ≫ B.isoZero.inv := by
          rw [Iso.eq_comp_inv]
          simpa using h0
        rw [hh]
        infer_instance
    | succ k ih =>
        intro hi
        have hk : k < A.length := hi
        exact (hpb k hk).isIso_fst_of_isIso (ih (le_of_lt hk))
  unfold BlowupSequence_1.isomorphic_blowup_sequences
  exact ⟨hlen, fun i hi => @asIso Scheme _ _ _ (σ i hi) (hiso i hi), by simpa using h0,
    fun i hi => (hpb i hi).w, fun i hi => (hc i hi).symm⟩

namespace SchemeGeometry

theorem boundary_ideal_congr (T : SchemeOverField.{u})
    (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ)
    (hj₂ : j₂ < L₂.length) (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩) :
    boundary_ideal_sheaf (T.with_boundary L₁) j₁ hj₁ = boundary_ideal_sheaf (T.with_boundary L₂) j₂ hj₂ := by
  rw [boundary_ideal_eq (T.with_boundary L₁) j₁ hj₁,
    boundary_ideal_eq (T.with_boundary L₂) j₂ hj₂]
  show modify_ideal_along_divisor T.ideal T.mult (L₁.get ⟨j₁, hj₁⟩)
      = modify_ideal_along_divisor T.ideal T.mult (L₂.get ⟨j₂, hj₂⟩)
  rw [heq]

structure SchemeIdealListLaws : Prop where
  smooth_id : ∀ X : Scheme.{u}, AlgebraicGeometry.Smooth (𝟙 X)
  surjective_id : ∀ X : Scheme.{u}, AlgebraicGeometry.Surjective (𝟙 X)
  boundary_ideal_eq_of_get_eq :
    ∀ (T : SchemeOverField.{u}) (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ)
      (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      boundary_ideal (T.with_boundary L₂) j₂ hj₂ = boundary_ideal (T.with_boundary L₁) j₁ hj₁
  boundary_congr_of_erase :
    ∀ (T : SchemeOverField.{u}) (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ)
      (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      SchemeOverField.boundary_list_relation (L₂.eraseIdx j₂) (L₁.eraseIdx j₁) →
      SchemeOverField.boundary_list_relation
        (List.take (L₂.length - 1) ((boundary_at_index (T.with_boundary L₂) j₂ hj₂).eraseIdx j₂))
        (List.take (L₁.length - 1) ((boundary_at_index (T.with_boundary L₁) j₁ hj₁).eraseIdx j₁))

private theorem boundary_sequence_stage_extension (n : ℕ) (L O : scheme_parameter_type.{u})
    (hL : MarkedReductionCertificate (fun d => d < n) L O)
    (S : SchemeOverField.{u}) (j : ℕ) (hj : j < S.boundary.length)
    (I₀ : S.scheme.IdealSheafData) (E₀ : List S.scheme.IdealSheafData)
    (D' : S.scheme.IdealSheafData)
    (ψ : D'.subscheme ⟶ (replace_boundary_data S j hj I₀ E₀).scheme)
    [AlgebraicGeometry.Smooth ψ] [AlgebraicGeometry.Surjective ψ]
    (hq : ψ ≫ (replace_boundary_data S j hj I₀ E₀).structure_morphism_to_spec = D'.subschemeι ≫ S.structure_morphism_to_spec)
    (I₀' : S.scheme.IdealSheafData) (F : List S.scheme.IdealSheafData)
    (local_valuation_transfer_of_variable_family : (I₀.comap (S.boundary.get ⟨j, hj⟩).subschemeι).comap ψ = I₀'.comap D'.subschemeι)
    (h_loc_14001 : SchemeOverField.boundary_list_relation
      (List.map (fun DomainScaleBound => DomainScaleBound.comap ψ)
        (List.map (fun DomainScaleBound => DomainScaleBound.comap (S.boundary.get ⟨j, hj⟩).subschemeι)
          (List.take (S.boundary.length - 1) (E₀.eraseIdx j))))
      (List.map (fun DomainScaleBound => DomainScaleBound.comap D'.subschemeι) F))
    (hV₁ : (replace_boundary_data S j hj I₀ E₀).theta_value_entry_nonvanishing)
    (hd₁ : (replace_boundary_data S j hj I₀ E₀).dim < n)
    (hV₂ : (S.subst D'.subscheme (D'.subschemeι ≫ S.structure_morphism_to_spec) (I₀'.comap D'.subschemeι)
      (List.map (fun DomainScaleBound => DomainScaleBound.comap D'.subschemeι) F)).theta_value_entry_nonvanishing)
    (hd₂ : (S.subst D'.subscheme (D'.subschemeι ≫ S.structure_morphism_to_spec) (I₀'.comap D'.subschemeι)
      (List.map (fun DomainScaleBound => DomainScaleBound.comap D'.subschemeι) F)).dim < n) :
    scheme_data_compatible ψ
      (L (S.subst D'.subscheme (D'.subschemeι ≫ S.structure_morphism_to_spec) (I₀'.comap D'.subschemeι)
        (List.map (fun DomainScaleBound => DomainScaleBound.comap D'.subschemeι) F))).toBlowupSequence_1
      (L (replace_boundary_data S j hj I₀ E₀)).toBlowupSequence_1 := by
  rw [← local_valuation_transfer_of_variable_family] at hV₂ hd₂ ⊢
  have h_loc_20109 : SchemeOverField.boundary_list_relation
      ((replace_boundary_data S j hj I₀ E₀).pullback_scheme_data D'.subscheme
        (D'.subschemeι ≫ S.structure_morphism_to_spec) ψ).boundary
      (List.map (fun DomainScaleBound => DomainScaleBound.comap D'.subschemeι) F) := h_loc_14001
  have h_loc_13578 : (((replace_boundary_data S j hj I₀ E₀).pullback_scheme_data D'.subscheme
      (D'.subschemeι ≫ S.structure_morphism_to_spec) ψ).with_boundary
      (List.map (fun DomainScaleBound => DomainScaleBound.comap D'.subschemeι) F)).theta_value_entry_nonvanishing := hV₂
  have factorial_smul_divided_power : (((replace_boundary_data S j hj I₀ E₀).pullback_scheme_data D'.subscheme
      (D'.subschemeι ≫ S.structure_morphism_to_spec) ψ).with_boundary
      (List.map (fun DomainScaleBound => DomainScaleBound.comap D'.subschemeι) F)).dim < n := hd₂
  exact hL.char_zero_scheme_condition (replace_boundary_data S j hj I₀ E₀) hV₁ hd₁ D'.subscheme
    (D'.subschemeι ≫ S.structure_morphism_to_spec) ψ hq (List.map (fun DomainScaleBound => DomainScaleBound.comap D'.subschemeι) F)
    h_loc_20109 h_loc_13578 factorial_smul_divided_power

theorem boundary_entry_comparison
    (hbc : IdealSheafPullbackLaws.{u}) (h_loc_20222 : SchemeIdealListLaws.{u})
    (n : ℕ) (L O : scheme_parameter_type.{u}) (hL : MarkedReductionCertificate (fun d => d < n) L O)
    (T : SchemeOverField.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : T.scheme.IdealSheafData) (h_loc_9778 : List T.scheme.IdealSheafData)
    (hI : I₀' = I₀.comap (𝟙 T.scheme))
    (hE : SchemeOverField.boundary_list_relation
      (List.take (L₂.length - 1) (h_loc_9778.eraseIdx j₂))
      (List.map (fun D => D.comap (𝟙 T.scheme))
        (List.take (L₁.length - 1) (E₀.eraseIdx j₁))))
    (hV₁ : (replace_boundary_data (T.with_boundary L₁) j₁ hj₁ I₀ E₀).theta_value_entry_nonvanishing)
    (hd₁ : (replace_boundary_data (T.with_boundary L₁) j₁ hj₁ I₀ E₀).dim < n)
    (hV₂ : (replace_boundary_data (T.with_boundary L₂) j₂ hj₂ I₀' h_loc_9778).theta_value_entry_nonvanishing)
    (hd₂ : (replace_boundary_data (T.with_boundary L₂) j₂ hj₂ I₀' h_loc_9778).dim < n) :
    scheme_data_compatible
      (boundary_pullback_data (T.with_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) (boundary_eq_comap_identity L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (replace_boundary_data (T.with_boundary L₂) j₂ hj₂ I₀' h_loc_9778)).toBlowupSequence_1
      (L (replace_boundary_data (T.with_boundary L₁) j₁ hj₁ I₀ E₀)).toBlowupSequence_1 := by
  have hD : L₂.get ⟨j₂, hj₂⟩ = (L₁.get ⟨j₁, hj₁⟩).comap (𝟙 T.scheme) :=
    boundary_eq_comap_identity L₁ L₂ j₁ j₂ hj₁ hj₂ heq
  have h_loc_24505 : AlgebraicGeometry.Smooth (𝟙 T.scheme) := h_loc_20222.smooth_id T.scheme
  have h_surj_34 : AlgebraicGeometry.Surjective (𝟙 T.scheme) := h_loc_20222.surjective_id T.scheme
  have hsq := boundary_pullback_congr hbc (T.with_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme
    (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩) hD
  have h_loc_8557 : AlgebraicGeometry.Smooth
      (boundary_pullback_data (T.with_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) :=
    hbc.smooth_of_is_pullback T.scheme T.scheme
      ((T.with_boundary L₁).boundary.get ⟨j₁, hj₁⟩).subscheme (L₂.get ⟨j₂, hj₂⟩).subscheme
      ((T.with_boundary L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι (L₂.get ⟨j₂, hj₂⟩).subschemeι
      (𝟙 T.scheme)
      (boundary_pullback_data (T.with_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) hsq.flip h_loc_24505
  have hsur : AlgebraicGeometry.Surjective
      (boundary_pullback_data (T.with_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) :=
    @pullback_fst_surjective T.scheme T.scheme
      ((T.with_boundary L₁).boundary.get ⟨j₁, hj₁⟩).subscheme (L₂.get ⟨j₂, hj₂⟩).subscheme
      ((T.with_boundary L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι (L₂.get ⟨j₂, hj₂⟩).subschemeι
      (𝟙 T.scheme)
      (boundary_pullback_data (T.with_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) h_surj_34 hsq.flip
  have hw : (boundary_pullback_data (T.with_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) ≫ ((T.with_boundary L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι := by
    simpa using hsq.w
  have h2 : ((boundary_pullback_data (T.with_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) ≫ ((T.with_boundary L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι)
        ≫ (T.with_boundary L₁).structure_morphism_to_spec
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι ≫ (T.with_boundary L₁).structure_morphism_to_spec :=
    congrArg (fun f => f ≫ (T.with_boundary L₁).structure_morphism_to_spec) hw
  have hq : (boundary_pullback_data (T.with_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) ≫ (replace_boundary_data (T.with_boundary L₁) j₁ hj₁ I₀ E₀).structure_morphism_to_spec
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι ≫ (T.with_boundary L₁).structure_morphism_to_spec :=
    (Category.assoc _ _ _).symm.trans h2
  refine @boundary_sequence_stage_extension n L O hL (T.with_boundary L₁) j₁ hj₁ I₀ E₀
    (L₂.get ⟨j₂, hj₂⟩)
    (boundary_pullback_data (T.with_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) h_loc_8557 hsur hq I₀'
    (List.take (L₂.length - 1) (h_loc_9778.eraseIdx j₂)) ?_ ?_ hV₁ hd₁ hV₂ hd₂
  · rw [hI]
    exact subscheme_comap_naturality (𝟙 T.scheme) ((T.with_boundary L₁).boundary.get ⟨j₁, hj₁⟩)
      (L₂.get ⟨j₂, hj₂⟩) hD I₀
  · exact (boundary_relation_comap (𝟙 T.scheme)
      ((T.with_boundary L₁).boundary.get ⟨j₁, hj₁⟩) (L₂.get ⟨j₂, hj₂⟩) hD
      (List.take (L₁.length - 1) (E₀.eraseIdx j₁))
      (List.take (L₂.length - 1) (h_loc_9778.eraseIdx j₂)) hE).symm

theorem resolution_certificate_induction
    (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (n : ℕ) (L O : scheme_parameter_type.{u}) (hL : MarkedReductionCertificate (fun d => d < n) L O)
    (hbc : IdealSheafPullbackLaws.{u}) (h_loc_20222 : SchemeIdealListLaws.{u})
    (T : SchemeOverField.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (h_loc_14001 : SchemeOverField.boundary_list_relation (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.with_boundary L₁).theta_value_entry_nonvanishing)
    (h_arg_13623 : (T.with_boundary L₁).dim ≤ n)
    (h_loc_11790 : (T.with_boundary L₁).admissible_scheme_with_ideal)
    (h_arg_6344 : (T.with_boundary L₁).finite_type_ideal_condition hV₁.membership_eq)
    (h_loc_19652 : (order_at_least_locus (T.with_boundary L₁).ideal (T.with_boundary L₁).mult).Nonempty)
    (hV₂ : (T.with_boundary L₂).theta_value_entry_nonvanishing)
    (h_le_8568 : (T.with_boundary L₂).dim ≤ n)
    (h_loc_12713 : (T.with_boundary L₂).admissible_scheme_with_ideal)
    (h_arg_12752 : (T.with_boundary L₂).finite_type_ideal_condition hV₂.membership_eq)
    (h_loc_23539 : (order_at_least_locus (T.with_boundary L₂).ideal (T.with_boundary L₂).mult).Nonempty)
    (int_109 : boundary_ideal_sheaf (T.with_boundary L₁) j₁ hj₁ = ⊤) :
    scheme_data_compatible
      (boundary_pullback_data (T.with_boundary L₁) j₁ hj₁ (distinguished_ideal (T.with_boundary L₁))
        (boundary_ideals (T.with_boundary L₁)) T.scheme (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩)
        (boundary_eq_comap_identity L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (boundary_stage_1 (T.with_boundary L₂) j₂ hj₂)).toBlowupSequence_1
      (L (boundary_stage_1 (T.with_boundary L₁) j₁ hj₁)).toBlowupSequence_1 := by
  have h_loc_9389 : boundary_ideal_sheaf (T.with_boundary L₂) j₂ hj₂ = ⊤ := by
    rw [← boundary_ideal_congr T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
    exact int_109
  have h_loc_17201 : (L₁.eraseIdx j₁).length = L₁.length - 1 := by
    simp [List.length_eraseIdx, hj₁]
  have h_loc_6747 : (L₂.eraseIdx j₂).length = L₂.length - 1 := by
    simp [List.length_eraseIdx, hj₂]
  have ht₁ : List.take (L₁.length - 1) (L₁.eraseIdx j₁) = L₁.eraseIdx j₁ := by
    rw [← h_loc_17201]; simp
  have ht₂ : List.take (L₂.length - 1) (L₂.eraseIdx j₂) = L₂.eraseIdx j₂ := by
    rw [← h_loc_6747]; simp
  have hI : distinguished_ideal (T.with_boundary L₂)
      = (distinguished_ideal (T.with_boundary L₁)).comap (𝟙 T.scheme) :=
    (Scheme.IdealSheafData.comap_id _).symm
  have hE : SchemeOverField.boundary_list_relation
      (List.take (L₂.length - 1) ((boundary_ideals (T.with_boundary L₂)).eraseIdx j₂))
      (List.map (fun D => D.comap (𝟙 T.scheme))
        (List.take (L₁.length - 1) ((boundary_ideals (T.with_boundary L₁)).eraseIdx j₁))) := by
    rw [boundary_ideals_eq (T.with_boundary L₂), boundary_ideals_eq (T.with_boundary L₁)]
    show SchemeOverField.boundary_list_relation (List.take (L₂.length - 1) (L₂.eraseIdx j₂))
        (List.map (fun D => D.comap (𝟙 T.scheme)) (List.take (L₁.length - 1) (L₁.eraseIdx j₁)))
    rw [ht₁, ht₂, map_comap_id]
    exact h_loc_14001
  have polynomial_degree_condition_holds_11 : (boundary_stage_1 (T.with_boundary L₁) j₁ hj₁).theta_value_entry_nonvanishing :=
    h_gt_5.normalized_gap_reduction (T.with_boundary L₁) hV₁ h_loc_11790 h_arg_6344 j₁ hj₁ int_109
  have h_le_2148 : (boundary_stage_1 (T.with_boundary L₂) j₂ hj₂).theta_value_entry_nonvanishing :=
    h_gt_5.normalized_gap_reduction (T.with_boundary L₂) hV₂ h_loc_12713 h_arg_12752 j₂ hj₂ h_loc_9389
  have hda : (boundary_stage_1 (T.with_boundary L₁) j₁ hj₁).dim < n :=
    lt_of_lt_of_le (h_gt_5.boundary_step_spec (T.with_boundary L₁) hV₁ h_loc_19652 j₁ hj₁
      (distinguished_ideal (T.with_boundary L₁)) (boundary_ideals (T.with_boundary L₁))) h_arg_13623
  have hdb : (boundary_stage_1 (T.with_boundary L₂) j₂ hj₂).dim < n :=
    lt_of_lt_of_le (h_gt_5.boundary_step_spec (T.with_boundary L₂) hV₂ h_loc_23539 j₂ hj₂
      (distinguished_ideal (T.with_boundary L₂)) (boundary_ideals (T.with_boundary L₂))) h_le_8568
  exact boundary_entry_comparison hbc h_loc_20222 n L O hL T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    (distinguished_ideal (T.with_boundary L₁)) (boundary_ideals (T.with_boundary L₁))
    (distinguished_ideal (T.with_boundary L₂)) (boundary_ideals (T.with_boundary L₂))
    hI hE polynomial_degree_condition_holds_11 hda h_le_2148 hdb

theorem resolution_certificate_shift
    (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (n : ℕ) (L O : scheme_parameter_type.{u}) (hL : MarkedReductionCertificate (fun d => d < n) L O)
    (hbc : IdealSheafPullbackLaws.{u}) (h_loc_20222 : SchemeIdealListLaws.{u})
    (T : SchemeOverField.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (h_loc_14001 : SchemeOverField.boundary_list_relation (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.with_boundary L₁).theta_value_entry_nonvanishing)
    (h_arg_13623 : (T.with_boundary L₁).dim ≤ n)
    (h_loc_11790 : (T.with_boundary L₁).admissible_scheme_with_ideal)
    (h_arg_6344 : (T.with_boundary L₁).finite_type_ideal_condition hV₁.membership_eq)
    (h_loc_19652 : (order_at_least_locus (T.with_boundary L₁).ideal (T.with_boundary L₁).mult).Nonempty)
    (hV₂ : (T.with_boundary L₂).theta_value_entry_nonvanishing)
    (h_le_8568 : (T.with_boundary L₂).dim ≤ n)
    (h_loc_12713 : (T.with_boundary L₂).admissible_scheme_with_ideal)
    (h_arg_12752 : (T.with_boundary L₂).finite_type_ideal_condition hV₂.membership_eq)
    (h_loc_23539 : (order_at_least_locus (T.with_boundary L₂).ideal (T.with_boundary L₂).mult).Nonempty)
    (int_109 : boundary_ideal_sheaf (T.with_boundary L₁) j₁ hj₁ ≠ ⊤) :
    scheme_data_compatible
      (boundary_pullback_data (T.with_boundary L₁) j₁ hj₁ (boundary_ideal (T.with_boundary L₁) j₁ hj₁)
        (boundary_at_index (T.with_boundary L₁) j₁ hj₁) T.scheme (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩)
        (boundary_eq_comap_identity L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (boundary_stage (T.with_boundary L₂) j₂ hj₂)).toBlowupSequence_1
      (L (boundary_stage (T.with_boundary L₁) j₁ hj₁)).toBlowupSequence_1 := by
  have h_loc_9389 : boundary_ideal_sheaf (T.with_boundary L₂) j₂ hj₂ ≠ ⊤ := by
    rw [← boundary_ideal_congr T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
    exact int_109
  have hI := eq_comap_id_of_eq (h_loc_20222.boundary_ideal_eq_of_get_eq T L₁ L₂ j₁ hj₁ j₂ hj₂ heq)
  have hE := boundary_relation_map_comap_id (h_loc_20222.boundary_congr_of_erase T L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_loc_14001)
  have polynomial_degree_condition_holds_11 : (boundary_stage (T.with_boundary L₁) j₁ hj₁).theta_value_entry_nonvanishing :=
    h_gt_5.normalized_gap_basis_criterion_1 (T.with_boundary L₁) hV₁ h_loc_11790 h_arg_6344 j₁ hj₁ int_109
  have h_le_2148 : (boundary_stage (T.with_boundary L₂) j₂ hj₂).theta_value_entry_nonvanishing :=
    h_gt_5.normalized_gap_basis_criterion_1 (T.with_boundary L₂) hV₂ h_loc_12713 h_arg_12752 j₂ hj₂ h_loc_9389
  have hda : (boundary_stage (T.with_boundary L₁) j₁ hj₁).dim < n :=
    lt_of_lt_of_le (h_gt_5.boundary_step_spec (T.with_boundary L₁) hV₁ h_loc_19652 j₁ hj₁
      (boundary_ideal (T.with_boundary L₁) j₁ hj₁)
      (boundary_at_index (T.with_boundary L₁) j₁ hj₁)) h_arg_13623
  have hdb : (boundary_stage (T.with_boundary L₂) j₂ hj₂).dim < n :=
    lt_of_lt_of_le (h_gt_5.boundary_step_spec (T.with_boundary L₂) hV₂ h_loc_23539 j₂ hj₂
      (boundary_ideal (T.with_boundary L₂) j₂ hj₂)
      (boundary_at_index (T.with_boundary L₂) j₂ hj₂)) h_le_8568
  exact boundary_entry_comparison hbc h_loc_20222 n L O hL T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    (boundary_ideal (T.with_boundary L₁) j₁ hj₁) (boundary_at_index (T.with_boundary L₁) j₁ hj₁)
    (boundary_ideal (T.with_boundary L₂) j₂ hj₂) (boundary_at_index (T.with_boundary L₂) j₂ hj₂)
    hI hE polynomial_degree_condition_holds_11 hda h_le_2148 hdb

structure BoundaryListResolution (hres : scheme_resolution_property_3.{u}) (n : ℕ)
    (L : scheme_parameter_type.{u}) : Prop where
  gap_basis_scheme_condition :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (h_arg_1931 : T.dim ≤ n) (h_arg_1747 : T.admissible_scheme_with_ideal)
      (h_arg_3035 : T.finite_type_ideal_condition hV.membership_eq) (L₁ L₂ : List T.scheme.IdealSheafData)
      (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      SchemeOverField.boundary_list_relation (L₂.eraseIdx j₂) (L₁.eraseIdx j₁) →
      (T.with_boundary L₁).theta_value_entry_nonvanishing → (T.with_boundary L₂).theta_value_entry_nonvanishing →
      scheme_data_compatible (𝟙 T.scheme)
        (((scheme_data_of_resolution hres).iterate_scheme_data L j₂ (T.with_boundary L₂)).toBlowupSequence_1)
        (((scheme_data_of_resolution hres).iterate_scheme_data L j₁ (T.with_boundary L₁)).toBlowupSequence_1)

theorem shift_principle_of_resolution (hres : scheme_resolution_property_3.{u}) (n : ℕ)
    (L : scheme_parameter_type.{u}) (h_loc_20222 : BoundaryListResolution hres n L) :
    IdealSheafShiftPrinciple (fun d => d ≤ n) fun j => (scheme_data_of_resolution hres).iterate_scheme_data L j := by
  refine ⟨?_⟩
  intro T hdim hO hft h_loc_16078 E₁ E₂ E₁' E₂' D h_arg_3497 h_loc_18396 hV1 hV2
  have h_loc_842 : E₁.length < (E₁ ++ D :: E₂).length := by simp
  have h_loc_9391 : E₁'.length < (E₁' ++ D :: E₂').length := by simp
  have h_loc_13102 : (E₁' ++ D :: E₂').get ⟨E₁'.length, h_loc_9391⟩
      = (E₁ ++ D :: E₂).get ⟨E₁.length, h_loc_842⟩ := by
    rw [get_append_cons_length, get_append_cons_length]
  have hbe : SchemeOverField.boundary_list_relation ((E₁ ++ D :: E₂).eraseIdx E₁.length)
      ((E₁' ++ D :: E₂').eraseIdx E₁'.length) := by
    rw [erase_idx_append_cons_length, erase_idx_append_cons_length]
    exact h_arg_3497.boundary_relation_append h_loc_18396
  have h_loc_3471 := h_loc_20222.gap_basis_scheme_condition (T.with_boundary (E₁' ++ D :: E₂')) hV2
    hdim hO h_loc_16078 (E₁' ++ D :: E₂') (E₁ ++ D :: E₂) E₁'.length h_loc_9391 E₁.length h_loc_842
    h_loc_13102 hbe hV2 hV1
  exact blowup_compatible_of_identity _ _ h_loc_3471

end SchemeGeometry

end SchemeGeometry_7

end
