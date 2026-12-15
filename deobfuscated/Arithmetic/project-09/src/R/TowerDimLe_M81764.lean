import Mathlib
import R.SchemeResolutionProperty_M25534
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.SupportComapIso_M53566
import R.MarkedIdealReductionOfTwoLe_M44920
import R.SmoothCenterHypotheses_M37205
import R.BddAboveOfOrderBound_M63285
import R.BoundaryAdjustedIdealEqOfUnique_M50169
import R.BoundaryIdealFactorization_M28420
import R.ExistsRootReflectionMatrix_M99844
import R.NormalizedGapOfFactorization_M44066
import R.EventuallySiegelFamilyEstimate_M44529
import R.AdmissibleNonemptyCenter_M37079
import R.IntegralLieBracketBasis_M20838
import R.MonomialIdealFactorization_M04777
import R.SmoothPushforward_M01475
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.SemilinearDegreeTransfer_M95436
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

section Transport

theorem list_comap_id (B : Scheme.{u}) (E : List B.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap (𝟙 B)) E = E := by
  have h : ∀ D : B.IdealSheafData, D.comap (𝟙 B) = D := fun D => by simp
  induction E with
  | nil => rfl
  | cons D E ih => rw [List.map_cons, h D, ih]

theorem order_locus_comap_eq_to_hom {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData) (c : ℕ) :
    order_at_least_locus (J.comap (eqToHom h)) c = (eqToHom h).base ⁻¹' order_at_least_locus J c := by
  subst h
  simp

theorem scheme_with_ideal_congr_1 {k : Type u} [Field k] {A : Scheme.{u}}
    {p q : A ⟶ Spec (CommRingCat.of k)} {I J : A.IdealSheafData} {m n : ℕ}
    {E F : List A.IdealSheafData} (hp : p = q) (hI : I = J) (hm : m = n) (hE : E = F)
    (h : (SchemeOverField.mk k A p I m E).theta_value_entry_nonvanishing) :
    (SchemeOverField.mk k A q J n F).theta_value_entry_nonvanishing := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem transform_ideal_list_eq_boundary {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealBoundarySequence p I m E) (i : ℕ) (hi : i ≤ s.length) :
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.transform_ideal_list_2 E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      rw [SchemeTowerOver.transform_list_zero]
      exact s.boundary_zero.symm
  | succ i ih =>
      intro hi
      have hlt : i < s.length := hi
      rw [SchemeTowerOver.boundary_succ, ih (Nat.le_of_lt hlt)]
      exact (s.local_index_lt i hlt).symm

end Transport

section h_arg_8581

abbrev dimension_induction_specialization (T : SchemeOverField.{u}) (A : scheme_parameter_type.{u}) :
    (S : SchemeOverField.{u}) → S.dim ≤ T.dim → S.UltrafilterSpecialization :=
  fun S _ => A S

private theorem quasi_compact_of_noetherian_source {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : AlgebraicGeometry.IsNoetherian X) : AlgebraicGeometry.QuasiCompact f := by
  have := h
  infer_instance

private theorem locally_finite_type_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.LocallyOfFiniteType f := by
  have := h
  infer_instance

theorem normalized_gap_basis_terminal (h_arg_5711 : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (tower_end_with_ideal T s (s.ideal s.length) T.mult).theta_value_entry_nonvanishing := by
  have hlen : s.length ≤ s.boundary_tower_of_maximal.length :=
    le_of_eq (IdealSheafTowerWithProjections.induced_tower_length s).symm
  have eval2_smul_of_is_homogeneous : Smooth (s.proj s.length ≫ T.structure_morphism_to_spec) := by
    have h := IdealBoundarySequence.smooth_boundary_morphism scheme_ideal_principle hT s.boundary_tower_of_maximal
      s.length hlen
    rwa [IdealSheafTowerWithProjections.boundary_morphism_eq_proj_comp] at h
  have hnz : is_admissible_center (s.ideal s.length) := by
    have h := IdealBoundarySequence.admissible_center_tower_invariant scheme_ideal_principle hT
      s.boundary_tower_of_maximal s.length hlen
    rwa [IdealSheafTowerWithProjections.boundary_tower_ideal_eq] at h
  have h_loc_23664 : ideal_sheaves_over_field (s.proj s.length ≫ T.structure_morphism_to_spec) (s.boundary s.length) := by
    have h := IdealBoundarySequence.boundary_over_field_at_stage scheme_ideal_principle hT s.boundary_tower_of_maximal
      s.length hlen
    rwa [IdealSheafTowerWithProjections.boundary_morphism_eq_proj_comp, IdealSheafTowerWithProjections.boundary_tower_of_maximal_boundary] at h
  have hno : AlgebraicGeometry.IsNoetherian (s.obj s.length) := by
    have h := IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hT s.boundary_tower_of_maximal
      s.length hlen
    rwa [IdealSheafTowerWithProjections.boundary_tower_obj_eq] at h
  exact ⟨hT.charZero, locally_finite_type_of_smooth _ eval2_smul_of_is_homogeneous, hnz, hT.one_le_mult,
    quasi_compact_of_noetherian_source _ hno, eval2_smul_of_is_homogeneous, h_loc_23664⟩

theorem tower_dim_le (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    (tower_end_with_ideal T s J μ).dim ≤ T.dim := by
  rw [tower_end_dim]
  have hlen : s.length ≤ s.boundary_tower_of_maximal.length :=
    le_of_eq (IdealSheafTowerWithProjections.induced_tower_length s).symm
  have h := hG.scheme_data_4.stage_dimension_le T hT s.boundary_tower_of_maximal s.length hlen
  rwa [IdealSheafTowerWithProjections.boundary_tower_obj_eq] at h

theorem terminal_ideal_transform_relation (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}}
    (hT : T.theta_value_entry_nonvanishing) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    MonomialIdealFactorization (s.boundary s.length) (s.ideal s.length)
      (transform_ideal_sheaf_1 (s.boundary s.length) (s.ideal s.length)) (terminal_ideal T s) := by
  have h := hG.monomial_factorization_of_normalized (tower_end_with_ideal T s (s.ideal s.length) T.mult)
    (normalized_gap_basis_terminal hG hT s)
  exact h

theorem exists_terminal_order_bound (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}}
    (hT : T.theta_value_entry_nonvanishing) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    ∃ B : ℕ, ∀ x : ↥(s.obj s.length), ideal_order_at (terminal_ideal T s) x ≤ (B : ℕ∞) := by
  have wed_100 := normalized_gap_basis_terminal hG hT s
  have hnz : is_admissible_center (s.ideal s.length) := wed_100.sheaf_membership_identity
  have hsplit := terminal_ideal_transform_relation hG hT s
  have h_loc_10360 : is_admissible_center (terminal_ideal T s) :=
    hsplit.residual_factor_admissible hnz
  exact hG.scheme_data_4.normalized_gap_pullback (tower_end_with_ideal T s (s.ideal s.length) T.mult) wed_100
    (terminal_ideal T s) h_loc_10360

theorem smooth_center_tower_local_property (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}}
    (hT : T.theta_value_entry_nonvanishing) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (x : ↥(s.obj s.length)) :
    ideal_order_at (terminal_ideal T s) x ≤ ((ideal_sheaf_tower_length_1 T s : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := exists_terminal_order_bound hG hT s
  have h : ideal_sheaf_tower_length_1 T s = ideal_sheaf_order (terminal_ideal T s) := rfl
  rw [h]
  exact point_order_le_global_order (terminal_ideal T s) hB x

abbrev tower_scheme_with_ideal (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) : SchemeOverField.{u} :=
  tower_end_with_ideal T s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)

theorem normalized_gap_basis_of_admissible_tower (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) (hcont : admissible_ideal_tower T s) :
    (tower_scheme_with_ideal T s).theta_value_entry_nonvanishing := by
  have hbase : (tower_end_with_ideal T s (s.ideal s.length) T.mult).theta_value_entry_nonvanishing := normalized_gap_basis_terminal hG hT s
  have hsplit : MonomialIdealFactorization (s.boundary s.length) (s.ideal s.length)
      (transform_ideal_sheaf_1 (s.boundary s.length) (s.ideal s.length)) (terminal_ideal T s) :=
    terminal_ideal_transform_relation hG hT s
  have h_loc_23329 : is_admissible_center (s.ideal s.length) := hbase.sheaf_membership_identity
  have hnz : is_admissible_center (terminal_ideal T s) :=
    hsplit.residual_factor_admissible h_loc_23329
  have h_loc_2456 : 1 ≤ ideal_sheaf_tower_length_1 T s :=
    le_trans hT.one_le_mult ((terminal_order_locus_nonempty T s).1 hcont).1
  exact ⟨hbase.charZero, hbase.membership_eq, hnz, h_loc_2456, hbase.quasi_compact, hbase.smooth,
    hbase.scheme_compatibility⟩

end h_arg_8581

section Round

theorem admissible_tower_dim_bound (hG : SmoothCenterHypotheses_1.{u}) {n : ℕ} {A B : scheme_parameter_type.{u}}
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (hdim : T.dim ≤ n) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hcont : admissible_ideal_tower T s) :
    (IdealSheafTowerWithProjections.compatible_tower_of_centers
          (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
            (tower_dim_le hG hT s _ _))).toSchemeTowerOver.SchemeTowerIdealConditions
      (s.proj s.length ≫ T.structure_morphism_to_spec) (s.ideal s.length) T.mult (s.boundary s.length) := by
  have hμ : T.mult ≤ ideal_sheaf_tower_length_1 T s := ((terminal_order_locus_nonempty T s).1 hcont).1
  have hTop : (tower_end_with_ideal T s (s.ideal s.length) T.mult).theta_value_entry_nonvanishing := normalized_gap_basis_terminal hG hT s
  have haux : (tower_scheme_with_ideal T s).theta_value_entry_nonvanishing := normalized_gap_basis_of_admissible_tower hG hT s hcont
  have hsplit : MonomialIdealFactorization (s.boundary s.length) (s.ideal s.length)
      (transform_ideal_sheaf_1 (s.boundary s.length) (s.ideal s.length)) (terminal_ideal T s) :=
    terminal_ideal_transform_relation hG hT s
  have h_le_52 : (tower_scheme_with_ideal T s).dim ≤ n :=
    le_trans (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)) hdim
  have h_loc_25128 : (tower_scheme_with_ideal T s).admissible_scheme_with_ideal :=
    (SchemeOverField.order_bound_iff (tower_scheme_with_ideal T s)).2 fun x =>
      smooth_center_tower_local_property hG hT s x
  have h_loc_11950 := hspec.order_le (tower_scheme_with_ideal T s) haux h_le_52 h_loc_25128
  exact smooth_center_order_bound hG hTop hsplit hμ
    (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
      (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s))) h_loc_11950

def smooth_center_tower_step (hG : SmoothCenterHypotheses_1.{u}) {n : ℕ} {A B : scheme_parameter_type.{u}}
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (hdim : T.dim ≤ n) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hcont : admissible_ideal_tower T s) :
    IdealSheafTowerWithProjections (s.proj s.length ≫ T.structure_morphism_to_spec) (s.ideal s.length) T.mult
      (s.boundary s.length) :=
  SchemeTowerOver.ideal_sheaf_tower_of_centers
    (IdealSheafTowerWithProjections.compatible_tower_of_centers
        (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
          (tower_dim_le hG hT s _ _))).toSchemeTowerOver
    (s.proj s.length ≫ T.structure_morphism_to_spec) (s.ideal s.length) T.mult (s.boundary s.length)
    (admissible_tower_dim_bound hG hspec hT hdim s hcont)

@[simp]
theorem admissible_tower_terminal_condition (hG : SmoothCenterHypotheses_1.{u}) {n : ℕ} {A B : scheme_parameter_type.{u}}
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (hdim : T.dim ≤ n) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hcont : admissible_ideal_tower T s) :
    (smooth_center_tower_step hG hspec hT hdim s hcont).length =
      (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
        (tower_dim_le hG hT s _ _)).length := by
  exact IdealSheafTowerWithProjections.compatible_tower_length
    (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
      (tower_dim_le hG hT s _ _))

private theorem order_locus_comap_nonempty {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    (hp : AlgebraicGeometry.Smooth p) (e : Y ≅ X) (N : X.IdealSheafData) (c : ℕ)
    (eva_108 : (order_at_least_locus N c).Nonempty) :
    (order_at_least_locus (N.comap e.hom) c).Nonempty := by
  have := hp
  have : AlgebraicGeometry.Smooth e.inv := inferInstance
  obtain ⟨x, hx⟩ := eva_108
  have hcomp : (N.comap e.hom).comap e.inv = N := by
    rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id]
    simp
  have hsub := image_order_locus_subset k p e.inv (N.comap e.hom) c
  rw [hcomp] at hsub
  exact ⟨_, hsub (Set.mem_image_of_mem _ hx)⟩

theorem admissible_tower_order_pos (hG : SmoothCenterHypotheses_1.{u}) {n : ℕ} {A B : scheme_parameter_type.{u}}
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (hdim : T.dim ≤ n) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hcont : admissible_ideal_tower T s) :
    0 < (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
      (tower_dim_le hG hT s _ _)).length := by
  have haux : (tower_scheme_with_ideal T s).theta_value_entry_nonvanishing := normalized_gap_basis_of_admissible_tower hG hT s hcont
  have h_le_52 : (tower_scheme_with_ideal T s).dim ≤ n :=
    le_trans (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)) hdim
  have h_loc_25128 : (tower_scheme_with_ideal T s).admissible_scheme_with_ideal :=
    (SchemeOverField.order_bound_iff (tower_scheme_with_ideal T s)).2 fun x =>
      smooth_center_tower_local_property hG hT s x
  have key : 0 < (A (tower_scheme_with_ideal T s)).length := by
    by_contra house_zero_2
    have hlen : (A (tower_scheme_with_ideal T s)).length = 0 := by omega
    have hres := hspec.smooth_scheme_of_char_zero (tower_scheme_with_ideal T s) haux h_le_52 h_loc_25128
    rw [IdealBoundarySequence.terminal_iff_order_locus_empty] at hres
    rw [IdealBoundarySequence.terminal_ideal_eq] at hres
    rw [hlen] at hres
    rw [IdealBoundarySequence.eq_zero_of_pderiv_closed] at hres
    have := haux.charZero
    have h_le_2947 : AlgebraicGeometry.Smooth ((A (tower_scheme_with_ideal T s)).boundary_structure_morphism 0) :=
      IdealBoundarySequence.smooth_boundary_morphism scheme_ideal_principle haux
        (A (tower_scheme_with_ideal T s)) 0 (Nat.zero_le _)
    have eva_108 : (order_at_least_locus ((tower_scheme_with_ideal T s).ideal.comap
        (A (tower_scheme_with_ideal T s)).isoZero.hom) (tower_scheme_with_ideal T s).mult).Nonempty :=
      order_locus_comap_nonempty ((A (tower_scheme_with_ideal T s)).boundary_structure_morphism 0) h_le_2947
        (A (tower_scheme_with_ideal T s)).isoZero (tower_scheme_with_ideal T s).ideal
        (tower_scheme_with_ideal T s).mult (((terminal_order_locus_nonempty T s).1 hcont).2)
    exact absurd hres (Set.nonempty_iff_ne_empty.mp eva_108)
  exact key

theorem admissible_tower_continuation (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) (hcont : admissible_ideal_tower T s) :
    ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A) s =
      s.append_reindexed_tower_maps (smooth_center_tower_step hG hspec hT hdim s hcont) hinv := by
  have h := specialization_by_dimension_induction hinv T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
    (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s))
    (admissible_tower_dim_bound hG hspec hT hdim s hcont)
  exact h

private theorem boundary_adjusted_ideal_transport {A B : Scheme.{u}} (hAB : A = B)
    (F : List B.IdealSheafData) (J : B.IdealSheafData) :
    boundary_adjusted_ideal (List.map (fun D : B.IdealSheafData => D.comap (eqToHom hAB)) F)
        (J.comap (eqToHom hAB)) = (boundary_adjusted_ideal F J).comap (eqToHom hAB) := by
  subst hAB
  simp only [eqToHom_refl]
  rw [list_comap_id]
  simp

theorem append_positive_ideal_tower (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (t : IdealSheafTowerWithProjections (s.proj s.length ≫ T.structure_morphism_to_spec) (s.ideal s.length) T.mult
      (s.boundary s.length))
    (ht : 0 < t.length)
    (h : (s.append_reindexed_tower_maps t hinv).obj (s.append_reindexed_tower_maps t hinv).length = t.obj t.length) :
    terminal_ideal T (s.append_reindexed_tower_maps t hinv) =
      (boundary_adjusted_ideal (t.boundary t.length) (t.ideal t.length)).comap (eqToHom h) := by
  have key : ∀ D : MarkedScheme.{u} T.base,
      D = (s.append_reindexed_tower_maps t hinv).exp_bound_of_based_comparison (s.append_reindexed_tower_maps t hinv).length →
      ∀ hh : D.embedding_comparison_of_general_type = t.obj t.length,
        boundary_adjusted_ideal D.boundary D.ideal =
          (boundary_adjusted_ideal (t.boundary t.length) (t.ideal t.length)).comap (eqToHom hh) := by
    intro D hD
    subst hD
    rw [IdealSheafTowerWithProjections.tower_terminal_iso_compatibility s t hinv ht]
    intro hh
    simp only [MarkedScheme.transport_ideal_1, MarkedScheme.transport_boundary]
    exact boundary_adjusted_ideal_transport hh (t.boundary t.length) (t.ideal t.length)
  exact key ((s.append_reindexed_tower_maps t hinv).exp_bound_of_based_comparison (s.append_reindexed_tower_maps t hinv).length) rfl h

private def marked_scheme_complexity {k : Type u} [Field k] (D : MarkedScheme.{u} k) : ℕ :=
  ideal_sheaf_order (boundary_adjusted_ideal D.boundary D.ideal)

private theorem embedding_invariant_transport {k : Type u} [Field k] (D : MarkedScheme.{u} k)
    {Y : Scheme.{u}} (hY : Y = D.embedding_comparison_of_general_type) :
    marked_scheme_complexity (D.eventually_siegel_family_estimate (eqToIso hY)) = marked_scheme_complexity D := by
  subst hY
  rw [eqToIso_refl, MarkedScheme.transport_refl]

private theorem monomial_factorization_congr {X : Scheme.{u}}
    {E F : List X.IdealSheafData} {I J M N : X.IdealSheafData} (hE : E = F) (hI : I = J)
    (h : MonomialIdealFactorization F J M N) : MonomialIdealFactorization E I M N := by
  subst hE
  subst hI
  exact h

private theorem compatible_tower_stage {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealBoundarySequence p I m E) (J : X.IdealSheafData) (c : ℕ) (i : ℕ) :
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.ideal_transform_tower J c i
      = IdealBoundarySequence.controlled_transform_1 s J c i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      exact congrArg
        (fun Z : (s.extend_by_product i).IdealSheafData =>
          semilinear_degree_transfer (Z.comap (s.transition_map i)) (s.exists_nonzero_poly_vanishing_on_exceptional i) c) ih

private theorem admissible_tower_order_pos_1 (hG : SmoothCenterHypotheses_1.{u}) {n : ℕ} {A B : scheme_parameter_type.{u}}
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (hdim : T.dim ≤ n) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hcont : admissible_ideal_tower T s) :
    0 < (smooth_center_tower_step hG hspec hT hdim s hcont).length := by
  rw [admissible_tower_terminal_condition hG hspec hT hdim s hcont]
  exact admissible_tower_order_pos hG hspec hT hdim s hcont

private theorem admissible_tower_end_condition (hG : SmoothCenterHypotheses_1.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}}
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (hdim : T.dim ≤ n) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hcont : admissible_ideal_tower T s) :
    (smooth_center_tower_step hG hspec hT hdim s hcont).boundary
        (smooth_center_tower_step hG hspec hT hdim s hcont).length
      = (A (tower_scheme_with_ideal T s)).boundary (A (tower_scheme_with_ideal T s)).length :=
  transform_ideal_list_eq_boundary (A (tower_scheme_with_ideal T s)) (A (tower_scheme_with_ideal T s)).length le_rfl

private theorem admissible_tower_order_bound_1 (hG : SmoothCenterHypotheses_1.{u}) {n : ℕ} {A B : scheme_parameter_type.{u}}
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (hdim : T.dim ≤ n) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hcont : admissible_ideal_tower T s) :
    (smooth_center_tower_step hG hspec hT hdim s hcont).ideal (smooth_center_tower_step hG hspec hT hdim s hcont).length
      = IdealBoundarySequence.controlled_transform_1 (A (tower_scheme_with_ideal T s))
          (tower_end_with_ideal T s (s.ideal s.length) T.mult).ideal
          (tower_end_with_ideal T s (s.ideal s.length) T.mult).mult
          (A (tower_scheme_with_ideal T s)).length :=
  compatible_tower_stage
    (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
      (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)))
    (s.ideal s.length) T.mult
    (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
      (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s))).length

private theorem admissible_tower_center_condition (hG : SmoothCenterHypotheses_1.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}}
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (hdim : T.dim ≤ n) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hcont : admissible_ideal_tower T s) :
    boundary_adjusted_ideal
        ((smooth_center_tower_step hG hspec hT hdim s hcont).boundary
          (smooth_center_tower_step hG hspec hT hdim s hcont).length)
        ((smooth_center_tower_step hG hspec hT hdim s hcont).ideal
          (smooth_center_tower_step hG hspec hT hdim s hcont).length)
      = (A (tower_scheme_with_ideal T s)).ideal (A (tower_scheme_with_ideal T s)).length := by
  have h_loc_24055 : T.mult ≤ ideal_sheaf_tower_length_1 T s := ((terminal_order_locus_nonempty T s).1 hcont).1
  have hTop : (tower_end_with_ideal T s (s.ideal s.length) T.mult).theta_value_entry_nonvanishing := normalized_gap_basis_terminal hG hT s
  have haux : (tower_scheme_with_ideal T s).theta_value_entry_nonvanishing := normalized_gap_basis_of_admissible_tower hG hT s hcont
  have hsplit : MonomialIdealFactorization (s.boundary s.length) (s.ideal s.length)
      (transform_ideal_sheaf_1 (s.boundary s.length) (s.ideal s.length)) (terminal_ideal T s) :=
    terminal_ideal_transform_relation hG hT s
  have h_le_52 : (tower_scheme_with_ideal T s).dim ≤ n :=
    le_trans (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)) hdim
  have h_loc_25128 : (tower_scheme_with_ideal T s).admissible_scheme_with_ideal :=
    (SchemeOverField.order_bound_iff (tower_scheme_with_ideal T s)).2 fun x =>
      smooth_center_tower_local_property hG hT s x
  have h_loc_7108 := hspec.order_le (tower_scheme_with_ideal T s) haux h_le_52 h_loc_25128
  have commuting_matrix_polynomial_relation := (split_ideal_boundary_sequence hG hTop hsplit h_loc_24055 (A (tower_scheme_with_ideal T s)) h_loc_7108
      (A (tower_scheme_with_ideal T s)).length le_rfl).1
  have hvalid := normalized_gap_basis_terminal hG hTop (smooth_center_tower_step hG hspec hT hdim s hcont)
  exact hG.boundary_adjusted_ideal_eq_of_unique _ hvalid _ _
    (monomial_factorization_congr (admissible_tower_end_condition hG hspec hT hdim s hcont)
      (admissible_tower_order_bound_1 hG hspec hT hdim s hcont) commuting_matrix_polynomial_relation)

private theorem admissible_tower_extension_1 (hG : SmoothCenterHypotheses_1.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}}
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (hdim : T.dim ≤ n) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hcont : admissible_ideal_tower T s) :
    ideal_sheaf_order ((A (tower_scheme_with_ideal T s)).ideal (A (tower_scheme_with_ideal T s)).length)
      < ideal_sheaf_tower_length_1 T s := by
  have h_loc_24055 : T.mult ≤ ideal_sheaf_tower_length_1 T s := ((terminal_order_locus_nonempty T s).1 hcont).1
  have h_loc_14143 : 1 ≤ ideal_sheaf_tower_length_1 T s := le_trans hT.one_le_mult h_loc_24055
  have haux : (tower_scheme_with_ideal T s).theta_value_entry_nonvanishing := normalized_gap_basis_of_admissible_tower hG hT s hcont
  have h_le_52 : (tower_scheme_with_ideal T s).dim ≤ n :=
    le_trans (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)) hdim
  have h_loc_25128 : (tower_scheme_with_ideal T s).admissible_scheme_with_ideal :=
    (SchemeOverField.order_bound_iff (tower_scheme_with_ideal T s)).2 fun x =>
      smooth_center_tower_local_property hG hT s x
  have hres := hspec.smooth_scheme_of_char_zero (tower_scheme_with_ideal T s) haux h_le_52 h_loc_25128
  rw [IdealBoundarySequence.terminal_iff_order_locus_empty, IdealBoundarySequence.terminal_ideal_eq] at hres
  exact tower_pointwise_order_bound (A (tower_scheme_with_ideal T s))
    (hspec.order_le (tower_scheme_with_ideal T s) haux h_le_52 h_loc_25128) hres h_loc_14143

theorem admissible_tower_order_bound (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) (hcont : admissible_ideal_tower T s) :
    ideal_sheaf_tower_length_1 T (ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A) s) < ideal_sheaf_tower_length_1 T s := by
  have ht : 0 < (smooth_center_tower_step hG hspec hT hdim s hcont).length :=
    admissible_tower_order_pos_1 hG hspec hT hdim s hcont
  have hconv : ideal_sheaf_tower_length_1 T (s.append_reindexed_tower_maps (smooth_center_tower_step hG hspec hT hdim s hcont) hinv)
      = ideal_sheaf_order (boundary_adjusted_ideal
          ((smooth_center_tower_step hG hspec hT hdim s hcont).boundary
            (smooth_center_tower_step hG hspec hT hdim s hcont).length)
          ((smooth_center_tower_step hG hspec hT hdim s hcont).ideal
            (smooth_center_tower_step hG hspec hT hdim s hcont).length)) := by
    show marked_scheme_complexity ((s.append_reindexed_tower_maps (smooth_center_tower_step hG hspec hT hdim s hcont) hinv).exp_bound_of_based_comparison
      (s.append_reindexed_tower_maps (smooth_center_tower_step hG hspec hT hdim s hcont) hinv).length) = _
    rw [IdealSheafTowerWithProjections.tower_terminal_iso_compatibility s (smooth_center_tower_step hG hspec hT hdim s hcont) hinv ht]
    exact embedding_invariant_transport _ _
  rw [admissible_tower_continuation hG hinv hspec hT hdim s hcont, hconv,
    admissible_tower_center_condition hG hspec hT hdim s hcont]
  exact admissible_tower_extension_1 hG hspec hT hdim s hcont

end Round

section h_arg_11514

private theorem initial_tower_order (T : SchemeOverField.{u}) :
    ideal_sheaf_tower_length_1 T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) =
      ideal_sheaf_order (boundary_adjusted_ideal T.boundary T.ideal) := by
  rfl

private theorem admissible_tower_induction (hG : SmoothCenterHypotheses_1.{u})
    (hinv : IdealSheafLocusInvariance.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (N : ℕ)
    (szp_100 : ∀ f : ℕ, f ≤ N → admissible_ideal_tower T (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f)) (f : ℕ) :
    f ≤ N →
      ideal_sheaf_tower_length_1 T (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f) + f ≤
        ideal_sheaf_order (boundary_adjusted_ideal T.boundary T.ideal) := by
  induction f with
  | zero =>
      intro _
      have h0 : ideal_sheaf_tower_length_1 T (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) 0) =
          ideal_sheaf_order (boundary_adjusted_ideal T.boundary T.ideal) := by
        rw [ideal_sheaf_tower_zero hinv T (dimension_induction_specialization T A)]
        exact initial_tower_order T
      omega
  | succ f ih =>
      intro hf
      have hf' : f ≤ N := by omega
      have hc := szp_100 f hf'
      have exists_square_parameter_configuration := ideal_tower_succ hinv T (dimension_induction_specialization T A) f hc
      have hlt := admissible_tower_order_bound hG hinv hspec hT hdim
        (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f) hc
      have h_loc_17198 := ih hf'
      rw [exists_square_parameter_configuration]
      omega

theorem admissible_tower_mono (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : (S : SchemeOverField.{u}) → S.dim ≤ T.dim → S.UltrafilterSpecialization) {f g : ℕ} (hgf : g ≤ f)
    (h : admissible_ideal_tower T (ideal_sheaf_tower_1 hinv T rc f)) :
    admissible_ideal_tower T (ideal_sheaf_tower_1 hinv T rc g) := by
  by_contra hn
  have he := ideal_tower_eventually_constant hinv T rc g hn f hgf
  rw [he] at h
  exact hn h

theorem admissible_tower_of_sequence_certificate (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (f : ℕ)
    (hcont : admissible_ideal_tower T (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f)) :
    ideal_sheaf_tower_length_1 T (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f) + f ≤
      ideal_sheaf_order (boundary_adjusted_ideal T.boundary T.ideal) :=
  admissible_tower_induction hG hinv hspec hT hdim f
    (fun _g hg => admissible_tower_mono hinv T (dimension_induction_specialization T A) hg hcont) f le_rfl

theorem admissible_tower_of_dimension_induction (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) :
    ¬ admissible_ideal_tower T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) := by
  intro hcont
  rw [ideal_tower_order_bound hinv T (dimension_induction_specialization T A)] at hcont
  have szp_100 : ∀ f : ℕ, f ≤ ideal_sheaf_order (boundary_adjusted_ideal T.boundary T.ideal) + 1 →
      admissible_ideal_tower T (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f) := by
    intro f hf
    by_contra hnc
    have he := ideal_tower_eventually_constant hinv T (dimension_induction_specialization T A) f hnc
      (ideal_sheaf_order (boundary_adjusted_ideal T.boundary T.ideal) + 1) hf
    rw [he] at hcont
    exact hnc hcont
  have hfin := admissible_tower_induction hG hinv hspec hT hdim
    (ideal_sheaf_order (boundary_adjusted_ideal T.boundary T.ideal) + 1) szp_100
    (ideal_sheaf_order (boundary_adjusted_ideal T.boundary T.ideal) + 1) le_rfl
  omega

theorem adjusted_order_bound (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (g : ℕ)
    (hg : ideal_sheaf_order (boundary_adjusted_ideal T.boundary T.ideal) + 1 ≤ g) :
    ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) g = ideal_tower_of_specialization hinv T (dimension_induction_specialization T A) := by
  have hnc : ¬ admissible_ideal_tower T (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A)
      (ideal_sheaf_order (boundary_adjusted_ideal T.boundary T.ideal) + 1)) := by
    rw [← ideal_tower_order_bound hinv T (dimension_induction_specialization T A)]
    exact admissible_tower_of_dimension_induction hG hinv hspec hT hdim
  rw [ideal_tower_order_bound hinv T (dimension_induction_specialization T A)]
  exact ideal_tower_eventually_constant hinv T (dimension_induction_specialization T A)
    (ideal_sheaf_order (boundary_adjusted_ideal T.boundary T.ideal) + 1) hnc g hg

private theorem tower_center_nonempty {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (t : IdealSheafTowerWithProjections p I m E) (μ i : ℕ)
    (eva_108 : (↑(t.center i).support : Set ↥(t.obj i)).Nonempty)
    (h_loc_16015 : MarkedIdealTransform (t.obj i) (t.proj i ≫ p) (t.ideal i) μ
      (t.boundary_tower_of_maximal.product_extension_locus i) (t.center i)) :
    AdmissibleNonemptyCenter μ (t.exp_bound_of_based_comparison i) := by
  refine ⟨eva_108, ?_⟩
  rw [IdealSheafTowerWithProjections.stage_locus_eq_product_locus]
  exact h_loc_16015

private theorem admissible_tower_stage_condition (hG : SmoothCenterHypotheses_1.{u}) {n : ℕ} {A B : scheme_parameter_type.{u}}
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (hdim : T.dim ≤ n) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hcont : admissible_ideal_tower T s) (i : ℕ)
    (hi : i < (smooth_center_tower_step hG hspec hT hdim s hcont).length) :
    AdmissibleNonemptyCenter T.mult ((smooth_center_tower_step hG hspec hT hdim s hcont).exp_bound_of_based_comparison i) := by
  have haux : (tower_scheme_with_ideal T s).theta_value_entry_nonvanishing := normalized_gap_basis_of_admissible_tower hG hT s hcont
  have h_le_52 : (tower_scheme_with_ideal T s).dim ≤ n :=
    le_trans (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)) hdim
  have h_loc_25128 : (tower_scheme_with_ideal T s).admissible_scheme_with_ideal :=
    (SchemeOverField.order_bound_iff (tower_scheme_with_ideal T s)).2 fun x =>
      smooth_center_tower_local_property hG hT s x
  have h_loc_24055 : T.mult ≤ ideal_sheaf_tower_length_1 T s := ((terminal_order_locus_nonempty T s).1 hcont).1
  have hTop : (tower_end_with_ideal T s (s.ideal s.length) T.mult).theta_value_entry_nonvanishing := normalized_gap_basis_terminal hG hT s
  have hsplit := terminal_ideal_transform_relation hG hT s
  have h_loc_11950 := hspec.order_le (tower_scheme_with_ideal T s) haux h_le_52 h_loc_25128
  have h_loc_18797 := hspec.cert (tower_scheme_with_ideal T s) haux h_le_52 h_loc_25128
  have eva_108 := hspec.center_nonempty (tower_scheme_with_ideal T s) haux h_le_52 h_loc_25128
  rw [admissible_tower_terminal_condition hG hspec hT hdim s hcont] at hi
  have hprinc := smooth_center_order_control hG hTop hsplit h_loc_24055
    (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
      (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s))) h_loc_11950 h_loc_18797 i hi
  have hidl : (smooth_center_tower_step hG hspec hT hdim s hcont).ideal i =
      IdealBoundarySequence.controlled_transform_1
        (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
          (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)))
        (s.ideal s.length) T.mult i :=
    compatible_tower_stage
      (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
        (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)))
      (s.ideal s.length) T.mult i
  have h_loc_10773 : (smooth_center_tower_step hG hspec hT hdim s hcont).proj i =
      (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
        (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s))).structure_morphism_to_spec i :=
    SchemeTowerOver.to_tower_proj_eq
      (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
        (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s))).toBlowupSequence_1 i
  have noe_100 : (smooth_center_tower_step hG hspec hT hdim s hcont).boundary_tower_of_maximal.boundary i =
      (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
        (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s))).boundary i := by
    rw [IdealSheafTowerWithProjections.boundary_tower_of_maximal_boundary]
    exact transform_ideal_list_eq_boundary
      (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
        (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s))) i (le_of_lt hi)
  have hloc : (smooth_center_tower_step hG hspec hT hdim s hcont).boundary_tower_of_maximal.product_extension_locus i =
      (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
        (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s))).product_extension_locus i := by
    apply Set.ext
    intro x
    rw [IdealBoundarySequence.mem_product_locus_iff_boundary_support
      (smooth_center_tower_step hG hspec hT hdim s hcont).boundary_tower_of_maximal i x]
    constructor
    · intro hx
      rw [noe_100] at hx
      exact (IdealBoundarySequence.mem_product_locus_iff_boundary_support
        (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
          (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s))) i x).2 hx
    · intro hx
      have hx' := (IdealBoundarySequence.mem_product_locus_iff_boundary_support
        (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s)
          (tower_dim_le hG hT s (terminal_ideal T s) (ideal_sheaf_tower_length_1 T s))) i x).1 hx
      rw [← noe_100] at hx'
      exact hx'
  refine tower_center_nonempty (smooth_center_tower_step hG hspec hT hdim s hcont) T.mult i (eva_108 i hi) ?_
  rw [h_loc_10773, hidl, hloc]
  exact hprinc

private theorem induction_tower_centers (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (f : ℕ) :
    ∀ i < (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f).length,
      AdmissibleNonemptyCenter T.mult ((ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f).exp_bound_of_based_comparison i) := by
  induction f with
  | zero =>
      intro i hi
      rw [ideal_sheaf_tower_zero hinv T (dimension_induction_specialization T A)] at hi
      rw [ideal_sheaf_tower_length] at hi
      exact absurd hi (Nat.not_lt_zero i)
  | succ f ih =>
      by_cases hc : admissible_ideal_tower T (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f)
      · have he : ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (f + 1) =
            (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f).append_reindexed_tower_maps
              (smooth_center_tower_step hG hspec hT hdim (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f) hc) hinv := by
          rw [ideal_tower_succ hinv T (dimension_induction_specialization T A) f hc,
            admissible_tower_continuation hG hinv hspec hT hdim (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) f) hc]
        rw [he]
        intro i hi
        exact IdealSheafTowerWithProjections.append_preserves_stage_property _ _ hinv
          (fun D => AdmissibleNonemptyCenter T.mult D)
          (admissible_nonempty_center_condition hG.ideal_resolution_property_holds T.mult) ih
          (fun j hj => admissible_tower_stage_condition hG hspec hT hdim _ hc j hj) i hi
      · rw [tower_succ_eq_of_not_admissible hinv T (dimension_induction_specialization T A) f hc]
        exact ih

theorem specialization_ideal_tower_center (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (i : ℕ)
    (hi : i < (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)).length) :
    AdmissibleNonemptyCenter T.mult ((ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)).exp_bound_of_based_comparison i) := by
  rw [ideal_tower_order_bound hinv T (dimension_induction_specialization T A)] at hi ⊢
  exact induction_tower_centers hG hinv hspec hT hdim _ i hi

theorem specialization_terminal_object (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n)
    (x : ↥((ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)).obj (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)).length)) :
    ideal_order_at (terminal_ideal T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A))) x < ((T.mult : ℕ) : ℕ∞) := by
  have hB : ∀ y : ↥((ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)).obj (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)).length),
      ideal_order_at (terminal_ideal T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A))) y ≤
        ((ideal_sheaf_tower_length_1 T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) : ℕ) : ℕ∞) :=
    fun y => smooth_center_tower_local_property hG hT (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) y
  have : Nonempty
      ↥((ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)).obj (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)).length) := ⟨x⟩
  have eva_108 : (order_at_least_locus (terminal_ideal T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)))
      (ideal_sheaf_order (terminal_ideal T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A))))).Nonempty :=
    maximal_order_locus_nonempty (terminal_ideal T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A))) hB
  have hnc : ¬ admissible_ideal_tower T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) :=
    admissible_tower_of_dimension_induction hG hinv hspec hT hdim
  rw [terminal_order_locus_nonempty] at hnc
  have hmax : ideal_sheaf_tower_length_1 T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) =
      ideal_sheaf_order (terminal_ideal T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A))) := rfl
  have hlt : ideal_sheaf_order (terminal_ideal T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A))) < T.mult := by
    by_contra hle
    push Not at hle
    exact hnc ⟨by rw [hmax]; exact hle, by rw [hmax]; exact eva_108⟩
  exact ideal_order_at_lt_of_order_lt (terminal_ideal T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A))) hB hlt x

end h_arg_11514

end SchemeGeometry_7

end
