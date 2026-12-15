import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.AppendObjRight_M78032
import R.SmoothCenterHypotheses_M37205
import R.BddAboveOfOrderBound_M63285
import R.BoundaryAdjustedIdealEqOfUnique_M50169
import R.TowerCenterCertificate_M72912
import R.BoundaryIdealFactorization_M28420
import R.ExistsRootReflectionMatrix_M99844
import R.TowerDimLe_M81764
import R.NormalizedGapOfFactorization_M44066
import R.TerminalOrderLeTowerLength_M03391
import R.ExistsIndependentLinearProjections_M37445
import R.IntegralLieBracketBasis_M20838
import R.SmoothPushforward_M01475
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

theorem BlowupSequence_1.blowup_compatible_of_length_zero {X : Scheme.{u}} (B B' : BlowupSequence_1 X)
    (h : B.length = 0) (h' : B'.length = 0) : B.isomorphic_blowup_sequences B' := by
  have hl : (SchemeTowerOver.to_scheme_tower B).length = 0 := by
    rw [SchemeTowerOver.to_scheme_tower_length]; exact h
  have hl' : (SchemeTowerOver.to_scheme_tower B').length = 0 := by
    rw [SchemeTowerOver.to_scheme_tower_length]; exact h'
  have hz : ∀ i : ℕ, i ≤ (SchemeTowerOver.to_scheme_tower B).length → i = 0 := by
    intro i hi
    rw [hl] at hi
    exact Nat.le_zero.mp hi
  have h_loc_23400 : ∀ p : (SchemeTowerOver.to_scheme_tower B).obj 0 = (SchemeTowerOver.to_scheme_tower B).obj 0,
      eqToIso p = Iso.refl ((SchemeTowerOver.to_scheme_tower B).obj 0) := fun _ => rfl
  have h_loc_11340 : ∀ p : (SchemeTowerOver.to_scheme_tower B').obj 0 = (SchemeTowerOver.to_scheme_tower B').obj 0,
      eqToIso p = Iso.refl ((SchemeTowerOver.to_scheme_tower B').obj 0) := fun _ => rfl
  have key : (SchemeTowerOver.to_scheme_tower B).blowup_sequence_of_tower_with_centers.isomorphic_blowup_sequences (SchemeTowerOver.to_scheme_tower B').blowup_sequence_of_tower_with_centers := by
    refine SchemeTowerOver.tower_iso_of_compatible_steps (SchemeTowerOver.to_scheme_tower B) (SchemeTowerOver.to_scheme_tower B')
      (by rw [hl, hl'])
      (fun i hi => eqToIso (congrArg (SchemeTowerOver.to_scheme_tower B).obj (hz i hi)) ≪≫
        (SchemeTowerOver.to_scheme_tower B).isoZero ≪≫ (SchemeTowerOver.to_scheme_tower B').isoZero.symm ≪≫
          eqToIso (congrArg (SchemeTowerOver.to_scheme_tower B').obj (hz i hi).symm)) ?_ ?_ ?_
    · simp only [h_loc_23400, h_loc_11340, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Category.assoc,
        Category.id_comp, Category.comp_id, Iso.inv_hom_id]
    · intro i hi
      exact absurd hi (by rw [hl]; exact Nat.not_lt_zero i)
    · intro i hi
      exact absurd hi (by rw [hl]; exact Nat.not_lt_zero i)
  exact ((SchemeTowerOver.tower_of_centers_compatible B).symm.trans key).trans (SchemeTowerOver.tower_of_centers_compatible B')

theorem IdealSheafTowerWithProjections.maximal_blowup_sequence_compatible {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (d d' : IdealSheafTowerWithProjections p I m E) (h : d = d') :
    d.boundary_tower_of_maximal.toBlowupSequence_1.isomorphic_blowup_sequences d'.boundary_tower_of_maximal.toBlowupSequence_1 := by
  subst h
  exact BlowupSequence_1.blowup_sequence_compatible_refl _

theorem scheme_with_ideal_data_congr (f : scheme_parameter_type.{u}) (T : SchemeOverField.{u})
    (p : T.scheme ⟶ Spec (CommRingCat.of T.base)) (I : T.scheme.IdealSheafData) (m : ℕ)
    (E : List T.scheme.IdealSheafData) (hp : p = T.structure_morphism_to_spec) (hI : I = T.ideal)
    (hm : m = T.mult) (hE : E = T.boundary) :
    (f { base := T.base, instField := T.instField, scheme := T.scheme, structure_morphism_to_spec := p,
          ideal := I, mult := m, boundary := E }).toBlowupSequence_1.isomorphic_blowup_sequences (f T).toBlowupSequence_1 := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact BlowupSequence_1.blowup_sequence_compatible_refl _

theorem IdealBoundarySequence.transform_top {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {N : X.IdealSheafData} {μ : ℕ}
    {E : List X.IdealSheafData} (s : IdealBoundarySequence p N μ E) (i : ℕ) :
    s.exceptional_ideal_transform ⊤ μ i = ⊤ := by
  induction i with
  | zero =>
      rw [IdealBoundarySequence.initial_ideal_eq_comap]
      simp
  | succ n ih =>
      rw [IdealBoundarySequence.boundary_transform_succ, ih, Nat.sub_self, pow_zero, mul_one]
      simp

private theorem append_ideal_tower_compatibility {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealSheafTowerWithProjections p I m E)
    (t : IdealSheafTowerWithProjections (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IdealSheafLocusInvariance.{u}) (ht : 0 < t.length)
    (h : order_at_least_locus (t.ideal t.length) m = ∅) :
    order_at_least_locus ((s.append_reindexed_tower_maps t hinv).ideal (s.append_reindexed_tower_maps t hinv).length) m = ∅ := by
  have hlen : (s.append_reindexed_tower_maps t hinv).length = s.length + t.length :=
    IdealSheafTowerWithProjections.append_length s t hinv
  rw [hlen, IdealSheafTowerWithProjections.concat_terminal_ideal s t hinv ht]
  exact order_locus_empty_eq_to_hom _ _ _ h

theorem certificate_of_bounded_dim_empty_boundary (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (h_monic_17 : TowerCenterCertificate hinv) {n : ℕ} {A B : scheme_parameter_type.{u}}
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (hdim : T.dim ≤ n) (hE : T.boundary = [])
    (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) :
    (specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).toBlowupSequence_1.isomorphic_blowup_sequences (A T).toBlowupSequence_1 := by
  by_cases hcs : order_at_least_locus T.ideal T.mult = ∅
  · exact BlowupSequence_1.blowup_compatible_of_length_zero _ _
      (specialization_length_zero_of_empty hinv T A hcs)
      (hspec.scheme_with_ideal_condition_1 T hT hdim h_loc_11950 hcs)
  · obtain ⟨x₁, hx₁⟩ : (order_at_least_locus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    have : Nonempty ↥T.scheme := ⟨x₁⟩
    obtain ⟨x₀, hx₀⟩ := exists_point_attaining_ideal_order_1 T.ideal h_loc_11950
    have hmax : ideal_sheaf_order T.ideal = T.mult := by
      refine le_antisymm ?_ ?_
      · have h := h_loc_11950 x₀
        rw [hx₀] at h
        exact_mod_cast h
      · have h1 : (T.mult : ℕ∞) ≤ ideal_order_at T.ideal x₁ := hx₁
        have h2 := point_order_le_global_order T.ideal h_loc_11950 x₁
        have h3 : (T.mult : ℕ∞) ≤ ((ideal_sheaf_order T.ideal : ℕ) : ℕ∞) := le_trans h1 h2
        exact_mod_cast h3
    have h_loc_16021 : terminal_ideal T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)
        = T.ideal :=
      hG.adjusted_ideal_nil T hT hE
    have hμ0 : ideal_sheaf_tower_length_1 T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)
        = T.mult := by
      have h := congrArg (fun N => ideal_sheaf_order N) h_loc_16021
      exact h.trans hmax
    have hmem : ((ideal_sheaf_tower_length_1 T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) : ℕ) : ℕ∞)
        ≤ ideal_order_at (terminal_ideal T
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)) x₁ := by
      rw [hμ0, h_loc_16021]
      exact hx₁
    have hcont : admissible_ideal_tower T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) :=
      ⟨le_of_eq hμ0.symm, ⟨x₁, hmem⟩⟩
    have hlt := admissible_tower_order_bound hG hinv hspec hT hdim
      (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) hcont
    rw [hμ0] at hlt
    have hnot : ¬ admissible_ideal_tower T (ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A)
        (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)) := by
      intro hc
      have h1 : T.mult ≤ ideal_sheaf_tower_length_1 T (ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A)
        (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)) := hc.1
      omega
    have house_zero_2 : ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) 0
        = ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary := by
      simp only [ideal_sheaf_tower_1]
    have h_loc_740 : ∀ j : ℕ, admissible_ideal_tower T (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) j) →
        ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (j + 1)
          = ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A) (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) j) := by
      intro j hj
      simp only [ideal_sheaf_tower_1]
      split_ifs with h
      · rfl
      · exact absurd hj h
    have h_loc_3139 : ∀ j : ℕ, ¬ admissible_ideal_tower T (ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) j) →
        ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (j + 1) = ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) j := by
      intro j hj
      simp only [ideal_sheaf_tower_1]
      split_ifs with h
      · exact absurd h hj
      · rfl
    have h_loc_3526 : ∀ j : ℕ, ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (j + 1)
        = ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A)
            (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) := by
      intro j
      induction j with
      | zero =>
          rw [h_loc_740 0 (by rw [house_zero_2]; exact hcont), house_zero_2]
      | succ j ih =>
          rw [h_loc_3139 (j + 1) (by rw [ih]; exact hnot), ih]
    have h_loc_24932 : ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)
        = ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A)
            (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) := by
      simp only [ideal_tower_of_specialization]
      exact h_loc_3526 _
    have h_loc_4417 := admissible_tower_continuation hG hinv hspec hT hdim
      (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) hcont
    have h_lt_144 : 0 < (smooth_center_tower_step hG hspec hT hdim
        (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) hcont).length := by
      rw [admissible_tower_terminal_condition hG hspec hT hdim _ hcont]
      exact admissible_tower_order_pos hG hspec hT hdim _ hcont
    have hcong : ∀ (Y : Scheme.{u}) (d : SchemeTowerOver Y) (I₁ I₂ : Y.IdealSheafData) (m₁ m₂ j : ℕ),
        I₁ = I₂ → m₁ = m₂ → d.ideal_transform_tower I₁ m₁ j = d.ideal_transform_tower I₂ m₂ j := by
      intro Y d I₁ I₂ m₁ m₂ j h1 h2
      rw [h1, h2]
    have h_lt_396 : ∀ (Y : Scheme.{u}) (real_coordinate_matrix_1 : Y.IdealSheafData) (m₁ m₂ : ℕ), m₁ = m₂ →
        order_at_least_locus real_coordinate_matrix_1 m₁ = ∅ → order_at_least_locus real_coordinate_matrix_1 m₂ = ∅ := by
      intro Y real_coordinate_matrix_1 m₁ m₂ h hh
      subst h
      exact hh
    have hTop : (tower_scheme_with_ideal T
        (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)).theta_value_entry_nonvanishing :=
      normalized_gap_basis_of_admissible_tower hG hT _ hcont
    have h_loc_20816 : (tower_scheme_with_ideal T
        (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)).dim ≤ n :=
      le_trans (tower_dim_le hG hT _ _ _) hdim
    have h_loc_12799 : (tower_scheme_with_ideal T
        (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)).admissible_scheme_with_ideal := by
      rw [SchemeOverField.admissible_scheme_with_ideal.eq_def]
      intro x
      exact smooth_center_tower_local_property hG hT
        (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) x
    have h_loc_20162 : IdealBoundarySequence.boundary_sequence_admissible_1
        (A (tower_scheme_with_ideal T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary))) :=
      hspec.smooth_scheme_of_char_zero _ hTop h_loc_20816 h_loc_12799
    have h_le_4222 : order_at_least_locus
        ((A (tower_scheme_with_ideal T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary))).ideal
          (A (tower_scheme_with_ideal T
            (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary))).length) T.mult = ∅ := by
      have h := (IdealBoundarySequence.terminal_iff_order_locus_empty _).mp h_loc_20162
      rw [IdealBoundarySequence.terminal_ideal_eq] at h
      exact h_lt_396 _ _ _ _ hμ0 h
    have local_valuation_transfer_of_variable_family : (smooth_center_tower_step hG hspec hT hdim
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) hcont).ideal
        (smooth_center_tower_step hG hspec hT hdim
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) hcont).length
        = (A (tower_scheme_with_ideal T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary))).ideal
          (A (tower_scheme_with_ideal T
            (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary))).length := by
      have h1 := IdealSheafTowerWithProjections.ideal_transform_eq_stage_ideal
        (IdealSheafTowerWithProjections.compatible_tower_of_centers
          (A (tower_scheme_with_ideal T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary))))
        (A (tower_scheme_with_ideal T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary))).length
        (le_of_eq (IdealSheafTowerWithProjections.compatible_tower_length _).symm)
      have h2 := IdealSheafTowerWithProjections.compatible_tower_ideal
        (A (tower_scheme_with_ideal T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)))
        (A (tower_scheme_with_ideal T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary))).length
      have h3 := hcong _
        (IdealSheafTowerWithProjections.compatible_tower_of_centers
          (A (tower_scheme_with_ideal T
            (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)))).toSchemeTowerOver
        ((ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary).ideal
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary).length)
        (terminal_ideal T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary))
        T.mult (ideal_sheaf_tower_length_1 T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary))
        (A (tower_scheme_with_ideal T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary))).length
        h_loc_16021.symm hμ0.symm
      exact h3.trans (h1.trans h2)
    have continuous_matrix_eq : order_at_least_locus ((smooth_center_tower_step hG hspec hT hdim
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) hcont).ideal
        (smooth_center_tower_step hG hspec hT hdim
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) hcont).length) T.mult = ∅ := by
      rw [local_valuation_transfer_of_variable_family]
      exact h_le_4222
    have differential_eq : order_at_least_locus ((ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A)
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)).ideal
        (ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A)
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)).length) T.mult = ∅ := by
      rw [h_loc_4417]
      exact append_ideal_tower_compatibility _ _ hinv h_lt_144 continuous_matrix_eq
    have h_loc_1865 : ∀ (Y : Scheme.{u}) (N : Y.IdealSheafData),
        ideal_order_on_set N (∅ : Set ↥Y) = 0 := by
      intro Y N
      rw [ideal_order_on_set.eq_def]
      simp
    have h_loc_9394 : ¬ ideal_tower_condition T (ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A)
        (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)) := by
      intro hc
      have h1 : 1 ≤ ideal_order_on_set
          (terminal_ideal T (ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A)
            (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)))
          (order_at_least_locus ((ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A)
            (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)).ideal
            (ideal_sheaf_tower_of_spec hinv T (dimension_induction_specialization T A)
              (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)).length) T.mult) := hc
      rw [differential_eq, h_loc_1865] at h1
      omega
    have h_loc_5585 : ¬ ideal_tower_condition T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) := by
      rw [h_loc_24932]
      exact h_loc_9394
    have h_loc_3308 : ∀ (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) (j : ℕ),
        ¬ ideal_tower_condition T (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) s j) →
        iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) s (j + 1)
          = iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) s j := by
      intro s j hj
      simp only [iterate_ideal_sheaf_tower_1]
      split_ifs with h
      · exact absurd h hj
      · rfl
    have hp2 : ∀ j : ℕ, iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) j
        = ideal_tower_of_specialization hinv T (dimension_induction_specialization T A) := by
      intro j
      induction j with
      | zero => simp only [iterate_ideal_sheaf_tower_1]
      | succ j ih =>
          rw [h_loc_3308 _ j (by rw [ih]; exact h_loc_5585), ih]
    have h_loc_20701 : tower_of_specialization hinv T (dimension_induction_specialization T A) = ideal_tower_of_specialization hinv T (dimension_induction_specialization T A) := by
      simp only [tower_of_specialization]
      exact hp2 _
    have lift_compatibility_1 : order_at_least_locus ((tower_of_specialization hinv T (dimension_induction_specialization T A)).ideal
        (tower_of_specialization hinv T (dimension_induction_specialization T A)).length) T.mult = ∅ := by
      rw [h_loc_20701, h_loc_24932]
      exact differential_eq
    have h_loc_23032 : (terminal_specialization_tower hinv T A).length = 0 := by
      show (IdealSheafTowerWithProjections.compatible_tower_of_centers
        (invariant_ideal_sheaf_locus hinv (scheme_with_ideal_transform hinv T A))).length = 0
      rw [IdealSheafTowerWithProjections.compatible_tower_length]
      exact h_monic_17.scheme_with_ideal_condition_1 _
        (specialization_tower_end hG hinv hspec hT hdim) lift_compatibility_1
    have hAlg : specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)
        = (ultrafilter_specialization_tower hinv T (dimension_induction_specialization T A)).boundary_tower_of_maximal := by
      unfold specialization_of_locus_invariance
      rw [if_neg hcs]
    rw [hAlg]
    have e1 : ((ultrafilter_specialization_tower hinv T (dimension_induction_specialization T A)).boundary_tower_of_maximal).toBlowupSequence_1.isomorphic_blowup_sequences
        ((tower_of_specialization hinv T (dimension_induction_specialization T A)).boundary_tower_of_maximal).toBlowupSequence_1 := by
      rw [reindexed_tower_maps_compatible hinv T A]
      exact IdealSheafTowerWithProjections.extend_terminal_ideal_tower _ _ hinv h_loc_23032
    have e2 : ((tower_of_specialization hinv T (dimension_induction_specialization T A)).boundary_tower_of_maximal).toBlowupSequence_1.isomorphic_blowup_sequences
        ((smooth_center_tower_step hG hspec hT hdim
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)
          hcont).boundary_tower_of_maximal).toBlowupSequence_1 := by
      rw [h_loc_20701, h_loc_24932, h_loc_4417]
      exact IdealSheafTowerWithProjections.tower_terminal_structure T.structure_morphism_to_spec T.ideal T.mult T.boundary _ hinv
    have spe_100 : ((smooth_center_tower_step hG hspec hT hdim
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)
          hcont).boundary_tower_of_maximal).toBlowupSequence_1.isomorphic_blowup_sequences
        (A (tower_scheme_with_ideal T
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary))).toBlowupSequence_1 := by
      simp only [smooth_center_tower_step, SchemeTowerOver.associated_tower_eq,
        IdealSheafTowerWithProjections.compatible_tower_underlying]
      exact SchemeTowerOver.tower_of_centers_compatible _
    have finite_prime_condition_of_max_valuation_diff : (A (tower_scheme_with_ideal T
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary))).toBlowupSequence_1.isomorphic_blowup_sequences
        (A T).toBlowupSequence_1 :=
      scheme_with_ideal_data_congr A T
        ((ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary).proj
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary).length ≫ T.structure_morphism_to_spec)
        (terminal_ideal T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary))
        (ideal_sheaf_tower_length_1 T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary))
        ((ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary).boundary
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary).length)
        (by rw [trivial_tower_projection_eq_id, Category.id_comp]) h_loc_16021 hμ0 rfl
    exact e1.trans (e2.trans (spe_100.trans finite_prime_condition_of_max_valuation_diff))

end SchemeGeometry_7

end
