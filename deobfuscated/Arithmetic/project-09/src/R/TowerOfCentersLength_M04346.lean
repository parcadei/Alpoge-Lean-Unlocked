import Mathlib
import R.SchemeResolutionProperty_M25534
import R.TransitionIsBlowup_M98547
import R.MemOrderAtLeastLocus_M29553
import R.DifferentialBasisOfUnitDet_M20108
import R.IdealOrderAtSmoothComap_M55916
import R.FlatBaseChangeCompatible_M04576
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.ContDiffClmApplyOfContDiff_M10244
import R.ExistsFixedSlTriple_M06201
import R.SmoothCenterHypotheses_M37205
import R.BoundaryConditionOfIntersectionBounds_M41112
import R.TowerCenterCertificate_M72912
import R.BoundaryIdealFactorization_M28420
import R.ExistsRootReflectionMatrix_M99844
import R.TowerDimLe_M81764
import R.TerminalOrderLeTowerLength_M03391
import R.LintegralWeightedMeasureLe_M77298
import R.ExistsPrimeLeOfDerivativeDetNotMem_M16430
import R.DerivationCompatibilityOfBasis_M93968
import R.ExistsIndependentLinearProjections_M37445
import R.BoundaryIntersectionBounds_M42939
import R.IntegralLieBracketBasis_M20838
import R.IsBoundaryCompatibleGapBasis_M63390
import R.ExistsBoundAfterMatrixMap_M81686
import R.EventuallySiegelFamilyEstimate_M85715
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem tower_boundary_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    s.boundary_tower_of_maximal.toBlowupSequence_1.structure_morphism_to_spec i = s.proj i :=
  (s.tower_projection_eq_structure_map i).symm

theorem scheme_parameter_base_change (F : scheme_parameter_type.{u})
    {k₁ k₂ : Type u} [Field k₁] [Field k₂] {B Q : Scheme.{u}}
    (pB : B ⟶ Spec (CommRingCat.of k₁)) (rational_matrix_size_bound : B.IdealSheafData) (mul_pair_indexed_matrix_apply : ℕ)
    (EB : List B.IdealSheafData) (q : Q ⟶ B)
    (h_arg_3866 h_arg_13773 : Q ⟶ Spec (CommRingCat.of k₂)) (h_arg_10734 h_arg_14799 : Q.IdealSheafData) (monotone_q h_arg_1084 : ℕ)
    (h_arg_5069 h_arg_7695 : List Q.IdealSheafData)
    (hp : h_arg_3866 = h_arg_13773) (hI : h_arg_10734 = h_arg_14799) (hm : monotone_q = h_arg_1084) (hE : h_arg_5069 = h_arg_7695)
    (h : compatible_blowup_sequences q (F (SchemeOverField.mk k₂ Q h_arg_3866 h_arg_10734 monotone_q h_arg_5069)).toBlowupSequence_1
        (F (SchemeOverField.mk k₁ B pB rational_matrix_size_bound mul_pair_indexed_matrix_apply EB)).toBlowupSequence_1) :
    compatible_blowup_sequences q (F (SchemeOverField.mk k₂ Q h_arg_13773 h_arg_14799 h_arg_1084 h_arg_7695)).toBlowupSequence_1
      (F (SchemeOverField.mk k₁ B pB rational_matrix_size_bound mul_pair_indexed_matrix_apply EB)).toBlowupSequence_1 := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem tower_condition_congr {k : Type u} [Field k] {X : Scheme.{u}}
    (p₁ p₂ : X ⟶ Spec (CommRingCat.of k)) (I₁ I₂ : X.IdealSheafData) (m₁ m₂ : ℕ)
    (E₁ E₂ : List X.IdealSheafData)
    (hp : p₁ = p₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hE : E₁ = E₂)
    (h : BlowupSequence.IsBoundaryCompatibleGapBasis (SchemeOverField.mk k X p₁ I₁ m₁ E₁)) :
    BlowupSequence.IsBoundaryCompatibleGapBasis (SchemeOverField.mk k X p₂ I₂ m₂ E₂) := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem SchemeTowerOver.tower_of_centers_length {X : Scheme.{u}} (s : BlowupSequence_1 X) :
    (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.length = s.length := by
  rw [SchemeTowerOver.scheme_tower_of_centers_length]
  rfl

private theorem extend_by_product_to_scheme_tower {X : Scheme.{u}} (s : BlowupSequence_1 X) (j : ℕ) :
    (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.extend_by_product j = s.extend_by_product j :=
  (SchemeTowerOver.tower_of_centers_obj_1 _ j).trans (SchemeTowerOver.to_scheme_tower_obj s j)

private theorem le_length_of_le_tower_length {X : Scheme.{u}} (s : BlowupSequence_1 X) {j : ℕ}
    (hj : j ≤ (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.length) : j ≤ s.length := by
  rw [SchemeTowerOver.tower_of_centers_length] at hj
  exact hj

private theorem le_length_to_scheme_tower {X : Scheme.{u}} (s : BlowupSequence_1 X) {j : ℕ}
    (hj : j ≤ s.length) : j ≤ (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.length := by
  rw [SchemeTowerOver.tower_of_centers_length]
  exact hj

theorem SchemeTowerOver.to_tower_structure_morphism {X : Scheme.{u}} (t : BlowupSequence_1 X) (j : ℕ) :
    (SchemeTowerOver.to_scheme_tower t).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j = t.structure_morphism_to_spec j :=
  (SchemeTowerOver.structure_morphism_eq_proj (SchemeTowerOver.to_scheme_tower t) j).trans (SchemeTowerOver.to_tower_proj_eq t j)

namespace ReindexedSchemeTowerMap

variable {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X}

private def tower_comparison_morphism (c : ReindexedSchemeTowerMap φ s' s) (j : ℕ)
    (hj : j ≤ (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.length) :
    (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.extend_by_product j ⟶ (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.extend_by_product (c.idx j) :=
  eqToHom (extend_by_product_to_scheme_tower s' j) ≫ c.map j (le_length_of_le_tower_length s' hj) ≫
    eqToHom (extend_by_product_to_scheme_tower s (c.idx j)).symm

private theorem reindex_length_2 (c : ReindexedSchemeTowerMap φ s' s) :
    c.idx (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.length = (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.length := by
  rw [SchemeTowerOver.tower_of_centers_length s', SchemeTowerOver.tower_of_centers_length s]
  exact c.scheme_eq

private theorem reindex_lt_length (c : ReindexedSchemeTowerMap φ s' s) :
    ∀ j : ℕ, j < (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.length →
      c.idx j < (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.length := by
  intro j hj
  rw [SchemeTowerOver.tower_of_centers_length] at hj
  rw [SchemeTowerOver.tower_of_centers_length]
  exact c.scheme_bound j hj

private theorem tower_index_strict_mono (c : ReindexedSchemeTowerMap φ s' s) :
    ∀ j : ℕ, j < (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  rw [SchemeTowerOver.tower_of_centers_length] at hj
  exact c.scheme_dimension_bound j hj

private theorem restricted_center_map_eq (c : ReindexedSchemeTowerMap φ s' s) (j : ℕ)
    (hj : j ≤ (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.length) :
    tower_comparison_morphism c j hj = c.map j (le_length_of_le_tower_length s' hj) := by
  show 𝟙 (s'.extend_by_product j) ≫ c.map j (le_length_of_le_tower_length s' hj) ≫ 𝟙 (s.extend_by_product (c.idx j))
      = c.map j (le_length_of_le_tower_length s' hj)
  exact (Category.id_comp _).trans (Category.comp_id _)

private theorem is_pullback_congr {A B C D : Scheme.{u}} {f f' : A ⟶ B} {g g' : A ⟶ C}
    {h h' : B ⟶ D} {k k' : C ⟶ D} (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k')
    (H : IsPullback f g h k) : IsPullback f' g' h' k' := by
  subst hf
  subst hg
  subst hh
  subst hk
  exact H

private theorem reindex_structure_square (c : ReindexedSchemeTowerMap φ s' s) :
    ∀ (j : ℕ) (hj : j ≤ (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.length),
      IsPullback (tower_comparison_morphism c j hj) ((SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j)
        ((SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec (c.idx j)) φ := by
  intro j hj
  exact is_pullback_congr (restricted_center_map_eq c j hj).symm
    (SchemeTowerOver.to_tower_structure_morphism s' j).symm
    (SchemeTowerOver.to_tower_structure_morphism s (c.idx j)).symm rfl
    (c.isPullback j (le_length_of_le_tower_length s' hj))

private theorem to_scheme_tower_transition {W : Scheme.{u}} (t : BlowupSequence_1 W) {i i' : ℕ}
    (h : i ≤ i') : (SchemeTowerOver.to_scheme_tower t).exists_prime_le_of_derivative_det_not_mem h = t.exists_prime_le_of_derivative_det_not_mem h := by
  induction h with
  | refl =>
      have e1 : (SchemeTowerOver.to_scheme_tower t).exists_prime_le_of_derivative_det_not_mem (le_refl i) = 𝟙 ((SchemeTowerOver.to_scheme_tower t).obj i) := by
        rw [SchemeTowerOver.transition_refl]
      have e2 : t.exists_prime_le_of_derivative_det_not_mem (le_refl i) = 𝟙 (t.extend_by_product i) := by
        rw [BlowupSequence_1.transition_self_eq_identity]
      exact e1.trans e2.symm
  | @step m hm ih =>
      have is_unit_of_matrix_base_change : (SchemeTowerOver.to_scheme_tower t).exists_prime_le_of_derivative_det_not_mem (Nat.le_succ m) = t.transition_map m :=
        (SchemeTowerOver.transition_succ_eq_map (SchemeTowerOver.to_scheme_tower t) m).trans (SchemeTowerOver.to_scheme_tower_map t m)
      have h1 : (SchemeTowerOver.to_scheme_tower t).exists_prime_le_of_derivative_det_not_mem (Nat.le_trans hm (Nat.le_succ m))
          = (SchemeTowerOver.to_scheme_tower t).exists_prime_le_of_derivative_det_not_mem (Nat.le_succ m) ≫ (SchemeTowerOver.to_scheme_tower t).exists_prime_le_of_derivative_det_not_mem hm :=
        (SchemeTowerOver.transition_comp (SchemeTowerOver.to_scheme_tower t) hm (Nat.le_succ m)).symm
      have h_loc_13632 : (SchemeTowerOver.to_scheme_tower t).exists_prime_le_of_derivative_det_not_mem (Nat.le_succ m) ≫ (SchemeTowerOver.to_scheme_tower t).exists_prime_le_of_derivative_det_not_mem hm
          = t.transition_map m ≫ (SchemeTowerOver.to_scheme_tower t).exists_prime_le_of_derivative_det_not_mem hm :=
        congrArg (fun f : t.extend_by_product (m + 1) ⟶ t.extend_by_product m => f ≫ (SchemeTowerOver.to_scheme_tower t).exists_prime_le_of_derivative_det_not_mem hm) is_unit_of_matrix_base_change
      have h2b : t.transition_map m ≫ (SchemeTowerOver.to_scheme_tower t).exists_prime_le_of_derivative_det_not_mem hm
          = t.transition_map m ≫ t.exists_prime_le_of_derivative_det_not_mem hm :=
        congrArg (fun g : t.extend_by_product m ⟶ t.extend_by_product i => t.transition_map m ≫ g) ih
      have h3 : t.transition_map m ≫ t.exists_prime_le_of_derivative_det_not_mem hm = t.exists_prime_le_of_derivative_det_not_mem (Nat.le_trans hm (Nat.le_succ m)) := by
        rw [BlowupSequence_1.transition_map_eq_descend]
        exact BlowupSequence_1.transition_comp_1 t hm (Nat.le_succ m)
      exact h1.trans (h_loc_13632.trans (h2b.trans h3))

private theorem tower_descent_eq {W : Scheme.{u}} (t : BlowupSequence_1 W) {i i' : ℕ}
    (h : i ≤ i') : (SchemeTowerOver.to_scheme_tower t).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem h = t.exists_prime_le_of_derivative_det_not_mem h :=
  (SchemeTowerOver.tower_of_centers_descend (SchemeTowerOver.to_scheme_tower t) h).trans (to_scheme_tower_transition t h)

private theorem blowup_tower_transition {W : Scheme.{u}} (t : BlowupSequence_1 W) (i : ℕ) :
    (SchemeTowerOver.to_scheme_tower t).blowup_sequence_of_tower_with_centers.transition_map i = t.transition_map i :=
  (BlowupSequence_1.transition_map_eq_descend ((SchemeTowerOver.to_scheme_tower t).blowup_sequence_of_tower_with_centers) i).trans
    ((tower_descent_eq t (Nat.le_succ i)).trans
      (BlowupSequence_1.transition_map_eq_descend t i).symm)

private theorem reindex_transition_comm (c : ReindexedSchemeTowerMap φ s' s) :
    ∀ (j : ℕ) (hj : j < (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.length),
      (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.transition_map j ≫ tower_comparison_morphism c j (le_of_lt hj) =
        tower_comparison_morphism c (j + 1) hj ≫
          (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (le_of_lt (tower_index_strict_mono c j hj)) := by
  intro j hj
  have hlt : j < s'.length := by
    have h := hj
    rw [SchemeTowerOver.tower_of_centers_length] at h
    exact h
  rw [restricted_center_map_eq c j (le_of_lt hj), restricted_center_map_eq c (j + 1) hj,
    blowup_tower_transition, tower_descent_eq]
  exact c.step j hlt

private theorem eq_to_hom_comp_cancel {A B : Scheme.{u}} (hA : A = A) (hB : B = B)
    (f : A ⟶ B) : eqToHom hA ≫ f ≫ eqToHom hB = f := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem reindex_center_comap (c : ReindexedSchemeTowerMap φ s' s) :
    ∀ (j : ℕ) (hj : j < (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.length),
      (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.center j =
        ((SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.center (c.idx j)).comap (tower_comparison_morphism c j (le_of_lt hj)) := by
  intro j hj
  have hj' : j < s'.length := lt_of_lt_of_le hj (le_of_eq (SchemeTowerOver.tower_of_centers_length s'))
  have is_unit_of_matrix_base_change : tower_comparison_morphism c j (le_of_lt hj) = c.map j (le_of_lt hj') :=
    eq_to_hom_comp_cancel (extend_by_product_to_scheme_tower s' j) (extend_by_product_to_scheme_tower s (c.idx j)).symm
      (c.map j (le_length_of_le_tower_length s' (le_of_lt hj)))
  rw [is_unit_of_matrix_base_change]
  exact c.comap_eq_center j hj'

private theorem reindex_center_ne_top (c : ReindexedSchemeTowerMap φ s' s) :
    ∀ j : ℕ, j < (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.length →
      (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.center j ≠ ⊤ := by
  intro j hj
  have hj' : j < s'.length := lt_of_lt_of_le hj (le_of_eq (SchemeTowerOver.tower_of_centers_length s'))
  exact c.finite_type_scheme_reduction j hj'

private theorem skipped_center_avoids_image (c : ReindexedSchemeTowerMap φ s' s) :
    ∀ i : ℕ, i < (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.length →
      (∀ j : ℕ, j < (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.length → c.idx j ≠ i) →
      ∀ z : ↥((SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.extend_by_product i),
        z ∈ ((SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec i).base z := by
  intro i hi h_loc_19713 z hz x'
  have hi' : i < s.length := by
    rw [SchemeTowerOver.tower_of_centers_length] at hi
    exact hi
  have h_loc_5269 : ∀ j : ℕ, j < s'.length → c.idx j ≠ i := by
    intro j hj
    refine h_loc_19713 j ?_
    rw [SchemeTowerOver.tower_of_centers_length]
    exact hj
  have h := c.omitted i hi' h_loc_5269 z hz x'
  rw [SchemeTowerOver.to_tower_structure_morphism s i]
  exact h

def toData_1 (c : ReindexedSchemeTowerMap φ s' s) :
    ReindexedSchemeTowerMap φ (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers where
  idx := c.idx
  map := tower_comparison_morphism c
  scheme_eq := reindex_length_2 c
  scheme_bound := reindex_lt_length c
  scheme_dimension_bound := tower_index_strict_mono c
  isPullback := reindex_structure_square c
  step := reindex_transition_comm c
  comap_eq_center := reindex_center_comap c
  finite_type_scheme_reduction := reindex_center_ne_top c
  omitted := skipped_center_avoids_image c

private def bounded_tower_comparison
    (c : ReindexedSchemeTowerMap φ (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers)
    (j : ℕ) (hj : j ≤ s'.length) : s'.extend_by_product j ⟶ s.extend_by_product (c.idx j) :=
  eqToHom (extend_by_product_to_scheme_tower s' j).symm ≫ c.map j (le_length_to_scheme_tower s' hj) ≫
    eqToHom (extend_by_product_to_scheme_tower s (c.idx j))

private theorem idx_length_1
    (c : ReindexedSchemeTowerMap φ (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers) :
    c.idx s'.length = s.length := by
  have h := c.scheme_eq
  rw [SchemeTowerOver.tower_of_centers_length s', SchemeTowerOver.tower_of_centers_length s] at h
  exact h

private theorem idx_lt_length
    (c : ReindexedSchemeTowerMap φ (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers) :
    ∀ j : ℕ, j < s'.length → c.idx j < s.length := by
  intro j hj
  have hj' : j < (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.length := by
    rw [SchemeTowerOver.tower_of_centers_length]
    exact hj
  have h := c.scheme_bound j hj'
  rw [SchemeTowerOver.tower_of_centers_length] at h
  exact h

private theorem reindex_lt_succ_2
    (c : ReindexedSchemeTowerMap φ (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers) :
    ∀ j : ℕ, j < s'.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  refine c.scheme_dimension_bound j ?_
  rw [SchemeTowerOver.tower_of_centers_length]
  exact hj

private theorem restricted_tower_map_eq
    (c : ReindexedSchemeTowerMap φ (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers)
    (j : ℕ) (hj : j ≤ s'.length) :
    bounded_tower_comparison c j hj = c.map j (le_length_to_scheme_tower s' hj) :=
  eq_to_hom_comp_cancel (extend_by_product_to_scheme_tower s' j).symm (extend_by_product_to_scheme_tower s (c.idx j))
    (c.map j (le_length_to_scheme_tower s' hj))

private theorem idx_structure_square
    (c : ReindexedSchemeTowerMap φ (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers) :
    ∀ (j : ℕ) (hj : j ≤ s'.length),
      IsPullback (bounded_tower_comparison c j hj) (s'.structure_morphism_to_spec j) (s.structure_morphism_to_spec (c.idx j)) φ := by
  intro j hj
  exact is_pullback_congr (restricted_tower_map_eq c j hj).symm (SchemeTowerOver.to_tower_structure_morphism s' j)
    (SchemeTowerOver.to_tower_structure_morphism s (c.idx j)) rfl
    (c.isPullback j (le_length_to_scheme_tower s' hj))

private theorem idx_transition_comm
    (c : ReindexedSchemeTowerMap φ (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers) :
    ∀ (j : ℕ) (hj : j < s'.length),
      s'.transition_map j ≫ bounded_tower_comparison c j (le_of_lt hj) =
        bounded_tower_comparison c (j + 1) hj ≫ s.exists_prime_le_of_derivative_det_not_mem (le_of_lt (reindex_lt_succ_2 c j hj)) := by
  intro j hj
  have hj' : j < (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.length := by
    rw [SchemeTowerOver.tower_of_centers_length]
    exact hj
  have key := c.step j hj'
  rw [blowup_tower_transition, tower_descent_eq] at key
  rw [restricted_tower_map_eq c j (le_of_lt hj), restricted_tower_map_eq c (j + 1) hj]
  exact key

private theorem center_eq_comap_idx
    (c : ReindexedSchemeTowerMap φ (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers) :
    ∀ (j : ℕ) (hj : j < s'.length),
      s'.center j = (s.center (c.idx j)).comap (bounded_tower_comparison c j (le_of_lt hj)) := by
  intro j hj
  have hj' : j < (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.length := by
    rw [SchemeTowerOver.tower_of_centers_length]
    exact hj
  have is_unit_of_matrix_base_change : bounded_tower_comparison c j (le_of_lt hj) = c.map j (le_of_lt hj') :=
    eq_to_hom_comp_cancel (extend_by_product_to_scheme_tower s' j).symm (extend_by_product_to_scheme_tower s (c.idx j))
      (c.map j (le_length_to_scheme_tower s' (le_of_lt hj)))
  rw [is_unit_of_matrix_base_change]
  exact c.comap_eq_center j hj'

private theorem center_ne_top_of_reindex
    (c : ReindexedSchemeTowerMap φ (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers) :
    ∀ j : ℕ, j < s'.length → s'.center j ≠ ⊤ := by
  intro j hj
  have hj' : j < (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.length := by
    rw [SchemeTowerOver.tower_of_centers_length]
    exact hj
  exact c.finite_type_scheme_reduction j hj'

private theorem image_avoids_skipped_center
    (c : ReindexedSchemeTowerMap φ (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers) :
    ∀ i : ℕ, i < s.length → (∀ j : ℕ, j < s'.length → c.idx j ≠ i) →
      ∀ z : ↥(s.extend_by_product i), z ∈ (s.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ (s.structure_morphism_to_spec i).base z := by
  intro i hi h_loc_19713 z hz x'
  have hi' : i < (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.length := by
    rw [SchemeTowerOver.tower_of_centers_length]
    exact hi
  have h_loc_5269 : ∀ j : ℕ, j < (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers.length → c.idx j ≠ i := by
    intro j hj
    refine h_loc_19713 j ?_
    rw [SchemeTowerOver.tower_of_centers_length] at hj
    exact hj
  have h := c.omitted i hi' h_loc_5269 z hz x'
  rw [SchemeTowerOver.to_tower_structure_morphism s i] at h
  exact h

def polynomial_system (c : ReindexedSchemeTowerMap φ (SchemeTowerOver.to_scheme_tower s').blowup_sequence_of_tower_with_centers (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers) :
    ReindexedSchemeTowerMap φ s' s where
  idx := c.idx
  map := bounded_tower_comparison c
  scheme_eq := idx_length_1 c
  scheme_bound := idx_lt_length c
  scheme_dimension_bound := reindex_lt_succ_2 c
  isPullback := idx_structure_square c
  step := idx_transition_comm c
  comap_eq_center := center_eq_comap_idx c
  finite_type_scheme_reduction := center_ne_top_of_reindex c
  omitted := image_avoids_skipped_center c

end ReindexedSchemeTowerMap

end SchemeGeometry_7

end
