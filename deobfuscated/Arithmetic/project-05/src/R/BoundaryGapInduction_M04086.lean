import Mathlib
import R.SchemeResolutionProperty_M25534
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.MarkedIdealReductionOfTwoLe_M44920
import R.ExistsIndependentLinearProjections_M37445
import R.IsIrreducibleOfMemStratumComponents_M24460
import R.BoundaryIntersectionBounds_M42939
import R.IntegralLieBracketBasis_M20838
import R.IsBoundaryCompatibleGapBasis_M63390
import R.ExistsBoundAfterMatrixMap_M81686
import R.TransformTowerEqAppend_M00128
import R.OriginalIndicesImageEqErase_M29715
import R.SmoothPushforward_M01475
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def tower_target (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) : SchemeOverField.{u} :=
  @SchemeOverField.mk T.base T.instField (s.obj s.length)
    (s.proj s.length ≫ T.structure_morphism_to_spec) (s.ideal s.length) T.mult (s.boundary s.length)

@[simp]
theorem tower_target_base (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (tower_target T s).base = T.base := rfl

@[simp]
theorem tower_target_scheme (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (tower_target T s).scheme = s.obj s.length := rfl

@[simp]
theorem tower_target_structure_morphism (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (tower_target T s).structure_morphism_to_spec = s.proj s.length ≫ T.structure_morphism_to_spec := rfl

@[simp]
theorem tower_target_ideal (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (tower_target T s).ideal = s.ideal s.length := rfl

@[simp]
theorem tower_target_mult (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (tower_target T s).mult = T.mult := rfl

@[simp]
theorem tower_target_boundary (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (tower_target T s).boundary = s.boundary s.length := rfl

noncomputable abbrev ideal_tower_at_stage (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u}) (n : ℕ) :
    IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary :=
  IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv
    (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) n

noncomputable abbrev locus_invariant (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u}) : ℕ :=
  ideal_sheaf_invariant hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary

theorem terminal_boundary_index_ne_zero (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (h : IdealSheafTowerWithProjections.tower_admissible s) :
    boundary_order_index (tower_target T s).ideal (tower_target T s).mult
      (tower_target T s).boundary ≠ 0 := by
  intro h0
  have hc : combine_ideal_sheaves_1 (s.ideal s.length) T.mult (s.boundary s.length) = ⊤ :=
    combined_ideal_top_of_index_zero (s.ideal s.length) T.mult (s.boundary s.length) h0
  exact h.1 hc

theorem tower_target_nonzero_invariant (h_arg_190 : BoundaryIntersectionBounds.{u})
    (T : SchemeOverField.{u}) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hs : BlowupSequence.IsBoundaryCompatibleGapBasis (tower_target T s))
    (h : boundary_order_index (tower_target T s).ideal (tower_target T s).mult
      (tower_target T s).boundary ≠ 0) :
    IdealSheafTowerWithProjections.tower_admissible s :=
  center_properties_of_index_ne_zero h_arg_190 hs h

private theorem stage_ideal_over_field (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) (n : ℕ) (hn : s.length = n) :
    tower_target T s =
      @SchemeOverField.mk T.base T.instField (s.obj n) (s.proj n ≫ T.structure_morphism_to_spec) (s.ideal n) T.mult
        (s.boundary n) := by
  subst hn
  rfl

private theorem scheme_with_ideal_transport {k : Type u} [h_loc_6061 : Field k] {A B : Scheme.{u}}
    (hAB : A = B) (q : B ⟶ Spec (CommRingCat.of k)) (J : B.IdealSheafData) (m : ℕ)
    (E : List B.IdealSheafData) :
    @SchemeOverField.mk k h_loc_6061 A (eqToHom hAB ≫ q) (J.comap (eqToHom hAB)) m
        (List.map (fun D => D.comap (eqToHom hAB)) E) =
      @SchemeOverField.mk k h_loc_6061 B q J m E := by
  subst hAB
  refine SchemeOverField.scheme_with_ideal_mk_congr _ _ ?_ ?_ ?_ <;> simp

private theorem transform_of_not_admissible {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E)
    (h : ¬ IdealSheafTowerWithProjections.tower_admissible s) :
    IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv s = s := by
  unfold IdealSheafTowerWithProjections.transform_ideal_sheaf_tower
  rw [dif_neg h]

private theorem compatible_gap_basis_target
    (h_arg_190 : BoundaryIntersectionBounds.{u}) (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hs : BlowupSequence.IsBoundaryCompatibleGapBasis (tower_target T s)) :
    BlowupSequence.IsBoundaryCompatibleGapBasis
      (tower_target T (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv s)) := by
  by_cases exists_square_parameter_configuration : IdealSheafTowerWithProjections.tower_admissible s
  · have hlen := IdealSheafTowerWithProjections.transform_tower_length hinv s exists_square_parameter_configuration
    have hobj := IdealSheafTowerWithProjections.tower_obj_succ_length hinv s exists_square_parameter_configuration
    have h_loc_13933 := IdealSheafTowerWithProjections.terminal_ideal_transform_comap hinv s exists_square_parameter_configuration
    have h_loc_8609 := IdealSheafTowerWithProjections.terminal_ideal_pullback hinv s exists_square_parameter_configuration
    have h_loc_10773 := IdealSheafTowerWithProjections.extended_projection_eq_comp hinv s exists_square_parameter_configuration
    have stable_subspace_of_commuting_span := terminal_boundary_index_ne_zero T s exists_square_parameter_configuration
    have key : tower_target T (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv s) =
        transform_scheme_with_ideal (tower_target T s) := by
      rw [stage_ideal_over_field T (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv s) (s.length + 1)
          hlen, h_loc_10773, h_loc_13933, h_loc_8609]
      simp only [Category.assoc]
      exact scheme_with_ideal_transport hobj _ _ _ _
    rw [key]
    exact transformed_boundary_compatible_gap_basis h_arg_190 hs stable_subspace_of_commuting_span
  · rw [transform_of_not_admissible hinv s exists_square_parameter_configuration]
    exact hs

theorem boundary_gap_induction
    (h_arg_190 : BoundaryIntersectionBounds.{u}) (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) (n : ℕ) :
    BlowupSequence.IsBoundaryCompatibleGapBasis (tower_target T (ideal_tower_at_stage hinv T n)) := by
  induction n with
  | zero =>
    have h0 : ideal_tower_at_stage hinv T 0 =
        ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary :=
      IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower_zero hinv _
    rw [h0]
    have adj_101 : tower_target T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) = T := by
      rw [stage_ideal_over_field T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) 0
        (ideal_sheaf_tower_length T.structure_morphism_to_spec T.ideal T.mult T.boundary)]
      exact SchemeOverField.scheme_with_ideal_mk_congr T.scheme T.mult (Category.id_comp T.structure_morphism_to_spec)
        (constant_tower_ideal T.structure_morphism_to_spec T.ideal T.mult T.boundary 0)
        (constant_tower_boundary T.structure_morphism_to_spec T.ideal T.mult T.boundary 0)
    rw [adj_101]
    exact hT
  | succ n ih =>
    have exists_square_parameter_configuration : ideal_tower_at_stage hinv T (n + 1) =
        IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv (ideal_tower_at_stage hinv T n) :=
      IdealSheafTowerWithProjections.iterate_tower_succ hinv _ n
    rw [exists_square_parameter_configuration]
    exact compatible_gap_basis_target h_arg_190 hinv T
      (ideal_tower_at_stage hinv T n) ih

theorem boundary_order_ne_zero (hinv : IdealSheafLocusInvariance.{u})
    (T : SchemeOverField.{u}) (n : ℕ) (hn : n < locus_invariant hinv T) :
    boundary_order_index (tower_target T (ideal_tower_at_stage hinv T n)).ideal
        (tower_target T (ideal_tower_at_stage hinv T n)).mult
        (tower_target T (ideal_tower_at_stage hinv T n)).boundary ≠ 0 := by
  refine terminal_boundary_index_ne_zero T (ideal_tower_at_stage hinv T n) ?_
  exact iterate_tower_admissible hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary n hn

private theorem tower_target_transform (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (exists_square_parameter_configuration : IdealSheafTowerWithProjections.tower_admissible s) :
    tower_target T (IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv s) =
      transform_scheme_with_ideal (tower_target T s) := by
  have hlen := IdealSheafTowerWithProjections.transform_tower_length hinv s exists_square_parameter_configuration
  have hobj := IdealSheafTowerWithProjections.tower_obj_succ_length hinv s exists_square_parameter_configuration
  have h_loc_13933 := IdealSheafTowerWithProjections.terminal_ideal_transform_comap hinv s exists_square_parameter_configuration
  have h_loc_8609 := IdealSheafTowerWithProjections.terminal_ideal_pullback hinv s exists_square_parameter_configuration
  have h_loc_10773 := IdealSheafTowerWithProjections.extended_projection_eq_comp hinv s exists_square_parameter_configuration
  simp only [tower_target]
  rw [hlen, h_loc_13933, h_loc_8609, h_loc_10773]
  simp only [Category.assoc]
  exact @scheme_with_ideal_transport T.base T.instField _ _ hobj _ _ _ _

private theorem initial_iterate_locus_invariance (h_arg_190 : BoundaryIntersectionBounds.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) :
    ∃ n : ℕ, IdealSheafTowerWithProjections.tower_locus_invariance hinv
      (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) n := by
  by_contra hcon
  have h_loc_14448 : ∀ n : ℕ, IdealSheafTowerWithProjections.tower_admissible (ideal_tower_at_stage hinv T n) := by
    intro n
    by_contra hn
    exact hcon ⟨n, (IdealSheafTowerWithProjections.tower_invariance_iff_not_admissible hinv
      (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) n).mpr hn⟩
  have hloc : ∀ n : ℕ, BlowupSequence.IsBoundaryCompatibleGapBasis
      (tower_target T (ideal_tower_at_stage hinv T n)) :=
    fun n => boundary_gap_induction h_arg_190 hinv T hT n
  have stable_subspace_of_commuting_span : ∀ n : ℕ,
      boundary_order_index (tower_target T (ideal_tower_at_stage hinv T n)).ideal
        (tower_target T (ideal_tower_at_stage hinv T n)).mult
        (tower_target T (ideal_tower_at_stage hinv T n)).boundary ≠ 0 :=
    fun n => terminal_boundary_index_ne_zero T (ideal_tower_at_stage hinv T n) (h_loc_14448 n)
  have hmono : ∀ n : ℕ, tower_target T (ideal_tower_at_stage hinv T (n + 1)) =
      transform_scheme_with_ideal (tower_target T (ideal_tower_at_stage hinv T n)) := by
    intro n
    have exists_strip_exp_power : ideal_tower_at_stage hinv T (n + 1) =
        IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv (ideal_tower_at_stage hinv T n) :=
      IdealSheafTowerWithProjections.iterate_tower_succ hinv
        (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) n
    rw [exists_strip_exp_power]
    exact tower_target_transform hinv T (ideal_tower_at_stage hinv T n) (h_loc_14448 n)
  have hdim : ∀ n : ℕ,
      scheme_complexity (tower_target T (ideal_tower_at_stage hinv T n)).scheme ≤ T.dim := by
    intro n
    induction n with
    | zero =>
      have h0 : ideal_tower_at_stage hinv T 0 = ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary :=
        IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower_zero hinv
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary)
      have aev_102 : (tower_target T (ideal_tower_at_stage hinv T 0)).scheme = T.scheme := by
        rw [tower_target_scheme, h0, initial_tower_obj]
      exact le_of_eq (congrArg scheme_complexity aev_102)
    | succ n ih =>
      rw [hmono n]
      exact le_trans (transform_dimension_le h_arg_190 (hloc n) (stable_subspace_of_commuting_span n)) ih
  have h_mem_1416 : ∀ n : ℕ,
      resolution_complexity T.dim (tower_target T (ideal_tower_at_stage hinv T (n + 1))) <
        resolution_complexity T.dim (tower_target T (ideal_tower_at_stage hinv T n)) := by
    intro n
    have h' : boundary_order_index (transform_scheme_with_ideal (tower_target T (ideal_tower_at_stage hinv T n))).ideal
        (transform_scheme_with_ideal (tower_target T (ideal_tower_at_stage hinv T n))).mult
        (transform_scheme_with_ideal (tower_target T (ideal_tower_at_stage hinv T n))).boundary ≠ 0 := by
      rw [← hmono n]
      exact stable_subspace_of_commuting_span (n + 1)
    rw [hmono n]
    exact boundary_index_transform h_arg_190 (hloc n) (stable_subspace_of_commuting_span n) (hdim n) h'
  have main : ∀ a : Lex (ℕ × Lex (ℕ × ℕ)), Acc (· < ·) a → ∀ n : ℕ,
      resolution_complexity T.dim (tower_target T (ideal_tower_at_stage hinv T n)) = a → False := by
    intro a ha
    induction ha with
    | intro x hx ih =>
      intro n hn
      refine ih (resolution_complexity T.dim
        (tower_target T (ideal_tower_at_stage hinv T (n + 1)))) ?_ (n + 1) rfl
      rw [← hn]
      exact h_mem_1416 n
  exact main (resolution_complexity T.dim (tower_target T (ideal_tower_at_stage hinv T 0)))
    (wellFounded_lt.apply _) 0 rfl

theorem tower_target_multiplicity (h_arg_190 : BoundaryIntersectionBounds.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) :
    boundary_order_index (tower_target T (ideal_tower_at_stage hinv T (locus_invariant hinv T))).ideal
        (tower_target T (ideal_tower_at_stage hinv T (locus_invariant hinv T))).mult
        (tower_target T (ideal_tower_at_stage hinv T (locus_invariant hinv T))).boundary = 0 := by
  by_contra eva_108
  have h_loc_7090 := tower_locus_invariance_iterate hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary
    (initial_iterate_locus_invariance h_arg_190 hinv T hT)
  have hnot := (IdealSheafTowerWithProjections.tower_invariance_iff_not_admissible hinv
    (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) (locus_invariant hinv T)).mp h_loc_7090
  exact hnot (tower_target_nonzero_invariant h_arg_190 T
    (ideal_tower_at_stage hinv T (locus_invariant hinv T))
    (boundary_gap_induction h_arg_190 hinv T hT
      (locus_invariant hinv T)) eva_108)

theorem not_admissible_at_invariant (h_arg_190 : BoundaryIntersectionBounds.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) :
    ¬ IdealSheafTowerWithProjections.tower_admissible (ideal_tower_at_stage hinv T (locus_invariant hinv T)) := by
  intro h
  have h0 : boundary_order_index (tower_target T (ideal_tower_at_stage hinv T (locus_invariant hinv T))).ideal
      (tower_target T (ideal_tower_at_stage hinv T (locus_invariant hinv T))).mult
      (tower_target T (ideal_tower_at_stage hinv T (locus_invariant hinv T))).boundary = 0 :=
    tower_target_multiplicity h_arg_190 hinv T hT
  exact terminal_boundary_index_ne_zero T
    (ideal_tower_at_stage hinv T (locus_invariant hinv T)) h h0

theorem tower_at_invariant_eq_iterate (h_arg_190 : BoundaryIntersectionBounds.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) :
    IdealSheafTowerWithProjections.tower_locus_invariance hinv
      (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) (locus_invariant hinv T) := by
  refine (IdealSheafTowerWithProjections.tower_invariance_iff_not_admissible hinv
      (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) (locus_invariant hinv T)).mpr ?_
  exact not_admissible_at_invariant h_arg_190 hinv T hT

theorem tower_locus_invariance_canonical (h_arg_190 : BoundaryIntersectionBounds.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (T : SchemeOverField.{u}) (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) :
    ∃ n : ℕ, IdealSheafTowerWithProjections.tower_locus_invariance hinv
      (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) n :=
  ⟨locus_invariant hinv T, tower_at_invariant_eq_iterate h_arg_190 hinv T hT⟩

theorem invariant_locus_length (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u}) :
    (invariant_ideal_sheaf_locus hinv T).length = locus_invariant hinv T := by
  rw [maximal_boundary_tower_eq, IdealSheafTowerWithProjections.induced_tower_length, invariant_tower_length]

theorem length_zero_of_empty_locus (hinv : IdealSheafLocusInvariance.{u}) :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      order_at_least_locus T.ideal T.mult = ∅ → (invariant_ideal_sheaf_locus hinv T).length = 0 := by
  intro T hT hcs
  have stable_subspace_of_commuting_span : boundary_order_index T.ideal T.mult T.boundary = 0 :=
    boundary_index_zero_of_empty_locus hT.valid hcs
  have adj_101 : tower_target T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) = T := by
    rw [stage_ideal_over_field T (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) 0
      (ideal_sheaf_tower_length T.structure_morphism_to_spec T.ideal T.mult T.boundary)]
    exact SchemeOverField.scheme_with_ideal_mk_congr T.scheme T.mult (Category.id_comp T.structure_morphism_to_spec)
      (constant_tower_ideal T.structure_morphism_to_spec T.ideal T.mult T.boundary 0)
      (constant_tower_boundary T.structure_morphism_to_spec T.ideal T.mult T.boundary 0)
  have hns : ¬ IdealSheafTowerWithProjections.tower_admissible
      (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) := by
    intro exists_square_parameter_configuration
    have h := terminal_boundary_index_ne_zero T
      (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) exists_square_parameter_configuration
    rw [adj_101] at h
    exact h stable_subspace_of_commuting_span
  have house_zero_2 : IdealSheafTowerWithProjections.ideal_tower_invariant hinv
      (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) = 0 :=
    IdealSheafTowerWithProjections.invariant_zero_of_not_admissible hinv
      (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) hns
  rw [invariant_locus_length]
  exact (ideal_invariant_eq_tower_invariant hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary).trans house_zero_2

theorem invariant_sequence_of_gap_basis (h_arg_190 : BoundaryIntersectionBounds.{u})
    (hinv : IdealSheafLocusInvariance.{u}) :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      IdealBoundarySequence.boundary_sequence_admissible_1 (invariant_ideal_sheaf_locus hinv T) := by
  intro T hT
  have h_monic_17 : BlowupSequence.IsBoundaryCompatibleGapBasis
      (tower_target T (ideal_tower_at_stage hinv T (locus_invariant hinv T))) :=
    boundary_gap_induction h_arg_190 hinv T hT (locus_invariant hinv T)
  have house_zero_2 := tower_target_multiplicity h_arg_190 hinv T hT
  have hcs := order_locus_empty_of_invariant_zero h_arg_190 h_monic_17 house_zero_2
  refine (IdealBoundarySequence.terminal_iff_order_locus_empty _).mpr ?_
  rw [maximal_boundary_tower_eq, IdealSheafTowerWithProjections.maximal_boundary_tower_data]
  exact hcs

private theorem support_nonempty_comap_eq {A B : Scheme.{u}} (h : A = B)
    (J : B.IdealSheafData) (blo_104 : (J.support : Set ↥B).Nonempty) :
    ((J.comap (eqToHom h)).support : Set ↥A).Nonempty := by
  subst h
  obtain ⟨x, hx⟩ := blo_104
  exact ⟨x, Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr (by simpa using hx)⟩

theorem boundary_compatible_center_support (h_arg_190 : BoundaryIntersectionBounds.{u})
    (hinv : IdealSheafLocusInvariance.{u}) :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      ∀ i < (invariant_ideal_sheaf_locus hinv T).length,
        (((invariant_ideal_sheaf_locus hinv T).center i).support :
          Set ↥((invariant_ideal_sheaf_locus hinv T).extend_by_product i)).Nonempty := by
  intro T hT i hi
  rw [invariant_locus_length] at hi
  have hlen : i < ideal_sheaf_invariant hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary := hi
  have hs := boundary_gap_induction h_arg_190 hinv T hT i
  have stable_subspace_of_commuting_span := boundary_order_ne_zero hinv T i hlen
  have eva_108 : ((combine_ideal_sheaves_1 (tower_target T (ideal_tower_at_stage hinv T i)).ideal
      (tower_target T (ideal_tower_at_stage hinv T i)).mult
      (tower_target T (ideal_tower_at_stage hinv T i)).boundary).support :
      Set ↥(tower_target T (ideal_tower_at_stage hinv T i)).scheme).Nonempty := by
    rw [support_eq_boundary_locus h_arg_190 hs stable_subspace_of_commuting_span]
    exact locus_nonempty_of_invariant_ne_zero h_arg_190 hs stable_subspace_of_commuting_span
  have hsupp : ((IdealSheafTowerWithProjections.terminal_ideal_sheaf_2 (ideal_tower_at_stage hinv T i)).support :
      Set ↥((ideal_tower_at_stage hinv T i).obj (ideal_tower_at_stage hinv T i).length)).Nonempty := eva_108
  rw [maximal_boundary_tower_eq, IdealSheafTowerWithProjections.boundary_tower_center_eq,
    tower_center_eq_terminal_ideal hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary i hlen]
  exact support_nonempty_comap_eq
    (ideal_tower_object_eq_iterate hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary i (Nat.le_of_lt hlen))
    (IdealSheafTowerWithProjections.terminal_ideal_sheaf_2 (ideal_tower_at_stage hinv T i)) hsupp

private theorem stage_center_support_nonempty (h_arg_190 : BoundaryIntersectionBounds.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) (i : ℕ) (hi : i < locus_invariant hinv T) :
    ((IdealSheafTowerWithProjections.terminal_ideal_sheaf_2 (ideal_tower_at_stage hinv T i)).support :
        Set ↥((ideal_tower_at_stage hinv T i).obj (ideal_tower_at_stage hinv T i).length)) ⊆
      ⋃ D ∈ (ideal_tower_at_stage hinv T i).boundary (ideal_tower_at_stage hinv T i).length,
        ((D.support : Set ↥((ideal_tower_at_stage hinv T i).obj (ideal_tower_at_stage hinv T i).length))) :=
  center_support_subset_boundary h_arg_190
    (boundary_gap_induction h_arg_190 hinv T hT i)
    (boundary_order_ne_zero hinv T i hi)

theorem center_support_subset (h_arg_190 : BoundaryIntersectionBounds.{u})
    (hinv : IdealSheafLocusInvariance.{u}) :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      ∀ i < (invariant_ideal_sheaf_locus hinv T).length,
        ↑((invariant_ideal_sheaf_locus hinv T).center i).support ⊆
          IdealBoundarySequence.product_extension_locus (invariant_ideal_sheaf_locus hinv T) i := by
  intro T hT i hi
  have nonnegative_scale_3 : i < locus_invariant hinv T := by
    rwa [invariant_locus_length] at hi
  have h_loc_24000 := tower_center_eq_terminal_ideal hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary i nonnegative_scale_3
  have noe_100 := tower_boundary_eq_map_comap hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary i (Nat.le_of_lt nonnegative_scale_3)
  rw [maximal_boundary_tower_eq]
  intro x hx
  rw [IdealSheafTowerWithProjections.boundary_tower_center_eq, h_loc_24000] at hx
  refine (IdealBoundarySequence.mem_product_locus_iff_boundary_support _ _ _).mpr ?_
  rw [IdealSheafTowerWithProjections.boundary_tower_of_maximal_boundary, noe_100]
  obtain ⟨D, hD, hxD⟩ :=
    Set.mem_iUnion₂.mp
      (stage_center_support_nonempty h_arg_190 hinv T hT i nonnegative_scale_3
        (Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp hx))
  exact ⟨_, List.mem_map.mpr ⟨D, hD, rfl⟩, Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr hxD⟩

private theorem terminal_ideal_eq_combined {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (d : IdealSheafTowerWithProjections p I m E) :
    IdealSheafTowerWithProjections.terminal_ideal_sheaf_2 d =
      combine_ideal_sheaves_1 (d.ideal d.length) m (d.boundary d.length) := rfl

private theorem combine_ideals_comap_eq {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (m : ℕ) (E : List Y.IdealSheafData) :
    combine_ideal_sheaves_1 (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E) =
      (combine_ideal_sheaves_1 J m E).comap (eqToHom h) := by
  subst h
  simp

theorem invariant_sequence_center (h_arg_14088 : BoundaryIntersectionBounds.{u})
    (hinv : IdealSheafLocusInvariance.{u}) :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      ∀ i < (invariant_ideal_sheaf_locus hinv T).length,
        (invariant_ideal_sheaf_locus hinv T).center i =
          combine_ideal_sheaves_1 ((invariant_ideal_sheaf_locus hinv T).ideal i) T.mult
            ((invariant_ideal_sheaf_locus hinv T).boundary i) := by
  intro T _ i hi
  rw [invariant_locus_length hinv T] at hi
  have hi' : i < ideal_sheaf_invariant hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary := hi
  have hle : i ≤ ideal_sheaf_invariant hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary := le_of_lt hi'
  have hobj := ideal_tower_object_eq_iterate hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary i hle
  rw [maximal_boundary_tower_eq, IdealSheafTowerWithProjections.boundary_tower_center_eq,
    IdealSheafTowerWithProjections.boundary_tower_ideal_eq, IdealSheafTowerWithProjections.boundary_tower_of_maximal_boundary,
    tower_center_eq_terminal_ideal hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary i hi',
    iterate_tower_ideal hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary i hle,
    tower_boundary_eq_map_comap hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary i hle,
    terminal_ideal_eq_combined]
  exact (combine_ideals_comap_eq hobj _ T.mult _).symm

private theorem boundary_index_comap_eq {A B : Scheme.{u}} (h : A = B)
    (J : B.IdealSheafData) (m : ℕ) (E : List B.IdealSheafData) :
    boundary_order_index (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E) =
      boundary_order_index J m E := by
  subst h
  simp

theorem invariant_sequence_boundary_index (h_arg_14088 : BoundaryIntersectionBounds.{u})
    (hinv : IdealSheafLocusInvariance.{u}) :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      ∀ i < (invariant_ideal_sheaf_locus hinv T).length,
        boundary_order_index ((invariant_ideal_sheaf_locus hinv T).ideal i) T.mult
          ((invariant_ideal_sheaf_locus hinv T).boundary i) ≠ 0 := by
  intro T _ i hi
  rw [invariant_locus_length] at hi
  have hlt : i < ideal_sheaf_invariant hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary := hi
  have hle : i ≤ ideal_sheaf_invariant hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary := Nat.le_of_lt hlt
  have stable_subspace_of_commuting_span : boundary_order_index
      ((IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) i).ideal
        (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) i).length) T.mult
      ((IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) i).boundary
        (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) i).length) ≠ 0 :=
    boundary_order_ne_zero hinv T i hlt
  have h_loc_5482 := boundary_index_comap_eq
      (ideal_tower_object_eq_iterate hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary i hle)
      ((IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) i).ideal
        (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) i).length) T.mult
      ((IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) i).boundary
        (IdealSheafTowerWithProjections.iterate_ideal_sheaf_tower hinv
          (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) i).length)
  rw [maximal_boundary_tower_eq, IdealSheafTowerWithProjections.boundary_tower_ideal_eq,
    IdealSheafTowerWithProjections.boundary_tower_of_maximal_boundary,
    iterate_tower_ideal hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary i hle,
    tower_boundary_eq_map_comap hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary i hle]
  intro h0
  exact stable_subspace_of_commuting_span (h_loc_5482.symm.trans h0)

private theorem boundary_condition_comap_eq {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (F : List Y.IdealSheafData) (m : ℕ)
    (h_monic_17 : ∀ y ∈ order_at_least_locus J m, BlowupSequence.marked_ideal_condition_at F J y)
    (x : ↥X) (hx : x ∈ order_at_least_locus (J.comap (eqToHom h)) m) :
    BlowupSequence.marked_ideal_condition_at (List.map (fun D => D.comap (eqToHom h)) F)
      (J.comap (eqToHom h)) x := by
  subst h
  have hx' : x ∈ order_at_least_locus J m := by simpa using hx
  simpa using h_monic_17 x hx'

theorem invariant_sequence_order_locus (h_arg_190 : BoundaryIntersectionBounds.{u})
    (hinv : IdealSheafLocusInvariance.{u}) :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      ∀ i ≤ (invariant_ideal_sheaf_locus hinv T).length,
        ∀ x ∈ order_at_least_locus ((invariant_ideal_sheaf_locus hinv T).ideal i) T.mult,
          BlowupSequence.marked_ideal_condition_at ((invariant_ideal_sheaf_locus hinv T).boundary i)
            ((invariant_ideal_sheaf_locus hinv T).ideal i) x := by
  intro T hT i hi
  have nonnegative_scale_3 : i ≤ ideal_sheaf_invariant hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary := by
    rwa [invariant_locus_length] at hi
  have local_valuation_transfer_of_variable_family := iterate_tower_ideal hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary i nonnegative_scale_3
  have noe_100 := tower_boundary_eq_map_comap hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary i nonnegative_scale_3
  have h_monic_17 : ∀ y ∈ order_at_least_locus ((ideal_tower_at_stage hinv T i).ideal
        (ideal_tower_at_stage hinv T i).length) T.mult,
      BlowupSequence.marked_ideal_condition_at
        ((ideal_tower_at_stage hinv T i).boundary (ideal_tower_at_stage hinv T i).length)
        ((ideal_tower_at_stage hinv T i).ideal (ideal_tower_at_stage hinv T i).length) y :=
    (boundary_gap_induction h_arg_190 hinv T hT i).boundary_condition_of_order
  rw [maximal_boundary_tower_eq]
  intro x hx
  rw [IdealSheafTowerWithProjections.boundary_tower_ideal_eq, local_valuation_transfer_of_variable_family] at hx
  rw [IdealSheafTowerWithProjections.boundary_tower_ideal_eq, IdealSheafTowerWithProjections.boundary_tower_of_maximal_boundary, local_valuation_transfer_of_variable_family, noe_100]
  refine boundary_condition_comap_eq _ _ _ T.mult ?_ x hx
  exact h_monic_17

theorem invariant_sequence_marked_transform (h_arg_190 : BoundaryIntersectionBounds.{u})
    (hinv : IdealSheafLocusInvariance.{u}) :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      ∀ i < (invariant_ideal_sheaf_locus hinv T).length,
        MarkedIdealTransform ((invariant_ideal_sheaf_locus hinv T).extend_by_product i)
          (IdealBoundarySequence.boundary_structure_morphism (invariant_ideal_sheaf_locus hinv T) i)
          ((invariant_ideal_sheaf_locus hinv T).ideal i) T.mult
          (IdealBoundarySequence.product_extension_locus (invariant_ideal_sheaf_locus hinv T) i)
          ((invariant_ideal_sheaf_locus hinv T).center i) := by
  intro T hT i hi
  exact MarkedIdealTransform.h_arg_5733
    (center_support_subset h_arg_190 hinv T hT i hi)

private theorem bounds_le_of_integral_idempotent {n n' : ℕ} {a : BlowupSequence.LocalGeneratingSystemBounds n} {b : BlowupSequence.LocalGeneratingSystemBounds n'}
    (h : BlowupSequence.LocalGeneratingSystemBounds.IntegralLieBracketBasis a b) : BlowupSequence.LocalGeneratingSystemBounds.Le a b := by
  unfold BlowupSequence.LocalGeneratingSystemBounds.Le
  exact Or.inl h

private theorem comap_eq_to_hom_self {A : Scheme.{u}} (h : A = A)
    (D : A.IdealSheafData) : D.comap (eqToHom h) = D := by
  rw [eqToHom_refl]
  simp

private theorem map_comap_eq_to_hom_self_1 {A : Scheme.{u}} (h : A = A)
    (E : List A.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h)) E = E := by
  induction E with
  | nil => rfl
  | cons _ _ _ => simp

private theorem addition_formula_derivatives_le {A B A' B' : Scheme.{u}} (h : A = B) (h' : A' = B')
    (m : ℕ) (J : B.IdealSheafData) (E : List B.IdealSheafData)
    (J' : B'.IdealSheafData) (E' : List B'.IdealSheafData)
    (hle : BlowupSequence.LocalGeneratingSystemBounds.Le (BlowupSequence.addition_formula_derivatives J m E) (BlowupSequence.addition_formula_derivatives J' m E')) :
    BlowupSequence.LocalGeneratingSystemBounds.Le
      (BlowupSequence.addition_formula_derivatives (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E))
      (BlowupSequence.addition_formula_derivatives (J'.comap (eqToHom h')) m
        (List.map (fun D => D.comap (eqToHom h')) E')) := by
  subst h
  subst h'
  rw [map_comap_eq_to_hom_self_1 rfl E, map_comap_eq_to_hom_self_1 rfl E',
    comap_eq_to_hom_self rfl J, comap_eq_to_hom_self rfl J']
  exact hle

theorem invariant_locus_derivative_bound (h_arg_190 : BoundaryIntersectionBounds.{u})
    (hinv : IdealSheafLocusInvariance.{u}) :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      ∀ t : ℕ, t + 1 < (invariant_ideal_sheaf_locus hinv T).length →
        (BlowupSequence.addition_formula_derivatives ((invariant_ideal_sheaf_locus hinv T).ideal t) T.mult
            ((invariant_ideal_sheaf_locus hinv T).boundary t)).Le
          (BlowupSequence.addition_formula_derivatives ((invariant_ideal_sheaf_locus hinv T).ideal (t + 1)) T.mult
            ((invariant_ideal_sheaf_locus hinv T).boundary (t + 1))) := by
  intro T hT t ht
  rw [invariant_locus_length hinv T] at ht
  have mem_base_of_mem_dvr_localizations : t + 1 < ideal_sheaf_invariant hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary := ht
  have exc_101 : t < ideal_sheaf_invariant hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary :=
    Nat.lt_of_succ_lt mem_base_of_mem_dvr_localizations
  have exists_square_parameter_configuration : IdealSheafTowerWithProjections.tower_admissible (ideal_tower_at_stage hinv T t) :=
    iterate_tower_admissible hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary t exc_101
  have h_loc_11490 : ideal_tower_at_stage hinv T (t + 1) =
      IdealSheafTowerWithProjections.transform_ideal_sheaf_tower hinv (ideal_tower_at_stage hinv T t) :=
    IdealSheafTowerWithProjections.iterate_tower_succ hinv
      (ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary) t
  have hTop : tower_target T (ideal_tower_at_stage hinv T (t + 1)) =
      transform_scheme_with_ideal (tower_target T (ideal_tower_at_stage hinv T t)) := by
    rw [h_loc_11490]
    exact tower_target_transform hinv T (ideal_tower_at_stage hinv T t) exists_square_parameter_configuration
  have hloc := boundary_gap_induction h_arg_190 hinv T hT t
  have stable_subspace_of_commuting_span := boundary_order_ne_zero hinv T t exc_101
  have h_loc_22601 := boundary_order_ne_zero hinv T (t + 1) mem_base_of_mem_dvr_localizations
  have h_loc_9146 := transform_invariant_dichotomy h_arg_190 hloc stable_subspace_of_commuting_span
  rw [← hTop] at h_loc_9146
  have hlt : BlowupSequence.LocalGeneratingSystemBounds.IntegralLieBracketBasis
      (BlowupSequence.addition_formula_derivatives (tower_target T (ideal_tower_at_stage hinv T t)).ideal T.mult
        (tower_target T (ideal_tower_at_stage hinv T t)).boundary)
      (BlowupSequence.addition_formula_derivatives (tower_target T (ideal_tower_at_stage hinv T (t + 1))).ideal T.mult
        (tower_target T (ideal_tower_at_stage hinv T (t + 1))).boundary) := by
    rcases h_loc_9146 with h | h
    · exact absurd h h_loc_22601
    · exact h
  have hle := bounds_le_of_integral_idempotent hlt
  rw [maximal_boundary_tower_eq,
    IdealSheafTowerWithProjections.boundary_tower_ideal_eq, IdealSheafTowerWithProjections.boundary_tower_ideal_eq,
    IdealSheafTowerWithProjections.boundary_tower_of_maximal_boundary, IdealSheafTowerWithProjections.boundary_tower_of_maximal_boundary,
    iterate_tower_ideal hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary t (Nat.le_of_lt exc_101),
    iterate_tower_ideal hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary (t + 1) (Nat.le_of_lt mem_base_of_mem_dvr_localizations),
    tower_boundary_eq_map_comap hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary t (Nat.le_of_lt exc_101),
    tower_boundary_eq_map_comap hinv T.structure_morphism_to_spec T.ideal T.mult T.boundary (t + 1) (Nat.le_of_lt mem_base_of_mem_dvr_localizations)]
  exact addition_formula_derivatives_le _ _ T.mult _ _ _ _ hle

structure CentersInBoundary (F : scheme_parameter_type.{u}) : Prop where
  center_support_subset_1 :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      ∀ i < (F T).length,
        ↑((F T).center i).support ⊆ IdealBoundarySequence.product_extension_locus (F T) i
  cert :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      ∀ i < (F T).length,
        MarkedIdealTransform ((F T).extend_by_product i) (IdealBoundarySequence.boundary_structure_morphism (F T) i) ((F T).ideal i) T.mult
          (IdealBoundarySequence.product_extension_locus (F T) i) ((F T).center i)
  center_eq :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      ∀ i < (F T).length,
        (F T).center i = combine_ideal_sheaves_1 ((F T).ideal i) T.mult ((F T).boundary i)
  boundary_invariant_ne_zero :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      ∀ i < (F T).length, boundary_order_index ((F T).ideal i) T.mult ((F T).boundary i) ≠ 0
  scaled_sq_mul_pow_le_two_pow_size :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      ∀ t : ℕ, t + 1 < (F T).length →
        (BlowupSequence.addition_formula_derivatives ((F T).ideal t) T.mult ((F T).boundary t)).Le
          (BlowupSequence.addition_formula_derivatives ((F T).ideal (t + 1)) T.mult ((F T).boundary (t + 1)))
  order_locus_condition :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      ∀ i ≤ (F T).length,
        ∀ x ∈ order_at_least_locus ((F T).ideal i) T.mult,
          BlowupSequence.marked_ideal_condition_at ((F T).boundary i) ((F T).ideal i) x
  center_nonempty :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      ∀ i < (F T).length, (((F T).center i).support : Set ↥((F T).extend_by_product i)).Nonempty
  smooth_scheme_of_char_zero :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      IdealBoundarySequence.boundary_sequence_admissible_1 (F T)
  scheme_with_ideal_condition_1 :
    ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      order_at_least_locus T.ideal T.mult = ∅ → (F T).length = 0

theorem invariant_locus_centers_in_boundary (h_arg_190 : BoundaryIntersectionBounds.{u})
    (hinv : IdealSheafLocusInvariance.{u}) : CentersInBoundary (invariant_ideal_sheaf_locus hinv) :=
  { center_support_subset_1 :=
      center_support_subset h_arg_190 hinv
    cert := invariant_sequence_marked_transform h_arg_190 hinv
    center_eq := invariant_sequence_center h_arg_190 hinv
    boundary_invariant_ne_zero := invariant_sequence_boundary_index h_arg_190 hinv
    scaled_sq_mul_pow_le_two_pow_size := invariant_locus_derivative_bound h_arg_190 hinv
    order_locus_condition := invariant_sequence_order_locus h_arg_190 hinv
    center_nonempty := boundary_compatible_center_support h_arg_190 hinv
    smooth_scheme_of_char_zero := invariant_sequence_of_gap_basis h_arg_190 hinv
    scheme_with_ideal_condition_1 := length_zero_of_empty_locus hinv }

end SchemeGeometry_7

end
