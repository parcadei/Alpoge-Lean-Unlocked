import Mathlib
import R.MemOrderAtLeastLocus_M29553
import R.ExistsIndependentLinearProjections_M37445
import R.MonomialIdealFactorization_M04777
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

open scoped Classical

noncomputable section

namespace SchemeGeometry_7

section Splitting

variable {X : Scheme.{u}}

def extend_siegel_family_2 (E : List X.IdealSheafData) (I : X.IdealSheafData) :
    X.IdealSheafData × X.IdealSheafData :=
  if h : ∃ q : X.IdealSheafData × X.IdealSheafData, MonomialIdealFactorization E I q.1 q.2 then
    h.choose
  else (⊤, I)

def transform_ideal_sheaf_1 (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  (extend_siegel_family_2 E I).1

def boundary_adjusted_ideal (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  (extend_siegel_family_2 E I).2

theorem boundary_ideal_factorization_1 (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (h : ∃ q : X.IdealSheafData × X.IdealSheafData, MonomialIdealFactorization E I q.1 q.2) :
    MonomialIdealFactorization E I (transform_ideal_sheaf_1 E I) (boundary_adjusted_ideal E I) := by
  unfold transform_ideal_sheaf_1 boundary_adjusted_ideal extend_siegel_family_2
  rw [dif_pos h]
  exact h.choose_spec

end Splitting

section h_arg_12125

variable {X : Scheme.{u}}

def ideal_sheaf_order (N : X.IdealSheafData) : ℕ :=
  sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_order_at N x}

def ideal_order_on_set (N : X.IdealSheafData) (S : Set ↥X) : ℕ :=
  sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_order_at N x}

end h_arg_12125

section h_arg_8103

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def extend_ideal_tower_1 (s : IdealSheafTowerWithProjections p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (t : IdealBoundarySequence (s.proj s.length ≫ p) J μ (s.boundary s.length)) :
    Option (IdealSheafTowerWithProjections (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :=
  if h : (SchemeTowerOver.to_scheme_tower t.toBlowupSequence_1).SchemeTowerIdealConditions (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length) then
    some ((SchemeTowerOver.to_scheme_tower t.toBlowupSequence_1).ideal_sheaf_tower_of_centers (s.proj s.length ≫ p)
      (s.ideal s.length) m (s.boundary s.length) h)
  else
    none

def append_boundary_sequence_1 (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (t : IdealBoundarySequence (s.proj s.length ≫ p) J μ (s.boundary s.length)) :
    IdealSheafTowerWithProjections p I m E :=
  match extend_ideal_tower_1 s J μ t with
  | some d => s.append_reindexed_tower_maps d hinv
  | none => s

end h_arg_8103

section h_arg_733

def tower_end_with_ideal (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) : SchemeOverField.{u} where
  base := T.base
  instField := T.instField
  scheme := s.obj s.length
  structure_morphism_to_spec := s.proj s.length ≫ T.structure_morphism_to_spec
  ideal := J
  mult := μ
  boundary := s.boundary s.length

def extend_tower_with_ideals (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → S.UltrafilterSpecialization)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary :=
  if h : (tower_end_with_ideal T s J μ).dim ≤ T.dim then
    append_boundary_sequence_1 hinv s J μ (rc (tower_end_with_ideal T s J μ) h)
  else s

def ideal_sheaf_tower_1 (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → S.UltrafilterSpecialization) :
    ℕ → IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary
  | 0 => ideal_sheaf_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary
  | n + 1 =>
    if T.mult ≤
          ideal_sheaf_order (boundary_adjusted_ideal ((ideal_sheaf_tower_1 hinv T rc n).boundary
            (ideal_sheaf_tower_1 hinv T rc n).length)
            ((ideal_sheaf_tower_1 hinv T rc n).ideal (ideal_sheaf_tower_1 hinv T rc n).length)) ∧
        (order_at_least_locus
            (boundary_adjusted_ideal ((ideal_sheaf_tower_1 hinv T rc n).boundary
              (ideal_sheaf_tower_1 hinv T rc n).length)
              ((ideal_sheaf_tower_1 hinv T rc n).ideal (ideal_sheaf_tower_1 hinv T rc n).length))
            (ideal_sheaf_order (boundary_adjusted_ideal ((ideal_sheaf_tower_1 hinv T rc n).boundary
              (ideal_sheaf_tower_1 hinv T rc n).length)
              ((ideal_sheaf_tower_1 hinv T rc n).ideal
                (ideal_sheaf_tower_1 hinv T rc n).length)))).Nonempty then
      extend_tower_with_ideals hinv T rc (ideal_sheaf_tower_1 hinv T rc n)
        (boundary_adjusted_ideal ((ideal_sheaf_tower_1 hinv T rc n).boundary
          (ideal_sheaf_tower_1 hinv T rc n).length)
          ((ideal_sheaf_tower_1 hinv T rc n).ideal (ideal_sheaf_tower_1 hinv T rc n).length))
        (ideal_sheaf_order (boundary_adjusted_ideal ((ideal_sheaf_tower_1 hinv T rc n).boundary
          (ideal_sheaf_tower_1 hinv T rc n).length)
          ((ideal_sheaf_tower_1 hinv T rc n).ideal (ideal_sheaf_tower_1 hinv T rc n).length)))
    else ideal_sheaf_tower_1 hinv T rc n

def ideal_tower_of_specialization (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → S.UltrafilterSpecialization) :
    IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary :=
  ideal_sheaf_tower_1 hinv T rc (ideal_sheaf_order (boundary_adjusted_ideal T.boundary T.ideal) + 1)

def iterate_ideal_sheaf_tower_1 (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → S.UltrafilterSpecialization)
    (s₀ : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    ℕ → IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary
  | 0 => s₀
  | n + 1 =>
    if 1 ≤
        ideal_order_on_set
          (boundary_adjusted_ideal ((iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).boundary
            (iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).length)
            ((iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).ideal (iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).length))
          (order_at_least_locus ((iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).ideal
            (iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).length) T.mult) then
      extend_tower_with_ideals hinv T rc (iterate_ideal_sheaf_tower_1 hinv T rc s₀ n)
        (boundary_adjusted_ideal ((iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).boundary
            (iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).length)
            ((iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).ideal (iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).length) ^ T.mult ⊔
          (iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).ideal (iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).length ^
            ideal_order_on_set
              (boundary_adjusted_ideal ((iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).boundary
                (iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).length)
                ((iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).ideal (iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).length))
              (order_at_least_locus ((iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).ideal
                (iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).length) T.mult))
        (T.mult *
          ideal_order_on_set
            (boundary_adjusted_ideal ((iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).boundary
              (iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).length)
              ((iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).ideal (iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).length))
            (order_at_least_locus ((iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).ideal
              (iterate_ideal_sheaf_tower_1 hinv T rc s₀ n).length) T.mult))
    else iterate_ideal_sheaf_tower_1 hinv T rc s₀ n

def tower_of_specialization (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → S.UltrafilterSpecialization) :
    IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary :=
  iterate_ideal_sheaf_tower_1 hinv T rc (ideal_tower_of_specialization hinv T rc)
    (ideal_order_on_set
      (boundary_adjusted_ideal ((ideal_tower_of_specialization hinv T rc).boundary (ideal_tower_of_specialization hinv T rc).length)
        ((ideal_tower_of_specialization hinv T rc).ideal (ideal_tower_of_specialization hinv T rc).length))
      (order_at_least_locus ((ideal_tower_of_specialization hinv T rc).ideal (ideal_tower_of_specialization hinv T rc).length) T.mult) + 1)

def ultrafilter_specialization_tower (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → S.UltrafilterSpecialization) :
    IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary :=
  (tower_of_specialization hinv T rc).append_reindexed_tower_maps
    (IdealSheafTowerWithProjections.compatible_tower_of_centers
      (invariant_ideal_sheaf_locus hinv
        (tower_end_with_ideal T (tower_of_specialization hinv T rc)
          ((tower_of_specialization hinv T rc).ideal (tower_of_specialization hinv T rc).length) T.mult)))
    hinv

def specialization_of_locus_invariance (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → S.UltrafilterSpecialization) : T.UltrafilterSpecialization :=
  if order_at_least_locus T.ideal T.mult = ∅ then
    ideal_boundary_sequence_extension T.structure_morphism_to_spec T.ideal T.mult T.boundary
  else
    (ultrafilter_specialization_tower hinv T rc).boundary_tower_of_maximal

end h_arg_733

end SchemeGeometry_7

end
