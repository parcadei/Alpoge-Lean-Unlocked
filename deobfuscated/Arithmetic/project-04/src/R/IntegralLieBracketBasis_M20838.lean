import Mathlib
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsIndependentLinearProjections_M37445
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace BlowupSequence

def boundary_ideal_condition_1 {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData) : Prop :=
  ∀ x : ↥X, ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure MonomialIdealCondition (T : SchemeOverField.{u}) : Prop where
  valid : T.theta_value_entry_nonvanishing
  monomial : boundary_ideal_condition_1 T.boundary T.ideal

def finset_indices {n : ℕ} (J : Finset (Fin n)) : List ℕ :=
  (J.sort (· ≤ ·)).map Fin.val

theorem finset_indices_eq_sorted {n : ℕ} (J : Finset (Fin n)) :
    finset_indices J = (J.sort (· ≤ ·)).map Fin.val := rfl

theorem mem_finset_indices_iff {n : ℕ} (J : Finset (Fin n)) (a : ℕ) :
    a ∈ finset_indices J ↔ ∃ j ∈ J, (j : ℕ) = a := by
  simp [finset_indices, List.mem_map, Finset.mem_sort]

structure LocalGeneratingSystemBounds (n : ℕ) : Type where
  positions : Finset (Fin n)
  rank : ℕ
  value : ℕ∞

def LocalGeneratingSystemBounds.finset_indices {n : ℕ} (K : LocalGeneratingSystemBounds n) : List ℕ :=
  _root_.SchemeGeometry_7.BlowupSequence.finset_indices K.positions

def LocalGeneratingSystemBounds.IntegralLieBracketBasis {n n' : ℕ} (K : LocalGeneratingSystemBounds n) (K' : LocalGeneratingSystemBounds n') : Prop :=
  K.rank < K'.rank ∨
    (K.rank = K'.rank ∧
      (K'.value < K.value ∨
        (K.value = K'.value ∧
          List.Lex (· < ·) K.finset_indices K'.finset_indices)))

def LocalGeneratingSystemBounds.Le {n n' : ℕ} (K : LocalGeneratingSystemBounds n) (K' : LocalGeneratingSystemBounds n') : Prop :=
  K.IntegralLieBracketBasis K' ∨
    (K.rank = K'.rank ∧ K.value = K'.value ∧ K.finset_indices = K'.finset_indices)

def LocalGeneratingSystemBounds.exists_countable_compatible_extension {n : ℕ} (K : LocalGeneratingSystemBounds n) : LocalGeneratingSystemBounds (n + 1) where
  positions := K.positions.image Fin.castSucc
  rank := K.rank
  value := K.value

def addition_formula_derivatives {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    LocalGeneratingSystemBounds L.length where
  positions := selected_ideal_indices I m L
  rank := boundary_order_index I m L
  value := marked_ideal_order I m L

@[simp] theorem order_data_positions {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (addition_formula_derivatives I m L).positions = selected_ideal_indices I m L := rfl

@[simp] theorem order_data_rank {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (addition_formula_derivatives I m L).rank = boundary_order_index I m L := rfl

@[simp] theorem order_data_value {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (addition_formula_derivatives I m L).value = marked_ideal_order I m L := rfl

@[simp] theorem order_data_indices {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    (addition_formula_derivatives I m L).finset_indices = finset_indices (selected_ideal_indices I m L) := rfl

def scheme_image_condition : Prop :=
  ∀ (T : SchemeOverField.{u}), MonomialIdealCondition T →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
      MonomialIdealCondition (T.pullback_scheme_data Y q h) →
      ((boundary_order_index (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0 ∨
          (addition_formula_derivatives T.ideal T.mult T.boundary).Le
            (addition_formula_derivatives (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h))) ∧
        (((addition_formula_derivatives T.ideal T.mult T.boundary).rank =
              (addition_formula_derivatives (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).rank ∧
            (addition_formula_derivatives T.ideal T.mult T.boundary).value =
              (addition_formula_derivatives (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).value ∧
            (addition_formula_derivatives T.ideal T.mult T.boundary).finset_indices =
              (addition_formula_derivatives (T.ideal.comap h) T.mult
                (T.boundary.map fun D => D.comap h)).finset_indices) →
          combine_ideal_sheaves_1 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) =
            (combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap h) ∧
        ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap h = ⊤ →
          (addition_formula_derivatives T.ideal T.mult T.boundary).IntegralLieBracketBasis
              (addition_formula_derivatives (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)) ∨
            boundary_order_index (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0))

def smooth_chart_condition : Prop :=
  ∀ (n n' : ℕ) (f : Fin n → Fin n'), StrictMono f →
    ∀ J J' : Finset (Fin n), J.card = J'.card →
      (List.Lex (· < ·) (finset_indices J) (finset_indices J') ↔
        List.Lex (· < ·) (finset_indices (J.image f)) (finset_indices (J'.image f)))

end BlowupSequence

end SchemeGeometry_7

end
