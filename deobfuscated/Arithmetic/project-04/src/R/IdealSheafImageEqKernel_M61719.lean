import Mathlib
import R.IdealSheafPullbackEqComap_M66304
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def ideal_sheaf_image_1 {S X : Scheme.{u}} (σ : S ⟶ X) (I : S.IdealSheafData) : X.IdealSheafData :=
  (I.subschemeι ≫ σ).ker

theorem ideal_map_eq_image {S X : Scheme.{u}} (f : S ⟶ X) (I : S.IdealSheafData) :
    I.map f = ideal_sheaf_image_1 f I := rfl

theorem ideal_image_comp_1 {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) (I : W.IdealSheafData) :
    ideal_sheaf_image_1 (g ≫ w) I = ideal_sheaf_image_1 w (ideal_sheaf_image_1 g I) := by
  simp only [← ideal_map_eq_image, Scheme.IdealSheafData.map_comp]

theorem ideal_sheaf_image_eq_kernel {S X : Scheme.{u}} (σ : S ⟶ X) (I : S.IdealSheafData) :
    ideal_sheaf_image_1 σ I = (I.subschemeι ≫ σ).ker := rfl

def BlowupSequence_1.isomorphic_blowup_sequences {X : Scheme.{u}} (B B' : BlowupSequence_1 X) : Prop :=
  B.length = B'.length ∧
    ∃ e : ∀ i : ℕ, i ≤ B.length → (B.extend_by_product i ≅ B'.extend_by_product i),
      ((e 0 (Nat.zero_le _)).hom ≫ B'.isoZero.hom = B.isoZero.hom) ∧
      (∀ i : ℕ, ∀ hi : i < B.length,
        (e (i + 1) hi).hom ≫ B'.transition_map i = B.transition_map i ≫ (e i hi.le).hom) ∧
      (∀ i : ℕ, ∀ hi : i < B.length,
        (B'.center i).comap (e i hi.le).hom = B.center i)

theorem BlowupSequence_1.blowup_sequence_compatible_refl {X : Scheme.{u}} (B : BlowupSequence_1 X) : B.isomorphic_blowup_sequences B := by
  refine ⟨rfl, fun i _ => Iso.refl _, ?_, ?_, ?_⟩ <;> simp

def blowup_sequence_over_closed_immersion {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (B : BlowupSequence_1 X) (series_evaluation_algebra : BlowupSequence_1 S) : Prop :=
  series_evaluation_algebra.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ series_evaluation_algebra.length → (series_evaluation_algebra.extend_by_product i ⟶ B.extend_by_product i),
      (∀ i : ℕ, ∀ hi : i ≤ series_evaluation_algebra.length, IsClosedImmersion (σ i hi)) ∧
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = series_evaluation_algebra.isoZero.hom ≫ j) ∧
      (∀ i : ℕ, ∀ hi : i < series_evaluation_algebra.length,
        σ (i + 1) hi ≫ B.transition_map i = series_evaluation_algebra.transition_map i ≫ σ i hi.le) ∧
      (∀ i : ℕ, ∀ hi : i < series_evaluation_algebra.length,
        series_evaluation_algebra.center i = (B.center i).comap (σ i hi.le)) ∧
      (∀ i : ℕ, ∀ hi : i < series_evaluation_algebra.length,
        (σ (i + 1) hi).ker =
          transform_ideal_sheaf (B.transition_map i) (B.center i) (σ i hi.le).ker)

def blowup_sequences_compatible {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (series_evaluation_algebra : BlowupSequence_1 S) (B : BlowupSequence_1 X) : Prop :=
  series_evaluation_algebra.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ series_evaluation_algebra.length → (series_evaluation_algebra.extend_by_product i ⟶ B.extend_by_product i),
      (∀ i : ℕ, ∀ hi : i ≤ series_evaluation_algebra.length, IsClosedImmersion (σ i hi)) ∧
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = series_evaluation_algebra.isoZero.hom ≫ j) ∧
      (∀ i : ℕ, ∀ hi : i < series_evaluation_algebra.length,
        σ (i + 1) hi ≫ B.transition_map i = series_evaluation_algebra.transition_map i ≫ σ i hi.le) ∧
      (∀ i : ℕ, ∀ hi : i < series_evaluation_algebra.length,
        B.center i = ideal_sheaf_image_1 (σ i hi.le) (series_evaluation_algebra.center i)) ∧
      (∀ i : ℕ, ∀ hi : i < series_evaluation_algebra.length,
        (σ (i + 1) hi).ker =
          transform_ideal_sheaf (B.transition_map i) (B.center i) (σ i hi.le).ker)

theorem blowup_sequences_compatible.compatible_center_support {S X : Scheme.{u}} {j : S ⟶ X} [IsClosedImmersion j]
    {series_evaluation_algebra : BlowupSequence_1 S} {B : BlowupSequence_1 X} (h : blowup_sequences_compatible j series_evaluation_algebra B) :
    series_evaluation_algebra.length = B.length := h.1

def scheme_data_compatible {X' X : Scheme.{u}} (φ : X' ⟶ X)
    (B' : BlowupSequence_1 X') (B : BlowupSequence_1 X) : Prop :=
  B'.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ B'.length → (B'.extend_by_product i ⟶ B.extend_by_product i),
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = B'.isoZero.hom ≫ φ) ∧
      (∀ i : ℕ, ∀ hi : i < B'.length,
        IsPullback (σ (i + 1) hi) (B'.transition_map i) (B.transition_map i) (σ i hi.le)) ∧
      (∀ i : ℕ, ∀ hi : i < B'.length,
        B'.center i = (B.center i).comap (σ i hi.le))

private def initial_stage_map {X' X : Scheme.{u}} (g : X' ⟶ X) (t : BlowupSequence_1 X') (s : BlowupSequence_1 X)
    (i : ℕ) (mul_vec_mem_kernel : i = 0) : t.extend_by_product i ⟶ s.extend_by_product i :=
  eqToHom (congrArg t.extend_by_product mul_vec_mem_kernel) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
    eqToHom (congrArg s.extend_by_product mul_vec_mem_kernel).symm

theorem scheme_data_compatible.compatible_of_length_zero_3 {X' X : Scheme.{u}} (g : X' ⟶ X) (t : BlowupSequence_1 X')
    (s : BlowupSequence_1 X) (ht : t.length = 0) (hs : s.length = 0) :
    scheme_data_compatible g t s := by
  refine ⟨ht.trans hs.symm,
    fun i hi => initial_stage_map g t s i (Nat.eq_zero_of_le_zero (le_of_le_of_eq hi ht)),
    ?_, ?_, ?_⟩
  · simp [initial_stage_map]
  · intro i hi
    exact absurd (lt_of_lt_of_eq hi ht) (Nat.not_lt_zero i)
  · intro i hi
    exact absurd (lt_of_lt_of_eq hi ht) (Nat.not_lt_zero i)

theorem scheme_data_compatible.compatible_center_support {X' X : Scheme.{u}} {φ : X' ⟶ X}
    {B' : BlowupSequence_1 X'} {B : BlowupSequence_1 X} (h : scheme_data_compatible φ B' B) :
    B'.length = B.length := h.1

end SchemeGeometry_7
