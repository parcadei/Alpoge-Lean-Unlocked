import Mathlib
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

abbrev restrict_ideal_sheaf {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens) :
    U.toScheme.IdealSheafData :=
  I.comap U.ι

theorem restrict_ideal_sheaf_eq_comap_1 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens) :
    restrict_ideal_sheaf I U = I.comap U.ι := rfl

theorem restrict_eq_top_iff_disjoint_support {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.Opens) :
    restrict_ideal_sheaf I U = ⊤ ↔ ∀ x : X, x ∈ U → x ∉ I.support := by
  have hbot : ((⊥ : TopologicalSpace.Closeds U.toScheme) : Set U.toScheme) = ∅ := rfl
  have h_loc_5791 : ∀ A : TopologicalSpace.Closeds U.toScheme,
      (A = ⊥ ↔ ∀ y : U.toScheme, y ∉ A) := by
    intro A
    constructor
    · rintro rfl y hy
      have hy' : y ∈ ((⊥ : TopologicalSpace.Closeds U.toScheme) : Set U.toScheme) := hy
      rw [hbot] at hy'
      exact hy'
    · intro szp_100
      have hA : (A : Set U.toScheme) = ∅ :=
        Set.Subset.antisymm (fun y hy => absurd hy (szp_100 y)) (Set.empty_subset _)
      exact SetLike.coe_injective (hA.trans hbot.symm)
  have key : ∀ (x : X) (hx : x ∈ U),
      ((⟨x, hx⟩ : U.toScheme) ∈ (I.comap U.ι).support ↔ x ∈ I.support) := by
    intro x hx
    simp only [Scheme.IdealSheafData.support_comap]
    rfl
  rw [restrict_ideal_sheaf_eq_comap_1]
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, h_loc_5791]
  constructor
  · intro h x hx hmem
    exact h ⟨x, hx⟩ ((key x hx).mpr hmem)
  · rintro h ⟨x, hx⟩ hy
    exact h x hx ((key x hx).mp hy)

theorem restrict_ideal_eq_comap_of_le {X : Scheme.{u}} (I : X.IdealSheafData)
    {U V : X.Opens} (h : V ≤ U) :
    restrict_ideal_sheaf I V = (restrict_ideal_sheaf I U).comap (X.homOfLE h) := by
  have hcomp : X.homOfLE h ≫ U.ι = V.ι := by simp
  show I.comap V.ι = (I.comap U.ι).comap (X.homOfLE h)
  rw [← Scheme.IdealSheafData.comap_comp, hcomp]

theorem restrict_eq_of_le_1 {X : Scheme.{u}} {I J : X.IdealSheafData} {U V : X.Opens}
    (h : V ≤ U) (hU : restrict_ideal_sheaf I U = restrict_ideal_sheaf J U) :
    restrict_ideal_sheaf I V = restrict_ideal_sheaf J V := by
  rw [restrict_ideal_eq_comap_of_le I h,
    restrict_ideal_eq_comap_of_le J h, hU]

theorem restrict_comap_1 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    restrict_ideal_sheaf (I.comap f) V = (restrict_ideal_sheaf I U).comap (f.resLE U V h) := by
  have hcomp : f.resLE U V h ≫ U.ι = V.ι ≫ f := by simp
  show (I.comap f).comap V.ι = (I.comap U.ι).comap (f.resLE U V h)
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcomp]

abbrev ideal_support {X : Scheme.{u}} (I : X.IdealSheafData) : TopologicalSpace.Closeds X :=
  I.support

theorem ideal_locus_eq_support {X : Scheme.{u}} (I : X.IdealSheafData) :
    ideal_support I = I.support := rfl

def ideal_sheaf_relation {X : Scheme.{u}} (I J : X.IdealSheafData) : Prop := I ≤ J

theorem ideal_inclusion_iff_le {X : Scheme.{u}} (I J : X.IdealSheafData) :
    ideal_sheaf_relation I J ↔ I ≤ J := Iff.rfl

theorem ideal_relation_refl {X : Scheme.{u}} (I : X.IdealSheafData) : ideal_sheaf_relation I I :=
  le_refl I

theorem ideal_relation_top {X : Scheme.{u}} (I : X.IdealSheafData) : ideal_sheaf_relation I ⊤ :=
  le_top

def is_admissible_center {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ T ∈ irreducibleComponents (↥X), ¬ T ⊆ (I.support : Set ↥X)

theorem admissible_center_iff {X : Scheme.{u}} (I : X.IdealSheafData) :
    is_admissible_center I ↔ ∀ T ∈ irreducibleComponents (↥X), ¬ T ⊆ (I.support : Set ↥X) :=
  Iff.rfl

def ideal_sheaf_over_field_condition {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) : Prop :=
  ideal_sheaf_condition_3 D ∧ AlgebraicGeometry.Smooth (D.subschemeι ≫ p)

theorem smooth_condition_iff {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) :
    ideal_sheaf_over_field_condition p D ↔
      ideal_sheaf_condition_3 D ∧ AlgebraicGeometry.Smooth (D.subschemeι ≫ p) :=
  Iff.rfl

abbrev coordinate_space (k : Type u) [Field k] (m : ℕ) : Scheme.{u} :=
  AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k))

abbrev structure_morphism (k : Type u) [Field k] (m : ℕ) :
    coordinate_space k m ⟶ Spec (CommRingCat.of k) :=
  (coordinate_space k m ↘ Spec (CommRingCat.of k))

structure EtaleCoordinateChart {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (m : ℕ) : Type u where
  map : U.toScheme ⟶ coordinate_space k m
  scheme_relation : map ≫ structure_morphism k m = U.ι ≫ p
  scheme_compatibility_2 : AlgebraicGeometry.Etale map

def coordinate_ideal_sheaf (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (coordinate_space k m).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.span
      ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
        (S : Set (Fin m))))

theorem affine_coordinate_span (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    coordinate_ideal_sheaf k m S =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span
          ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
            (S : Set (Fin m)))) := rfl

def EtaleCoordinateChart.coordinate_stratum_ideal_1 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (S : Finset (Fin m)) : U.toScheme.IdealSheafData :=
  (coordinate_ideal_sheaf k m S).comap c.map

theorem EtaleCoordinateChart.coordinate_ideal_eq_comap {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (S : Finset (Fin m)) :
    c.coordinate_stratum_ideal_1 S = (coordinate_ideal_sheaf k m S).comap c.map := rfl

def local_ideal_sheaf_condition {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (x : X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : EtaleCoordinateChart p U m) (a : ℕ → Option (Fin m)),
    (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
    (∀ i, ∀ h : i < E.length, a i = none → restrict_ideal_sheaf (E[i]'h) U = ⊤) ∧
    (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
      restrict_ideal_sheaf (E[i]'h) U = c.coordinate_stratum_ideal_1 {t})

def ideal_sheaves_over_field {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) : Prop :=
  (∀ D ∈ E, ideal_sheaf_over_field_condition p D) ∧ ∀ x : X, local_ideal_sheaf_condition p E x

theorem boundary_condition_iff {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) :
    ideal_sheaves_over_field p E ↔
      (∀ D ∈ E, ideal_sheaf_over_field_condition p D) ∧ ∀ x : X, local_ideal_sheaf_condition p E x :=
  Iff.rfl

def boundary_resolution_condition {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) : Prop :=
  ∀ x ∈ Z.support,
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : EtaleCoordinateChart p U m) (a : ℕ → Option (Fin m))
      (S : Finset (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → restrict_ideal_sheaf (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        restrict_ideal_sheaf (E[i]'h) U = c.coordinate_stratum_ideal_1 {t}) ∧
      restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S

theorem boundary_resolution_iff_pointwise {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    boundary_resolution_condition p Z E ↔
      ∀ x ∈ Z.support,
        ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : EtaleCoordinateChart p U m) (a : ℕ → Option (Fin m))
          (S : Finset (Fin m)),
          (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
          (∀ i, ∀ h : i < E.length, a i = none → restrict_ideal_sheaf (E[i]'h) U = ⊤) ∧
          (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
            restrict_ideal_sheaf (E[i]'h) U = c.coordinate_stratum_ideal_1 {t}) ∧
          restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S :=
  Iff.rfl

theorem boundary_resolution_condition.exists_siegel_combination_matrix {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {E : List X.IdealSheafData} (h : boundary_resolution_condition p Z E) {x : X} (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : EtaleCoordinateChart p U m) (a : ℕ → Option (Fin m))
      (S : Finset (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → restrict_ideal_sheaf (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        restrict_ideal_sheaf (E[i]'h) U = c.coordinate_stratum_ideal_1 {t}) ∧
      restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S :=
  h x hx

theorem resolution_condition_iff_pointwise {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    boundary_resolution_condition p Z E ↔
      ∀ x ∈ Z.support,
        ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : EtaleCoordinateChart p U m) (S : Finset (Fin m)),
          restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S ∧
          ∃ a : ℕ → Option (Fin m),
            (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
            (∀ i, ∀ h : i < E.length, a i = none → restrict_ideal_sheaf (E[i]'h) U = ⊤) ∧
            (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
              restrict_ideal_sheaf (E[i]'h) U = c.coordinate_stratum_ideal_1 {t}) := by
  constructor
  · intro h x hx
    obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := h x hx
    exact ⟨U, hU, m, c, S, h4, a, h1, h2, h3⟩
  · intro h x hx
    obtain ⟨U, hU, m, c, S, h4, a, h1, h2, h3⟩ := h x hx
    exact ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩

theorem exists_etale_chart_on_support {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {E : List X.IdealSheafData}
    (h : ∀ x ∈ Z.support,
      ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : EtaleCoordinateChart p U m) (a : ℕ → Option (Fin m))
        (S : Finset (Fin m)),
        (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
        (∀ i, ∀ h : i < E.length, a i = none → restrict_ideal_sheaf (E[i]'h) U = ⊤) ∧
        (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
          restrict_ideal_sheaf (E[i]'h) U = c.coordinate_stratum_ideal_1 {t}) ∧
        restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) :
    boundary_resolution_condition p Z E :=
  h

theorem boundary_chart_criterion {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {E : List X.IdealSheafData} {x : X}
    (h : ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : EtaleCoordinateChart p U m) (a : ℕ → Option (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → restrict_ideal_sheaf (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        restrict_ideal_sheaf (E[i]'h) U = c.coordinate_stratum_ideal_1 {t})) :
    local_ideal_sheaf_condition p E x :=
  h

theorem local_ideal_sheaf_condition.exists_siegel_combination_matrix {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {E : List X.IdealSheafData} {x : X}
    (h : local_ideal_sheaf_condition p E x) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : EtaleCoordinateChart p U m) (a : ℕ → Option (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → restrict_ideal_sheaf (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        restrict_ideal_sheaf (E[i]'h) U = c.coordinate_stratum_ideal_1 {t}) :=
  h

theorem boundary_resolution_condition.exists_boundary_cons_chart {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {H : X.IdealSheafData} {E : List X.IdealSheafData}
    (h : boundary_resolution_condition p Z (H :: E)) {x : X} (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : EtaleCoordinateChart p U m) (S : Finset (Fin m))
      (aH : Option (Fin m)) (a : ℕ → Option (Fin m)),
      restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S ∧
      (aH = none → restrict_ideal_sheaf H U = ⊤) ∧
      (∀ t : Fin m, aH = some t → restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {t}) ∧
      (∀ i, ∀ h : i < E.length, a i = none → restrict_ideal_sheaf (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        restrict_ideal_sheaf (E[i]'h) U = c.coordinate_stratum_ideal_1 {t}) ∧
      (∀ i < E.length, ∀ t : Fin m, a i = some t → aH ≠ some t) ∧
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) := by
  obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := h x hx
  have house_zero_2 : 0 < (H :: E).length := by simp
  refine ⟨U, hU, m, c, S, a 0, fun i => a (i + 1), h4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hres := h2 0 house_zero_2 h0
    simpa using hres
  · intro t ht
    have hres := h3 0 house_zero_2 t ht
    simpa using hres
  · intro i hi hni
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hres := h2 (i + 1) hi' hni
    simpa using hres
  · intro i hi t ht
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hres := h3 (i + 1) hi' t ht
    simpa using hres
  · intro i hi t ht hc
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have := h1 (i + 1) hi' 0 house_zero_2 t ht hc
    omega
  · intro i hi j hj t hti integral_polynomial_relation_holds
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hj' : j + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have := h1 (i + 1) hi' (j + 1) hj' t hti integral_polynomial_relation_holds
    omega

theorem local_ideal_sheaf_condition.exists_polynomial_specialization {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : X.IdealSheafData} {L : List X.IdealSheafData}
    {x : X} (h : local_ideal_sheaf_condition p (D :: L) x) : local_ideal_sheaf_condition p [D] x := by
  obtain ⟨U, hU, m, c, a, h1, h2, h3⟩ := h
  have house_zero_2 : 0 < (D :: L).length := by simp
  refine ⟨U, hU, m, c, a, ?_, ?_, ?_⟩
  · intro i hi j hj t hti integral_polynomial_relation_holds
    simp only [List.length_singleton] at hi hj
    omega
  · intro i hi hni
    simp only [List.length_singleton] at hi
    have mul_vec_mem_kernel : i = 0 := by omega
    subst mul_vec_mem_kernel
    have := h2 0 house_zero_2 hni
    simpa using this
  · intro i hi t ht
    simp only [List.length_singleton] at hi
    have mul_vec_mem_kernel : i = 0 := by omega
    subst mul_vec_mem_kernel
    have := h3 0 house_zero_2 t ht
    simpa using this

theorem ideal_sheaves_over_field.exists_polynomial_specialization {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : X.IdealSheafData} {L : List X.IdealSheafData}
    (h : ideal_sheaves_over_field p (D :: L)) : ideal_sheaves_over_field p [D] := by
  refine ⟨?_, fun x => (h.2 x).exists_polynomial_specialization⟩
  intro D' hD'
  simp only [List.mem_singleton] at hD'
  subst hD'
  exact h.1 D' (by simp)

end SchemeGeometry_7
