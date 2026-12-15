module
public import P.FiniteFamilyCondition_M17961
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

noncomputable section

universe u

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open MvPolynomial GradedFreeComplex

variable {ι : Type*} {B : Type*} [CommRing B] [Fintype ι]

def GradedFreeComplex.chart_polynomial_submodule (C : GradedFreeComplex ι B) (j : ℕ) (J : Finset ι) (d : ℤ) :
    Submodule B (Fin (C.rank j) → polynomial_algebra_2 ι B) where
  carrier := {v | ∀ l, supported_on_variables J (v l) ∧ is_homogeneous_degree (d - C.twist j l) (v l)}
  zero_mem' l := ⟨fun a ha => by simp at ha, fun a ha => by simp at ha⟩
  add_mem' {v w} wed_100 hw l := by
    constructor
    · intro a ha i hi
      have ha' := Finsupp.support_add ha
      rcases Finset.mem_union.1 ha' with h | h
      · exact (wed_100 l).1 a h i hi
      · exact (hw l).1 a h i hi
    · intro a ha
      have ha' := Finsupp.support_add ha
      rcases Finset.mem_union.1 ha' with h | h
      · exact (wed_100 l).2 a h
      · exact (hw l).2 a h
  smul_mem' r v wed_100 l := by
    constructor
    · intro a ha i hi
      exact (wed_100 l).1 a (Finsupp.support_smul ha) i hi
    · intro a ha
      exact (wed_100 l).2 a (Finsupp.support_smul ha)

abbrev GradedFreeComplex.graded_component (C : GradedFreeComplex ι B) (J : Finset ι) (d : ℤ) :
    Type _ :=
  C.chart_polynomial_submodule 0 J d ⧸ (Submodule.map
    ((Matrix.mulVecLin ((C.diff 0).map (polynomial_ring_hom ι B))).restrictScalars B)
    (C.chart_polynomial_submodule 1 J d)).comap (C.chart_polynomial_submodule 0 J d).subtype

def flat_of_bounded_exact_coresolution : Prop :=
  ∀ (B : Type u) [CommRing B] (X : ℕ → Type u) [∀ p, AddCommGroup (X p)] [∀ p, Module B (X p)]
    (f : ∀ p, X p →ₗ[B] X (p + 1)) (r : ℕ), Function.Injective (f 0) →
    (∀ p, LinearMap.range (f p) = LinearMap.ker (f (p + 1))) →
    (∀ p, r < p → Subsingleton (X p)) → (∀ p, 1 ≤ p → Module.Flat B (X p)) →
    Module.Flat B (X 0)

def graded_component_flat_of_localizations : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B)
    (𝔞 : Ideal (MvPolynomial ι B)), (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∀ (J : Finset ι), J.Nonempty → ∀ d, Module.Flat B (C.graded_component J d)

def flat_of_graded_component_flat : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B) (m : ℤ), (∀ n ≤ Fintype.card ι, C.integer_degree_condition 0 n m) →
    (∀ (J : Finset ι), J.Nonempty → Module.Flat B (C.graded_component J m)) →
    Module.Flat B (C.eventually_filtration_succ_eq m)

def polynomial_localization_condition : Prop := flat_of_bounded_exact_coresolution.{u} → flat_of_graded_component_flat.{u}

def polynomial_atlas_condition_12 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B) (𝔞 : Ideal (MvPolynomial ι B)) (d₀ : ℤ),
    (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    (∀ j, j + 2 ≤ Fintype.card ι → C.signed_degree_admissible j d₀) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∃ n₁ : ℤ, ∀ d, n₁ ≤ d → Module.Flat B (C.eventually_filtration_succ_eq d)

end w_arith.AbelianHeights_1.curve_open_pair_data
