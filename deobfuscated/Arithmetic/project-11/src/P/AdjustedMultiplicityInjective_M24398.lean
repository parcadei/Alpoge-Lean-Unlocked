import P.IntegralConjugateFamily_M50007
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Rat.Star
import Mathlib.RingTheory.SimpleRing.Principal

noncomputable section
namespace ExplicitBounds_1.NumberFieldIdeals_1.Choice
open MvPolynomial Finset

def adjusted_multiplicity {k r : ℕ} (f : Fin k → Fin (r + 1)) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)

theorem adjusted_multiplicity_injective (k r : ℕ) : Function.Injective (adjusted_multiplicity (k := k) (r := r)) := by
  intro f g h
  funext i
  have := congrArg (fun s : Fin k →₀ ℕ => s i) h
  simp [adjusted_multiplicity] at this
  exact Fin.ext this

def bounded_integer_polynomials_1 (k r : ℕ) (B : ℤ) : Finset (MvPolynomial (Fin k) ℤ) :=
  (Fintype.piFinset fun _ : Fin k → Fin (r + 1) => Icc (-B) B).image fun c => ∑ f,
      monomial (adjusted_multiplicity f) (c f)

theorem card_bounded_polynomials_le_3 (k r : ℕ) (B : ℤ) : #(bounded_integer_polynomials_1 k r B) ≤ #(Icc (-B) B) ^ ((r + 1) ^ k) := by
  unfold bounded_integer_polynomials_1
  refine card_image_le.trans ?_
  simp

theorem mem_bounded_polynomials_1 {k r : ℕ} {B : ℤ} {P : MvPolynomial (Fin k) ℤ} (hP : P.totalDegree ≤ r)
    (hc : ∀ a, |P.coeff a| ≤ B) : P ∈ bounded_integer_polynomials_1 k r B := by
  classical
  unfold bounded_integer_polynomials_1
  refine mem_image.2 ⟨fun f => P.coeff (adjusted_multiplicity f), Fintype.mem_piFinset.2 fun f =>
      mem_Icc.2 (abs_le.1 (hc _)), ?_⟩
  have hsub : P.support ⊆ univ.image (adjusted_multiplicity (k := k) (r := r)) := by
    intro s hs
    have hle : ∀ i, s i < r + 1 := fun i =>
      Nat.lt_succ_of_le (((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree P i)).trans hP)
    refine mem_image.2 ⟨fun i => ⟨s i, hle i⟩, mem_univ _, ?_⟩
    ext i
    simp [adjusted_multiplicity]
  show ∑ f, monomial (adjusted_multiplicity f) (P.coeff (adjusted_multiplicity f)) = P
  calc ∑ f, monomial (adjusted_multiplicity f) (P.coeff (adjusted_multiplicity f))
      = ∑ s ∈ univ.image (adjusted_multiplicity (k := k) (r := r)), monomial s (P.coeff s) :=
        (sum_image (f := fun s => monomial s (P.coeff s)) fun f _ g _ h =>
            adjusted_multiplicity_injective k r h).symm
    _ = ∑ s ∈ P.support, monomial s (P.coeff s) :=
        (sum_subset hsub fun s _ hs => by rw [notMem_support_iff.1 hs, monomial_zero]).symm
    _ = P := P.as_sum.symm

end ExplicitBounds_1.NumberFieldIdeals_1.Choice
