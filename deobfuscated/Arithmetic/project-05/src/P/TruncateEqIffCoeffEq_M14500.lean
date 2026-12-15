module
public import P.WittCoordinateLift_M36453

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomialTheory
open MvPolynomial

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def relation_term_of_lt (l : ι) (i : ℕ) (h : i < dep l) : RelationTerm dep := ⟨(l, i), h⟩

theorem relation_term_ext {u v : RelationTerm dep} (h₁ : u.1.1 = v.1.1) (h₂ : u.1.2 = v.1.2) : u = v :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem coeff_universal_polynomial_of_lt {l : ι} {i : ℕ} (h : i < dep l) : (exists_universal_support_polynomial p dep K l).coeff i = X (relation_term_of_lt l i h) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, h, dite_true]
  rfl

theorem support_polynomial_top_coeff (v : RelationTerm dep) : (exists_universal_support_polynomial p dep K v.1.1).coeff v.1.2 = X v :=
  coeff_universal_polynomial_of_lt v.2

variable [Fact p.Prime]

theorem witt_sum_coeff (v : RelationTerm dep) :
    eventually_distance_bound_of_rationality p dep K (X v) =
      (WittVector.map (C : Pol_101 K dep →+* Pol_101 (Pol_101 K dep) dep) (exists_universal_support_polynomial p dep K v.1.1) +
        exists_universal_support_polynomial p dep (Pol_101 K dep) v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem truncate_eq_iff_coeff_eq {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2

end Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomialTheory
