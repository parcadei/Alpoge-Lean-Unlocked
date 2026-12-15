import P.BinaryFormShearLaws_M99866

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial

namespace polynomial_estimate_transfer_1

theorem polynomial_estimate_mul {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    finite_polynomial_system_estimate j (a * b) = finite_polynomial_system_estimate j a * finite_polynomial_system_estimate j b := by
  unfold finite_polynomial_system_estimate
  exact map_mul _ a b

theorem substitution_preserves_dvd {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    finite_polynomial_system_estimate j a ∣ finite_polynomial_system_estimate j b := by
  unfold finite_polynomial_system_estimate
  exact map_dvd _ h

theorem substitution_preserves_units {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (finite_polynomial_system_estimate j a) := by
  unfold finite_polynomial_system_estimate
  exact h.map _

end polynomial_estimate_transfer_1

open polynomial_estimate_transfer_1 in
theorem polynomial_estimate_transfer : polynomial_estimate_transfer_1 := by
  intro hA K _ j G hG x hx
  have hinv : finite_polynomial_system_estimate j (finite_polynomial_system_estimate (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have hlo_120 : finite_polynomial_system_estimate (-j) (finite_polynomial_system_estimate j G) = G := (hA K j G).2.2.2.2
  have hd : finite_polynomial_system_estimate (-j) x * finite_polynomial_system_estimate (-j) x ∣ G := by
    rw [← polynomial_estimate_mul, ← hlo_120]
    exact substitution_preserves_dvd (-j) hx
  rw [← hinv]
  exact substitution_preserves_units j (hG _ hd)

end w_arith.ridout_form_condition
