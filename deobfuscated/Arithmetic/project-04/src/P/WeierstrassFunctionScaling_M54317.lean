module
public import P.WeierstrassCoordinateLaws_M81398
import P.WeierstrassHomothety_M89171

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private lemma div_eq_of_weight_twelve_scaling {c a b a' b' : ℂ} (hc : c ≠ 0) (ha : a' = c ^ 12 * a)
    (hb : b' = c ^ 12 * b) : a' / b' = a / b := by
  rw [ha, hb, mul_div_mul_left _ _ (pow_ne_zero _ hc)]

theorem weierstrass_function_scaling (k : Fin 3) {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) (z : ℂ) :
    period_function k L' z = period_function k L (c * z) := by
  obtain ⟨hP, hg₂, hg₃⟩ := weierstrass_homothety L L' c hc h
  fin_cases k <;> simp only [period_function] <;> rw [hg₂, hg₃, hP] <;>
    exact div_eq_of_weight_twelve_scaling hc (by ring) (by ring)

end Corollaries_1.SubspaceDegree
