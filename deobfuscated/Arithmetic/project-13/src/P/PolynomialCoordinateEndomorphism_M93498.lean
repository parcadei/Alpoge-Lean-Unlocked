import P.PrimitiveElementConstant_M44652

section

open scoped BigOperators
noncomputable section
namespace w_arith
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField

def polynomial_coordinate_endomorphism (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    Pol_101 K (fun _ : ι × Fin d => n) →ₐ[K] Pol_101 K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* Pol_101 K (fun _ : ι × Fin d => n)) (c q.2 a) * exists_universal_support_polynomial p
        (fun _ : ι × Fin d => n) K (q.1, a))

end w_arith
