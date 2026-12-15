import P.ExistsPolynomialSpecialization_M91836

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

variable (p) in
def witt_component_transform {S : Type} [CommRing S] (i : ℕ) (ξ : WittVector p S) : WittVector p S :=
  (⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ

variable (dep : ι → ℕ) (c : ℕ → ℕ) (K : Type) [CommRing K] in
def residue_character (y : WittCoordinateLift p ι K) : Pol_101 K dep :=
  ∏ β : RelationTerm dep, witt_coordinate_eval_1 c (dep β.1.1)
    (WittVector.map (C : K →+* Pol_101 K dep) (witt_component_transform p (dep β.1.1 - 1 - β.1.2) (y β.1.1))) (X β)

variable {dep : ι → ℕ} (c : ℕ → ℕ) {K A : Type} [CommRing K] [CommRing A] [Algebra K A] in
def witt_relation_value (D : ℕ) (n : RelationTerm dep → ℕ → A) (β : RelationTerm dep) (ξ : WittVector p K) : A :=
  ∏ i ∈ Finset.range D, witt_coordinate_eval_1 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (-witt_component_transform p i ξ)) (n β i)

end w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
