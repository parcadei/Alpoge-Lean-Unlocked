import P.CharacteristicPhaseAction_M55994

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def witt_power_term {A : Type} [CommRing A] (h : WittVector p A) (e : ℤ) (n : ℕ) : WittVector p A :=
  (1 + h) ^ e.toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ (-e).toNat

def deform_witt_coordinates (x : WittCoordinateLift p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    WittCoordinateLift p ι (Pol_101 S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (x l) *
    witt_power_term p ((δ : WittVector p _) * WittVector.map C u₁ *
      exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S none) (e l) n *
    (1 + exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S (some l))

def witt_lift_polynomial {K : Type} [Field K] [Algebra K S] (Q : AnalyticCoordinateData K (m + 1) ι) (x : WittCoordinateLift p ι S)
    (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : Pol_101 S fun _ : Option ι => m + 1 :=
  ev K _ (deform_witt_coordinates p m x u₁ e δ n) Q

def witt_matrix_lift {K κ η : Type} [Field K] [Algebra K S] [Fintype ι]
    (Γ θ D k c ε N δ : ℕ) (Q : AnalyticCoordinateData K (m + 1) ι) (e : ι → ℤ) (x u' t : WittCoordinateLift p ι S) (u : WittVector p S)
    (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S) :
    Prop :=
  2 * m + 2 ≤ Γ ∧ m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k ∧ Q ∈ weight_filtration_1 p _ K 1 k ∧
    polynomial_exponent_bound p m K Q D k e ε N ∧ (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) ∧
    (∀ l, t l * u' l = u ^ ε) ∧ (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) ∧
    (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) ∧ witt_expression_bound p m K w c u ∧
    (∀ l, witt_expression_bound p m K w c (x l)) ∧ ∀ i, bounded_adjoin_representation p K (m + 1) w c (y i)
end Defs

def witt_matrix_entry_filtration_bounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : AnalyticCoordinateData K (m + 1) ι) (e : ι → ℤ) (x u' t : WittCoordinateLift p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S),
  witt_matrix_lift p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  ∃ M : (Mat_100 fun _ : Option ι => m + 1) → (Mat_100 fun _ : κ => m + 1) → S,
    (∀ I, index p m Γ I < (θ + 1) * p ^ m → (map_of_equiv_add_smul p m x v Q).coeff I =
      ∑ J ∈ (witt_lift_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).support, (witt_lift_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) ∧
    (∀ J I, M J I ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧
    (∀ J I, ∀ a ≤ k + 1, u.coeff 0 ^ (a * p ^ m) * M J I ∈ witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) ∧
    ∀ J I, index p m Γ I < index p m Γ J + p ^ m → u.coeff 0 ^ (δ * p ^ m) * M J I ∈
      witt_evaluation_submodule p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 5 : ℕ)

def polynomial_weight_condition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : AnalyticCoordinateData K (m + 1) ι) (e : ι → ℤ) (x u' t : WittCoordinateLift p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  witt_matrix_lift p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 → wit_100 p m Γ θ x Q 𝔅 →
    ∀ J, index p m Γ J < θ * p ^ m → (witt_lift_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def polynomial_degree_condition_93 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : AnalyticCoordinateData K (m + 1) ι) (e : ι → ℤ) (x u' t : WittCoordinateLift p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  witt_matrix_lift p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  (∀ J, index p m Γ J < θ * p ^ m → (witt_lift_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) →
    ∀ J, index p m Γ J < (θ + 1) * p ^ m → u.coeff 0 ^ (N * p ^ m) * (witt_lift_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈
      Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} * witt_evaluation_submodule p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 5 : ℕ) ⊔ 𝔅 * witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def polynomial_fiber_condition_1 : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → witt_coordinate_polynomial_condition → witt_matrix_entry_filtration_bounds
def witt_term_polynomial_degree_condition : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_weight_condition_4
def polynomial_growth_condition_16 : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_degree_condition_93

end w_arith.FixedDegree_1
