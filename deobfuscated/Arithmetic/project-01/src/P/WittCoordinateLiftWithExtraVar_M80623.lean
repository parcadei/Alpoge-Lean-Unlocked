import P.WittPowerTerm_M08226

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def augmented_witt_matrix_1 [DecidableEq ι] (x : WittCoordinateLift p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ : ℕ) :
    Matrix ι (Option ι) (WittVector p S) :=
  fun l o => o.elim ((δ : WittVector p S) * u₁ * (e l : WittVector p S) * x l) fun l' => if l = l' then x l else 0

def witt_coordinate_lift_with_extra_var (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : WittCoordinateLift p (Option ι) (Pol_101 S fun _ : Option ι => m + 1) :=
  let Y := exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S
  let h := (δ : WittVector p _) * WittVector.map C u₁ * Y none
  fun o => o.elim (Y none) fun l => (1 + Y (some l) + (e l : WittVector p _) * h) * witt_power_term p h (-e l) n - 1
end Defs

def polynomial_family_condition_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [DecidableEq ι] (Q : AnalyticCoordinateData K (m + 1) ι) (e : ι → ℤ) (x : WittCoordinateLift p ι S) (u₁ : WittVector p S)
  (I : Mat_100 fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → index p m Γ I < n →
    (map_of_equiv_add_smul p m x (augmented_witt_matrix_1 p x u₁ e δ) Q).coeff I = ∑ J ∈ (witt_lift_polynomial p m Q x u₁ e δ n).support,
      (witt_lift_polynomial p m Q x u₁ e δ n).coeff J * (ev K _ (witt_coordinate_lift_with_extra_var p m u₁ e δ n) (monomial J 1)).coeff I

def polynomial_family_bound_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (u u₁ : WittVector p S), u * u₁ = 1 → ∀ j ≤ m, u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j ∈
    witt_evaluation_submodule p K (m + 1) (fun _ : Unit => u) (((2 * j + 1) * p ^ j : ℕ) / p ^ m)

def polynomial_system_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] (e : ι → ℤ) (u u₁ : WittVector p S) (J I : Mat_100 fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → δ ≤ 1 → 2 ≤ n →
  u * u₁ = 1 → let M := (ev K _ (witt_coordinate_lift_with_extra_var p m u₁ e δ n) (monomial J 1)).coeff I
    (M ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧ ∀ a : ℕ, index p m Γ I ≤ index p m Γ J + a →
      u.coeff 0 ^ (δ * a) * M ∈ witt_evaluation_submodule p K (m + 1) (fun _ : Unit => u) (a / p ^ m)

def witt_polynomial_condition_10 : Prop := CharacteristicPhaseAction → polynomial_family_condition_5
def pol_107 : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_family_bound_1
def polynomial_atlas_condition_1 : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_family_bound_1 → polynomial_system_condition
def endpoint_estimate_condition : Prop :=
  SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coordinate_polynomial_condition → polynomial_family_condition_5 → polynomial_system_condition → witt_matrix_entry_filtration_bounds

end w_arith.FixedDegree_1
