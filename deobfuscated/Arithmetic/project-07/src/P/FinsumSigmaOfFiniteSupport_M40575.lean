module

public import P.ExistsLocalReconstructionChart_M01257
public import P.PairedWeightedOrderEstimates_M58930

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2

section projective_valuation_matrix_condition
variable {k : Type} [Field k] [DecidableEq k]

theorem weighted_order_equivariance (γ : GL (Fin 2) k) {N : Finset (OnePoint k)} (hN : ∀ v ∈ N, γ • v ∈ N)
    (hγ : ∀ v ∈ N, γ • γ • v = v) {a : ℕ} (ha : Even a) {f g : k[X]} (h : IsCoprime f g)
    (hpos : 0 < weighted_order_sum (fun _ => a) N f g) (s : OnePoint k) : γ • rational_map_apply f g (γ • s) = rational_map_apply f g s := by
  obtain ⟨h₁, e₁, v₁⟩ := paired_weighted_order_estimates γ (fun _ => a) N id (fun v => γ • v) h
  obtain ⟨h₂, e₂, v₂⟩ := weighted_order_under_matrix_action γ (fun _ => a) N id (fun v => γ • v) h₁
  set f₁ := fractional_linear_transform γ (polynomial_pair_index f g) f
  set g₁ := fractional_linear_transform γ (polynomial_pair_index f g) g
  set f₂ := C (γ 1 0) * g₁ + C (γ 1 1) * f₁
  set g₂ := C (γ 0 0) * g₁ + C (γ 0 1) * f₁
  have e₃ : weighted_order_sum (fun _ => a) N f₂ g₂ = weighted_order_difference (fun _ => a) N id (fun v => γ • γ • v) f₂ g₂ := by
    simp only [weighted_order_sum, weighted_order_difference, id]
    congr 1
    exact Finset.sum_congr rfl fun v wed_100 => by rw [hγ v wed_100]
  have e₄ : weighted_order_difference (fun _ => a) N (fun v => γ • id v) (fun v => γ • v) f g = weighted_order_sum (fun _ => a) N f g := by
    simp only [weighted_order_sum, weighted_order_difference, id]
    congr 1
    exact Finset.sum_nbij' (fun v => γ • v) (fun v => γ • v) hN hN hγ hγ fun _ _ => rfl
  have e : weighted_order_sum (fun _ => a) N f₂ g₂ = weighted_order_sum (fun _ => a) N f g := by rw [e₃, e₂, e₁, e₄]
  have h_loc_19963 := rational_map_eq_of_cross_mul h₂ h (cross_mul_eq_of_positive_orders (fun _ => ha) h₂ h (e ▸ hpos) hpos)
  rw [← v₁, ← v₂, h_loc_19963]

def finsum_sigma_of_finite_support (h2 : (2 : k) ≠ 0) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![4, -12; 1, -4] (by
    rw [Matrix.det_fin_two_of, show (4 : k) * -4 - -12 * 1 = -(2 * 2) by ring]
    exact neg_ne_zero.2 (mul_ne_zero h2 h2))

theorem mobius_action_eq_of_cross_mul (h2 : (2 : k) ≠ 0) {s t : k} (hs : s ≠ 4) (e : 4 * s - 12 = t * (s - 4)) :
    finsum_sigma_of_finite_support h2 • (s : OnePoint k) = t := by
  have hs' : s + -4 ≠ 0 := fun e => hs (by linear_combination e)
  rw [OnePoint.smul_some_eq_ite]
  simp only [finsum_sigma_of_finite_support, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, hs', ite_false]
  rw [OnePoint.coe_eq_coe, div_eq_iff hs']
  linear_combination e

theorem fixed_point_eq_six_or_two (h2 : (2 : k) ≠ 0) {s : OnePoint k} (hs : finsum_sigma_of_finite_support h2 • s = s) :
    s = (6 : k) ∨ s = (2 : k) := by
  induction s using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite] at hs
    simp [finsum_sigma_of_finite_support] at hs
  | coe s =>
    rw [OnePoint.smul_some_eq_ite] at hs
    simp only [finsum_sigma_of_finite_support, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hs
    split_ifs at hs with h0
    · exact absurd hs (OnePoint.infty_ne_coe s)
    rw [OnePoint.coe_eq_coe, div_eq_iff h0] at hs
    have : (s - 6) * (s - 2) = 0 := by linear_combination -hs
    rcases mul_eq_zero.1 this with e | e
    · exact Or.inl (by rw [sub_eq_zero.1 e])
    · exact Or.inr (by rw [sub_eq_zero.1 e])

theorem smul_zero_eq_three (h2 : (2 : k) ≠ 0) : finsum_sigma_of_finite_support h2 • ((0 : k) : OnePoint k) = (3 : k) :=
  mobius_action_eq_of_cross_mul h2 (fun e => mul_ne_zero h2 h2 (by linear_combination -e)) (by ring)

theorem transform_three_eq_zero (h2 : (2 : k) ≠ 0) : finsum_sigma_of_finite_support h2 • ((3 : k) : OnePoint k) = (0 : k) :=
  mobius_action_eq_of_cross_mul h2 (fun e => one_ne_zero (α := k) (by linear_combination -e)) (by ring)

theorem transform_two_eq_two (h2 : (2 : k) ≠ 0) : finsum_sigma_of_finite_support h2 • ((2 : k) : OnePoint k) = (2 : k) :=
  mobius_action_eq_of_cross_mul h2 (fun e => h2 (by linear_combination -e)) (by ring)

theorem transform_six_eq_six (h2 : (2 : k) ≠ 0) : finsum_sigma_of_finite_support h2 • ((6 : k) : OnePoint k) = (6 : k) :=
  mobius_action_eq_of_cross_mul h2 (fun e => h2 (by linear_combination e)) (by ring)
end projective_valuation_matrix_condition

variable {p : ℕ} [Fact p.Prime]

theorem mem_projective_residues_iff {v : OnePoint (ZMod p)} :
    v ∈ projective_residues p ↔ v = (0 : ZMod p) ∨ v = (2 : ZMod p) ∨ v = (3 : ZMod p) := by
  simp only [projective_residues, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl) <;> simp

theorem two_ne_zero_of_three_le_prime (hp : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro e
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast e))
  omega

theorem ratio_at_six_alternative (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < weighted_order_sum (fun _ => a) (projective_residues p) f g) :
    rational_map_apply f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      rational_map_apply f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  have h2 := two_ne_zero_of_three_le_prime hp
  have hN : ∀ v ∈ projective_residues p, finsum_sigma_of_finite_support h2 • v ∈ projective_residues p ∧ finsum_sigma_of_finite_support h2 • finsum_sigma_of_finite_support h2 • v = v := by
    intro v wed_100
    rcases mem_projective_residues_iff.1 wed_100 with rfl | rfl | rfl <;> simp [mem_projective_residues_iff, smul_zero_eq_three, transform_two_eq_two, transform_three_eq_zero]
  have := weighted_order_equivariance (finsum_sigma_of_finite_support h2) (fun v wed_100 => (hN v wed_100).1) (fun v wed_100 => (hN v wed_100).2) ha h hpos (6 : ZMod p)
  rw [transform_six_eq_six] at this
  exact fixed_point_eq_six_or_two h2 this

end Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2
