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
  obtain ⟨hB, chart_repr_eventually_eq_comp, quadratic_residual_le_two⟩ := paired_weighted_order_estimates γ (fun _ => a) N id (γ • ·) h
  obtain ⟨hF, pol_113, weighted_residue_average⟩ := weighted_order_under_matrix_action γ (fun _ => a) N id (γ • ·) hB
  have back : weighted_order_difference (fun _ => a) N (fun v => γ • id v) (γ • ·) f g = weighted_order_sum (fun _ => a) N f g := by
    unfold weighted_order_sum weighted_order_difference
    congr 1
    exact Finset.sum_nbij' (γ • ·) (γ • ·) hN hN hγ hγ fun _ _ => rfl
  have key : ∀ {F G : k[X]}, weighted_order_difference (fun _ => a) N id (fun v => γ • γ • v) F G = weighted_order_sum (fun _ => a) N F G :=
    fun {F G} => by
      unfold weighted_order_sum weighted_order_difference
      congr 1
      exact Finset.sum_congr rfl fun v wed_100 => by simp only [id, hγ v wed_100]
  have pos := hpos
  rw [← back, ← chart_repr_eventually_eq_comp, ← pol_113, key] at pos
  rw [congrFun (rational_map_eq_of_cross_mul h hF (cross_mul_eq_of_positive_orders (fun _ => ha) h hF hpos pos)) s, weighted_residue_average, quadratic_residual_le_two]

def finsum_sigma_of_finite_support (h2 : (2 : k) ≠ 0) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![4, -12; 1, -4] (by
    rw [Matrix.det_fin_two_of]
    intro h
    exact h2 (mul_self_eq_zero.1 (by linear_combination -h)))

omit [DecidableEq k] in
private theorem explicit_matrix_eq (h2 : (2 : k) ≠ 0) : (finsum_sigma_of_finite_support h2 : Matrix (Fin 2) (Fin 2) k) = !![4, -12; 1, -4] :=
  rfl

theorem mobius_action_eq_of_cross_mul (h2 : (2 : k) ≠ 0) {s t : k} (hs : s ≠ 4) (e : 4 * s - 12 = t * (s - 4)) :
    finsum_sigma_of_finite_support h2 • (s : OnePoint k) = t := by
  have hs' : s + -4 ≠ 0 := by rwa [← sub_eq_add_neg, sub_ne_zero]
  simp [OnePoint.smul_some_eq_ite, explicit_matrix_eq, hs']
  rw [div_eq_iff hs']
  linear_combination e

theorem fixed_point_eq_six_or_two (h2 : (2 : k) ≠ 0) {s : OnePoint k} (hs : finsum_sigma_of_finite_support h2 • s = s) :
    s = (6 : k) ∨ s = (2 : k) := by
  induction s using OnePoint.rec with
  | infty => simp [explicit_matrix_eq, OnePoint.smul_infty_eq_ite] at hs
  | coe x =>
    have hx : x + -4 ≠ 0 := fun hx => by simp [explicit_matrix_eq, OnePoint.smul_some_eq_ite, hx] at hs
    simp [explicit_matrix_eq, OnePoint.smul_some_eq_ite, hx] at hs
    have e := (div_eq_iff hx).1 hs
    have : (x - 6) * (x - 2) = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (by rw [sub_eq_zero.1 h])
    · exact .inr (by rw [sub_eq_zero.1 h])

theorem smul_zero_eq_three (h2 : (2 : k) ≠ 0) : finsum_sigma_of_finite_support h2 • ((0 : k) : OnePoint k) = (3 : k) :=
  mobius_action_eq_of_cross_mul h2 (fun h => h2 (mul_self_eq_zero.1 (by linear_combination -h))) (by ring)

theorem transform_three_eq_zero (h2 : (2 : k) ≠ 0) : finsum_sigma_of_finite_support h2 • ((3 : k) : OnePoint k) = (0 : k) :=
  mobius_action_eq_of_cross_mul h2 (fun h => h2 (by linear_combination -2 * h)) (by ring)

theorem transform_two_eq_two (h2 : (2 : k) ≠ 0) : finsum_sigma_of_finite_support h2 • ((2 : k) : OnePoint k) = (2 : k) :=
  mobius_action_eq_of_cross_mul h2 (fun h => h2 (by linear_combination -h)) (by ring)

theorem transform_six_eq_six (h2 : (2 : k) ≠ 0) : finsum_sigma_of_finite_support h2 • ((6 : k) : OnePoint k) = (6 : k) :=
  mobius_action_eq_of_cross_mul h2 (fun h => h2 (by linear_combination h)) (by ring)
end projective_valuation_matrix_condition

variable {p : ℕ} [Fact p.Prime]

theorem mem_projective_residues_iff {v : OnePoint (ZMod p)} :
    v ∈ projective_residues p ↔ v = (0 : ZMod p) ∨ v = (2 : ZMod p) ∨ v = (3 : ZMod p) := by
  show v ∈ ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩ ↔ _
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, by simp, rfl⟩

theorem two_ne_zero_of_three_le_prime (hp : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 h')
  omega

theorem ratio_at_six_alternative (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < weighted_order_sum (fun _ => a) (projective_residues p) f g) :
    rational_map_apply f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      rational_map_apply f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  have h2 := two_ne_zero_of_three_le_prime hp
  have hN : ∀ v ∈ projective_residues p, finsum_sigma_of_finite_support h2 • v ∈ projective_residues p ∧ finsum_sigma_of_finite_support h2 • finsum_sigma_of_finite_support h2 • v = v := fun v wed_100 => by
    rcases mem_projective_residues_iff.1 wed_100 with rfl | rfl | rfl <;>
      simp [mem_projective_residues_iff, smul_zero_eq_three, transform_two_eq_two, transform_three_eq_zero]
  refine fixed_point_eq_six_or_two h2 ?_
  have := weighted_order_equivariance (finsum_sigma_of_finite_support h2) (fun v wed_100 => (hN v wed_100).1) (fun v wed_100 => (hN v wed_100).2) ha h hpos (6 : ZMod p)
  rwa [transform_six_eq_six] at this

end Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2
