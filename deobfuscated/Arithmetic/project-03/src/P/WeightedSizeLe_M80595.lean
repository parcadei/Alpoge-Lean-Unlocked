module
public import P.UniformBasisBound_M14239

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open Polynomial
open scoped Polynomial.Bivariate

variable {R : Type} [CommRing R] {n : ℕ}

variable (R) in
def weighted_degree_filtration_3 : WeightedRingFiltration R where
  size _ := 0
  size_zero := rfl
  size_one := rfl
  alg_of_size_neg _ := rfl
  alg_of_size_mul_2 _ _ := le_rfl
  alg_of_size_add_1 _ _ := Nat.zero_le _

@[simp] theorem weighted_filtration_size_zero (x : R) : (weighted_degree_filtration_3 R).size x = 0 := rfl

theorem weighted_size_le (x : R) : (weighted_degree_filtration_3 R).size x ≤ n := Nat.zero_le n

theorem weighted_size_eq_nat_degree (p : R[X]) : (weighted_degree_filtration_3 R).map_pow_and_aeval_of_map_mul_right.size p = p.natDegree :=
  le_antisymm ((weighted_degree_filtration_3 R).polynomial_size_le_add le_rfl fun _ => le_rfl) ((weighted_degree_filtration_3 R).nat_degree_le_size p)

section Map
variable {S : Type} [CommRing S] (ν : WeightedRingFiltration R) (f : R →+* S)

theorem polynomial_size_map_le (p : R[X]) : (weighted_degree_filtration_3 S).map_pow_and_aeval_of_map_mul_right.size (p.map f) ≤ ν.map_pow_and_aeval_of_map_mul_right.size p :=
  ν.size_map_le_1 _ f (fun _ => Nat.zero_le _) p

theorem bivariate_size_map_le (u : R[X][Y]) : (weighted_degree_filtration_3 S).energy_gap_le_perturbed_norm_sq.size (u.map (mapRingHom f)) ≤ ν.energy_gap_le_perturbed_norm_sq.size u :=
  ν.size_map_le _ f (fun _ => Nat.zero_le _) u

theorem polynomial_size_comparison (p : R[X]) : (weighted_degree_filtration_3 R).map_pow_and_aeval_of_map_mul_right.size p ≤ ν.map_pow_and_aeval_of_map_mul_right.size p := by
  simpa using polynomial_size_map_le ν (RingHom.id R) p

theorem weighted_degree_size_le (u : R[X][Y]) : (weighted_degree_filtration_3 R).energy_gap_le_perturbed_norm_sq.size u ≤ ν.energy_gap_le_perturbed_norm_sq.size u := by
  simpa using bivariate_size_map_le ν (RingHom.id R) u

variable {ν}

theorem AdjoinedPolynomialFamily.UniformBasisBound.residue_degree_eq_finrank_of_surjective {κ : Type} {N : ℕ} {t : AdjoinedPolynomialFamily κ N R} (h : t.UniformBasisBound ν n) :
    t.UniformBasisBound (weighted_degree_filtration_3 R) n :=
  ⟨fun c => (weighted_degree_size_le ν _).trans (h.eqn c), fun γ => (polynomial_size_comparison ν _).trans (h.trace γ)⟩

end Map

end w_arith.scalar_extension_condition_1
