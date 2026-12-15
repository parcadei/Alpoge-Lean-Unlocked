module
public import P.PolynomialConditionOfPrimeLift_M81872

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open Polynomial prime_poly_ring
open scoped Polynomial.Bivariate
variable (p : ℕ) [Fact p.Prime] (k : Type) {K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (prime_poly_ring p k) A]

structure ResidueDerivation (red : A →+* K) (D : A → K) : Prop where
  map_add : ∀ u v, D (u + v) = D u + D v
  map_mul : ∀ u v, D (u * v) = red u ^ p * D v + red v ^ p * D u
  map_algebraMap : ∀ l : prime_poly_ring p k, D (algebraMap (prime_poly_ring p k) A l) = 0

@[ext] structure WittPolynomialWitness_2 (red : A →+* K) where
  hom : A →+* prime_poly_ring p K
  reduce_hom : ∀ u, prime_polynomial_eval (hom u) = red u
  hom_algebra_map : ∀ l : prime_poly_ring p k, hom (algebraMap (prime_poly_ring p k) A l) = map_cell_measure (algebraMap k K) l

variable (K A) in
structure LocalReductionData where
  red : A →+* K
  coord : A
  residue_expansion_of_constant : ∀ l : prime_poly_ring p k, red (algebraMap (prime_poly_ring p k) A l) = algebraMap k K (prime_polynomial_eval l)
  is_unit_of_red_ne_zero : ∀ u, red u ≠ 0 → IsUnit u
  vanish_of_coord_eq_zero : ∀ D, ResidueDerivation p k red D → D coord = 0 → ∀ u, D u = 0
  reduction_data_nonempty : Nonempty (WittPolynomialWitness_2 p k red)

variable {p k}

namespace WittPolynomialWitness_2
variable {red : A →+* K}

def compare_local_measure_profiles (φ : WittPolynomialWitness_2 p k red) (u : A) : K := residue_polynomial_value (φ.hom u)

theorem local_profile_comparison (φ : WittPolynomialWitness_2 p k red) (u v : A) :
    φ.compare_local_measure_profiles (u + v) = φ.compare_local_measure_profiles u + φ.compare_local_measure_profiles v + compare_local_sections p (red u) (red v) := by
  simp only [compare_local_measure_profiles, map_add, residue_value_add_correction, reduce_hom]

theorem triangular_witt_pullback [CharP K p] (φ : WittPolynomialWitness_2 p k red) (u v : A) :
    φ.compare_local_measure_profiles (u * v) = red u ^ p * φ.compare_local_measure_profiles v + red v ^ p * φ.compare_local_measure_profiles u := by
  simp only [compare_local_measure_profiles, map_mul, residue_value_mul_1, reduce_hom]

theorem residue_polynomial_map_1 (φ : WittPolynomialWitness_2 p k red) (l : prime_poly_ring p k) :
    φ.compare_local_measure_profiles (algebraMap (prime_poly_ring p k) A l) = algebraMap k K (residue_polynomial_value l) := by
  simp only [compare_local_measure_profiles, hom_algebra_map, residue_value_map]

theorem witt_hom_aeval_aeval (φ : WittPolynomialWitness_2 p k red) (x y : A) (Q : (prime_poly_ring p k)[X][Y]) :
    φ.hom (aevalAeval x y Q) = (map_bivariate_prime_poly (algebraMap k K) Q).evalEval (φ.hom x) (φ.hom y) := by
  have h : φ.hom.comp (aevalAeval x y : (prime_poly_ring p k)[X][Y] →ₐ[prime_poly_ring p k] A).toRingHom =
      (evalEvalRingHom (φ.hom x) (φ.hom y)).comp (mapRingHom (mapRingHom (map_cell_measure (algebraMap k K)))) := by
    ext c <;> simp [φ.hom_algebra_map]
  exact congr($h Q)

theorem residue_derivation_of_difference [CharP K p] (φ φ' : WittPolynomialWitness_2 p k red) :
    ResidueDerivation p k red fun u => φ'.compare_local_measure_profiles u - φ.compare_local_measure_profiles u where
  map_add u v := by simp only [local_profile_comparison]; ring
  map_mul u v := by simp only [triangular_witt_pullback]; ring
  map_algebraMap l := by simp only [residue_polynomial_map_1, sub_self]

end WittPolynomialWitness_2

namespace LocalReductionData
variable (M : LocalReductionData p k K A)

abbrev Lift : Type := WittPolynomialWitness_2 p k M.red

abbrev exists_valuation_adapted_coordinates : K := M.red M.coord

theorem red_aeval_aeval (x y : A) (Q : (prime_poly_ring p k)[X][Y]) :
    M.red (aevalAeval x y Q) = aevalAeval (M.red x) (M.red y) (polynomial_condition_of_prime_lift Q) := by
  have h : M.red.comp (aevalAeval x y : (prime_poly_ring p k)[X][Y] →ₐ[prime_poly_ring p k] A).toRingHom =
      (aevalAeval (M.red x) (M.red y) : k[X][Y] →ₐ[k] K).toRingHom.comp (mapRingHom (mapRingHom prime_polynomial_eval)) := by
    ext c <;> simp [M.residue_expansion_of_constant]
  exact congr($h Q)

theorem residue_aeval_eq_aeval_map (x : A) (Q : (prime_poly_ring p k)[X]) : M.red (aeval x Q) = aeval (M.red x) (Q.map prime_polynomial_eval) := by
  have h : M.red.comp (algebraMap (prime_poly_ring p k) A) = (algebraMap k K).comp prime_polynomial_eval :=
    RingHom.ext M.residue_expansion_of_constant
  rw [aeval_def, aeval_def, hom_eval₂, h, eval₂_map]

theorem reduction_ring_inverse (u : A) : M.red (Ring.inverse u) = (M.red u)⁻¹ := by
  by_cases hu : IsUnit u
  · refine (eq_inv_of_mul_eq_one_left ?_)
    rw [← map_mul, Ring.inverse_mul_cancel u hu, map_one]
  · have h0 : M.red u = 0 := by_contra fun h => hu (M.is_unit_of_red_ne_zero u h)
    rw [Ring.inverse_non_unit u hu, map_zero, h0, inv_zero]

variable [CharP K p] (d : Derivation k K K)

theorem residue_derivation_frobenius : ResidueDerivation p k M.red fun u => d (M.red u) ^ p where
  map_add u v := by simp only [map_add, add_pow_char]
  map_mul u v := by simp only [map_mul, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow]
  map_algebraMap l := by
    simp only [M.residue_expansion_of_constant, Derivation.map_algebraMap, zero_pow (Fact.out : p.Prime).ne_zero]

def shift (φ : M.Lift) (ξ : K) : M.Lift where
  hom :=
    { toFun u := φ.hom u + prime_poly_const (ξ * d (M.red u) ^ p)
      map_one' := by
        simp [Derivation.map_one_eq_zero, zero_pow (Fact.out : p.Prime).ne_zero]
      map_mul' u v := by
        rw [map_mul, add_mul, mul_add, mul_add, constant_product_vanishes, add_zero, mul_prime_poly_const,
          mul_comm (prime_poly_const _) (φ.hom v), mul_prime_poly_const, φ.reduce_hom, φ.reduce_hom, add_assoc, ← prime_poly_const_add]
        congr 2
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_pow_char, mul_pow, mul_pow]
        ring
      map_zero' := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
      map_add' u v := by
        simp only [map_add, add_pow_char, mul_add, prime_poly_const_add]
        abel }
  reduce_hom u := by simp [φ.reduce_hom]
  hom_algebra_map l := by
    simp [M.residue_expansion_of_constant, φ.hom_algebra_map, zero_pow (Fact.out : p.Prime).ne_zero]

theorem lift_add_frobenius_eval (φ : M.Lift) (ξ : K) (u : A) :
    (M.shift d φ ξ).compare_local_measure_profiles u = φ.compare_local_measure_profiles u + ξ * d (M.red u) ^ p :=
  residue_value_add_prime_poly_const _ _

variable {d}

theorem exists_lift_vanishing {u : A} (hu : d (M.red u) ≠ 0) : ∃ φ : M.Lift, φ.compare_local_measure_profiles u = 0 := by
  obtain ⟨φ⟩ := M.reduction_data_nonempty
  refine ⟨M.shift d φ (-φ.compare_local_measure_profiles u / d (M.red u) ^ p), ?_⟩
  rw [lift_add_frobenius_eval, div_mul_cancel₀ _ (pow_ne_zero _ hu), add_neg_cancel]

variable (hd : d M.exists_valuation_adapted_coordinates = 1)
include hd

theorem residue_derivation_eq_coord_mul {D : A → K} (hD : ResidueDerivation p k M.red D) (u : A) : D u = d (M.red u) ^ p * D M.coord := by
  have hE : ResidueDerivation p k M.red fun v => D v - d (M.red v) ^ p * D M.coord :=
    have h := M.residue_derivation_frobenius d
    { map_add v w := by rw [hD.map_add, h.map_add]; ring
      map_mul v w := by rw [hD.map_mul, h.map_mul]; ring
      map_algebraMap l := by rw [hD.map_algebraMap, h.map_algebraMap, zero_mul, sub_zero] }
  have h0 : D M.coord - d (M.red M.coord) ^ p * D M.coord = 0 := by
    rw [show M.red M.coord = M.exists_valuation_adapted_coordinates from rfl, hd, one_pow, one_mul, sub_self]
  exact sub_eq_zero.mp (M.vanish_of_coord_eq_zero _ hE h0 u)

theorem lift_comparison_sub_formula (φ φ' : M.Lift) (u : A) :
    φ'.compare_local_measure_profiles u - φ.compare_local_measure_profiles u = d (M.red u) ^ p * (φ'.compare_local_measure_profiles M.coord - φ.compare_local_measure_profiles M.coord) :=
  M.residue_derivation_eq_coord_mul hd (φ.residue_derivation_of_difference φ') u

theorem profile_ext {φ φ' : M.Lift} {u : A} (hu : d (M.red u) ≠ 0) (h : φ.compare_local_measure_profiles u = φ'.compare_local_measure_profiles u) :
    φ = φ' := by
  have hc : φ'.compare_local_measure_profiles M.coord - φ.compare_local_measure_profiles M.coord = 0 := by
    have := M.lift_comparison_sub_formula hd φ φ' u
    rw [h, sub_self, eq_comm, mul_eq_zero] at this
    exact this.resolve_left (pow_ne_zero _ hu)
  refine WittPolynomialWitness_2.ext (RingHom.ext fun v => prime_residue_joint_injective (by rw [φ.reduce_hom, φ'.reduce_hom]) ?_)
  have := M.lift_comparison_sub_formula hd φ φ' v
  rw [hc, mul_zero, sub_eq_zero] at this
  exact this.symm

end LocalReductionData
end w_arith.scalar_extension_condition_1
