module
public import P.SubmoduleValueEqLimit_M62837
public import P.GeneratedSubspacesHeightComparison_M93467
public import P.BinaryMonomialAtInfinity_M69799
public import P.DomainMul_M02695
public import P.CardCarryPairsLe_M43925

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

namespace PlaceMeasureBounds
open Polynomial NumberField

section Dom
variable {L : Type} [Field L] [NumberField L]

def BoundedArithmeticTheta (H : ℝ) (N : ℕ) (p : L[X]) : Prop := ∀ n, house (p.coeff n) ≤ H ^ N * (N.choose n : ℝ)

theorem house_one_3 : house (1 : L) = 1 := by
  calc house (1 : L) = house ((1 : L) ^ 0) := by rw [pow_zero]
    _ = 1 := by rw [house_pow, pow_zero]

theorem house_zero_4 : house (0 : L) = 0 := by
  have := house_nat_mul (0 : L) 0
  simpa using this

theorem bounded_arithmetic_theta_one (H : ℝ) : BoundedArithmeticTheta H 0 (1 : L[X]) := by
  intro n
  rcases n with _ | n
  · simp [house_one_3]
  · simp [coeff_one, house_zero_4]

theorem bounded_theta_add_mul {H : ℝ} (hH : 0 ≤ H) {a b : ℕ} {p q : L[X]} (hp : BoundedArithmeticTheta H a p) (hq : BoundedArithmeticTheta H b q) :
    BoundedArithmeticTheta H (a + b) (p * q) := by
  intro n
  rw [coeff_mul]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, house (p.coeff x.1 * q.coeff x.2)
      ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (H ^ a * (a.choose x.1 : ℝ)) * (H ^ b * (b.choose x.2 : ℝ)) := by
        refine Finset.sum_le_sum fun x _ => (house_mul_le _ _).trans ?_
        exact mul_le_mul (hp _) (hq _) (house_nonneg _) (by positivity)
    _ = H ^ (a + b) * ((a + b).choose n : ℝ) := by
        rw [Nat.add_choose_eq, Nat.cast_sum, Finset.mul_sum, pow_add]
        refine Finset.sum_congr rfl fun x _ => ?_
        push_cast
        ring

theorem bounded_theta_pow {H : ℝ} (hH : 0 ≤ H) {a : ℕ} {p : L[X]} (m : ℕ) (hp : BoundedArithmeticTheta H a p) : BoundedArithmeticTheta H (m * a) (p ^ m) := by
  induction m with
  | zero => simpa using bounded_arithmetic_theta_one (L := L) H
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact bounded_theta_add_mul hH ih hp

theorem bounded_arithmetic_theta_prod {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (a : ι → ℕ) (f : ι → L[X])
    (hf : ∀ i ∈ s, BoundedArithmeticTheta H (a i) (f i)) : BoundedArithmeticTheta H (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_arithmetic_theta_one (L := L) H
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact bounded_theta_add_mul hH (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem bounded_theta_of_linear_combination {H : ℝ} {x : L × L} (h1 : house x.1 ≤ H) (h2 : house x.2 ≤ H) : BoundedArithmeticTheta H 1 (com_125.polynomial_of_pair x) := by
  intro n
  rcases n with _ | _ | n
  · simpa [com_125.polynomial_of_pair, coeff_C] using h2
  · simpa [com_125.polynomial_of_pair, coeff_C, coeff_X] using h1
  · simp [com_125.polynomial_of_pair, coeff_C, coeff_X, house_zero_4, Nat.choose_eq_zero_of_lt (show 1 < n + 1 + 1 by omega)]

theorem house_coeff_le_of_bounded_theta {H : ℝ} (hH : 0 ≤ H) {N : ℕ} {p : L[X]} (hp : BoundedArithmeticTheta H N p) (n : ℕ) :
    house (p.coeff n) ≤ (2 * H) ^ N := by
  refine (hp n).trans ?_
  rw [mul_pow, mul_comm ((2 : ℝ) ^ N)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hH N)
  exact_mod_cast Nat.choose_le_two_pow N n

end Dom

section admissible_prime_weights
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ}

def unimodular_lift_pair (E : h.IntegralUnimodularLifts k) (v : Fin k) (a : Fin 2) : 𝓞 L × 𝓞 L := (E.exists_factorial_unit_threshold_of_std v a 0, E.exists_factorial_unit_threshold_of_std v a 1)

def block_lift_matrix (E : h.IntegralUnimodularLifts k) (s : Fin k → ℕ) (e : ℕ) :
    Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) (𝓞 L) := fun r c =>
  Sum.elim (fun j : Fin e => ((∏ v, com_125.polynomial_of_pair (unimodular_lift_pair E v 0) ^ s v) * X ^ (j : ℕ)).coeff r)
    (fun p => (com_125.PolynomialLinearAlgebra.indexed_sum_kernel s e (unimodular_lift_pair E) p).coeff r) c

theorem prod_scaled_conjugates_eq_minpoly (E : h.IntegralUnimodularLifts k) (v : Fin k) (a b : Fin 2) : E.g v a b = algebraMap (𝓞 L) L (E.exists_factorial_unit_threshold_of_std v a b) := by
  rw [E.cast v]
  rfl

theorem map_polynomial_of_pair {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R × R) :
    (com_125.polynomial_of_pair x).map f = com_125.polynomial_of_pair (f x.1, f x.2) := by
  simp [com_125.polynomial_of_pair]

theorem map_indexed_sum_kernel {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : Fin k → ℕ) (e : ℕ)
    (q : Fin k → Fin 2 → R × R) (p : Σ v, Fin (s v)) :
    (com_125.PolynomialLinearAlgebra.indexed_sum_kernel s e q p).map f = com_125.PolynomialLinearAlgebra.indexed_sum_kernel s e (fun v a => (f (q v a).1, f (q v a).2)) p := by
  simp only [com_125.PolynomialLinearAlgebra.indexed_sum_kernel, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod, map_polynomial_of_pair]

theorem map_integral_coordinate_pairs (E : h.IntegralUnimodularLifts k) :
    ArithmeticMeasures.GaloisPolynomials.rational_coordinate_pair E = fun v a => (algebraMap (𝓞 L) L (unimodular_lift_pair E v a).1, algebraMap (𝓞 L) L (unimodular_lift_pair E v a).2) := by
  funext v a
  simp only [ArithmeticMeasures.GaloisPolynomials.rational_coordinate_pair, unimodular_lift_pair, prod_scaled_conjugates_eq_minpoly]

theorem to_field_block_lift (E : h.IntegralUnimodularLifts k) (s : Fin k → ℕ) (e : ℕ) :
    toF (block_lift_matrix E s e) = ArithmeticMeasures.GaloisPolynomials.block_index_matrix E s e := by
  ext r c
  rcases c with j | p
  · show algebraMap (𝓞 L) L (((∏ v, com_125.polynomial_of_pair (unimodular_lift_pair E v 0) ^ s v) * X ^ (j : ℕ)).coeff r) =
      (ArithmeticMeasures.GaloisPolynomials.lift_polynomial_2 E s * X ^ (j : ℕ)).coeff r
    rw [← Polynomial.coeff_map, ArithmeticMeasures.GaloisPolynomials.lift_polynomial_eq_prod, map_integral_coordinate_pairs]
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, map_polynomial_of_pair, Polynomial.map_X]
  · show algebraMap (𝓞 L) L ((com_125.PolynomialLinearAlgebra.indexed_sum_kernel s e (unimodular_lift_pair E) p).coeff r) =
      (com_125.PolynomialLinearAlgebra.indexed_sum_kernel s e (ArithmeticMeasures.GaloisPolynomials.rational_coordinate_pair E) p).coeff r
    rw [← Polynomial.coeff_map, map_indexed_sum_kernel, map_integral_coordinate_pairs]

theorem house_block_entry_le (E : h.IntegralUnimodularLifts k) {s : Fin k → ℕ} {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e)
    (r : Fin (e + ∑ v, s v)) (c : Fin e ⊕ (Σ v, Fin (s v))) :
    house (ArithmeticMeasures.GaloisPolynomials.block_index_matrix E s e r c) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by
  have h_ne_zero_173 : (0 : ℝ) ≤ E.H := Nat.cast_nonneg _
  have h_loc_530 : (1 : ℝ) ≤ 2 * (E.H : ℝ) := by
    have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    linarith
  have coefficient_linear_map_3 : ∀ v a, BoundedArithmeticTheta (E.H : ℝ) 1 (com_125.polynomial_of_pair (ArithmeticMeasures.GaloisPolynomials.rational_coordinate_pair E v a)) := by
    intro v a
    refine bounded_theta_of_linear_combination ?_ ?_
    · show house (E.g v a 0) ≤ E.H
      rw [prod_scaled_conjugates_eq_minpoly]
      exact E.bound v a 0
    · show house (E.g v a 1) ≤ E.H
      rw [prod_scaled_conjugates_eq_minpoly]
      exact E.bound v a 1
  rcases c with j | p
  · show house ((ArithmeticMeasures.GaloisPolynomials.lift_polynomial_2 E s * X ^ (j : ℕ)).coeff r) ≤ _
    have hπ : BoundedArithmeticTheta (E.H : ℝ) (∑ v, s v) (ArithmeticMeasures.GaloisPolynomials.lift_polynomial_2 E s) := by
      rw [ArithmeticMeasures.GaloisPolynomials.lift_polynomial_eq_prod]
      have := bounded_arithmetic_theta_prod h_ne_zero_173 Finset.univ (fun v => s v * 1)
        (fun v => com_125.polynomial_of_pair (ArithmeticMeasures.GaloisPolynomials.rational_coordinate_pair E v 0) ^ s v) (fun v _ => bounded_theta_pow h_ne_zero_173 (s v) (coefficient_linear_map_3 v 0))
      simpa using this
    rw [coeff_mul_X_pow']
    split_ifs
    · exact (house_coeff_le_of_bounded_theta h_ne_zero_173 hπ _).trans (pow_le_pow_right₀ h_loc_530 (by omega))
    · rw [house_zero_4]
      positivity
  · show house ((com_125.PolynomialLinearAlgebra.indexed_sum_kernel s e (ArithmeticMeasures.GaloisPolynomials.rational_coordinate_pair E) p).coeff r) ≤ _
    have hc := bounded_theta_add_mul h_ne_zero_173 (bounded_theta_add_mul h_ne_zero_173 (bounded_theta_pow h_ne_zero_173 (p.2 : ℕ) (coefficient_linear_map_3 p.1 0))
      (bounded_theta_pow h_ne_zero_173 (com_125.PolynomialLinearAlgebra.coordinate_degree s e p.1 - p.2) (coefficient_linear_map_3 p.1 1)))
      (bounded_arithmetic_theta_prod h_ne_zero_173 (Finset.univ.erase p.1) (fun u => 3 * s u * 1)
        (fun u => com_125.polynomial_of_pair (ArithmeticMeasures.GaloisPolynomials.rational_coordinate_pair E u 0) ^ (3 * s u)) fun u _ => bounded_theta_pow h_ne_zero_173 _ (coefficient_linear_map_3 u 0))
    simp only [mul_one] at hc
    rw [com_125.PolynomialLinearAlgebra.exponent_sum_erase he p] at hc
    exact house_coeff_le_of_bounded_theta h_ne_zero_173 hc _

theorem block_lift_mul_vec_injective (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) {s : Fin k → ℕ} {e : ℕ}
    (he : 2 * ∑ v, s v + 1 ≤ e) : Function.Injective (block_lift_matrix E s e).mulVec := by
  intro x y hxy
  have hd : (block_lift_matrix E s e).mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hL : (ArithmeticMeasures.GaloisPolynomials.block_index_matrix E s e).mulVec (fun i => algebraMap (𝓞 L) L ((x - y) i)) = 0 := by
    rw [← to_field_block_lift]
    funext r
    have := RingHom.map_mulVec (algebraMap (𝓞 L) L) (block_lift_matrix E s e) (x - y) r
    rw [hd] at this
    simpa [toF, Function.comp_def] using this.symm
  have h0 := ArithmeticMeasures.GaloisPolynomials.block_matrix_kernel_eq_zero E h₀ he hL
  funext i
  have hi : algebraMap (𝓞 L) L ((x - y) i) = algebraMap (𝓞 L) L 0 := by
    simpa using congrFun h0 i
  have := FaithfulSMul.algebraMap_injective (𝓞 L) L hi
  exact sub_eq_zero.1 (by simpa using this)

end admissible_prime_weights

end PlaceMeasureBounds

namespace ArithmeticMeasures
open PlaceMeasureBounds NumberField
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ}

theorem exists_matrix_of_large_dimension : ∃ C : ℕ, 1 ≤ C ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ (E : h.IntegralUnimodularLifts k), E.uniform_polynomial_criterion (0, 1) →
    ∀ {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}, h.WeightedSublatticeFiltration E s W → ∀ (n : ℤ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      ∃ ConvexEquivariantParametrization : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) (𝓞 L),
        Function.Injective (derivation_frame_base_change h.ω ConvexEquivariantParametrization).mulVec ∧
        rational_matrix_height_bound (cast_int_matrix ℚ (derivation_frame_base_change h.ω ConvexEquivariantParametrization)) ((C * (2 * E.H) ^ (e + ∑ v, s v - 1) : ℕ) : ℝ) ∧
        ((unimodular_tuple_subspace E s n e).sum_index_submodule (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun p : (Σ v, Fin (s v)) =>
            (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ))).map (toF ConvexEquivariantParametrization) =
          unimodular_tuple_subspace E s (n + 1) (e + ∑ v, s v) := by
  obtain ⟨c0, hc0, h_loc_18213⟩ := exists_repr_le_house h.ω
  set S : ℝ := ∑ d, house ((h.ω d : 𝓞 L) : L) with hS
  refine ⟨⌈c0 * S⌉₊ + 1, by omega, ?_⟩
  intro k _ E h₀ s W hW n e he
  refine ⟨block_lift_matrix E s e, base_change_mul_vec_injective h.ω (block_lift_mul_vec_injective E h₀ he), ?_, ?_⟩
  · intro p q
    show |(((h.ω.repr (block_lift_matrix E s e p.1 q.1 * h.ω q.2) p.2 : ℤ) : ℚ) : ℝ)| ≤ _
    rw [Rat.cast_intCast]
    refine (h_loc_18213 _ _).trans ?_
    have hg : house ((block_lift_matrix E s e p.1 q.1 : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by
      have := congrFun (congrFun (to_field_block_lift E s e) p.1) q.1
      simp only [toF, Matrix.map_apply] at this
      have hx : ((block_lift_matrix E s e p.1 q.1 : 𝓞 L) : L) = algebraMap (𝓞 L) L (block_lift_matrix E s e p.1 q.1) := rfl
      rw [hx, this]
      exact house_block_entry_le E he p.1 q.1
    have hw : house ((h.ω q.2 : 𝓞 L) : L) ≤ S :=
      Finset.single_le_sum (f := fun d => house ((h.ω d : 𝓞 L) : L)) (fun d _ => house_nonneg _)
        (Finset.mem_univ q.2)
    have hm : house (((block_lift_matrix E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) * S := by
      have hmul : (((block_lift_matrix E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) =
          ((block_lift_matrix E s e p.1 q.1 : 𝓞 L) : L) * ((h.ω q.2 : 𝓞 L) : L) := by push_cast; rfl
      rw [hmul]
      exact (house_mul_le _ _).trans (mul_le_mul hg hw (house_nonneg _) (by positivity))
    have hceil : c0 * S ≤ ((⌈c0 * S⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (c0 * S)]
    calc c0 * house (((block_lift_matrix E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L)
        ≤ c0 * ((2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) * S) := mul_le_mul_of_nonneg_left hm hc0
      _ = (c0 * S) * (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by ring
      _ ≤ ((⌈c0 * S⌉₊ + 1 : ℕ) : ℝ) * (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) :=
          mul_le_mul_of_nonneg_right hceil (by positivity)
      _ = _ := by push_cast; ring
  · rw [to_field_block_lift]
    have exists_square_parameter_configuration : ∀ p : Σ v, Fin (s v),
        ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) = ((n + 1 : ℤ) : ℝ) * s p.1 - p.2 := fun p => by
      push_cast
      ring
    simp only [exists_square_parameter_configuration]
    exact ArithmeticMeasures.GaloisPolynomials.weighted_derivative_subspace E h₀ hW n he

end ArithmeticMeasures

namespace NumberFieldVolumes_2

alias exists_matrix_of_large_dimension := ArithmeticMeasures.exists_matrix_of_large_dimension

end NumberFieldVolumes_2
end com_125.Field
