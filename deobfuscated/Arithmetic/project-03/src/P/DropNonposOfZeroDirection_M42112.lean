module
public import P.ScaledFromColsWeightLe_M81871

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialSLRepresentation
open MvPolynomial MultivariatePolynomial_2.MultivariateRelations_1

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def drop_nonpos_of_zero_direction (v : RelationTerm dep) : Pol_101 A dep →ₐ[A] Polynomial A := aeval fun u => if u = v then Polynomial.X else 0

theorem univariate_restriction_coeff (v : RelationTerm dep) (T : Pol_101 A dep) (s : ℕ) : (drop_nonpos_of_zero_direction v T).coeff s = T.coeff (Finsupp.single v s) := by
  induction T using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [drop_nonpos_of_zero_direction, aeval_C, coeff_C, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    simp [eq_comm]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, coeff_mul_X', drop_nonpos_of_zero_direction, aeval_X, ← drop_nonpos_of_zero_direction]
    by_cases hu : u = v
    · subst hu
      cases s with
      | zero => simp
      | succ s => simp [hP, Finsupp.single_add]
    · simp [hu]

def witt_coordinate_shift (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (l : ι) (i : ℕ) (τ : S) : WittCoordinateLift p ι S := Pi.single l (filtered_prime_power_condition p i τ)

theorem coeff_single_prime_component {S : Type} [CommRing S] (l l' : ι) (i j : ℕ) (τ : S) :
    (witt_coordinate_shift p l i τ l').coeff j = if l' = l ∧ j = i then τ else 0 := by
  unfold witt_coordinate_shift
  by_cases h : l' = l
  · subst h
    simp [filtered_prime_power_coeff]
  · simp [h]

theorem prime_smul_witt_coordinate {S : Type} [CommRing S] [CharP S p] (l : ι) (i : ℕ) (τ : S) :
    p • witt_coordinate_shift p l i τ = witt_coordinate_shift p l (i + 1) (τ ^ p) := by
  funext l'
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  ext j
  cases j with
  | zero => simp [WittVector.mul_charP_coeff_zero, coeff_single_prime_component]
  | succ j =>
    rw [WittVector.mul_charP_coeff_succ, coeff_single_prime_component, coeff_single_prime_component]
    simp [(Fact.out : p.Prime).ne_zero]

theorem restrict_pow_eq_expand (v : RelationTerm dep) (m : ℕ) (T : Pol_101 A dep) :
    ev A dep (witt_coordinate_shift p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) T = Polynomial.expand A m (drop_nonpos_of_zero_direction v T) := by
  have : ev A dep (witt_coordinate_shift p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) =
      (Polynomial.expand A m).comp (drop_nonpos_of_zero_direction v) := by
    refine algHom_ext fun u => ?_
    have hu : (u.1.1 = v.1.1 ∧ u.1.2 = v.1.2) ↔ u = v := by
      rw [← Prod.ext_iff]
      exact Subtype.ext_iff.symm
    rw [ev_variable, coeff_single_prime_component, AlgHom.comp_apply, drop_nonpos_of_zero_direction, aeval_X]
    simp only [hu]
    split_ifs <;> simp
  rw [this, AlgHom.comp_apply]

omit [DecidableEq ι] in
theorem eval_nsmul_eq_pow {S : Type} [CommRing S] [Algebra A S] {T : Pol_101 A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : WittCoordinateLift p ι S, ev A dep (x + y) T = ev A dep x T * ev A dep y T) (x : WittCoordinateLift p ι S) (k : ℕ) :
    ev A dep (k • x) T = ev A dep x T ^ k := by
  induction k with
  | zero => rw [zero_smul, witt_eval_zero_eq_constant_coeff, h0, map_one, pow_zero]
  | succ k ih => rw [succ_nsmul, h, ih, pow_succ]

theorem witt_generator_eval_coeff [CharP A p] {T : Pol_101 A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : WittCoordinateLift p ι (Polynomial A), ev A dep (x + y) T = ev A dep x T * ev A dep y T) (v : RelationTerm dep) (s : ℕ) :
    (ev A dep (witt_coordinate_shift p v.1.1 (v.1.2 + 1) (Polynomial.X ^ p : Polynomial A)) T).coeff (s * p) =
      T.coeff (Finsupp.single v s) ^ p := by
  have h1 := restrict_pow_eq_expand (p := p) v 1 T
  rw [pow_one, Polynomial.expand_one] at h1
  rw [← prime_smul_witt_coordinate, eval_nsmul_eq_pow h0 h, h1, ← Polynomial.map_frobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos, univariate_restriction_coeff, frobenius_def]

theorem eval_at_depth_eq_constant {S : Type} [CommRing S] [Algebra A S] (l : ι) (τ : S) (T : Pol_101 A dep) :
    ev A dep (witt_coordinate_shift p l (dep l) τ) T = algebraMap A S (constantCoeff T) := by
  have : ev A dep (witt_coordinate_shift p l (dep l) τ) = ev A dep (0 : WittCoordinateLift p ι S) := by
    refine algHom_ext fun u => ?_
    rw [ev_variable, ev_variable, coeff_single_prime_component, ite_eq_right]
    · simp
    · rintro ⟨rfl, h⟩
      exact u.2.ne h
  rw [this, witt_eval_zero_eq_constant_coeff]

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialSLRepresentation
