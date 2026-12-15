import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519
import P.ExistsMonicDivisionDegreeBound_M56924

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.U

open Polynomial WeierstrassCurve.Affine UpperHalfPlane ModularForm

noncomputable section

def period_weierstrass_curve (L : PeriodPair) (c : ℂ) : WeierstrassCurve ℂ :=
  { a₁ := 0, a₂ := c, a₃ := 0, a₄ := c ^ 2 / 3 - L.g₂ / 4,
    a₆ := c ^ 3 / 27 - L.g₂ * c / 12 - L.g₃ / 4 }

def shifted_weierstrass_value (L : PeriodPair) (c z : ℂ) : ℂ := PeriodPair.weierstrassP L z - c / 3

def period_pair_function (L : PeriodPair) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP L z / 2

open scoped Classical in
def point_of_period_pair (L : PeriodPair) (c : ℂ) (W : WeierstrassCurve ℂ) (z : ℂ) : W.toAffine.Point :=
  if h : z ∉ L.lattice ∧ W.toAffine.Nonsingular (shifted_weierstrass_value L c z) (period_pair_function L z) then
    .some (shifted_weierstrass_value L c z) (period_pair_function L z) h.2
  else 0

def period_kernel_subgroup (L L' : PeriodPair) (c : ℂ) (W : WeierstrassCurve ℂ) : AddSubgroup W.toAffine.Point :=
  AddSubgroup.closure (point_of_period_pair L c W '' (L'.lattice : Set ℂ))

def exists_eisenstein_four_cube_eq_mul_discriminant : Prop := ∀ c : ℂ, ∃ τ : ℍ, E₄ τ ^ 3 = c * ModularForm.discriminant τ

def normalized_period_eisenstein_identities : Prop :=
  ∀ (L : PeriodPair) (τ : ℍ), L.ω₁ = 1 → L.ω₂ = (τ : ℂ) →
    L.G 4 = 2 * riemannZeta 4 * E₄ τ ∧ L.G 6 = 2 * riemannZeta 6 * E₆ τ

def dedekind_valuation_hypothesis : Prop :=
  ∀ (L L' : PeriodPair) (s : ℂ), s ≠ 0 → L'.ω₁ = s * L.ω₁ → L'.ω₂ = s * L.ω₂ →
    L'.g₂ = s⁻¹ ^ 4 * L.g₂ ∧ L'.g₃ = s⁻¹ ^ 6 * L.g₃

def zeta_series_condition : Prop :=
  ∀ L : PeriodPair, ∃ L' : PeriodPair, L'.lattice = L.lattice ∧ Med_100 L'

def dedekind_valuation_condition_1 : Prop :=
  ∀ g2 lift_compatibility_of_intertwining : ℂ, g2 ^ 3 ≠ 27 * lift_compatibility_of_intertwining ^ 2 → ∃ L : PeriodPair, L.g₂ = g2 ∧ L.g₃ = lift_compatibility_of_intertwining ∧ Med_100 L

def exists_reduced_period_pair_for_parameter : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 → ∃ L : PeriodPair, Med_100 L ∧ eventually_cubic_difference_relation L (exists_adjoin_generator_smul_sq l) = f l

def matrix_inv_and_det_derivative_formulas : Prop :=
  ∀ (L : PeriodPair) (c : ℂ),
    (∀ a b : ℂ, point_of_period_pair L c (period_weierstrass_curve L c) (a + b) = point_of_period_pair L c (period_weierstrass_curve L c) a + point_of_period_pair L c (period_weierstrass_curve L c) b) ∧
    (∀ z : ℂ, point_of_period_pair L c (period_weierstrass_curve L c) z = 0 ↔ z ∈ L.lattice) ∧
    Function.Surjective (point_of_period_pair L c (period_weierstrass_curve L c))

def zeta_curve_condition : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice →
    PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b →
    PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b → a - b ∈ L.lattice

def zeta_period_condition_1 : Prop :=
  ∀ (L : PeriodPair) (c w z : ℂ), w ∉ L.lattice →
    point_of_period_pair L c (period_weierstrass_curve L c) z + point_of_period_pair L c (period_weierstrass_curve L c) (w - z) = point_of_period_pair L c (period_weierstrass_curve L c) w

def zeta_weierstrass_relation : Prop :=
  ∀ (L : PeriodPair) (c a b : ℂ),
    point_of_period_pair L c (period_weierstrass_curve L c) (a + b) = point_of_period_pair L c (period_weierstrass_curve L c) a + point_of_period_pair L c (period_weierstrass_curve L c) b

def weierstrass_p_surjectivity_outside_lattice : Prop :=
  ∀ (L : PeriodPair) (x0 : ℂ), ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x0

def finite_period_kernel_and_rational_eval : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), eventually_cubic_difference_relation L (exists_adjoin_generator_smul_sq l) = f l → L.lattice ≤ L'.lattice →
    Finite (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l)) ∧
      ∀ z : ℂ, z ∉ L'.lattice →
        PeriodPair.weierstrassP L' z - exists_adjoin_generator_smul_sq l / 3 =
          RatFunc.eval (RingHom.id ℂ) (shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) z) (V.complex_vector_action l (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l)))

def zeta_lattice_condition : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), eventually_cubic_difference_relation L (exists_adjoin_generator_smul_sq l) = f l → L.lattice ≤ L'.lattice →
    ∀ z : ℂ, z ∉ L'.lattice →
      period_pair_function L' z = period_pair_function L z *
        RatFunc.eval (RingHom.id ℂ) (shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) z) (rat_func_transform (V.complex_vector_action l (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l))))

def zeta_coordinate_condition : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), eventually_cubic_difference_relation L (exists_adjoin_generator_smul_sq l) = f l → L.lattice ≤ L'.lattice →
    eventually_cubic_difference_relation L' (exists_adjoin_generator_smul_sq l) = g l (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l))

def zeta_weierstrass_condition : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ), eventually_cubic_difference_relation L (exists_adjoin_generator_smul_sq l) = f l →
    L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ →
    L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ →
      valuation_pow_degree_le_of_total_degree_le l (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l)) = M.det.natAbs

def period_matrix_primitive_of_order_bound : Prop :=
  ∀ (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ),
    L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ →
    L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ →
    (∃ w ∈ L'.lattice, ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → M.det.natAbs ≤ k) →
      ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1

def complex_submonoid : Prop := finite_period_kernel_and_rational_eval ∧ zeta_lattice_condition ∧ zeta_coordinate_condition ∧ zeta_weierstrass_condition ∧ period_matrix_primitive_of_order_bound

def zeta_period_condition_2 : Prop :=
  ∀ (L : PeriodPair) (β : ℂ), (∀ z ∈ L.lattice, β * z ∈ L.lattice) → IsIntegral ℤ β

def zeta_period_condition_4 : Prop :=
  ∀ (l : ℂ) (L : PeriodPair), eventually_cubic_difference_relation L (exists_adjoin_generator_smul_sq l) = f l → ∀ β : ℂ, β ≠ 0 →
    (∀ z ∈ L.lattice, β * z ∈ L.lattice) →
    ∃ φ : (MarkedLabel l).toAffine.Point →+ (MarkedLabel l).toAffine.Point,
      (∀ z : ℂ, φ (point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z) = point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (β * z)) ∧
      ∃ a b : ℂ[X], b ≠ 0 ∧
        ∀ (x y : ℂ) (h : (MarkedLabel l).toAffine.Nonsingular x y), b.eval x ≠ 0 →
          ∃ (y' : ℂ) (h' : (MarkedLabel l).toAffine.Nonsingular (a.eval x / b.eval x) y'),
            φ (.some x y h) = .some (a.eval x / b.eval x) y' h'

def algebraic_coordinates_of_torsion_point : Prop :=
  ∀ (l : ℂ), IsAlgebraic ℚ l → ∀ (x y : ℂ) (h : (MarkedLabel l).toAffine.Nonsingular x y),
    addOrderOf (Point.some x y h : (MarkedLabel l).toAffine.Point) ≠ 0 →
      IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y

def has_weierstrass_expansion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l : AlgebraicClosure K), weierstrass_point_condition_2 W l →
    ∀ (ι : AlgebraicClosure K →+* ℂ) (L : PeriodPair), eventually_cubic_difference_relation L (exists_adjoin_generator_smul_sq (ι l)) = f (ι l) →
    ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → (∀ n : ℤ, β ≠ n) → weierstrass_curve_condition_2 W

theorem period_curve_eq_marked_curve (L : PeriodPair) (l : ℂ) (h : eventually_cubic_difference_relation L (exists_adjoin_generator_smul_sq l) = f l) :
    period_weierstrass_curve L (exists_adjoin_generator_smul_sq l) = MarkedLabel l := by
  have h0 := congrArg (Polynomial.eval 0) h
  have h1 := congrArg (Polynomial.eval 1) h
  have hm := congrArg (Polynomial.eval (-1)) h
  simp only [eventually_cubic_difference_relation, f, exists_adjoin_generator_smul_sq, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one] at h0 h1 hm
  simp only [period_weierstrass_curve, MarkedLabel, exists_adjoin_generator_smul_sq, WeierstrassCurve.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · linear_combination (h1 - hm) / 2
  · linear_combination h0

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.U
