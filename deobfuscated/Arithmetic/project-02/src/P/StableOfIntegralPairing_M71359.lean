import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import P.ExistsBoundedCounterexampleCondition_M79665

namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev period_coordinate_space (n : Type) : Type := (n → ℝ) × (n → ℝ)

def is_period_matrix (Ω : Matrix n n ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

noncomputable def complex_phase (t : ℂ) : ℂ := exp (Real.pi * I * t)

def complexify_vector_1 (a : n → ℝ) : n → ℂ := fun i => a i

noncomputable def period_vector (Ω : Matrix n n ℂ) (a : period_coordinate_space n) : n → ℂ :=
  Ω *ᵥ complexify_vector_1 a.1 + complexify_vector_1 a.2

def real_pairing (a b : period_coordinate_space n) : ℝ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def period_lattice_vector (l : (n → ℤ) × (n → ℤ)) : period_coordinate_space n := (fun i => l.1 i, fun i => l.2 i)

def admissible_period_coordinates (a : period_coordinate_space n) : Prop :=
  ∃ (m : ℕ) (l : (n → ℤ) × (n → ℤ)), m ≠ 0 ∧ (m : ℝ) • a = period_lattice_vector l

def period_transformation_law (Ω : Matrix n n ℂ) (k : ℝ) (F : period_coordinate_space n → ℂ) : Prop :=
  ∃ f : (n → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ a,
    F a = complex_phase (k * (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a)) * f (period_vector Ω a)

noncomputable def stable_of_integral_pairing (k : ℝ) (b : period_coordinate_space n) (F : period_coordinate_space n →
    ℂ) (a : period_coordinate_space n) : ℂ := complex_phase (k * real_pairing b a) * F (a + b)

noncomputable def riemann_theta (Ω : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑' l : n → ℤ, complex_phase ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))

noncomputable def theta_value_1 (Ω : Matrix n n ℂ) (a : period_coordinate_space n) : ℂ :=
  complex_phase (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a) * riemann_theta Ω (period_vector Ω a)

noncomputable def residue_period_coordinates {m : ℕ} (b : paired_residue_indices n m) : period_coordinate_space n :=
  (fun i => (b.1 i : ℝ) / m, fun i => (b.2 i : ℝ) / m)

noncomputable def theta_period_value (m : ℕ) (Ω : Matrix n n ℂ) (a : period_coordinate_space n)
    (b : paired_residue_indices n m) : ℂ :=
  stable_of_integral_pairing 1 (residue_period_coordinates b) (theta_value_1 Ω) ((m : ℝ) • a)

noncomputable def theta_term (m : ℕ) (Ω : Matrix n n ℂ) (z : n →
    ℂ) (b : paired_residue_indices n m) : ℂ :=
  complex_phase (complexify_vector_1 (residue_period_coordinates b).1 ⬝ᵥ (period_vector Ω (residue_period_coordinates b) +
    (2 * m : ℂ) • z)) * riemann_theta Ω ((m : ℂ) • z + period_vector Ω (residue_period_coordinates b))

end ExplicitBounds_1.ArithmeticLinearAlgebra

namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

abbrev matrix_parameter_space (n : Type) : Type := (n → ℚ) × (n → ℚ)

def matrix_parameter_pairing (a b : matrix_parameter_space n) : ℚ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def prime_matrix_lattice (n : Type) : AddSubgroup (matrix_parameter_space n) :=
  (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1).prod
    (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1)

def matrix_parameter_of_residues {m : ℕ} (b : paired_residue_indices n m) : matrix_parameter_space n :=
  (fun i => (b.1 i : ℚ) / m, fun i => (b.2 i : ℚ) / m)

def geometric_differential (a : matrix_parameter_space n) : period_coordinate_space n := (fun i => a.1 i, fun i => a.2 i)

structure EvenMatrixThetaRelations (r : ℕ) (e : ℚ → k) (θ : matrix_parameter_space n → k) : Prop where
  add : ∀ s t, e (s + t) = e s * e t
  one : e 1 = -1
  even : ∀ a, θ (-a) = θ a
  eve_101 : ∀ a, ∀ l ∈ prime_matrix_lattice n, θ (a + l) = e (l.1 ⬝ᵥ l.2 + matrix_parameter_pairing a l) * θ a
  exists_shift_norm_prod_ge : ∃ c : paired_residue_indices n r → ℚ, ∀ a : Fin (2 * r) → matrix_parameter_space n,
    r ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b, e (c b + matrix_parameter_pairing (matrix_parameter_of_residues b) (∑ j, a j)) * ∏ i,
        θ (a i + matrix_parameter_of_residues b)

def matrix_parameter_function_condition (r : ℕ) (θ : matrix_parameter_space n → k) : Prop :=
  ∀ a, ∃ b, r • b ∈ prime_matrix_lattice n ∧ θ (a + b) ≠ 0

def residue_matrix_weight (m : ℕ) (e : ℚ → k) (θ : matrix_parameter_space n → k) (a : matrix_parameter_space n) (b : paired_residue_indices n m) :
    k :=
  e (matrix_parameter_pairing (matrix_parameter_of_residues b) (m • a)) * θ (m • a + matrix_parameter_of_residues b)

end ExplicitBounds_1.ArithmeticLinearAlgebra

namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix CategoryTheory MonObj
section
variable {n : Type} [Fintype n] [DecidableEq n]

def period_operator_condition {k : Type} [Field k] (E : ℚ → k) (θ : matrix_parameter_space n → k) (g : k → k) (N : ℕ)
    (U : matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space n) : Prop :=
  (∀ l ∈ prime_matrix_lattice n, U l ∈ prime_matrix_lattice n) ∧ ∀ a, N • a ∈ prime_matrix_lattice n →
    g (θ a) = θ (U a) ∧
    ∀ b, N • b ∈ prime_matrix_lattice n → g (E (matrix_parameter_pairing a b)) = E (matrix_parameter_pairing (U a) (U b))

end

end ExplicitBounds_1.ArithmeticLinearAlgebra

section
open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : padic_galois_group} {e : rational_alg_closure →+* ℂ} {B : ProperIntegralVariety M}
    {w : B.X ⟶ B.X}
  {j : period_coordinate_space (Fin g) →+ variety_base_change B (e.comp (algebraMap M rational_alg_closure))} {σ : RingAut ℂ}

def _root_.ExplicitBounds_1.SchemeDifferential_1.matrix_pair_action {k : Type} [CommRing k] (s : Matrix (Fin g) (Fin g) ℤ)
    (a : (Fin g → k) × (Fin g → k)) :
    (Fin g → k) × (Fin g → k) := (s.map (↑) *ᵥ a.1, sᵀ.map (↑) *ᵥ a.2)

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

def rational_coordinate_condition_2 (e : ℚ → k) : Prop := ∀ m : ℕ, (m : k) ≠ 0 → IsPrimitiveRoot (e (2 / m)) m

end ExplicitBounds_1.ArithmeticLinearAlgebra

namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {e : ℚ → k}
section

theorem eval_bihomogeneous_smul_left {I : Type} {P : MvPolynomial (I ⊕ I) k} {s t : ℕ}
    (h : IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) P (s, t))
    (c : k) (u v : I → k) : eval (Sum.elim (c • u) v) P = c ^ s * eval (Sum.elim u v) P := by
  have key : ∀ m : I ⊕ I →₀ ℕ, (m.prod fun i n => Sum.elim (c • u) v i ^ n) =
      c ^ (Finsupp.weight (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) m).1 *
        m.prod fun i n => Sum.elim u v i ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m m' a b =>
      rw [map_add, Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _, a, b, Prod.fst_add, pow_add]
      ring
    | single s n => rcases s with s | s <;> simp [Finsupp.weight_single, mul_pow]
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := key m
  rw [h (mem_support_iff.1 hm)] at this
  exact (congrArg _ this).trans (mul_left_comm _ _ _)

end

end ExplicitBounds_1.ArithmeticLinearAlgebra
