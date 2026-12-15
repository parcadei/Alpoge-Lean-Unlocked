module
public import Mathlib

@[expose] public section

noncomputable section

namespace w_arith.witt_homogeneous_certificate.operator_compatibility

open MvPolynomial

def homogeneous_mem_span_of_trivial_common_zero (q m N : ℕ) : Prop :=
  ∀ (ι K : Type) [Fintype ι] [Field K] [Infinite K] (f : ι → MvPolynomial (Fin q) K),
    (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (f a) = 0) → t = 0) →
    ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ Ideal.span (Set.range f)

def polynomial_parameter_condition_3 (q m N : ℕ) : Prop :=
  ∀ (ι K : Type) [Fintype ι] [Field K] [Infinite K] (f : ι → MvPolynomial (Fin (q + 1)) K),
    (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin (q + 1) → AlgebraicClosure K, (∀ a, aeval t (f a) = 0) → t = 0) →
    (∃ a, (f a).coeff (Finsupp.single 0 m) = 1) →
    ∀ g : MvPolynomial (Fin (q + 1)) K, g.IsHomogeneous N → g ∈ Ideal.span (Set.range f)

def matrix_substitution_1 {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun i => ∑ j, C (A i j) * X j

def eliminate_variable {K : Type} [Field K] {q : ℕ} (m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K) : MvPolynomial (Fin q) K :=
  (finSuccEquiv K q f).resultant (finSuccEquiv K q g) m m

def homogeneous_polynomial_condition : Prop := ∀ m, homogeneous_mem_span_of_trivial_common_zero 0 m 1

def mv_polynomial_degree_condition : Prop := ∀ q N, homogeneous_mem_span_of_trivial_common_zero (q + 1) 0 N

def homogeneous_ideal_degree_mono : Prop :=
  ∀ (K : Type) [Field K] (q N N' : ℕ) (J : Ideal (MvPolynomial (Fin q) K)), N ≤ N' →
    (∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ J) →
    ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N' → g ∈ J

def linear_substitution_comp : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K),
    matrix_substitution_1 B (matrix_substitution_1 A f) = matrix_substitution_1 (A * B) f ∧ matrix_substitution_1 1 f = f ∧
    (∀ m, f.IsHomogeneous m → (matrix_substitution_1 A f).IsHomogeneous m) ∧
    (∀ (L : Type) [Field L] [Algebra K L] (t : Fin n → L),
      aeval t (matrix_substitution_1 A f) = aeval (fun i => ∑ j, algebraMap K L (A i j) * t j) f) ∧
    (∀ (m : ℕ) (h : 0 < n), f.IsHomogeneous m →
      (matrix_substitution_1 A f).coeff (Finsupp.single ⟨0, h⟩ m) = eval (fun i => A i ⟨0, h⟩) f)

def polynomial_coefficient_hypothesis : Prop := linear_substitution_comp → ∀ q m N, polynomial_parameter_condition_3 q m N → homogeneous_mem_span_of_trivial_common_zero (q + 1) m N

def resultant_mem_span : Prop :=
  ∀ (K : Type) [Field K] (q m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K), 0 < m → f.IsHomogeneous m →
    g.IsHomogeneous m → rename Fin.succ (eliminate_variable m f g) ∈ Ideal.span {f, g}

def resultant_is_homogeneous : Prop :=
  ∀ (K : Type) [Field K] (q m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K), f.IsHomogeneous m →
    g.IsHomogeneous m → (eliminate_variable m f g).IsHomogeneous (m * m)

def resultant_zero_lifts : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [IsAlgClosed L] [Algebra K L] (q m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K),
    0 < m → f.IsHomogeneous m → f.coeff (Finsupp.single 0 m) = 1 → g.IsHomogeneous m → ∀ t : Fin q → L,
    aeval t (eliminate_variable m f g) = 0 → ∃ T : L, aeval (Fin.cons T t) f = 0 ∧ aeval (Fin.cons T t) g = 0

def exceptional_grid_density : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (ι : Type) [Fintype ι] (m : ℕ) (s : Fin (m + 1) ↪ K)
    (c : Finset (ι → L)), c.card ≤ m → 0 ∉ c → ∃ u : ι → Fin (m + 1), ∀ w ∈ c, ∑ a, algebraMap K L (s (u a)) * w a ≠ 0

def homogeneous_division : Prop :=
  ∀ (K : Type) [Field K] (q m D : ℕ) (f g : MvPolynomial (Fin (q + 1)) K), 0 < m → m ≤ D → f.IsHomogeneous m →
    f.coeff (Finsupp.single 0 m) = 1 → g.IsHomogeneous D →
    ∃ (h : MvPolynomial (Fin (q + 1)) K) (r : Fin m → MvPolynomial (Fin q) K), (∀ j, (r j).IsHomogeneous (D - j)) ∧
      g = h * f + ∑ j : Fin m, X 0 ^ (j : ℕ) * rename Fin.succ (r j)

def binary_form_condition_2 : Prop :=
  homogeneous_ideal_degree_mono → resultant_mem_span → resultant_is_homogeneous → resultant_zero_lifts → exceptional_grid_density → homogeneous_division →
    ∀ q m N, 0 < m → 0 < N → homogeneous_mem_span_of_trivial_common_zero q (m ^ 2) N → polynomial_parameter_condition_3 q m (N + m - 1)

end w_arith.witt_homogeneous_certificate.operator_compatibility
