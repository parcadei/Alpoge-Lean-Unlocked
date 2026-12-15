module
public import P.AbcPolynomialBound_M44426

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

section h_arg_11467

variable {K : Type} [Field K] {k r : ℕ}

def prod_units_zpow (γ : Fin k → Kˣ) (n : Fin k → ℤ) : Kˣ := ∏ i, γ i ^ n i

def torus_fourier_sum (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (n : Fin k → ℤ) : K :=
  ∑ j, a j * (prod_units_zpow (β j) n : K)

def normalized_unit_products (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r)) (j₀ : Fin r) (n : Fin k → ℤ) :
    Fin r → K :=
  fun j => if j ∈ I then ((prod_units_zpow (β j) n / prod_units_zpow (β j₀) n : Kˣ) : K) else 1

def lattice_function_condition_1 (f : (Fin k → ℤ) → K) : Prop :=
  ∃ (r : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ), ∀ n, f n = torus_fourier_sum a β n

end h_arg_11467

def lattice_set_condition {k : ℕ} (E : Set (Fin k → ℤ)) : Prop :=
  ∃ (m : ℕ) (c : Fin m → Fin k → ℤ) (H : Fin m → AddSubgroup (Fin k → ℤ)),
    E = {x | ∃ l, x - c l ∈ H l}

def finite_family_additive_condition {ι R : Type} [AddCommMonoid R] (y : ι → R) (I : Finset ι) : Prop :=
  2 ≤ I.card ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0 ∧ ∀ J ⊂ I, J.Nonempty → ∑ i ∈ J, y i ≠ 0

def mixed_linear_system {s L D : ℕ} (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ) (n : Fin s → ℕ) (z : Fin D → ℤ) : Prop :=
  ∀ r, ∑ i, C r i * (q i : ℤ) ^ n i + ∑ d, C' r d * z d = b r

def matrix_entry_bound_2 (L H : ℕ) : ℕ := L.factorial * (H + 1) ^ L

def unit_product_matrix_height_bound (L H : ℕ) : ℕ := (L + 1) * matrix_entry_bound_2 L H * (H + 1)

def matrix_growth_bound (A : ℕ → ℕ) (s : ℕ) : ℕ := ∑ m ∈ Finset.range (s + 1), A m

def unit_product_matrix_size_bound (A : ℕ → ℕ) (s G P : ℕ) : ℕ :=
  (2 * G ^ (s + 1) * P ^ (s + 1)) ^ matrix_growth_bound A s * G

def polynomial_family_degree (A : ℕ → ℕ) (s L H : ℕ) : ℕ :=
  matrix_entry_bound_2 L H + (matrix_entry_bound_2 L H).factorial + (s + 2) * unit_product_matrix_size_bound A s (unit_product_matrix_height_bound L H) (H + 1)

def polynomial_family_height_budget (A : ℕ → ℕ) (s L H : ℕ) : ℕ := (H + 1) + s * (H + 1) * (H + 1) ^ polynomial_family_degree A s L H

def linear_system_bound (A : ℕ → ℕ) (s L D H : ℕ) : ℕ :=
  polynomial_family_degree A s L H + matrix_entry_bound_2 L H +
    L * matrix_entry_bound_2 L H * (polynomial_family_height_budget A s L H + D * (H + 1) * matrix_entry_bound_2 L H)

section h_arg_6051

variable {K : Type} [Field K] {N k : ℕ}

def matrix_constraint (A : Matrix (Fin N) (Fin N) K) : Prop :=
  ∃ (P : (Matrix (Fin N) (Fin N) K)ˣ) (μ : Fin N → K),
    A = (P : Matrix (Fin N) (Fin N) K) * Matrix.diagonal μ *
      ((P⁻¹ : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K)

def matrix_power_product (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ) (n : Fin k → ℤ) : Matrix (Fin N) (Fin N) K :=
  B 0 * (List.ofFn fun i : Fin k =>
    ((A i ^ n i : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) * B i.succ).prod

end h_arg_6051

end w_arith.Roth_1.Subspace_1
