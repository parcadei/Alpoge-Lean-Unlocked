import Mathlib

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open Module
open scoped Classical

variable {k A V B ι : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V] {r : ℕ}

def linear_map_condition (E : A →ₗ[k] V) : Prop := Module.Finite k (LinearMap.range E)

def endomorphism_trace (E : End k A) : k :=
  LinearMap.trace k (LinearMap.range E) (E.restrict fun x _ => LinearMap.mem_range_self E x)

def linear_section_condition (p : A →ₗ[k] V) (s : V →ₗ[k] A) : Prop := linear_map_condition (.id - s ∘ₗ p) ∧ linear_map_condition (.id - p ∘ₗ s)

def endomorphism_pairing (p : A →ₗ[k] V) (s : V →ₗ[k] A) (T : End k A) (U : End k V) : k :=
  endomorphism_trace ((.id - s ∘ₗ p) ∘ₗ T) + endomorphism_trace (p ∘ₗ T ∘ₗ s - U)

def polynomial_family_relation_of_det_bound (j : ℕ) : ℤ := -((j : ℤ) + 1)

def integer_index_transform (n : ℤ) : ℤ := 6 * n ^ 2 - 6 * n + 1

variable (k A B) in
structure DerivationEmbeddingInvariance where
  c : B → ℤ → A →ₗ[k] k
  t : B → ℤ → A
  fin : ∀ f, (Function.support fun x : B × ℕ => c x.1 (polynomial_family_relation_of_det_bound x.2) f).Finite
  dual : ∀ β i j, c β i (t β j) = if i = j then 1 else 0

namespace DerivationEmbeddingInvariance
variable (Y : DerivationEmbeddingInvariance k A B)

def cont_diff_and_polynomial_of_linear_generators : A →ₗ[k] B × ℕ →₀ k where
  toFun f := .ofSupportFinite _ (Y.fin f)
  map_add' f g := by ext x; simp [Finsupp.ofSupportFinite_coe]
  map_smul' a f := by ext x; simp [Finsupp.ofSupportFinite_coe]

theorem coordinate_apply_eq_c (f : A) (x : B × ℕ) : Y.cont_diff_and_polynomial_of_linear_generators f x = Y.c x.1 (polynomial_family_relation_of_det_bound x.2) f := rfl

def G (β : B) (i : ℤ) (f : A) : Prop := ∀ l < i, Y.c β l f = 0

def m (T : End k A) (β : B) (j l : ℤ) : k := Y.c β j (T (Y.t β l))

def eval_sum_elim_eq_algebra_map_mul (T : End k A) : End k (B × ℕ →₀ k) :=
  Finsupp.linearCombination k fun x => (Y.cont_diff_and_polynomial_of_linear_generators (T (Y.t x.1 (polynomial_family_relation_of_det_bound x.2)))).filter fun y => y.1 = x.1

def local_component_lifting (s : (B × ℕ →₀ k) →ₗ[k] A) (T : End k A) : k := endomorphism_pairing Y.cont_diff_and_polynomial_of_linear_generators s T (Y.eval_sum_elim_eq_algebra_map_mul T)

def SupportedCountingFunction (T : End k A) (D : Finset B) (N : ℕ) : Prop :=
  (∀ β i f, Y.G β i f → Y.G β (i - N) (T f)) ∧ ∀ β ∉ D, ∀ f, Y.G β 0 f → Y.G β 0 (T f)

structure TensorDensityOperator (n : ℤ) (T : End k A) (α : B → ℤ → k) : Prop where
  indicator_transform_at_six : ∃ D N, Y.SupportedCountingFunction T D N
  entry : ∀ β j l, Y.m T β j l = α β (j - l + 1) * ((l + n * (j - l + 1) : ℤ) : k)
  fin : (Function.support fun x : B × ℕ => α x.1 (polynomial_family_relation_of_det_bound x.2)).Finite

structure PoleBoundData (n : ℤ) (Non_101 : Finset B) (Γ : Submodule k A) (π : ι → B) (D : Finset ι) (e : ι → ℕ → A)
    (q : Fin r → A) : Prop where
  pos : 1 ≤ n
  inj : Set.InjOn π D
  off : ∀ x ∈ D, π x ∉ Non_101
  low : ∀ f, (∀ β ∈ Non_101, Y.G β (1 - n) f) → f ∈ Γ
  up : ∀ f ∈ Γ, ∀ β ∈ Non_101, Y.G β (-n) f
  free : LinearIndependent k q
  span : ∀ f, f ∈ Submodule.span k (Set.range q) ↔ f ∈ Γ ∧ ∀ β ∉ Non_101, Y.G β 0 f
  pole : ∀ x ∈ D, ∀ j, e x j ∈ Γ ∧ ∀ β ∉ Non_101, ∀ i, Y.c β (polynomial_family_relation_of_det_bound i) (e x j) = if β = π x ∧ i = j then 1 else 0
  approx : ∀ v : B × ℕ →₀ k, ∃ f, ∀ y : B × ℕ, y.1 ∉ D.image π → Y.cont_diff_and_polynomial_of_linear_generators f y = v y

end DerivationEmbeddingInvariance

def automorphy_factor_action (α α' : B → ℤ → k) : k := ∑ᶠ x : B × ℕ,
  ((x.2 : k) ^ 3 - x.2) * (α x.1 (1 - x.2) * α' x.1 (1 + x.2) - α' x.1 (1 - x.2) * α x.1 (1 + x.2))

def finite_expansion_condition (c : ι → ℤ → A → k) (T : A → A) (n : ℤ) (a : ι → k) (D : Finset ι) (N : ℕ) (e : ι → ℕ → A)
    (q : Fin r → A) (τ : k) : Prop := ∃ m : Matrix (Fin r) (Fin r) k,
  (∀ i, T (q i) = ∑ j, m i j • q j + ∑ x ∈ D, ∑ j ∈ Finset.range N, c x (polynomial_family_relation_of_det_bound j) (T (q i)) • e x j) ∧
    τ = m.trace + ∑ x ∈ D, ∑ j ∈ Finset.range N, (c x (polynomial_family_relation_of_det_bound j) (T (e x j)) - a x * ((polynomial_family_relation_of_det_bound j + n : ℤ) : k))

def independent_mod_submodule (k : Type) {A : Type} [Field k] [AddCommGroup A] [Module k A] {r : ℕ} (q : Fin r → A)
    (W : Submodule k A) : Prop := LinearIndependent k q ∧ Submodule.span k (Set.range q) = W

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
