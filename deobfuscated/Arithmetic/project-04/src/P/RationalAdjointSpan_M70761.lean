import Mathlib
set_option autoImplicit false
open Polynomial Filter IntermediateField
open scoped ENNReal
noncomputable section
namespace PolynomialExtensions_1
abbrev Alg_100 : Type := AlgebraicClosure ℚ

def embedded_point_condition {k : Type} [Field k] (f : k[X]) : Prop :=
  ∃ p q c : k, (f - C p) * (f - C q) = C c * ((X - C p) * (X - C q)) * derivative f ^ 2

structure IntermediateFieldHeight (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] where
  S : IntermediateField Alg_100 Ω
  K : IntermediateField Alg_100 Ω
  ht : Ω → ℝ≥0∞
  fin : ∀ a ∈ S, ht a ≠ ⊤
  mem_iff_height_zero : ∀ a, a ∈ K ↔ a ∈ S ∧ ht a = 0
  add : ∀ a b, ht (a + b) ≤ ht a + ht b
  mul : ∀ a b, ht (a * b) ≤ ht a + ht b
  inv : ∀ a, ht a⁻¹ = ht a
  rat : ∀ (p q : Polynomial K) (a : Ω), IsCoprime p q → aeval a q ≠ 0 →
    ht (aeval a p / aeval a q) = (max p.natDegree q.natDegree : ℕ) * ht a
  root : ∀ (p : Polynomial Ω) (a : Ω), p.Monic → p.eval a = 0 → ht a ≤ ∑ i ∈ Finset.range p.natDegree, ht (p.coeff i)
  box : ∀ (a b s z : Ω) (m n : ℕ), s ≠ 0 →
    s ∈ Submodule.span K {c | ∃ i ≤ m, ∃ j ≤ n, c = a ^ i * b ^ j} →
    s * z ∈ Submodule.span K {c | ∃ i ≤ m, ∃ j ≤ n, c = a ^ i * b ^ j} → ht z ≤ m * ht a + n * ht b
  exists_glued_residue_data : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → Ω) (g : Ω) (δ : Derivation Alg_100 Ω Ω) (i : ι),
    AlgebraicIndependent Alg_100 y → (∀ j, y j ∈ S) → g ∈ S → IsAlgebraic (adjoin Alg_100 (Set.range y)) g →
    (∀ j, δ (y j) = if j = i then 1 else 0) → ht (δ g) ≤ 2 * (ht g + ∑ j, ht (y j))

structure ThresholdIndexedPath {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (H : IntermediateFieldHeight Ω) where
  f : Alg_100[X]
  two : 2 ≤ f.natDegree
  z : ℕ → Ω
  mem : ∀ a, z a ∈ H.S
  step : ∀ a, aeval (z (a + 1)) f = z a
  pos : H.ht (z 0) ≠ 0

def one_le_inverse_branch_jacobian_bound {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (f : Alg_100[X]) (x : Ω) : Ω :=
  aeval x (derivative^[3] f) / aeval x (derivative f) - 3 / 2 * (aeval x (derivative^[2] f) / aeval x (derivative f)) ^ 2

def polynomial_relation_over (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] {ι : Type} (y : ι → Ω) : Prop :=
  ¬ AlgebraicIndependent K y ∧ ∀ i : ι, AlgebraicIndependent K fun j : {j : ι // j ≠ i} => y j.1

def linear_transform_condition {I ι : Type} (U : Ultrafilter I) (ξ : ι → I → Alg_100) : Prop :=
  ∃ P : MvPolynomial ι Alg_100, P ≠ 0 ∧ ∀ᶠ t in U, MvPolynomial.eval (fun i => ξ i t) P = 0

def mem_of_iterate_smul_relation (f : Alg_100[X]) (x : Alg_100) (n : ℕ) : Alg_100 := (fun a => f.eval a)^[n] x
def algebraic_root_condition (f : Alg_100[X]) (x : Alg_100) : Prop := Function.Injective (mem_of_iterate_smul_relation f x)

def SamePowerClasses {I : Type} (U : Ultrafilter I) (m n : I → ℕ) : Prop :=
  ∃ (a b : ℕ) (c : ℤ), 0 < a ∧ 0 < b ∧ ∀ᶠ t in U, (a : ℤ) * m t - b * n t = c

def Mat_100 {I : Type} (w : I → Alg_100) : Prop :=
  ∃ (r : ℕ) (β : Fin r → Alg_100) (N : I → Fin r → ℤ), (∀ j, β j ≠ 0) ∧ ∀ t, w t = ∏ j, β j ^ N t j

def ComplexPeriodPresentation (f g : Alg_100[X]) : Prop := ∀ (I : Type) (U : Ultrafilter I) (x y : Alg_100) (m n : I → ℕ),
  algebraic_root_condition f x → algebraic_root_condition g y → Tendsto m U atTop → Tendsto n U atTop →
  linear_transform_condition U ![fun t => mem_of_iterate_smul_relation f x (m t), fun t => mem_of_iterate_smul_relation g y (n t)] → SamePowerClasses U m n

def compatible_level_coordinates {ι : Type} (f : ι → Alg_100[X]) : Prop := ∀ (I : Type) (U : Ultrafilter I) (s : Finset ι) (x : ι → Alg_100)
  (n : ι → I → ℕ), (∀ i ∈ s, algebraic_root_condition (f i) (x i) ∧ Tendsto (n i) U atTop) →
  linear_transform_condition U (fun i : {i // i ∈ s} => fun t => mem_of_iterate_smul_relation (f i.1) (x i.1) (n i.1 t)) →
  ∃ s' ⊆ s, (∀ i ∈ s', ∀ j ∈ s', SamePowerClasses U (n i) (n j)) ∧ linear_transform_condition U (fun i : {i // i ∈ s'} => fun t => mem_of_iterate_smul_relation (f i.1) (x i.1) (n i.1 t))
end PolynomialExtensions_1
