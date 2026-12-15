module
public import P.CosetPolynomialFamily_M87410
public import P.ExistsChartForParameterFiber_M91011

@[expose] public section

noncomputable section

namespace w_arith.AmpleCotangent_1.DifferentialCoordinateSystem

open AbcStatement_1 MvPolynomial Module

structure FieldTuple (R : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  x : Fin (R + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ i, x i ≠ 0
  integral_comparison_eq : IntermediateField.adjoin ℚ (Set.range x) = ⊤

attribute [instance] FieldTuple.field FieldTuple.charZero

variable {R : ℕ}

def FieldTuple.witt_growth_condition (Q : FieldTuple R) {F : Type} [Field F] [CharZero F] (T : Set (Fin (R + 1) → F)) :
    Prop :=
  ∀ G : MvPolynomial (Fin (R + 1)) ℚ, (∀ v ∈ T, aeval v G = 0) → aeval Q.x G = 0

def FieldTuple.point_set_condition (Q : FieldTuple R) {F : Type} [Field F] [CharZero F] (T : Set (Fin (R + 1) → F)) :
    Prop :=
  ∀ A : Subalgebra ℚ Q.K, A.FG → ∀ hA : ∀ i, Q.x i ∈ A,
    {v ∈ T | ¬ ∃ φ : A →ₐ[ℚ] F, ∀ i, φ ⟨Q.x i, hA i⟩ = v i}.Finite

def FieldTuple.unit_torsion_decomposition (Q : FieldTuple R) (n : ℕ) (aev_100 : Basis (Fin n) Q.K (Derivation ℚ Q.K Q.K)) : Pair where
  K := Q.K
  M := R
  x := Q.x
  x_zero := Q.x_zero
  x_ne := Q.x_ne
  integral_comparison_eq := Q.integral_comparison_eq
  n := n
  aev_100 := aev_100
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def pow_dvd_of_mem_sup_span {K : Type} [Field K] [CharZero K] {ι : Type} {n k : ℕ} (x : ι → K) (aev_100 : Fin n → Derivation ℚ K K)
    (e : Fin k → ι) (I : Fin (n + 1) → Fin k) : K :=
  augmented_minor (x ∘ e) (fun j i => aev_100 j (x (e i))) I

def exists_realization_with_prescribed_basis {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : Fin (k + 2) → F :=
  Fin.cons (α := fun _ => F) 1 (Fin.snoc (α := fun _ => F) z θ)

def embed_fin_add_two {k : ℕ} (l : Fin k) : Fin (k + 2) := l.castSucc.succ

theorem realization_coordinate {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) (l : Fin k) :
    exists_realization_with_prescribed_basis z θ (embed_fin_add_two l) = z l := by
  simp [exists_realization_with_prescribed_basis, embed_fin_add_two]

theorem realization_zero {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : exists_realization_with_prescribed_basis z θ 0 = 1 := by
  simp [exists_realization_with_prescribed_basis]

theorem realization_last {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : exists_realization_with_prescribed_basis z θ (Fin.last (k + 1)) = θ := by
  rw [← Fin.succ_last]
  simp [exists_realization_with_prescribed_basis]

end w_arith.AmpleCotangent_1.DifferentialCoordinateSystem
