import Mathlib
import P.EtaleSolution_M71087

noncomputable section
namespace w_arith.D
open NumberField Polynomial

abbrev OrthogonalTripotentDecomposition (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

structure CommonFormallyEtaleHypersurfaceChart (a N : ℕ) (G : (OrthogonalTripotentDecomposition F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

def exists_residue_specialization (G H : (OrthogonalTripotentDecomposition F)[X]) : OrthogonalTripotentDecomposition F := Algebra.norm (OrthogonalTripotentDecomposition F) (AdjoinRoot.mk G H)

def exists_monic_division_degree_bound (i : Fin 2) (G : (OrthogonalTripotentDecomposition F)[X]) : (OrthogonalTripotentDecomposition F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def specialize_bivariate_coeffs_2 (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F) : (OrthogonalTripotentDecomposition F)[X] :=
  C (MvPolynomial.C α) * exists_monic_division_degree_bound 0 G + C (MvPolynomial.C β) * exists_monic_division_degree_bound 1 G + C lam * derivative G

structure Data_1 (a N : ℕ) (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : CommonFormallyEtaleHypersurfaceChart a N G
  homogeneous_pred : lam.IsHomogeneous (a - 1)
  minimal_relation_of_independent_eval : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : OrthogonalTripotentDecomposition F, h ∣ exists_residue_specialization G (derivative G) → h ∣ exists_residue_specialization G (specialize_bivariate_coeffs_2 G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def Smooth_1 (N : ℕ) (G : MvPolynomial (Fin 3) F) : Prop :=
  G.IsHomogeneous N ∧ ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
    ∃ i, MvPolynomial.eval P (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0

def SuperellipticCondition_1 (N m : ℕ) : Prop := 2 ≤ N ∧ ∃ a : ℕ, 3 ≤ a * (N - 1) ∧ (m = a * N ∨ m + 1 = a * N)

end Defs

section number_field_zeta_condition
variable {F : Type} [Field F] [NumberField F]
def hP_1 {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, AbcStatement_1.ht (P.coeff m)
def bivariate_coefficient_height (G : (OrthogonalTripotentDecomposition F)[X]) : ℝ := ∑ i ∈ G.support, hP_1 (G.coeff i)
def hU_1 (f : F[X]) : ℝ := ∑ i ∈ f.support, AbcStatement_1.ht (f.coeff i)
end number_field_zeta_condition

def sharp_mordell_bound_1 (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F), Data_1 a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        AbcStatement_1.ht t ≤ A * (1 + bivariate_coefficient_height G + AbcStatement_1.ht α + AbcStatement_1.ht β + hP_1 lam + Real.log |(discr F : ℝ)|)

def exists_uniform_sharp_mordell_bound : Prop := ∀ a N d : ℕ, ∃ A : ℝ, sharp_mordell_bound_1 a N d A

def independent_sum_pair_condition (exists_preimage_of_mem_degree_zero : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ a N d, sharp_mordell_bound_1 a N d (exists_preimage_of_mem_degree_zero a N d)

def effective_mordell_sharp : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ independent_sum_pair_condition A

def effective_mordell_bound (N m d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      AbcStatement_1.ht t ≤ A * (1 + hU_1 f + Real.log |(discr F : ℝ)|)

def effective_mordell_condition_1 : Prop := ∀ N m d : ℕ, SuperellipticCondition_1 N m → ∃ A : ℝ, effective_mordell_bound N m d A

def effective_mordell_ternary_bound (exists_preimage_of_mem_degree_zero : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ N m d, SuperellipticCondition_1 N m → effective_mordell_bound N m d (exists_preimage_of_mem_degree_zero N m d)

def sharp_mordell_height_condition_1 : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ effective_mordell_ternary_bound A

def uniform_degree_height_bound (N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, Smooth_1 N G → ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 →
      ∀ i j, P i ≠ 0 → AbcStatement_1.ht (P j / P i) ≤ A * (1 + hP_1 G + Real.log |(discr F : ℝ)|)

def coprime_sum_bound_of_prime_divisor_bound : Prop := ∀ N d : ℕ, 4 ≤ N → ∃ A : ℝ, uniform_degree_height_bound N d A

def effective_mordell_binary_bound (exists_preimage_of_mem_degree_zero : ℕ → ℕ → ℕ) : Prop := ∀ N d, 4 ≤ N → uniform_degree_height_bound N d (exists_preimage_of_mem_degree_zero N d)

def uniform_mordell_hypothesis : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ effective_mordell_binary_bound A

end w_arith.D
