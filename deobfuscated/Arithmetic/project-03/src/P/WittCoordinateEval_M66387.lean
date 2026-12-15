module
public import P.PolynomialExpressionBoundMapOfMonomial_M56476

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.exists_symplectic_action_with_shift.Core (MonicPlaneModel)

section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

def theta_function_transform (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) : AnalyticCoordinateData K (m + 1) ι :=
  (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => m + 1) K) (ρ i)).coeff j

def eval_relation_term (x : WittCoordinateLift p ι Ω) (v : RelationTerm fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2

def witt_coordinate_eval_2 (T : Finset ι) (x : WittCoordinateLift p ι Ω) :
    AnalyticCoordinateData K (m + 1) ι →ₐ[K] MvPolynomial (RelationTerm fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (eval_relation_term (m := m) x v) else X v
end Defs

def polynomial_system_condition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : WittCoordinateLift p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (theta_function_transform (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j

def exists_multiplier_mem_span_of_witt_eval : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : WittCoordinateLift p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (AnalyticCoordinateData K (m + 1) ι)) (f : AnalyticCoordinateData K (m + 1) ι) (s : MvPolynomial (RelationTerm fun _ : ι => m + 1) Ω),
    eval (eval_relation_term x) s ≠ 0 →
    s * witt_coordinate_eval_2 T x f ∈ Ideal.span (witt_coordinate_eval_2 T x '' G) →
    ∃ s' : AnalyticCoordinateData K (m + 1) ι, ev K (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G

def multivariate_condition_of_system_and_relation : Prop := polynomial_system_condition_3 → exists_multiplier_mem_span_of_witt_eval → substitution_condition_of_polynomial_frame

end w_arith.V.CoprimeSumHypotheses
