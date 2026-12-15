import P.PowerSeriesEvaluationCondition_M24435
import P.DistLeOfRareResidueError_M20503

set_option autoImplicit false
namespace PolynomialMethods.lattice_hermite_polynomial
open Matrix MvPolynomial
theorem regular_matrix_degree_bound {k σ μ ν : Type} [Field k] [Fintype σ] [Fintype ν] {R b : ℕ} {M : Matrix μ ν (MvPolynomial σ k)} (l : 16 ≤ R)
    (h1 : Fintype.card σ ≤ R) (h2 : FinitelyGeneratedRelAlgClosedBase R M) (h3 : ∀ i j, (M i j).totalDegree ≤ R) (e : ack 5 R ≤ b) :
    (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {y | M *ᵥ y = 0 ∧ ∀ j, (y j).totalDegree ≤ b}) ∧
    ∀ x d, (∀ i, ((M *ᵥ x) i).totalDegree ≤ d) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j, (y j).totalDegree ≤ b * (d + 1) :=
  have o := (hb_le_ack h1 le_rfl l).trans e
  (mem_span_bounded_linear_family h1 h2 h3).imp (fun h x z => Submodule.span_mono (fun _ y => And.intro y.1 fun j => (y.2 j).trans o) (h x z))
    fun h x d z => (h x d z).imp fun _ y => ⟨y.1, fun j => (y.2 j).trans (Nat.mul_le_mul_right _ o)⟩
theorem norm_pairing_le_of_orthogonal : K.polynomial_matrix_kernel_and_preimage_bounds := fun _ _ _ _ _ _ _ R M b h1 h2 h3 =>
  regular_matrix_degree_bound (le_trans (by norm_num) b) h1 (regular_function_field_of_card_le_1 h2 M) h3 (ack_mono_left R (by norm_num : 5 ≤ 6))

end PolynomialMethods.lattice_hermite_polynomial
