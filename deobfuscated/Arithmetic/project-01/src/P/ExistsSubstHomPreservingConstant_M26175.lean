import P.ExistsCompatibleActionOfFixes_M94097
import P.BranchedFiberData_M63081
import P.ReductionNeZeroOfEven_M89814

namespace DualLieFrames.T

open CategoryTheory AlgebraicGeometry Matrix int_106 ComplexArithmetic.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : Equ_100} {e : Alg_100 →+* ℂ} {B : Abe_100 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ PairedCoreHypotheses.WittCoordinateLift B (e.comp (algebraMap M Alg_100))} {σ : RingAut ℂ}
namespace GeometricMatrix

open ComplexArithmetic.K.AdjointGeneratingTriple
variable {τ : RingAut ℂ} {a a' a'' b b' : V (Fin g)} {n : ℕ}

theorem exists_lattice_repr_of_mem : a ∈ BranchedFiberData g ↔ ∃ l, exists_kernel_vector_or_bounded_multiplier l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' exists_kernel_vector_or_bounded_multiplier fun _ _ => weierstrass_p_add _ _).range.closure_eq a :)

noncomputable def polynomial_sum_range_bound (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem series_eval_pair_mem (i) : polynomial_sum_range_bound g i ∈ BranchedFiberData g := by
  rcases i with i | i
  · exact exists_lattice_repr_of_mem.2 ⟨(Pi.single i 1, 0), by rw [lattice_embedding_basis]; ext j <;> simp [polynomial_sum_range_bound]⟩
  · exact exists_lattice_repr_of_mem.2 ⟨(0, Pi.single i 1), by rw [embedding_single_eq]; ext j <;> simp [polynomial_sum_range_bound]⟩

theorem gluing_degree_le_low {G : AddSubgroup (V (Fin g))} (h : ∀ i, polynomial_sum_range_bound g i ∈ G) : BranchedFiberData g ≤ G := fun a ha => by
  obtain ⟨l, rfl⟩ := exists_lattice_repr_of_mem.1 ha
  rw [← (polynomial_sum_range_bound g).sum_repr (exists_kernel_vector_or_bounded_multiplier l)]
  refine sum_mem fun i _ => ?_
  rcases i with i | i
  · simpa [polynomial_sum_range_bound, exists_kernel_vector_or_bounded_multiplier, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inl i)) (l.1 i)
  · simpa [polynomial_sum_range_bound, exists_kernel_vector_or_bounded_multiplier, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inr i)) (l.2 i)

theorem finite_evaluation_iff_lift_map_eq (hσ : ∀ z ∈ M, σ (e z) = e z) :
    FiniteEvaluationScheme j σ a a' ↔ PairedCoreHypotheses.WittCoordinateLift.map B _ (embedding_comp_fixed hσ) (j a) = j a' :=
  ⟨fun k => PairedCoreHypotheses.WittCoordinateLift.ext k, fun k => congrArg PairedCoreHypotheses.WittCoordinateLift.derivation_compatibility_of_realizations k⟩

variable (j) in
def Int (A : LinearMap.BilinForm ℝ (V (Fin g))) : Prop :=
  ∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, A a b = n

noncomputable def exists_subst_hom_preserving_constant (g : ℕ) : LinearMap.BilinForm ℝ (V (Fin g)) :=
  LinearMap.mk₂ ℝ (fun a b => 16 * sym a b) (fun _ _ _ => by rw [sym_add_left_2, mul_add])
    (fun _ _ _ => by rw [sym_smul_left, mul_left_comm, smul_eq_mul])
    (fun _ _ _ => by rw [sym_add_right_1, mul_add])
    fun _ _ _ => by rw [sym_smul_right_2, mul_left_comm, smul_eq_mul]

variable {A A' : LinearMap.BilinForm ℝ (V (Fin g))}

theorem ext_of_scaled_pairings {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ i i', A (m • polynomial_sum_range_bound g i) (m • polynomial_sum_range_bound g i') = A' (m • polynomial_sum_range_bound g i) (m • polynomial_sum_range_bound g i')) : A = A' :=
  LinearMap.ext_basis (polynomial_sum_range_bound g) (polynomial_sum_range_bound g) fun i i' => by
    have := k i i'
    simp only [map_nsmul, LinearMap.smul_apply] at this
    exact nsmul_right_injective m0 (nsmul_right_injective m0 this)

end GeometricMatrix

end DualLieFrames.T
