import P.WittSubstitutionBound_M03862
import P.ConstantMemFiltration_M66720
import P.TotalDegreePderivLeOfLeSucc_M03744

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)
open PolynomialRelations_6

private theorem sum_coordinate_weights_eq_weight {p : ℕ} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : Mat_100 fun _ : ι => m + 1) :
    ∑ l, exists_ring_maps_with_nilpotent_images p I l = Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) I := by
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem twice_sum_refinements_le_index {p : ℕ} {m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (hΓ : 2 * m + 2 ≤ Γ) (I : Mat_100 fun _ : κ => m + 1) : 2 * ∑ k, exists_ring_maps_with_nilpotent_images p I k ≤ index p m Γ I := by
  rw [sum_coordinate_weights_eq_weight, index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

theorem polynomial_system_property_holds : witt_span_bound_of_phase_action := by
  intro special_linear hSub p _ m Γ θ c k K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ x v A w I' I hΓ hk hρ hx hI
  rw [witt_coordinate_evaluation_formula ρ x v A I' I]
  refine atlas_coefficient_bound ρ x v A _ _ _ fun d hd => ⟨⟨witt_substitution_bound hSub hΓ ρ x v A I' I d hd,
    phase_action_substitution hSub ρ x v A I' I d hd⟩, witt_matrix_lift_bound special_linear hSub w ρ x v A I' I d
      (by omega) hρ hx ?_⟩
  have h1 := witt_substitution_bound hSub hΓ ρ x v A I' I d hd
  have h2 := phase_action_substitution hSub ρ x v A I' I d hd
  have h3 := twice_sum_refinements_le_index (p := p) hΓ I
  have h4 := twice_sum_refinements_le_index (p := p) hΓ I'
  rw [sum_coordinate_weights_eq_weight] at h4
  have h5 := Finset.sum_compl_add_sum A (fun a => exists_ring_maps_with_nilpotent_images p I a)
  have abv_100 : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  generalize (θ + 1) * p ^ m = B at hI abv_100
  generalize k * p ^ m = C at abv_100 ⊢
  omega

end w_arith.FixedDegree_1
