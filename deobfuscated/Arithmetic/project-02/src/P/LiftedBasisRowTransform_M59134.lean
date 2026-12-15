import P.PrimeCongruenceCondition_M78966

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace modular_prime_congruence_condition

variable {p : ℕ} [Fact p.Prime]

theorem lifted_basis_row_transform {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : witt_vector_ring p) {M : Matrix σ A (witt_vector_ring p)} (hM : IntegralDifferentialBasis M) :
    IntegralDifferentialBasis (paired_row_transform top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold IntegralDifferentialBasis at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → PrimeLocalAnalysis.padic_matrix_set_transform p := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, paired_row_transform, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum, apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

def witt_row_transform_1 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : witt_vector_ring p) (w : Matrix σ A (witt_vector_ring p))
    (S : Finset B) : Matrix σ A (witt_vector_ring p) :=
  fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0

theorem witt_row_transform_eq_paired {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : witt_vector_ring p) (w : Matrix σ A (witt_vector_ring p))
    (S : Finset B) : witt_row_transform_1 top bot t w S = paired_row_transform (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [witt_row_transform_1, paired_row_transform]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]

theorem lifted_basis_witt_row_transform {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : witt_vector_ring p) {w : Matrix σ A (witt_vector_ring p)} (hw : IntegralDifferentialBasis w)
    (S : Finset B) : IntegralDifferentialBasis (witt_row_transform_1 top bot t w S) := by
  rw [witt_row_transform_eq_paired]
  refine lifted_basis_row_transform ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) = Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)

theorem witt_row_transform_insert {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : witt_vector_ring p) (w : Matrix σ A (witt_vector_ring p)) {S : Finset B} {β : B}
    (hβ : β ∉ S) : witt_row_transform_1 top bot t w (insert β S) =
      (witt_row_transform_1 top bot t w S).updateRow (top β)
        (witt_row_transform_1 top bot t w S (top β) + ((p : witt_vector_ring p) ^ 0 * t) • witt_row_transform_1 top bot t w S (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [witt_row_transform_1, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]

theorem witt_matrix_local_measure_bound [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ξ : local_measure_index W n}
    {κ : ℝ} {ζ : IndependentSum W n} (hR : SumPullbackCompatibility ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (top bot : B → σ) (t : witt_vector_ring p)
    (b : σ × Fin n → ℝ≥0) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (hw : IntegralDifferentialBasis w)
    (hinj : Function.Injective (Sum.elim top bot)) (hb : ∀ β j, b (top β, j) = b (bot β, j)) :
    ξ Z (paired_row_transform top bot t w) b = ξ Z w b := by
  classical
  have key : ∀ S : Finset B, ξ Z (witt_row_transform_1 top bot t w S) b = ξ Z w b := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; ext α l; simp [witt_row_transform_1]
    | insert β S hβ ih =>
      have eva_108 : top β ≠ bot β := fun h => Sum.inl_ne_inr (hinj h)
      rw [witt_row_transform_insert hinj t w hβ, hR.finite_polynomial_system_estimate Z _ b (top β) (bot β) 0 t eva_108 int_109 (lifted_basis_witt_row_transform hinj t hw S)
        (fun m => by simp only [add_zero, hb]; exact le_rfl), ih]
  have hu : paired_row_transform top bot t w = witt_row_transform_1 top bot t w Finset.univ := by
    ext α l
    simp only [paired_row_transform, witt_row_transform_1]
  rw [hu]
  exact key _

end modular_prime_congruence_condition

theorem modular_prime_criterion : modular_prime_congruence_condition := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b int_109 hw hinj hb
  have h_loc_20222 : ∀ t, ξ Z (paired_row_transform top bot t w) b = ξ Z w b := fun t =>
    modular_prime_congruence_condition.witt_matrix_local_measure_bound hR Z w top bot t b int_109 hw hinj hb
  have hm : weighted_edge_functional κ top bot b = 0 := by
    unfold weighted_edge_functional
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [hb, sub_self]
  refine ⟨PrimeLocalAnalysis.weighted_order_bound.frobenius_transcendence_condition _, ?_, ?_, ?_⟩
  · rw [weighted_atlas_transform.TranscendentalParameter.recover_lattice_coordinate, h_loc_20222]
  · exact Eventually.of_forall fun t => by rw [weighted_atlas_transform.TranscendentalParameter.recover_lattice_coordinate, h_loc_20222]
  · simp only [h_loc_20222, hm, weighted_atlas_transform.TranscendentalParameter.single_depth_eq_pairing, weighted_atlas_transform.TranscendentalParameter.coefficient_bound_of_algebraic_independence, weighted_atlas_transform.TranscendentalParameter.specialization_relation_vanishes, ENNReal.toReal_zero, sub_zero, le_refl]

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
