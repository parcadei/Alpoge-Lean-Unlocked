module

public import P.ResidueRingMatrixCondition_M21139
public import P.PrimeSetConditionHolds_M58221
public import P.ExistsBranchedFibersAndPullback_M54853
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.AdjointRelationOfTraceSqEq_M13756
public import P.InvFunApplyProjectiveLift_M51185

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

namespace residue_matrix_condition_7

variable {p : ℕ} {σ : Type} [DecidableEq σ]

section h_arg_6051
variable [Fact p.Prime]

def le_span_unique_bounded_vectors (α γ : σ) (y : witt_vector_ring p) : Matrix σ σ (witt_vector_ring p) := 1 + Matrix.single α γ y

theorem character_mul_eq_add [Fintype σ] {α γ : σ} (eva_108 : α ≠ γ) (x y : witt_vector_ring p) : le_span_unique_bounded_vectors α γ x * le_span_unique_bounded_vectors α γ y = le_span_unique_bounded_vectors α γ (x + y) := by
  simp only [le_span_unique_bounded_vectors, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ eva_108.symm, add_zero,
    Matrix.single_add]
  abel

theorem is_unit_of_distinct_indices [Fintype σ] {α γ : σ} (eva_108 : α ≠ γ) (y : witt_vector_ring p) : IsUnit (le_span_unique_bounded_vectors α γ y) :=
  IsUnit.of_mul_eq_one (le_span_unique_bounded_vectors α γ (-y)) (by rw [character_mul_eq_add eva_108, add_neg_cancel, le_span_unique_bounded_vectors, Matrix.single_zero, add_zero])

theorem lifted_basis_of_unit [Fintype σ] {w : Matrix σ σ (witt_vector_ring p)} (h : IsUnit w) : IntegralDifferentialBasis w := by
  have h' := h.map (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)).mapMatrix
  have := Matrix.linearIndependent_rows_of_isUnit h'
  unfold IntegralDifferentialBasis
  convert this using 1
  funext a l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem row_update_matrix_product {α γ : σ} (eva_108 : α ≠ γ) (y : witt_vector_ring p) :
    (1 : Matrix σ σ (witt_vector_ring p)).updateRow α (Pi.single α (1 : witt_vector_ring p) + y • (Pi.single γ (1 : witt_vector_ring p) : σ → witt_vector_ring p)) =
      le_span_unique_bounded_vectors α γ y := by
  refine Matrix.ext fun r c => ?_
  by_cases hr : r = α
  · subst hr
    by_cases hc : c = r
    · subst hc; simp [le_span_unique_bounded_vectors, Matrix.updateRow_apply, eva_108.symm]
    · by_cases hc' : c = γ
      · subst hc'; simp [le_span_unique_bounded_vectors, Matrix.updateRow_apply, hc, Matrix.one_apply_ne eva_108]
      · simp [le_span_unique_bounded_vectors, Matrix.updateRow_apply, hc, hc', Ne.symm hc, Ne.symm hc']
  · simp [le_span_unique_bounded_vectors, Matrix.updateRow_apply, hr, Ne.symm hr]


def elementary_int_matrix (α γ : σ) (c : ℤ) : Matrix σ σ ℤ := 1 + Matrix.single α γ c

theorem map_elementary_int_matrix (α γ : σ) (c : ℤ) :
    (elementary_int_matrix α γ c).map (Int.cast : ℤ → witt_vector_ring p) = le_span_unique_bounded_vectors α γ (c : witt_vector_ring p) := by
  refine Matrix.ext fun r c => ?_
  simp only [elementary_int_matrix, le_span_unique_bounded_vectors, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem elementary_matrix_action_eq_update [Fintype σ] {n : ℕ} (E : σ → characteristic_locus → ZMod (p ^ n)) {α γ : σ} (eva_108 : α ≠ γ) (c : ℕ) :
    (fun β ω => ∑ δ, ((elementary_int_matrix α γ ((p : ℤ) ^ c)) β δ : ZMod (p ^ n)) * E δ ω) =
      Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ c * 1 * E γ ω) := by
  funext β ω
  by_cases hβ : β = α
  · subst hβ
    simp [elementary_int_matrix, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [elementary_int_matrix, hβ, Ne.symm hβ, Matrix.add_apply, Matrix.one_apply]

theorem kronecker_norm_antitone {n : ℕ} (b : Fin n → ℝ≥0) {l l' : ℕ} (h : l ≤ l') : norm_kronecker_eq_mul b l' ≤ norm_kronecker_eq_mul b l := by
  unfold norm_kronecker_eq_mul
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | omega

def witt_matrix_update (γ : σ) (s : witt_vector_ring p) (w : Matrix σ σ (witt_vector_ring p)) : Matrix σ σ (witt_vector_ring p) :=
  Matrix.of fun r c => (if r = γ then s else 1) * w r c

theorem is_unit_witt_matrix_update [Fintype σ] (γ : σ) {s : witt_vector_ring p} (hs : IsUnit s) {w : Matrix σ σ (witt_vector_ring p)} (hw : IsUnit w) :
    IsUnit (witt_matrix_update γ s w) := by
  have e : witt_matrix_update γ s w = Matrix.diagonal (fun r => if r = γ then s else 1) * w := by
    refine Matrix.ext fun r c => ?_
    simp [witt_matrix_update, Matrix.diagonal_mul]
  rw [e]
  refine IsUnit.mul ((Matrix.isUnit_diagonal).2 (Pi.isUnit_iff.2 fun r => ?_)) hw
  split_ifs
  · exact hs
  · exact isUnit_one

theorem elementary_witt_conjugation {α γ : σ} (eva_108 : α ≠ γ) (t : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) (z : witt_vector_ring p) :
    scale_witt_column γ t (witt_matrix_update γ (WittVector.teichmuller p ((t⁻¹ : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) : PrimeLocalAnalysis.padic_matrix_set_transform p)) (le_span_unique_bounded_vectors α γ z)) =
      le_span_unique_bounded_vectors α γ (z * WittVector.teichmuller p (t : PrimeLocalAnalysis.padic_matrix_set_transform p)) := by
  have ht : WittVector.teichmuller p (t : PrimeLocalAnalysis.padic_matrix_set_transform p) * WittVector.teichmuller p ((t⁻¹ : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) : PrimeLocalAnalysis.padic_matrix_set_transform p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [Units.val_inv_eq_inv_val] at ht
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr
      simp only [scale_witt_column, witt_matrix_update, le_span_unique_bounded_vectors, Matrix.of_apply, Matrix.add_apply, Matrix.single_apply, ite_true, eva_108,
        false_and, ite_false, add_zero, Matrix.one_apply_eq, mul_one, Units.val_inv_eq_inv_val]
      exact ht
    · by_cases h_loc_11880 : r = α
      · subst h_loc_11880; simp [scale_witt_column, witt_matrix_update, le_span_unique_bounded_vectors, Matrix.single_apply, hr, mul_comm]
      · simp [scale_witt_column, witt_matrix_update, le_span_unique_bounded_vectors, Matrix.single_apply, hr, Ne.symm h_loc_11880, Matrix.one_apply_ne hr]
  · by_cases hr : r = γ
    · subst hr; simp [scale_witt_column, witt_matrix_update, le_span_unique_bounded_vectors, Matrix.single_apply, hc, Ne.symm hc, Matrix.one_apply_ne (Ne.symm hc)]
    · simp [scale_witt_column, witt_matrix_update, le_span_unique_bounded_vectors, Matrix.single_apply, hc, Ne.symm hc, hr]

theorem teichmuller_matrix_update (γ : σ) (t : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) :
    scale_witt_column γ t (1 : Matrix σ σ (witt_vector_ring p)) = witt_matrix_update γ (WittVector.teichmuller p (t : PrimeLocalAnalysis.padic_matrix_set_transform p)) 1 := by
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr; simp [scale_witt_column, witt_matrix_update]
    · simp [scale_witt_column, witt_matrix_update, hr, Matrix.one_apply_ne hr]
  · by_cases hr : r = c
    · subst hr; simp [scale_witt_column, witt_matrix_update, hc]
    · simp [scale_witt_column, witt_matrix_update, hc, Matrix.one_apply_ne hr]

end h_arg_6051

section Rule
variable [Fact p.Prime] [Fintype σ]
variable [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {ξ : local_measure_index W n}

theorem xi_invariant_under_witt_update (hU : indexed_prime_residue_condition ξ) (E : σ → characteristic_locus → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (γ : σ) {s : witt_vector_ring p}
    (hs : IsUnit s) {w : Matrix σ σ (witt_vector_ring p)} (hE : siegel_uniformization_1 fun ω β => E β ω) (hw : IsUnit w) :
    ξ E (witt_matrix_update γ s w) a = ξ E w a :=
  hU E w a (fun r => if r = γ then s else 1) hE (lifted_basis_of_unit hw) fun r => by
    split_ifs
    · exact hs
    · exact isUnit_one

theorem residue_tail_bound (lim : prime_measure_square_corner_bounds) (hξ : SumUniformizationConditions ζ ξ) (hU : indexed_prime_residue_condition ξ) (a : σ × Fin n → ℝ≥0) {α γ : σ}
    (eva_108 : α ≠ γ) (i : ℕ) (h_loc_9611 : ∀ m, norm_kronecker_eq_mul (fun j => a (α, j)) (m + i) ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) m) (k : ℕ) :
    ∀ j, n ≤ j + k → ∀ (E : σ → characteristic_locus → ZMod (p ^ n)) (χ : witt_vector_ring p), (siegel_uniformization_1 fun ω β => E β ω) →
      ξ E (le_span_unique_bounded_vectors α γ ((p : witt_vector_ring p) ^ (i + j) * χ)) a = ζ E a := by
  induction k with
  | zero =>
    intro j hj E χ hE
    rw [hξ.congr E _ 1 a hE (lifted_basis_of_unit (is_unit_of_distinct_indices eva_108 _)) ?_, hξ.base E a hE]
    intro r c
    have e : le_span_unique_bounded_vectors α γ ((p : witt_vector_ring p) ^ (i + j) * χ) r c - (1 : Matrix σ σ (witt_vector_ring p)) r c =
        Matrix.single α γ ((p : witt_vector_ring p) ^ (i + j) * χ) r c := by
      simp [le_span_unique_bounded_vectors]
    rw [e, Matrix.single_apply]
    split_ifs
    · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
    · exact dvd_zero _
  | succ k ih =>
    intro j hj E χ hE
    obtain ⟨t, χ', hχ'⟩ := prime_set_condition_holds p 1 χ
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hχ'
    have hχ : χ = WittVector.teichmuller p (t 0) + p * χ' := by rw [← hχ']; ring1
    by_cases h0 : t 0 = 0
    · have e : (p : witt_vector_ring p) ^ (i + j) * χ = (p : witt_vector_ring p) ^ (i + (j + 1)) * χ' := by
        rw [hχ, h0, WittVector.teichmuller_zero]; ring1
      rw [e]
      exact ih (j + 1) (by omega) E χ' hE
    set u : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ := Units.mk0 (t 0) h0
    set s : witt_vector_ring p := WittVector.teichmuller p ((u⁻¹ : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) : PrimeLocalAnalysis.padic_matrix_set_transform p)
    have polynomial_criterion_of_level_bounds : WittVector.teichmuller p (u : PrimeLocalAnalysis.padic_matrix_set_transform p) * s = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hs : IsUnit s := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact polynomial_criterion_of_level_bounds)
    set z : witt_vector_ring p := (p : witt_vector_ring p) ^ (i + j) + (p : witt_vector_ring p) ^ (i + (j + 1)) * (χ' * s)
    have hz : z * WittVector.teichmuller p (u : PrimeLocalAnalysis.padic_matrix_set_transform p) = (p : witt_vector_ring p) ^ (i + j) * χ := by
      rw [hχ]
      have hts' := polynomial_criterion_of_level_bounds
      simp only [u, Units.val_mk0] at hts'
      simp only [z, u, Units.val_mk0]
      linear_combination ((p : witt_vector_ring p) ^ (i + (j + 1)) * χ') * hts'
    have hF := elementary_matrix_action_eq_update (p := p) E eva_108 (i + j)
    have hle_121 : siegel_uniformization_1 fun ω β => ∑ δ, ((elementary_int_matrix α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω := by
      have hF' : ∀ β ω, ∑ δ, ((elementary_int_matrix α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω =
          Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ (i + j) * 1 * E γ ω) β ω := fun β ω =>
        congrFun (congrFun hF β) ω
      simp only [hF']
      convert ResidueIntegration_1.siegel_uniformization_unit_shear hE eva_108 isUnit_one ((p : ZMod (p ^ n)) ^ (i + j) * 1) using 3
      simp [Function.update_apply]
    have h_le_6124 : ∀ m, norm_kronecker_eq_mul (fun l => a (α, l)) (m + (i + j)) ≤ norm_kronecker_eq_mul (fun l => a (γ, l)) m := fun m =>
      (kronecker_norm_antitone _ (by omega)).trans (h_loc_9611 m)
    have hmid : ξ E (le_span_unique_bounded_vectors α γ z) a = ζ E a := by
      have e : le_span_unique_bounded_vectors α γ z = le_span_unique_bounded_vectors α γ ((p : witt_vector_ring p) ^ (i + (j + 1)) * (χ' * s)) *
          (elementary_int_matrix α γ ((p : ℤ) ^ (i + j))).map (Int.cast : ℤ → witt_vector_ring p) := by
        have hz' : (p : witt_vector_ring p) ^ (i + (j + 1)) * (χ' * s) + (((p : ℤ) ^ (i + j) : ℤ) : witt_vector_ring p) = z := by
          simp only [z]; push_cast; ring
        rw [map_elementary_int_matrix, character_mul_eq_add eva_108, hz']
      rw [e, ← hξ.pull E _ _ a hE hle_121 (lifted_basis_of_unit (is_unit_of_distinct_indices eva_108 _)),
        ih (j + 1) (by omega) _ (χ' * s) hle_121, hF, hξ.finite_polynomial_system_estimate E a α γ (i + j) 1 eva_108 hE h_le_6124]
    obtain ⟨N, -, hN⟩ := hξ.witt_transform_of_linear_independent E γ hE
    have hA := hN (witt_matrix_update γ s (le_span_unique_bounded_vectors α γ z)) a u (lifted_basis_of_unit (is_unit_witt_matrix_update γ hs (is_unit_of_distinct_indices eva_108 z)))
    beta_reduce at hA
    rw [elementary_witt_conjugation eva_108, hz, xi_invariant_under_witt_update hU E a γ hs hE (is_unit_of_distinct_indices eva_108 z), hmid] at hA
    have hB := hN (1 : Matrix σ σ (witt_vector_ring p)) a u (lifted_basis_of_unit isUnit_one)
    beta_reduce at hB
    rw [teichmuller_matrix_update, xi_invariant_under_witt_update hU E a γ (IsUnit.of_mul_eq_one _ polynomial_criterion_of_level_bounds) hE isUnit_one,
      hξ.base E a hE] at hB
    exact (lim p W.M _).2.1 _ _ hA hB

end Rule

end residue_matrix_condition_7

open residue_matrix_condition_7 in
theorem residue_matrix_condition_holds_7 : residue_matrix_condition_7 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hξ _ hU σ _ _ E a α γ i χ eva_108 hE h_loc_9611
  rw [row_update_matrix_product eva_108]
  simpa using residue_tail_bound lim hξ hU a eva_108 i h_loc_9611 n 0 (by omega) E χ hE


end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
