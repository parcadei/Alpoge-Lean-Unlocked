module

public import P.LocalValuationTransfer_M87689
public import P.ExistsHermitianQuadraticPotential_M37047

@[expose] public section

open Finset

namespace Ari_102

namespace finite_index_family_2.PrimeIdealModel
variable {g m : ℕ}

theorem dist_le_sum_abs_coordinates (a b : double_block_equiv) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

private theorem abs_normalized_shift_le {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 2 * g) : |-1 + x / g| ≤ 2 := by
  have h1 : 0 ≤ x / g := by positivity
  have h2 : x / g ≤ 2 := div_le_of_le_mul₀ (Nat.cast_nonneg g) zero_le_two h
  rw [abs_le]
  constructor <;> linarith

private theorem twice_index_add_one_le (j : Fin g) : 2 * (j : ℝ) + 1 ≤ 2 * g := by
  have : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.2
  linarith

theorem abs_residue_block_le_two (s : EquivariantResidueModel g) (i : Fin 2) : |residue_block_equiv_1 s i| ≤ 2 :=
  abs_normalized_shift_le (by positivity) (twice_index_add_one_le (s i))

theorem abs_frame_block_le_two (e : PairedFrameCondition g) (i : Fin 2) : |block_equiv_of_measure e i| ≤ 2 := by
  have h : (e.2.1 : ℝ) ≤ g := by exact_mod_cast e.2.1.is_le
  simp only [block_equiv_of_measure]
  split_ifs
  · exact abs_normalized_shift_le (by positivity) (by linarith)
  · exact abs_normalized_shift_le (by positivity) (twice_index_add_one_le e.2.2)

theorem abs_marked_residue (s : EquivariantResidueModel g) (l : MarkedLabel) :
    |residue_block_equiv_1 s 0 - block_equiv_of_measure (marked_residue_condition s l) 0| + |residue_block_equiv_1 s 1 - block_equiv_of_measure (marked_residue_condition s l) 1| = 1 / g := by
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  have fwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * (x + 1) / g| = 1 / g := fun x => by
    rw [abs_sub_comm, ← abs_of_nonneg hg]; congr 1; ring
  have bwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * x / g| = 1 / g := fun x => by
    rw [← abs_of_nonneg hg]; congr 1; ring
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> simp [residue_block_equiv_1, block_equiv_of_measure, marked_residue_condition, -one_div, fwd, bwd]

theorem abs_ball_block_equiv_le (p : FiniteSetWithZeroAndFinset m) (i : Fin 2) : |ball_block_equiv p i| ≤ 2 := by
  have h : (p i : ℝ) ≤ 4 * m := by exact_mod_cast (p i).is_le
  have h1 : 0 ≤ (p i : ℝ) / m := by positivity
  have h2 : (p i : ℝ) / m ≤ 4 := div_le_of_le_mul₀ (Nat.cast_nonneg m) zero_le_four h
  simp only [ball_block_equiv]
  rw [abs_le]
  constructor <;> linarith

theorem ball_block_equiv_corners (hm : 0 < m) (a b : Bool) :
    ball_block_equiv (idempotent_glue_mul m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have : (m : ℝ) ≠ 0 := by positivity
  ext i
  fin_cases i <;> cases a <;> cases b <;> simp [ball_block_equiv, idempotent_glue_mul, this] <;> norm_num

def exists_balanced_affine_rescaling (m : ℕ) : FiniteSetWithZeroAndFinset m := fun _ => ⟨2 * m, by omega⟩

theorem dist_center_le_four (hm : 0 < m) {d : FiniteSetWithZeroAndFinset m → FiniteSetWithZeroAndFinset m → ℝ} (hd : finite_ball_distance_condition d) (p : FiniteSetWithZeroAndFinset m) : d (exists_balanced_affine_rescaling m) p ≤ 4 := by
  have h0 : ∀ i, ball_block_equiv (exists_balanced_affine_rescaling m) i = 0 := fun i => by
    have : (m : ℝ) ≠ 0 := by positivity
    simp [ball_block_equiv, exists_balanced_affine_rescaling, this]
  refine (hd _ _ fun a b h => ?_).trans ((dist_le_sum_abs_coordinates _ _).trans ?_)
  · have := congrArg (fun exists_coordinate_slice_degree_lt_three => (exists_coordinate_slice_degree_lt_three.1 0 : ℕ)) h
    cases a <;> simp [exists_balanced_affine_rescaling, idempotent_glue_mul] at this <;> omega
  · rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [abs_ball_block_equiv_le p 0, abs_ball_block_equiv_le p 1]

private theorem idempotent_glue_mul_injective (hm : 0 < m) {a b a' b' : Bool} (h : idempotent_glue_mul m a b = idempotent_glue_mul m a' b') : a = a' ∧ b = b' := by
  have h0 := congrArg (fun p => (p 0 : ℕ)) h
  have h1 := congrArg (fun p => (p 1 : ℕ)) h
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [idempotent_glue_mul] at h0 h1 ⊢ <;> omega

private theorem dist_le_four_of_shared_coordinate (hm : 0 < m) {d : FiniteSetWithZeroAndFinset m → FiniteSetWithZeroAndFinset m → ℝ} (hd : finite_ball_distance_condition d) {a b a' b' : Bool}
    (h : a = a' ∨ b = b') : d (idempotent_glue_mul m a b) (idempotent_glue_mul m a' b') ≤ 4 := by
  refine (hd _ _ fun a₀ b₀ h₀ => ?_).trans ((dist_le_sum_abs_coordinates _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h₀
    obtain ⟨rfl, rfl⟩ := idempotent_glue_mul_injective hm h1
    obtain ⟨rfl, rfl⟩ := idempotent_glue_mul_injective hm h2
    simp at h
  · rw [ball_block_equiv_corners hm, ball_block_equiv_corners hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h ⊢ <;> norm_num

theorem tensor_metric_bound (hm : 0 < m) (F : MonotoneTensorFunctional (FiniteSetWithZeroAndFinset m)) (hd : finite_ball_distance_condition F.d) : ball_distance_bound F.d ≤ 8 * √2 := by
  have sq : ∀ {a b a' b' : Bool}, a = a' ∨ b = b' → F.d (idempotent_glue_mul m a b) (idempotent_glue_mul m a' b') ^ 2 ≤ 4 ^ 2 := fun h =>
    pow_le_pow_left₀ (F.degree_nonneg_of_frame ..) (dist_le_four_of_shared_coordinate hm hd h) 2
  have hq := F.exists_hermitian_quadratic_potential (idempotent_glue_mul m true true) (idempotent_glue_mul m true false) (idempotent_glue_mul m false false) (idempotent_glue_mul m false true)
  have h1 := sq (a := true) (b := true) (a' := true) (b' := false) (.inl rfl)
  have h2 := sq (a := true) (b := false) (a' := false) (b' := false) (.inr rfl)
  have h3 := sq (a := false) (b := false) (a' := false) (b' := true) (.inl rfl)
  have h4 := sq (a := false) (b := true) (a' := true) (b' := true) (.inr rfl)
  unfold ball_distance_bound
  generalize F.d (idempotent_glue_mul m true true) (idempotent_glue_mul m false false) = x at hq ⊢
  generalize F.d (idempotent_glue_mul m true false) (idempotent_glue_mul m false true) = y at hq ⊢
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg (x - y)]

end finite_index_family_2.PrimeIdealModel

end Ari_102
