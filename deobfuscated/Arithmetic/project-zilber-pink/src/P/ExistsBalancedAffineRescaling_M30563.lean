module

public import P.LocalValuationTransfer_M87689
public import P.ExistsHermitianQuadraticPotential_M37047
import P.FieldRangeLeOfRatiosGenerate_M65961

@[expose] public section

open Finset

namespace Ari_102

namespace finite_index_family_2.PrimeIdealModel
variable {g m : ℕ}

theorem dist_le_sum_abs_coordinates (a b : double_block_equiv) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_abs (a 0 - b 0), sq_abs (a 1 - b 1),
    mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

theorem abs_residue_block_le_two (s : EquivariantResidueModel g) (i : Fin 2) : |residue_block_equiv_1 s i| ≤ 2 := FiniteEnumeration_6.abs_residue_block_le_two s i

theorem abs_frame_block_le_two (e : PairedFrameCondition g) (i : Fin 2) : |block_equiv_of_measure e i| ≤ 2 :=
  FiniteEnumeration_6.abs_frame_block_le_two e i

theorem abs_marked_residue (s : EquivariantResidueModel g) (l : MarkedLabel) :
    |residue_block_equiv_1 s 0 - block_equiv_of_measure (marked_residue_condition s l) 0| + |residue_block_equiv_1 s 1 - block_equiv_of_measure (marked_residue_condition s l) 1| = 1 / g := by
  obtain ⟨i, b⟩ := l
  rw [FiniteEnumeration_6.residue_block_equiv_eq_mid s i, FiniteEnumeration_6.residue_block_face_eq, FiniteEnumeration_6.abs_coordinate_sub_eq]
  cases b <;> simp [FiniteEnumeration_6.mid_sub_left, FiniteEnumeration_6.mid_sub_right]

theorem abs_ball_block_equiv_le (p : FiniteSetWithZeroAndFinset m) (i : Fin 2) : |ball_block_equiv p i| ≤ 2 := by
  show |(p i : ℝ) / m - 2| ≤ 2
  have h : (p i : ℝ) ≤ 4 * m := by exact_mod_cast Nat.lt_succ_iff.1 (p i).2
  have h4 : (p i : ℝ) / m ≤ 4 := div_le_of_le_mul₀ (by positivity) (by norm_num) h
  exact abs_le.2 ⟨by linarith [show 0 ≤ (p i : ℝ) / m by positivity], by linarith⟩

theorem ball_block_equiv_corners (hm : 0 < m) (a b : Bool) :
    ball_block_equiv (idempotent_glue_mul m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i; fin_cases i <;> cases a <;> cases b <;> simp [ball_block_equiv, idempotent_glue_mul, hm'] <;> norm_num

def exists_balanced_affine_rescaling (m : ℕ) : FiniteSetWithZeroAndFinset m := fun _ => ⟨2 * m, by omega⟩

theorem dist_center_le_four (hm : 0 < m) {d : FiniteSetWithZeroAndFinset m → FiniteSetWithZeroAndFinset m → ℝ} (hd : finite_ball_distance_condition d) (p : FiniteSetWithZeroAndFinset m) :
    d (exists_balanced_affine_rescaling m) p ≤ 4 := by
  refine (hd _ _ fun a b h => ?_).trans ((dist_le_sum_abs_coordinates _ _).trans ?_)
  · have h0 := congrFun (Prod.ext_iff.1 h).1 0
    cases a <;> simp [exists_balanced_affine_rescaling, idempotent_glue_mul, Fin.ext_iff] at h0 <;> omega
  · have hm' : (m : ℝ) ≠ 0 := by positivity
    have h0 : ∀ i, ball_block_equiv (exists_balanced_affine_rescaling m) i = 0 := fun i => by
      show (((2 * m : ℕ) : ℝ)) / m - 2 = 0
      field_simp; push_cast; ring
    rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [abs_ball_block_equiv_le p 0, abs_ball_block_equiv_le p 1]

private theorem idempotent_glue_mul_injective (hm : 0 < m) {a b a' b' : Bool} (h : idempotent_glue_mul m a b = idempotent_glue_mul m a' b') :
    a = a' ∧ b = b' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [idempotent_glue_mul, Fin.ext_iff] at h0 h1 ⊢ <;> omega

private theorem dist_le_four_of_shared_coordinate (hm : 0 < m) {d : FiniteSetWithZeroAndFinset m → FiniteSetWithZeroAndFinset m → ℝ} (hd : finite_ball_distance_condition d)
    {a b a' b' : Bool} (h : a = a' ∨ b = b') : d (idempotent_glue_mul m a b) (idempotent_glue_mul m a' b') ≤ 4 := by
  refine (hd _ _ fun c e h' => ?_).trans ((dist_le_sum_abs_coordinates _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    obtain ⟨rfl, rfl⟩ := idempotent_glue_mul_injective hm h1
    obtain ⟨rfl, rfl⟩ := idempotent_glue_mul_injective hm h2
    cases a <;> cases b <;> simp at h
  · rw [ball_block_equiv_corners hm, ball_block_equiv_corners hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h <;> norm_num

theorem tensor_metric_bound (hm : 0 < m) (F : MonotoneTensorFunctional (FiniteSetWithZeroAndFinset m)) (hd : finite_ball_distance_condition F.d) :
    ball_distance_bound F.d ≤ 8 * √2 := by
  have q := F.exists_hermitian_quadratic_potential (idempotent_glue_mul m true true) (idempotent_glue_mul m true false) (idempotent_glue_mul m false false)
    (idempotent_glue_mul m false true)
  have sq : ∀ {a b a' b' : Bool}, (a = a' ∨ b = b') →
      F.d (idempotent_glue_mul m a b) (idempotent_glue_mul m a' b') ^ 2 ≤ 4 ^ 2 := fun h =>
    pow_le_pow_left₀ (F.degree_nonneg_of_frame _ _) (dist_le_four_of_shared_coordinate hm hd h) 2
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  unfold ball_distance_bound
  nlinarith [sq (a := true) (b := true) (a' := true) (b' := false) (Or.inl rfl),
    sq (a := true) (b := false) (a' := false) (b' := false) (Or.inr rfl),
    sq (a := false) (b := false) (a' := false) (b' := true) (Or.inl rfl),
    sq (a := false) (b := true) (a' := true) (b' := true) (Or.inr rfl),
    sq_nonneg (F.d (idempotent_glue_mul m true true) (idempotent_glue_mul m false false)
      - F.d (idempotent_glue_mul m true false) (idempotent_glue_mul m false true))]

end finite_index_family_2.PrimeIdealModel

end Ari_102
