module

public import P.LocalValuationTransfer_M87689

@[expose] public section

open Finset

namespace Ari_102.finite_index_family_2.FiniteEnumeration_6

noncomputable def field_range_le_of_ratios_generate (i : Fin 2) (x y : ℝ) : double_block_equiv := WithLp.toLp 2 fun j => if j = i then x else y

theorem abs_pair_coordinate_le_two (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) :
    |field_range_le_of_ratios_generate i x y j| ≤ 2 := by
  simp only [field_range_le_of_ratios_generate, PiLp.toLp_apply]; split_ifs <;> assumption

theorem abs_coordinate_sub_eq (i : Fin 2) (x x' y : ℝ) :
    |field_range_le_of_ratios_generate i x y 0 - field_range_le_of_ratios_generate i x' y 0| + |field_range_le_of_ratios_generate i x y 1 - field_range_le_of_ratios_generate i x' y 1| = |x - x'| := by
  fin_cases i <;> simp [field_range_le_of_ratios_generate]

theorem dist_eq_sqrt_sum_sq (i : Fin 2) (x y x' y' : ℝ) :
    dist (field_range_le_of_ratios_generate i x y) (field_range_le_of_ratios_generate i x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  fin_cases i <;> simp [field_range_le_of_ratios_generate, Real.dist_eq, sq_abs, add_comm]

theorem abs_sub_fst_le_dist (i : Fin 2) (x y x' y' : ℝ) : |x - x'| ≤ dist (field_range_le_of_ratios_generate i x y) (field_range_le_of_ratios_generate i x' y') := by
  rw [dist_eq_sqrt_sum_sq]; exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem dist_le_sum_abs_sub (i : Fin 2) (x y x' y' : ℝ) :
    dist (field_range_le_of_ratios_generate i x y) (field_range_le_of_ratios_generate i x' y') ≤ |x - x'| + |y - y'| := by
  rw [dist_eq_sqrt_sum_sq, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs (x - x'), sq_abs (y - y'), abs_nonneg (x - x'), abs_nonneg (y - y'),
    mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]

theorem dist_coordinate_map_le (i : Fin 2) {x x' : ℝ} (y y' : ℝ) (hx : 1 / 2 ≤ |x - x'|) :
    dist (field_range_le_of_ratios_generate i x y) (field_range_le_of_ratios_generate i x' y') ≤ |x - x'| + (y - y') ^ 2 := by
  rw [dist_eq_sqrt_sum_sq, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs (x - x'), mul_nonneg (sub_nonneg.2 hx) (sq_nonneg (y - y')),
    sq_nonneg ((y - y') ^ 2)]

variable {g m h : ℕ}

noncomputable def exists_mul_representative (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

theorem abs_representative_le_two {n : ℕ} (hn : n ≤ g) : |exists_mul_representative g n| ≤ 2 := by
  have : (n : ℝ) ≤ g := by exact_mod_cast hn
  have : 2 * (n : ℝ) / g ≤ 2 := div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  rw [exists_mul_representative, abs_le]; constructor <;> linarith [show 0 ≤ 2 * (n : ℝ) / g by positivity]

theorem abs_mid_le_two (n : Fin g) : |mid g n| ≤ 2 := by
  have : ((n : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast n.isLt
  have : (2 * ((n : ℕ) : ℝ) + 1) / g ≤ 2 :=
    div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  rw [mid, abs_le]; constructor <;> linarith [show 0 ≤ (2 * ((n : ℕ) : ℝ) + 1) / g by positivity]

theorem mid_sub_left (g n : ℕ) : mid g n - exists_mul_representative g n = 1 / g := by
  simp only [mid, exists_mul_representative]; ring

theorem mid_sub_right (g n : ℕ) : mid g n - exists_mul_representative g (n + 1) = -(1 / g) := by
  simp only [mid, exists_mul_representative]; push_cast; ring

theorem scaled_grid_coordinate_eq (hh : 0 < h) (a : ℕ) : exists_mul_representative (2 * m * h) (a * h) = a / m - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [exists_mul_representative]
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  simp only [exists_mul_representative]; push_cast; field_simp; ring

theorem midpoint_offset_mem_interval (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hpos := n.pos
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hd : ((n : ℕ) : ℝ) = h * (n.divNat : ℕ) + ((n : ℕ) % h : ℕ) := by
    rw [Fin.coe_divNat]; exact_mod_cast (Nat.div_add_mod _ _).symm
  have hr : (((n : ℕ) % h : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Nat.mod_lt _ hh
  have h_loc_23855 : (0 : ℝ) < m := by exact_mod_cast hm
  have h_loc_4606 : (0 : ℝ) < h := by exact_mod_cast hh
  have key : mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) =
      (2 * (((n : ℕ) % h : ℕ) : ℝ) + 1) / (2 * m * h) := by
    rw [mid, hd]; push_cast; field_simp; ring
  rw [key, Set.mem_Icc]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) h_loc_23855]
  nlinarith [mul_le_mul_of_nonneg_left hr h_loc_23855.le]

def differential_height_of_lattice_pairs (i : Fin 2) (x r : Fin g) : EquivariantResidueModel g := fun j => if j = i then x else r

@[simp] theorem pair_apply_self (i : Fin 2) (x r : Fin g) : differential_height_of_lattice_pairs i x r i = x := by
  simp [differential_height_of_lattice_pairs]

@[simp] theorem pair_apply_rev (i : Fin 2) (x r : Fin g) : differential_height_of_lattice_pairs i x r i.rev = r := by
  fin_cases i <;> rfl

theorem coarsen_lattice_pair {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) :
    one_le_valuation_of_integral_ratios (differential_height_of_lattice_pairs i x r) = differential_height_of_lattice_pairs i x.divNat r.divNat := by
  funext j; simp only [one_le_valuation_of_integral_ratios, differential_height_of_lattice_pairs]; split_ifs <;> rfl

theorem sum_residue_model_eq_double_sum (i : Fin 2) (f : EquivariantResidueModel g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (differential_height_of_lattice_pairs i x r) := by
  have hs : ∀ s : EquivariantResidueModel g, differential_height_of_lattice_pairs i (s i) (s i.rev) = s := fun s => by
    funext j; fin_cases i <;> fin_cases j <;> rfl
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun s : EquivariantResidueModel g => (s i.rev, s i), fun p => differential_height_of_lattice_pairs i p.2 p.1, hs,
    fun p => by simp⟩ _ _ fun s => congrArg f (hs s).symm

theorem residue_block_equiv_eq_mid (s : EquivariantResidueModel g) (i : Fin 2) :
    residue_block_equiv_1 s = field_range_le_of_ratios_generate i (mid g (s i)) (mid g (s i.rev)) := by
  simp only [residue_block_equiv_1, field_range_le_of_ratios_generate, mid]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> simp

theorem measure_grid_point_eq (e : PairedFrameCondition g) : block_equiv_of_measure e = field_range_le_of_ratios_generate e.1 (exists_mul_representative g e.2.1) (mid g e.2.2) := rfl

theorem residue_block_face_eq (s : EquivariantResidueModel g) (i : Fin 2) (b : Bool) :
    block_equiv_of_measure (marked_residue_condition s (i, b)) = field_range_le_of_ratios_generate i (exists_mul_representative g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by
  cases b <;> simp [measure_grid_point_eq, marked_residue_condition]

theorem abs_residue_block_le_two (s : EquivariantResidueModel g) (j : Fin 2) : |residue_block_equiv_1 s j| ≤ 2 :=
  abs_mid_le_two (s j)

theorem abs_frame_block_le_two (e : PairedFrameCondition g) (j : Fin 2) : |block_equiv_of_measure e j| ≤ 2 := by
  rw [measure_grid_point_eq]
  exact abs_pair_coordinate_le_two _ (abs_representative_le_two (Nat.lt_succ_iff.mp e.2.1.isLt)) (abs_mid_le_two _) j

theorem reversed_index_shift_bound (α : EquivariantResidueModel (2 * m)) (i : Fin 2) (b : Bool) : ball_block_equiv (target α (i, b)) =
    field_range_le_of_ratios_generate i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (α 0).pos; omega)
  simp only [ball_block_equiv, field_range_le_of_ratios_generate, target]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp <;> field_simp <;> ring

theorem ball_block_equiv_split (e : Moc_101 (2 * m)) :
    ball_block_equiv (split_weight_coordinates e) = field_range_le_of_ratios_generate e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  obtain ⟨i, b, r⟩ := e
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := r.pos; omega)
  simp only [ball_block_equiv, field_range_le_of_ratios_generate, split_weight_coordinates]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp <;> field_simp <;> ring

theorem block_equiv_local_transfer (e : Moc_101 g) :
    block_equiv_of_measure (measure_condition_of_local_transfer e) = field_range_le_of_ratios_generate e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  obtain ⟨i, b, r⟩ := e
  have hg : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.pos.ne'
  rw [measure_grid_point_eq]
  cases b <;> simp [measure_condition_of_local_transfer, exists_mul_representative, mul_div_assoc, hg] <;> norm_num

theorem transfer_block_distance_le (e : Moc_101 (2 * m * h)) :
    dist (block_equiv_of_measure (measure_condition_of_local_transfer e)) (ball_block_equiv (split_weight_coordinates (rescale_ultrascale e))) ≤ 1 / m := by
  obtain ⟨i, b, r⟩ := e
  rw [block_equiv_local_transfer, ball_block_equiv_split]
  refine (dist_le_sum_abs_sub _ _ _ _ _).trans ?_
  have := midpoint_offset_mem_interval r
  have key : |mid (2 * m * h) r - (((r.divNat : ℕ) : ℝ) / m - 1)| ≤ 1 / m := by
    rw [abs_of_nonneg this.1]; exact this.2
  cases b <;> simpa [rescale_ultrascale] using key

theorem target_block_distance_le (s : EquivariantResidueModel (2 * m * h)) (l : MarkedLabel) :
    |dist (residue_block_equiv_1 s) (ball_block_equiv (target (one_le_valuation_of_integral_ratios s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  obtain ⟨hu0, hu1⟩ := midpoint_offset_mem_interval (s i)
  obtain ⟨height_cons_one_le_sum, hv1⟩ := midpoint_offset_mem_interval (s i.rev)
  have hσ : (if b then 1 else -1 : ℝ) = 1 ∨ (if b then 1 else -1 : ℝ) = -1 := by cases b <;> simp
  rw [residue_block_equiv_eq_mid s i, reversed_index_shift_bound, abs_le]
  simp only [one_le_valuation_of_integral_ratios]
  generalize (if b then 1 else -1 : ℝ) = σ at *
  generalize mid (2 * m * h) (s i) = x at *
  generalize (((s i).divNat : ℕ) : ℝ) / m - 1 = x' at *
  have : 2 / (m : ℝ) = 2 * (1 / m) := by ring
  refine ⟨le_trans ?_ (sub_le_sub_right (abs_sub_fst_le_dist ..) 1),
    (sub_le_sub_right (dist_le_sum_abs_sub ..) 1).trans ?_⟩ <;> try rw [abs_of_nonneg height_cons_one_le_sum]
  all_goals rcases abs_cases (x - (x' + σ)) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;>
    rcases hσ with rfl | rfl <;> linarith

theorem mid_block_equiv_formula (hm : 2 ≤ m) (i : Fin 2) (b : Bool) (a : Fin (2 * m))
    (r : Fin (2 * m * h)) :
    1 / m - 1 / m ^ 2 ≤ (if b then 1 else -1 : ℝ) *
      (dist (field_range_le_of_ratios_generate i (exists_mul_representative (2 * m * h) (a * h)) (mid (2 * m * h) r))
          (ball_block_equiv (target (differential_height_of_lattice_pairs i a r.divNat) (i, b))) -
        dist (field_range_le_of_ratios_generate i (exists_mul_representative (2 * m * h) ((a + 1) * h)) (mid (2 * m * h) r))
          (ball_block_equiv (target (differential_height_of_lattice_pairs i a r.divNat) (i, b)))) := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by have := r.pos; simp [h0] at this
  have hμ : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  have hμ0 : 0 ≤ 1 / (m : ℝ) := by positivity
  obtain ⟨height_cons_one_le_sum, hv1⟩ := midpoint_offset_mem_interval r
  have hsq := pow_le_pow_left₀ height_cons_one_le_sum hv1 2
  rw [scaled_grid_coordinate_eq hh, scaled_grid_coordinate_eq hh, reversed_index_shift_bound, pair_apply_self, pair_apply_rev, Nat.cast_succ, add_div,
    add_sub_right_comm, ← one_div_pow]
  generalize 1 / (m : ℝ) = μ at *
  generalize ((a : ℕ) : ℝ) / m - 1 = x
  cases b
  · rw [if_neg Bool.false_ne_true, neg_one_mul, neg_sub]
    refine le_trans ?_ (sub_le_sub (abs_sub_fst_le_dist ..) (dist_coordinate_map_le _ _ _ ?_)) <;>
      simp only [add_sub_add_left_eq_sub, sub_add_cancel_left, sub_neg_eq_add, neg_neg, abs_one,
        abs_of_nonneg (by linarith : 0 ≤ μ + 1)] <;> linarith
  · rw [if_pos rfl, one_mul]
    refine le_trans ?_ (sub_le_sub (abs_sub_fst_le_dist ..) (dist_coordinate_map_le _ _ _ ?_)) <;>
      simp only [add_sub_add_left_eq_sub, sub_add_cancel_left, abs_neg, abs_one, abs_sub_comm μ 1,
        abs_of_nonneg (by linarith : 0 ≤ 1 - μ)] <;> linarith

end Ari_102.finite_index_family_2.FiniteEnumeration_6
