module

public import P.LogCardFinFun_M03078
public import P.AffineRelationBifiltrationTransfer_M27731

@[expose] public section

open Finset Filter Topology

namespace Ari_102

open finite_index_family_2

noncomputable def marked_block_equiv (l : MarkedLabel) : double_block_equiv := EuclideanSpace.single l.1 (if l.2 then 1 else -1)

namespace IndexedSum

variable {m : ℕ}

def bool_finite_ball_data (m : ℕ) (e b : Bool) : FiniteSetWithZeroAndFinset m := idempotent_glue_mul m (!b) (e != b)

def exists_rational_shift_diagonal (m : ℕ) (A : Type) [DecidableEq A] : (FiniteSetWithZeroAndFinset m → Bool → A) → ℚ :=
  eval_section_eq_edge_sum (bool_finite_ball_data m) fun _ => A

def exists_common_source_indices (m : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] :
    (FiniteSetWithZeroAndFinset m → (Moc_101 (2 * m) → A) × (Bool → B)) → ℚ :=
  exists_bounded_integer_kernel_generators (push split_weight_coordinates (exists_finite_coordinates_of_rel_prime (2 * m) A)) (exists_rational_shift_diagonal m B)

section
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem diagonal_tensor_log_card [Nonempty A] (F : MonotoneTensorFunctional (FiniteSetWithZeroAndFinset m)) :
    F.val (is_term_eval_section (exists_rational_shift_diagonal m A) id) = ball_distance_bound F.d * Real.log (Fintype.card A) := by
  simp [exists_rational_shift_diagonal, F.eval_section_eq_edge_sum, Fintype.sum_bool, bool_finite_ball_data, ball_distance_bound, add_mul]

theorem log_card_le_filtration_value [Nonempty A] {g : ℕ} (F : MonotoneTensorFunctional P) (y : Moc_101 g → P) :
    ∑ e : Fin 2 × Fin g,
        F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (is_term_eval_section (exists_finite_coordinates_of_rel_prime g A) y) := by
  have h :=
    F.eval_section_eq_edge_sum (fun (e : Fin 2 × Fin g) (b : Bool) => ((e.1, b, e.2) : Moc_101 g)) (fun _ => A) y
  exact h.symm.trans_le <| F.exists_residue_specialization (BasedComparisonFamily.sub' (fun (v : Moc_101 g) x => x (v.1, v.2.2)) fun x =>
    if_congr ⟨fun h i j => (h (i, j)).symm, fun h (e : Fin 2 × Fin g) => (h e.1 e.2).symm⟩
      rfl rfl) y

theorem split_block_distance (hm : 0 < m) (i : Fin 2) (j : Fin (2 * m)) :
    dist (ball_block_equiv (split_weight_coordinates (i, false, j))) (ball_block_equiv (split_weight_coordinates (i, true, j))) = 2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
  fin_cases i <;> simp [Fin.sum_univ_two, ball_block_equiv, split_weight_coordinates, Real.dist_eq] <;> field_simp <;> norm_num

theorem opposite_block_distance (hm : 0 < m) (a b : Bool) :
    dist (ball_block_equiv (idempotent_glue_mul m a b)) (ball_block_equiv (idempotent_glue_mul m (!a) (!b))) = 4 * √2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  cases a <;> cases b <;> simp [Fin.sum_univ_two, ball_block_equiv, idempotent_glue_mul, Real.dist_eq] <;> field_simp <;>
    norm_num <;> nlinarith

theorem common_source_section_eval [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.exi_108 ball_block_equiv).val (is_term_eval_section (exists_common_source_indices m A B) id) := by
  have hl : exists_finite_coordinates_of_rel_prime (2 * m) A ≠ 0 := fun h => by
    simpa [exists_finite_coordinates_of_rel_prime] using congrFun h fun _ => Classical.arbitrary A
  have hd : exists_rational_shift_diagonal m B ≠ 0 := fun h => by
    simpa [exists_rational_shift_diagonal, eval_section_eq_edge_sum] using congrFun h fun _ _ => Classical.arbitrary B
  rw [exists_common_source_indices, (F.exi_108 ball_block_equiv).mul _ _ _ (push_ne_zero hl split_weight_coordinates) hd, MonotoneTensorFunctional.push', diagonal_tensor_log_card]
  refine add_le_add ((le_of_eq ?_).trans (log_card_le_filtration_value _ _)) (le_of_eq ?_)
  · simp [F.distance_eq_dist, split_block_distance hm]
    ring
  · have h1 := opposite_block_distance hm true true
    have h2 := opposite_block_distance hm true false
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    simp only [ball_distance_bound, MonotoneTensorFunctional.pullback_distance, F.distance_eq_dist, h1, h2]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem exists_integral_of_interval_pairing [Nonempty Q] (D : (MarkedLabel → Q) → ℚ) :
    ∃ D' : (MarkedLabel → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : MonotoneTensorFunctional P) (y : MarkedLabel → P), F.val (is_term_eval_section D' y) = F.val (is_term_eval_section D y) := by
  by_cases hD : D = 0
  · subst hD
    refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩,
      fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q, fun P F y => ?_⟩
    rw [F.zero]
    refine le_antisymm ?_ (F.nonneg_of_invariant_approximation _)
    have := F.exists_residue_specialization (BasedComparisonFamily.sub' (S := (fun _ => 1 : (MarkedLabel → Q) → ℚ))
      (T := finite_product_integrality (A := Unit) (univ : Finset MarkedLabel)) (fun _ _ => ()) fun x => by simp [finite_product_integrality]) y
    rw [F.exists_adjoin_coeffs_of_valuation_cover] at this
    simpa using this
  · obtain ⟨q, hq, hi⟩ := exists_bounded_integral_multiplier D
    have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    exact ⟨_, hi, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩

def eli_100 (m : ℕ) (D : (MarkedLabel → Q) → ℚ) : (FiniteSetWithZeroAndFinset m → Σ _ : EquivariantResidueModel (2 * m), MarkedLabel → Q) → ℚ :=
  deriv_eq_sum_of_weighted_sum (X := fun (_ : EquivariantResidueModel (2 * m)) (_ : FiniteSetWithZeroAndFinset m) => MarkedLabel → Q) fun α => push (target α) D

theorem integral_elimination_iterate {D : (MarkedLabel → Q) → ℚ} (h : Integral D) : Integral (eli_100 m D) := by
  exact Integral.deriv_eq_sum_of_weighted_sum fun α => h.push (target α)

theorem elimination_iterate_ne_zero (hm : 0 < m) {D : (MarkedLabel → Q) → ℚ} (h : D ≠ 0) : eli_100 m D ≠ 0 := by
  have α : EquivariantResidueModel (2 * m) := fun _ => ⟨0, by omega⟩
  exact (tensor_comparison.tensor_comparison_component_sum _ α).exists_residue_specialization.local_factor_congruence (push_ne_zero h _)

theorem functional_le_elimination_bound (F : MonotoneTensorFunctional (FiniteSetWithZeroAndFinset m)) (D : (MarkedLabel → Q) → ℚ) (α : EquivariantResidueModel (2 * m)) :
    F.val (is_term_eval_section D (target α)) ≤ F.val (is_term_eval_section (eli_100 m D) id) := by
  exact (F.push' _ _ _).symm.trans_le (F.valuation_le_section (fun α : EquivariantResidueModel (2 * m) => push (target α) D) id α)

theorem reversed_index_shift_bound (hm : 0 < m) (α : EquivariantResidueModel (2 * m)) (l : MarkedLabel) :
    ball_block_equiv (target α l) = marked_block_equiv l + WithLp.toLp 2 fun i => (α i : ℝ) / m - 1 := by
  rcases l with ⟨j, _ | _⟩ <;> ext i <;> by_cases hi : i = j <;>
    simp [ball_block_equiv, target, marked_block_equiv, hi, EuclideanSpace.single_apply] <;> field_simp <;> ring

end

def finite_ball_pairs_1 (m : ℕ) : Finset (FiniteSetWithZeroAndFinset m × FiniteSetWithZeroAndFinset m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (idempotent_glue_mul m a b, idempotent_glue_mul m (!a) (!b))}

noncomputable def ball_pair_distance (e : FiniteSetWithZeroAndFinset m × FiniteSetWithZeroAndFinset m) : ℝ := dist (ball_block_equiv e.1) (ball_block_equiv e.2)

theorem ball_pair_weight_pos (hm : 0 < m) : ∀ e ∈ finite_ball_pairs_1 m, 0 < ball_pair_distance e := by
  intro e he
  simp only [finite_ball_pairs_1, Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine dist_pos.2 fun h => he.1 (funext fun i => Fin.ext ?_)
  have := congrArg (fun v : double_block_equiv => v i) h
  simp [ball_block_equiv, hm.ne'] at this
  exact_mod_cast this

theorem finite_ball_pairs_nonempty (hm : 0 < m) : (finite_ball_pairs_1 m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => ⟨0, by omega⟩), ?_⟩
  simp only [finite_ball_pairs_1, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => by simpa [Fin.ext_iff] using congrFun h 0, fun a b h => ?_⟩
  have := congrFun (congrArg Prod.fst h) 0
  cases a <;> simp [idempotent_glue_mul, Fin.ext_iff] at this <;> omega

theorem inverse_scale_ball_bound (F : MonotoneTensorFunctional (FiniteSetWithZeroAndFinset m)) {s : ℝ} (hs : 0 < s)
    (h : ∀ e ∈ finite_ball_pairs_1 m, F.d e.1 e.2 ≤ s * ball_pair_distance e) :
    finite_ball_distance_condition (F.eval_weighted_homogeneous_scale s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [MonotoneTensorFunctional.scaled_distance_eq, inv_mul_le_iff₀ hs]
  by_cases he : p = q
  · subst he
    simp [F.dist_self_1]
  · exact h (p, q) (by simpa [finite_ball_pairs_1, he] using hpq)

theorem exists_uniform_flat_bound (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (MarkedLabel → Q) → ℚ),
      (F.exi_108 ball_block_equiv).val (is_term_eval_section (eli_100 m D) id) ≤ F.val (is_term_eval_section D marked_block_equiv) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.exi_108 ball_block_equiv).val (is_term_eval_section (affine_relation_bifiltration_transfer (finite_ball_pairs_1 m) ball_pair_distance u) id) ≤ u + c := by
  set K := ∑ v : FiniteSetWithZeroAndFinset m, dist (ball_block_equiv (idempotent_glue_mul m false false)) (ball_block_equiv v)
  set L := ∑ e ∈ finite_ball_pairs_1 m, ball_pair_distance e
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => dist_nonneg
  have h_lt_325 : 0 ≤ L := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hS := Real.log_natCast_nonneg (Fintype.card (EquivariantResidueModel (2 * m)))
  have hO := Real.log_natCast_nonneg (finite_ball_pairs_1 m).card
  refine ⟨K * Real.log (Fintype.card (EquivariantResidueModel (2 * m))) + L + K * Real.log (finite_ball_pairs_1 m).card,
    fun F => ?_⟩
  have hg : (F.exi_108 ball_block_equiv).g id ≤ K :=
    ((F.exi_108 ball_block_equiv).configuration_bound_le_sum id (idempotent_glue_mul m false false)).trans (le_of_eq (by simp [F.distance_eq_dist, K]))
  have h_loc_11628 := mul_nonneg hK0 hO
  have h_loc_20812 := mul_nonneg hK0 hS
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · have hα : ∀ α : EquivariantResidueModel (2 * m),
        (F.exi_108 ball_block_equiv).val (is_term_eval_section (push (target α) D) id) ≤ F.val (is_term_eval_section D marked_block_equiv) := fun α => by
      rw [MonotoneTensorFunctional.push', MonotoneTensorFunctional.pullback_val_eval]
      simp only [Function.comp_def, id_eq, reversed_index_shift_bound hm]
      exact (F.base_estimate_of_norm_transform (is_term_eval_section D marked_block_equiv) _).le
    have h1 := (F.exi_108 ball_block_equiv).evaluation_sum_bound _ id (F.nonneg_of_invariant_approximation (is_term_eval_section D marked_block_equiv)) hα
    have := mul_le_mul_of_nonneg_right hg hS
    rw [eli_100]
    linarith
  · have h2 := (F.exi_108 ball_block_equiv).tensor_functional_log_card_bound hu h_lt_325 (E := finite_ball_pairs_1 m) (len := ball_pair_distance) fun e he =>
      ⟨ball_pair_weight_pos hm e he, Finset.single_le_sum (f := ball_pair_distance) (fun _ _ => dist_nonneg) he,
        by simp [F.distance_eq_dist, ball_pair_distance]⟩
    have := mul_le_mul_of_nonneg_right hg hO
    linarith

end IndexedSum

end Ari_102
