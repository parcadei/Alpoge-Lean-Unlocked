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

def exists_rational_shift_diagonal (m : ℕ) (A : Type) [DecidableEq A] : (FiniteSetWithZeroAndFinset m → Bool → A) → ℚ := eval_section_eq_edge_sum (bool_finite_ball_data m) fun _ => A

def exists_common_source_indices (m : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] : (FiniteSetWithZeroAndFinset m → (Moc_101 (2 * m) → A) × (Bool → B)) → ℚ :=
  exists_bounded_integer_kernel_generators (push split_weight_coordinates (exists_finite_coordinates_of_rel_prime (2 * m) A)) (exists_rational_shift_diagonal m B)

section
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem diagonal_tensor_log_card [Nonempty A] (F : MonotoneTensorFunctional (FiniteSetWithZeroAndFinset m)) :
    F.val (is_term_eval_section (exists_rational_shift_diagonal m A) id) = ball_distance_bound F.d * Real.log (Fintype.card A) := by
  rw [exists_rational_shift_diagonal, F.eval_section_eq_edge_sum]
  simp only [Fintype.sum_bool, bool_finite_ball_data, ball_distance_bound, id]
  simp only [Bool.not_false, Bool.not_true, Bool.bne_false, bne_self_eq_false, Bool.bne_true]
  ring

theorem log_card_le_filtration_value [Nonempty A] {g : ℕ} (F : MonotoneTensorFunctional P) (y : Moc_101 g → P) :
    ∑ e : Fin 2 × Fin g, F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (is_term_eval_section (exists_finite_coordinates_of_rel_prime g A) y) := by
  rw [← F.eval_section_eq_edge_sum (fun (e : Fin 2 × Fin g) b => ((e.1, b, e.2) : Moc_101 g)) (fun _ => A) y]
  refine F.exists_residue_specialization (BasedComparisonFamily.sub' (fun e z => z (e.1, e.2.2)) fun z => ?_) y
  simp only [eval_section_eq_edge_sum, exists_finite_coordinates_of_rel_prime, Prod.forall]
  exact if_congr (forall₂_congr fun _ _ => eq_comm) rfl rfl

theorem split_block_distance (hm : 0 < m) (i : Fin 2) (j : Fin (2 * m)) :
    dist (ball_block_equiv (split_weight_coordinates (i, false, j))) (ball_block_equiv (split_weight_coordinates (i, true, j))) = 2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  fin_cases i <;> simp [ball_block_equiv, split_weight_coordinates, Real.dist_eq] <;> field_simp <;> ring

theorem opposite_block_distance (hm : 0 < m) (a b : Bool) :
    dist (ball_block_equiv (idempotent_glue_mul m a b)) (ball_block_equiv (idempotent_glue_mul m (!a) (!b))) = 4 * √2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have : 4 * √2 * (4 * √2) = 32 := by nlinarith
  rw [this]
  cases a <;> cases b <;> simp [ball_block_equiv, idempotent_glue_mul, Real.dist_eq, mul_div_assoc, div_self hm'] <;> norm_num

theorem common_source_section_eval [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.exi_108 ball_block_equiv).val (is_term_eval_section (exists_common_source_indices m A B) id) := by
  have h1 : exists_finite_coordinates_of_rel_prime (2 * m) A ≠ 0 := fun h => by
    simpa [exists_finite_coordinates_of_rel_prime] using congrFun h fun _ => Classical.arbitrary A
  have h2 : exists_rational_shift_diagonal m B ≠ 0 := fun h => by
    simpa [exists_rational_shift_diagonal, eval_section_eq_edge_sum] using congrFun h fun _ _ => Classical.arbitrary B
  rw [exists_common_source_indices, MonotoneTensorFunctional.mul _ _ _ _ (push_ne_zero h1 _) h2, diagonal_tensor_log_card, MonotoneTensorFunctional.push']
  refine add_le_add (le_trans (le_of_eq ?_) (log_card_le_filtration_value _ _)) (le_of_eq ?_)
  · simp only [MonotoneTensorFunctional.pullback_distance, F.distance_eq_dist, Function.comp, id, split_block_distance hm]
    simp
    ring
  · have h3 := opposite_block_distance hm true true
    have h4 := opposite_block_distance hm true false
    simp only [Bool.not_true, Bool.not_false] at h3 h4
    simp only [ball_distance_bound, MonotoneTensorFunctional.pullback_distance, F.distance_eq_dist, h3, h4]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem exists_integral_of_interval_pairing [Nonempty Q] (D : (MarkedLabel → Q) → ℚ) : ∃ D' : (MarkedLabel → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : MonotoneTensorFunctional P) (y : MarkedLabel → P), F.val (is_term_eval_section D' y) = F.val (is_term_eval_section D y) := by
  by_cases hD : D = 0
  · refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩, fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q,
      fun P F y => ?_⟩
    rw [hD, F.zero]
    refine le_antisymm ?_ (F.nonneg_of_invariant_approximation _)
    have h := F.exists_residue_specialization (S := fun _ : MarkedLabel → Q => 1) (T := finite_product_integrality (A := Unit) univ)
      (BasedComparisonFamily.sub' (fun _ _ => ()) fun _ => by simp [finite_product_integrality]) y
    simpa [F.exists_adjoin_coeffs_of_valuation_cover] using h
  · obtain ⟨q, hq, hint⟩ := exists_bounded_integral_multiplier D
    have hq' : (q : ℚ) ≠ 0 := by positivity
    exact ⟨_, hint, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩

def eli_100 (m : ℕ) (D : (MarkedLabel → Q) → ℚ) : (FiniteSetWithZeroAndFinset m → Σ _ : EquivariantResidueModel (2 * m), MarkedLabel → Q) → ℚ :=
  deriv_eq_sum_of_weighted_sum (X := fun (_ : EquivariantResidueModel (2 * m)) (_ : FiniteSetWithZeroAndFinset m) => MarkedLabel → Q) fun α => push (target α) D

theorem integral_elimination_iterate {D : (MarkedLabel → Q) → ℚ} (h : Integral D) : Integral (eli_100 m D) :=
  Integral.deriv_eq_sum_of_weighted_sum fun _ => h.push _

theorem elimination_iterate_ne_zero (hm : 0 < m) {D : (MarkedLabel → Q) → ℚ} (h : D ≠ 0) : eli_100 m D ≠ 0 :=
  (tensor_comparison.tensor_comparison_component_sum _ fun _ => ⟨0, by omega⟩).exists_residue_specialization.local_factor_congruence (push_ne_zero h _)

theorem functional_le_elimination_bound (F : MonotoneTensorFunctional (FiniteSetWithZeroAndFinset m)) (D : (MarkedLabel → Q) → ℚ) (α : EquivariantResidueModel (2 * m)) :
    F.val (is_term_eval_section D (target α)) ≤ F.val (is_term_eval_section (eli_100 m D) id) := by
  refine le_trans (le_of_eq ?_) (F.valuation_le_section _ id α)
  rw [F.push']
  rfl

theorem reversed_index_shift_bound (hm : 0 < m) (α : EquivariantResidueModel (2 * m)) (l : MarkedLabel) :
    ball_block_equiv (target α l) = marked_block_equiv l + WithLp.toLp 2 fun i => (α i : ℝ) / m - 1 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i
  obtain ⟨i', b⟩ := l
  by_cases h : i = i'
  · subst h
    cases b <;> simp [ball_block_equiv, target, marked_block_equiv] <;> field_simp <;> ring
  · simp [ball_block_equiv, target, marked_block_equiv, h]
    field_simp
    ring

end

def finite_ball_pairs_1 (m : ℕ) : Finset (FiniteSetWithZeroAndFinset m × FiniteSetWithZeroAndFinset m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (idempotent_glue_mul m a b, idempotent_glue_mul m (!a) (!b))}

noncomputable def ball_pair_distance (e : FiniteSetWithZeroAndFinset m × FiniteSetWithZeroAndFinset m) : ℝ := dist (ball_block_equiv e.1) (ball_block_equiv e.2)

theorem ball_pair_weight_pos (hm : 0 < m) : ∀ e ∈ finite_ball_pairs_1 m, 0 < ball_pair_distance e := by
  intro e he
  refine dist_pos.2 fun h => (mem_filter.1 he).2.1 (funext fun i => Fin.ext ?_)
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have : (e.1 i : ℝ) / m - 2 = (e.2 i : ℝ) / m - 2 := congrArg (fun p : double_block_equiv => p i) h
  exact_mod_cast (div_left_inj' hm').1 (sub_left_injective this)

theorem finite_ball_pairs_nonempty (hm : 0 < m) : (finite_ball_pairs_1 m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => 0), mem_filter.2 ⟨mem_univ _, fun h => ?_, fun a b h => ?_⟩⟩
  · simpa using congrArg Fin.val (congrFun h 0)
  · have := congrArg Fin.val (congrFun (congrArg Prod.fst h) 0)
    cases a <;> simp [idempotent_glue_mul] at this
    omega

theorem inverse_scale_ball_bound (F : MonotoneTensorFunctional (FiniteSetWithZeroAndFinset m)) {s : ℝ} (hs : 0 < s) (h : ∀ e ∈ finite_ball_pairs_1 m, F.d e.1 e.2 ≤ s * ball_pair_distance e) :
    finite_ball_distance_condition (F.eval_weighted_homogeneous_scale s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [MonotoneTensorFunctional.scaled_distance_eq, inv_mul_le_iff₀ hs]
  by_cases hp : p = q
  · rw [hp, F.dist_self_1, dist_self, mul_zero]
  · exact h (p, q) (mem_filter.2 ⟨mem_univ _, hp, hpq⟩)

theorem exists_uniform_flat_bound (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (MarkedLabel → Q) → ℚ),
      (F.exi_108 ball_block_equiv).val (is_term_eval_section (eli_100 m D) id) ≤ F.val (is_term_eval_section D marked_block_equiv) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.exi_108 ball_block_equiv).val (is_term_eval_section (affine_relation_bifiltration_transfer (finite_ball_pairs_1 m) ball_pair_distance u) id) ≤ u + c := by
  set G : ℝ := ∑ v : FiniteSetWithZeroAndFinset m, dist (ball_block_equiv (0 : FiniteSetWithZeroAndFinset m)) (ball_block_equiv v)
  set L : ℝ := ∑ e : FiniteSetWithZeroAndFinset m × FiniteSetWithZeroAndFinset m, ball_pair_distance e
  have hG : 0 ≤ G := sum_nonneg fun _ _ => dist_nonneg
  have hL : 0 ≤ L := sum_nonneg fun _ _ => dist_nonneg
  have h1 : 0 ≤ Real.log (Fintype.card (EquivariantResidueModel (2 * m))) := Real.log_natCast_nonneg _
  have h2 : 0 ≤ Real.log #(finite_ball_pairs_1 m) := Real.log_natCast_nonneg _
  refine ⟨G * Real.log (Fintype.card (EquivariantResidueModel (2 * m))) + (L + G * Real.log #(finite_ball_pairs_1 m)), fun F => ?_⟩
  have hg : (F.exi_108 ball_block_equiv).g (id : FiniteSetWithZeroAndFinset m → FiniteSetWithZeroAndFinset m) ≤ G := by
    simpa [F.distance_eq_dist] using (F.exi_108 ball_block_equiv).configuration_bound_le_sum (id : FiniteSetWithZeroAndFinset m → FiniteSetWithZeroAndFinset m) 0
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · refine ((F.exi_108 ball_block_equiv).evaluation_sum_bound _ id (F.nonneg_of_invariant_approximation (is_term_eval_section D marked_block_equiv)) fun α => le_of_eq ?_).trans ?_
    · rw [MonotoneTensorFunctional.push', MonotoneTensorFunctional.pullback_val_eval,
        ← F.base_estimate_of_norm_transform (is_term_eval_section D marked_block_equiv) (WithLp.toLp 2 fun i => (α i : ℝ) / m - 1)]
      congr 2
      exact funext fun l => reversed_index_shift_bound hm α l
    · have := mul_le_mul_of_nonneg_right hg h1
      have := mul_nonneg hG h2
      linarith
  · refine ((F.exi_108 ball_block_equiv).tensor_functional_log_card_bound hu hL fun e he => ⟨ball_pair_weight_pos hm e he, ?_, ?_⟩).trans ?_
    · exact single_le_sum (f := ball_pair_distance) (fun _ _ => dist_nonneg) (mem_univ e)
    · rw [MonotoneTensorFunctional.pullback_distance, F.distance_eq_dist]
      rfl
    · have := mul_le_mul_of_nonneg_right hg h2
      have := mul_nonneg hG h1
      linarith

end IndexedSum

end Ari_102
