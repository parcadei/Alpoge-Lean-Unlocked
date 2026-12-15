module

public import P.LocalValuationTransfer_M87689
public import P.ExistsBoundAfterMatrixMap_M00506

@[expose] public section

open Finset

namespace Ari_102

namespace finite_index_family_2.NaturalScalarFamilyCondition
variable {g k : ℕ} {Q : Type}

def equivariant_residue_basis (i : Fin 2) (a n : Fin g) : EquivariantResidueModel g := fun t => if t = i then a else n

theorem marked_residue_apply_bool (i : Fin 2) (a n : Fin g) (b : Bool) :
    marked_residue_condition (equivariant_residue_basis i a n) (i, b) = (i, if b then a.succ else a.castSucc, n) := by
  have : i.rev ≠ i := by fin_cases i <;> decide
  simp [marked_residue_condition, equivariant_residue_basis, this]

theorem marked_residue_surjective (v : PairedFrameCondition g) : ∃ s l, marked_residue_condition s l = v := by
  obtain ⟨i, p, n⟩ := v
  induction p using Fin.lastCases with
  | last =>
    obtain _ | g := g
    · exact n.elim0
    exact ⟨equivariant_residue_basis i (Fin.last g) n, (i, true), by simp [marked_residue_apply_bool]⟩
  | cast a => exact ⟨equivariant_residue_basis i a n, (i, false), by simp [marked_residue_apply_bool]⟩

theorem marked_residue_eq_iff_constant (e : PairedFrameCondition g → Q) :
    (∀ s i, e (marked_residue_condition s (i, true)) = e (marked_residue_condition s (i, false))) ↔
      ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  refine ⟨fun h i a n => ?_, fun h s i => (h i _ _).trans (h i _ _).symm⟩
  induction a using Fin.induction with
  | zero => rfl
  | succ b ih =>
    exact (by simpa [marked_residue_apply_bool] using h (equivariant_residue_basis i b n) i :
      e (i, b.succ, n) = e (i, b.castSucc, n)).trans ih

variable [Fintype Q] [DecidableEq Q]

theorem constant_weight_eq_coordinate_weight : exists_biquadratic_expansion (fun _ : EquivariantResidueModel g => marked_label_weight_1 Q) = exists_finite_coordinates_of_rel_prime g Q := by
  funext x
  have key : ∀ e : PairedFrameCondition g → Q, ((∀ p, e (measure_condition_of_local_transfer p) = x p) ∧
      ∀ s i, e (marked_residue_condition s (i, true)) = e (marked_residue_condition s (i, false))) ↔
      e = (fun v => x (v.1, false, v.2.2)) ∧ ∀ i j, x (i, true, j) = x (i, false, j) := by
    intro e
    rw [marked_residue_eq_iff_constant]
    constructor
    · rintro ⟨hp, ha⟩
      have h0 : ∀ i n, e (i, 0, n) = x (i, false, n) := fun i n => hp (i, false, n)
      refine ⟨funext fun ⟨i, a, n⟩ => (ha i a n).trans (h0 i n), fun i j => ?_⟩
      rw [← hp (i, true, j), ← h0]
      exact ha i _ j
    · rintro ⟨rfl, hx⟩
      refine ⟨fun ⟨i, b, n⟩ => ?_, fun _ _ _ => rfl⟩
      cases b
      · rfl
      · exact (hx i n).symm
  simp only [exists_biquadratic_expansion, marked_label_weight_1, Fintype.prod_boole, ← ite_and]
  rw [Finset.sum_congr rfl fun e _ => if_congr (key e) rfl rfl]
  simp [ite_and, exists_finite_coordinates_of_rel_prime]

theorem expansion_sum_over_choices {ι : Type} [Fintype ι] [DecidableEq ι] (B : EquivariantResidueModel g → ι → (MarkedLabel → Q) → ℚ) :
    exists_biquadratic_expansion (fun s => ∑ i, B s i) = ∑ i : EquivariantResidueModel g → ι, exists_biquadratic_expansion fun s => B s (i s) := by
  funext x
  simp only [exists_biquadratic_expansion, Finset.sum_apply, Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem biquadratic_expansion_eq_zero {B : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ} {s : EquivariantResidueModel g} (h : B s = 0) : exists_biquadratic_expansion B = 0 := by
  funext x
  refine Finset.sum_eq_zero fun e _ => ite_eq_right_iff.2 fun _ => ?_
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [h])

theorem expansion_ite_eq_ite_forall (c : EquivariantResidueModel g → Prop) [DecidablePred c] (B : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ) :
    exists_biquadratic_expansion (fun s => if c s then B s else 0) = if ∀ s, c s then exists_biquadratic_expansion B else 0 := by
  split_ifs with h
  · exact congrArg exists_biquadratic_expansion (funext fun s => if_pos (h s))
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact biquadratic_expansion_eq_zero (s := s) (if_neg hs)

theorem abs_expansion_le_prod_sum_abs (B : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ) (x) :
    |(exists_biquadratic_expansion B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| := by
  let φ : (PairedFrameCondition g → Q) → EquivariantResidueModel g → MarkedLabel → Q := fun e s l => e (marked_residue_condition s l)
  have hφ : Function.Injective φ := fun e e' h => funext fun v => by
    obtain ⟨s, l, rfl⟩ := marked_residue_surjective v
    exact congrFun (congrFun h s) l
  have h1 : |(exists_biquadratic_expansion B x : ℝ)| ≤ ∑ e : PairedFrameCondition g → Q, ∏ s, |(B s (φ e s) : ℝ)| := by
    simp only [exists_biquadratic_expansion, Rat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    split_ifs
    · exact le_of_eq (by rw [Rat.cast_prod, abs_prod])
    · rw [Rat.cast_zero, abs_zero]
      exact Finset.prod_nonneg fun _ _ => abs_nonneg _
  have h2 := Finset.sum_image (f := fun w : EquivariantResidueModel g → MarkedLabel → Q => ∏ s, |(B s (w s) : ℝ)|)
    (s := Finset.univ) fun e _ e' _ h => hφ h
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w : EquivariantResidueModel g → MarkedLabel → Q =>
    ∏ s, |(B s (w s) : ℝ)|) (Finset.subset_univ (Finset.univ.image φ))
    fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
  rw [Fintype.prod_sum]
  exact h1.trans (h2.symm.trans_le h3)

theorem push_marked_residue_expansion (B : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ) :
    tensor_comparison (push measure_condition_of_local_transfer (exists_biquadratic_expansion B)) (family_comparison_of_pointwise fun s => push (marked_residue_condition s) (B s)) := by
  refine ⟨fun v a b => ∑ q : Q, if b = (fun _ _ => q) ∧ ∀ p, measure_condition_of_local_transfer p = v → a p = q then 1 else 0,
    fun x => ?_⟩
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_and]
  rw [bilinear_columns_sum_1]
  simp only [Finset.sum_apply, tensor_graph_transform, push, family_comparison_of_pointwise, exists_biquadratic_expansion]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => by subst hp; exact (h p).symm, fun h p => (h _ p rfl).symm⟩
    rfl rfl

theorem evaluation_value_le_sum {P : Type} (F : MonotoneTensorFunctional P) (B : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ) (Φ : PairedFrameCondition g → P) :
    F.val (is_term_eval_section (exists_biquadratic_expansion B) (Φ ∘ measure_condition_of_local_transfer)) ≤ ∑ s, F.val (is_term_eval_section (B s) (Φ ∘ marked_residue_condition s)) := by
  by_cases hB : ∀ s, B s ≠ 0
  · rw [← F.push' measure_condition_of_local_transfer (exists_biquadratic_expansion B) Φ]
    refine (F.exists_residue_specialization (push_marked_residue_expansion B).exists_residue_specialization Φ).trans_eq ?_
    rw [F.family_comparison_of_pointwise _ (fun s => push_ne_zero (hB s) _) Φ]
    exact Finset.sum_congr rfl fun s _ => F.push' _ _ _
  · obtain ⟨s, hs⟩ := not_forall_not.1 hB
    rw [biquadratic_expansion_eq_zero hs, F.zero]
    exact Finset.sum_nonneg fun _ _ => F.nonneg_of_invariant_approximation _

omit [Fintype Q] in
theorem eval_eq_coordinate_agreement_indicator (n : ℕ) (x : Moc_101 g → Fin n → Q) :
    exists_uniform_valuation_bound_of_is_algebraic n (exists_finite_coordinates_of_rel_prime g Q) x = if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0 := by
  simp only [exists_uniform_valuation_bound_of_is_algebraic, exists_finite_coordinates_of_rel_prime, Fintype.prod_boole]
  congr 1

omit [Fintype Q] in
theorem power_bound_reindex_product [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ _ : Moc_101 (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : Moc_101 a → Fin n → Q,
      exists_uniform_valuation_bound_of_is_algebraic n (exists_finite_coordinates_of_rel_prime a Q) x = exists_uniform_valuation_bound_of_is_algebraic j (exists_finite_coordinates_of_rel_prime (a * h) (Fin k → Q)) fun e => r e (x (rescale_ultrascale e)) := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := Fin h × Fin j × Fin k)
    (by simp only [Fintype.card_prod, Fintype.card_fin]
        linarith [show h * k * j = h * (j * k) by ring])
  refine ⟨fun e u j' k' =>
    Function.extend ι u (fun _ => Classical.arbitrary Q) (e.2.2.modNat, j', k'),
    fun x => ?_⟩
  rw [eval_eq_coordinate_agreement_indicator, eval_eq_coordinate_agreement_indicator]
  refine if_congr ⟨fun hx j' d L => funext fun k' => ?_, fun hx i d l => ?_⟩ rfl rfl
  · simp only [rescale_ultrascale]
    rw [show x (d, true, L.divNat) = x (d, false, L.divNat) from funext fun i => hx i d _]
  · have H := congrFun (hx (ι i).2.1 d (finProdFinEquiv (l, (ι i).1))) (ι i).2.2
    have e := finProdFinEquiv.symm_apply_apply (l, (ι i).1)
    rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at e
    simp only [rescale_ultrascale, e.1, e.2, Prod.mk.eta, ι.injective.extend_apply] at H
    exact H

end finite_index_family_2.NaturalScalarFamilyCondition

end Ari_102
