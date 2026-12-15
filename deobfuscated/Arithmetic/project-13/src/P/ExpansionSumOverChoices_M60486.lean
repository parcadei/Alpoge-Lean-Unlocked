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
  have hi : i.rev ≠ i := by revert i; decide
  simp [marked_residue_condition, equivariant_residue_basis, hi]

theorem marked_residue_surjective (v : PairedFrameCondition g) : ∃ s l, marked_residue_condition s l = v := by
  obtain ⟨i, a, n⟩ := v
  induction a using Fin.lastCases with
  | cast a => exact ⟨equivariant_residue_basis i a n, (i, false), by simp [marked_residue_apply_bool]⟩
  | last =>
    obtain _ | g := g
    · exact n.elim0
    · exact ⟨equivariant_residue_basis i (Fin.last g) n, (i, true), by simp [marked_residue_apply_bool]⟩

theorem marked_residue_eq_iff_constant (e : PairedFrameCondition g → Q) :
    (∀ s i, e (marked_residue_condition s (i, true)) = e (marked_residue_condition s (i, false))) ↔ ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  constructor
  · intro h i a n
    induction a using Fin.induction with
    | zero => rfl
    | succ a ih =>
      have := h (equivariant_residue_basis i a n) i
      simp only [marked_residue_apply_bool, ite_true, Bool.false_eq_true, ite_false] at this
      exact this.trans ih
  · intro h s i
    exact (h _ _ _).trans (h _ _ _).symm

variable [Fintype Q] [DecidableEq Q]

theorem constant_weight_eq_coordinate_weight : exists_biquadratic_expansion (fun _ : EquivariantResidueModel g => marked_label_weight_1 Q) = exists_finite_coordinates_of_rel_prime g Q := by
  funext x
  have h_loc_5629 : ∀ e : PairedFrameCondition g → Q,
      (if ∀ p, e (measure_condition_of_local_transfer p) = x p then ∏ s : EquivariantResidueModel g, marked_label_weight_1 Q (fun l => e (marked_residue_condition s l)) else 0) =
        if e = fun v => x (v.1, false, v.2.2) then exists_finite_coordinates_of_rel_prime g Q x else 0 := by
    intro e
    simp only [marked_label_weight_1, Fintype.prod_boole, marked_residue_eq_iff_constant, exists_finite_coordinates_of_rel_prime, ← ite_and]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨hp, hc⟩
      have h0 : ∀ i n, e (i, 0, n) = x (i, false, n) := fun i n => hp (i, false, n)
      refine ⟨funext fun v => (hc v.1 v.2.1 v.2.2).trans (h0 _ _), fun i n => ?_⟩
      exact (hp (i, true, n)).symm.trans ((hc _ _ _).trans (h0 _ _))
    · rintro ⟨rfl, hx⟩
      refine ⟨?_, fun _ _ _ => rfl⟩
      rintro ⟨i, _ | _, n⟩
      · rfl
      · exact (hx i n).symm
  simp only [exists_biquadratic_expansion, h_loc_5629, sum_ite_eq', mem_univ, ite_true]

theorem expansion_sum_over_choices {ι : Type} [Fintype ι] [DecidableEq ι] (B : EquivariantResidueModel g → ι → (MarkedLabel → Q) → ℚ) :
    exists_biquadratic_expansion (fun s => ∑ i, B s i) = ∑ i : EquivariantResidueModel g → ι, exists_biquadratic_expansion fun s => B s (i s) := by
  funext x
  simp only [exists_biquadratic_expansion, Finset.sum_apply, Fintype.prod_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem biquadratic_expansion_eq_zero {B : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ} {s : EquivariantResidueModel g} (h : B s = 0) : exists_biquadratic_expansion B = 0 := by
  funext x
  refine sum_eq_zero fun e _ => ?_
  rw [prod_eq_zero (mem_univ s) (by rw [h]; rfl), ite_self]

theorem expansion_ite_eq_ite_forall (c : EquivariantResidueModel g → Prop) [DecidablePred c] (B : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ) :
    exists_biquadratic_expansion (fun s => if c s then B s else 0) = if ∀ s, c s then exists_biquadratic_expansion B else 0 := by
  split_ifs with h
  · simp only [h, ite_true]
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact biquadratic_expansion_eq_zero (s := s) (by simp [hs])

theorem abs_expansion_le_prod_sum_abs (B : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ) (x) : |(exists_biquadratic_expansion B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| := by
  have hinj : Function.Injective fun (e : PairedFrameCondition g → Q) (s : EquivariantResidueModel g) (l : MarkedLabel) => e (marked_residue_condition s l) := by
    intro e e' h
    funext v
    obtain ⟨s, l, rfl⟩ := marked_residue_surjective v
    exact congrFun (congrFun h s) l
  calc |(exists_biquadratic_expansion B x : ℝ)| ≤ ∑ e : PairedFrameCondition g → Q, ∏ s, |(B s (fun l => e (marked_residue_condition s l)) : ℝ)| := by
        rw [exists_biquadratic_expansion, Rat.cast_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
        split_ifs
        · rw [Rat.cast_prod, abs_prod]
        · rw [Rat.cast_zero, abs_zero]; positivity
    _ ≤ ∑ z : EquivariantResidueModel g → MarkedLabel → Q, ∏ s, |(B s (z s) : ℝ)| := by
        rw [← sum_image (f := fun z : EquivariantResidueModel g → MarkedLabel → Q => ∏ s, |(B s (z s) : ℝ)|) hinj.injOn]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = ∏ s, ∑ z, |(B s z : ℝ)| := (Fintype.prod_sum fun s z => |(B s z : ℝ)|).symm

theorem push_marked_residue_expansion (B : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ) :
    tensor_comparison (push measure_condition_of_local_transfer (exists_biquadratic_expansion B)) (family_comparison_of_pointwise fun s => push (marked_residue_condition s) (B s)) := by
  refine ⟨fun v x y => ∑ q : Q, if y = fun _ _ => q then (if ∀ p, measure_condition_of_local_transfer p = v → q = x p then 1 else 0) else 0,
    fun x => ?_⟩
  push_cast
  rw [bilinear_columns_sum_1 fun (v : PairedFrameCondition g) (q : Q) (x : Moc_101 g → Q) (y : EquivariantResidueModel g → MarkedLabel → Q) =>
    if y = fun _ _ => q then (if ∀ p, measure_condition_of_local_transfer p = v → q = x p then (1 : ℚ) else 0) else 0]
  simp only [push, exists_biquadratic_expansion, Finset.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  refine Eq.trans ?_ (tensor_graph_transform (Y := fun _ => EquivariantResidueModel g → MarkedLabel → Q)
    (fun (v : PairedFrameCondition g) (x : Moc_101 g → Q) => if ∀ p, measure_condition_of_local_transfer p = v → e v = x p then (1 : ℚ) else 0)
    (fun v _ _ _ => e v) _ x).symm
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => hp ▸ h p, fun h p => h _ p rfl⟩ rfl rfl

theorem evaluation_value_le_sum {P : Type} (F : MonotoneTensorFunctional P) (B : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ) (Φ : PairedFrameCondition g → P) :
    F.val (is_term_eval_section (exists_biquadratic_expansion B) (Φ ∘ measure_condition_of_local_transfer)) ≤ ∑ s, F.val (is_term_eval_section (B s) (Φ ∘ marked_residue_condition s)) := by
  by_cases h : ∀ s, B s ≠ 0
  · rw [← F.push']
    refine (F.exists_residue_specialization (push_marked_residue_expansion B).exists_residue_specialization Φ).trans_eq ?_
    rw [F.family_comparison_of_pointwise _ fun s => push_ne_zero (h s) _]
    exact sum_congr rfl fun s _ => F.push' _ _ _
  · obtain ⟨s, hs⟩ := not_forall.1 h
    rw [biquadratic_expansion_eq_zero (not_not.1 hs), F.zero]
    exact sum_nonneg fun s _ => F.nonneg_of_invariant_approximation _

omit [Fintype Q] in
theorem eval_eq_coordinate_agreement_indicator (n : ℕ) (x : Moc_101 g → Fin n → Q) :
    exists_uniform_valuation_bound_of_is_algebraic n (exists_finite_coordinates_of_rel_prime g Q) x = if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0 := by
  simp only [exists_uniform_valuation_bound_of_is_algebraic, exists_finite_coordinates_of_rel_prime, Fintype.prod_boole]
  congr

omit [Fintype Q] in
theorem power_bound_reindex_product [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ _ : Moc_101 (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : Moc_101 a → Fin n → Q,
      exists_uniform_valuation_bound_of_is_algebraic n (exists_finite_coordinates_of_rel_prime a Q) x = exists_uniform_valuation_bound_of_is_algebraic j (exists_finite_coordinates_of_rel_prime (a * h) (Fin k → Q)) fun e => r e (x (rescale_ultrascale e)) := by
  obtain ⟨ι⟩ : Nonempty (Fin n ↪ Fin h × Fin j × Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_right_comm, mul_assoc, mul_comm j k] using hn)
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  refine ⟨fun e u j' k' => Function.extend ι u (fun _ => q₀) (e.2.2.modNat, j', k'), fun x => ?_⟩
  rw [eval_eq_coordinate_agreement_indicator, eval_eq_coordinate_agreement_indicator]
  refine if_congr ⟨fun H j' d l => ?_, fun H i d l => ?_⟩ rfl rfl
  · simp only [rescale_ultrascale]
    rw [show x (d, true, l.divNat) = x (d, false, l.divNat) from funext fun i => H i d _]
  · have := congrFun (H (ι i).2.1 d (finProdFinEquiv (l, (ι i).1))) (ι i).2.2
    have hd : (finProdFinEquiv (l, (ι i).1)).divNat = l :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    have hm : (finProdFinEquiv (l, (ι i).1)).modNat = (ι i).1 :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    simpa only [rescale_ultrascale, hd, hm, Prod.mk.eta, ι.injective.extend_apply] using this

end finite_index_family_2.NaturalScalarFamilyCondition

end Ari_102
