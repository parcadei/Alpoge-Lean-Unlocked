module

public import P.TendstoOfFlatValuationTransfer_M35571
public import P.LocalValuationTransfer_M87689

@[expose] public section

open Finset

namespace Ari_102

namespace finite_index_family_2

variable {g : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem biquadratic_expansion_smul (c : EquivariantResidueModel g → ℚ) (B : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ) :
    exists_biquadratic_expansion (fun s => c s • B s) = (∏ s, c s) • exists_biquadratic_expansion B := by
  funext x
  simp [exists_biquadratic_expansion, prod_mul_distrib, mul_sum]

theorem biquadratic_expansion_sum {ι : EquivariantResidueModel g → Type} [∀ s, Fintype (ι s)] (B : ∀ s, ι s → (MarkedLabel → Q) → ℚ) (x : Moc_101 g → Q) :
    exists_biquadratic_expansion (fun s z => ∑ i, B s i z) x = ∑ i : ∀ s, ι s, exists_biquadratic_expansion (fun s => B s (i s)) x := by
  simp only [exists_biquadratic_expansion, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

def paired_frame_weight (a : EquivariantResidueModel g → MarkedLabel → Q → ℤ) (x : Moc_101 g → Q) (j : PairedFrameCondition g) : ℤ :=
  ∑ t : Q, if ∀ p, measure_condition_of_local_transfer p = j → t = x p then ∏ s, ∏ l, if marked_residue_condition s l = j then a s l t else 1 else 0

theorem biquadratic_expansion_prod (a : EquivariantResidueModel g → MarkedLabel → Q → ℤ) (x : Moc_101 g → Q) :
    exists_biquadratic_expansion (fun s z => ∏ l, (a s l (z l) : ℚ)) x = ∏ j, (paired_frame_weight a x j : ℚ) := by
  simp only [← Int.cast_prod, paired_frame_weight, prod_univ_sum, Fintype.piFinset_univ, exists_biquadratic_expansion, Int.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [prod_ite_zero, mem_univ, true_imp_iff, Int.cast_ite, Int.cast_zero]
  refine if_congr ⟨fun h j p hp => hp ▸ h p, fun h p => h _ p rfl⟩ (congrArg _ ?_) rfl
  rw [prod_comm (s := (univ : Finset (PairedFrameCondition g)))]
  refine prod_congr rfl fun s _ => ?_
  rw [prod_comm (s := (univ : Finset (PairedFrameCondition g)))]
  simp

theorem transfer_factor_congr {a a' : EquivariantResidueModel g → MarkedLabel → Q → ℤ} {x x' : Moc_101 g → Q} {j : PairedFrameCondition g}
    (ha : ∀ s l, marked_residue_condition s l = j → a s l = a' s l) (hx : ∀ p, measure_condition_of_local_transfer p = j → x p = x' p) :
    paired_frame_weight a x j = paired_frame_weight a' x' j := by
  refine sum_congr rfl fun t _ => if_congr (forall₂_congr fun p hp => by rw [hx p hp]) ?_ rfl
  exact prod_congr rfl fun s _ => prod_congr rfl fun l _ => ite_congr rfl (fun h => by rw [ha s l h]) fun _ => rfl

noncomputable def frame_assignment_equiv {E : Type} (sz : EquivariantResidueModel g → E → ℕ) :
    (∀ w : EquivariantResidueModel g × E ⊕ Moc_101 g, Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) ≃
      (∀ s i, Fin (sz s i)) × (Moc_101 g → Q) where
  toFun y := (fun s i => y (.inl (s, i)), fun p => (Fintype.equivFin Q).symm (y (.inr p)))
  invFun y w := match w with
    | .inl w => y.1 w.1 w.2
    | .inr p => Fintype.equivFin Q (y.2 p)
  left_inv y := by
    funext w
    rcases w with w | p
    · rfl
    · exact Equiv.apply_symm_apply _ _
  right_inv y := Prod.ext rfl (funext fun _ => Equiv.symm_apply_apply _ _)

theorem tensor_comparison_size_bound {Λ E : Type} [Nonempty Q] [Fintype Λ] [DecidableEq Λ] [Fintype E] [DecidableEq E]
    (en : E → Bool → MarkedLabel) (R : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ) (sz : EquivariantResidueModel g → E → ℕ) (log_height_le_of_size_bound : ∀ s i, 0 < sz s i)
    (hR : ∀ s, tensor_comparison (R s) (eval_section_eq_edge_sum en fun i => Fin (sz s i))) (π : PairedFrameCondition g → Λ) (hm : Moc_101 g → Λ) :
    tensor_comparison (push hm (exists_biquadratic_expansion R))
      (eval_section_eq_edge_sum (E := EquivariantResidueModel g × E ⊕ Moc_101 g)
        (Sum.elim (fun w b => π (marked_residue_condition w.1 (en w.2 b))) fun e b => cond b (hm e) (π (measure_condition_of_local_transfer e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose a ha hR using fun s => (hR s).exists_factorization_of_labels
  have : ∀ w : EquivariantResidueModel g × E ⊕ Moc_101 g, Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | p)
    exacts [⟨⟨0, log_height_le_of_size_bound _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  refine tensor_comparison.tensor_of_local_factorization (F := PairedFrameCondition g ⊕ Moc_101 g) (Sum.elim π hm)
    (fun f x y => f.elim (paired_frame_weight (fun s l t => a s l t ((frame_assignment_equiv (Q := Q) sz y).1 s)) (frame_assignment_equiv sz y).2)
      fun p => if (frame_assignment_equiv sz y).2 p = x p then 1 else 0) ?_ fun z => ?_
  · rintro (j | p) x y y' hy
    · refine transfer_factor_congr (fun s l hl => funext fun t => ha s l t _ _ fun i b hi => ?_) fun p hp => ?_
      · exact hy (.inl (s, i)) b (by simp [hi, hl])
      · exact congrArg (Fintype.equivFin Q).symm (hy (.inr p) false (by simp [hp]))
    · exact if_congr (Eq.congr_left (congrArg (Fintype.equivFin Q).symm (hy (.inr p) true rfl))) rfl rfl
  · rw [← (frame_assignment_equiv (Q := Q) sz).symm.sum_comp, Fintype.sum_prod_type, push, funext fun s => funext (hR s),
      biquadratic_expansion_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [Equiv.apply_symm_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← biquadratic_expansion_prod]
    rw [Fintype.sum_eq_single fun p => z (hm p) p]
    · simp
    · intro w hw
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hw
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ p) (by simp [hp]))

end finite_index_family_2

end Ari_102
