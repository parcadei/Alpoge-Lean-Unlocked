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

theorem biquadratic_expansion_sum {ι : EquivariantResidueModel g → Type} [∀ s, Fintype (ι s)] (B : ∀ s, ι s → (MarkedLabel → Q) → ℚ)
    (x : Moc_101 g → Q) :
    exists_biquadratic_expansion (fun s z => ∑ i, B s i z) x = ∑ i : ∀ s, ι s, exists_biquadratic_expansion (fun s => B s (i s)) x := by
  simp only [exists_biquadratic_expansion, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp

def paired_frame_weight (a : EquivariantResidueModel g → MarkedLabel → Q → ℤ) (x : Moc_101 g → Q) (j : PairedFrameCondition g) : ℤ :=
  ∑ t : Q, if ∀ p, measure_condition_of_local_transfer p = j → t = x p then ∏ s, ∏ l, if marked_residue_condition s l = j then a s l t else 1 else 0

theorem biquadratic_expansion_prod (a : EquivariantResidueModel g → MarkedLabel → Q → ℤ) (x : Moc_101 g → Q) :
    exists_biquadratic_expansion (fun s z => ∏ l, (a s l (z l) : ℚ)) x = ∏ j, (paired_frame_weight a x j : ℚ) := by
  simp only [paired_frame_weight, Int.cast_sum, Int.cast_ite, Int.cast_prod, Int.cast_one, Int.cast_zero,
    prod_univ_sum, Fintype.piFinset_univ, prod_ite_zero, exists_biquadratic_expansion]
  refine sum_congr rfl fun e _ => ?_
  congr 1
  · exact propext ⟨fun h j _ p hp => hp ▸ h p, fun h p => h _ (mem_univ _) p rfl⟩
  · simp [prod_comm (s := (univ : Finset (PairedFrameCondition g)))]

theorem transfer_factor_congr {a a' : EquivariantResidueModel g → MarkedLabel → Q → ℤ} {x x' : Moc_101 g → Q} {j : PairedFrameCondition g}
    (ha : ∀ s l, marked_residue_condition s l = j → a s l = a' s l) (hx : ∀ p, measure_condition_of_local_transfer p = j → x p = x' p) :
    paired_frame_weight a x j = paired_frame_weight a' x' j := by
  refine sum_congr rfl fun t _ => if_congr (forall_congr' fun p => forall_congr' fun hp => by
    rw [hx p hp]) (prod_congr rfl fun s _ => prod_congr rfl fun l _ => ?_) rfl
  split_ifs with h <;> simp [ha s l, h]

noncomputable def frame_assignment_equiv {E : Type} (sz : EquivariantResidueModel g → E → ℕ) :
    (∀ w : EquivariantResidueModel g × E ⊕ Moc_101 g, Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w))
      ≃ (∀ s i, Fin (sz s i)) × (Moc_101 g → Q) where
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

theorem tensor_comparison_size_bound {Λ E : Type} [Nonempty Q] [Fintype Λ] [DecidableEq Λ] [Fintype E]
    [DecidableEq E] (en : E → Bool → MarkedLabel) (R : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ) (sz : EquivariantResidueModel g → E → ℕ)
    (log_height_le_of_size_bound : ∀ s i, 0 < sz s i) (hR : ∀ s, tensor_comparison (R s) (eval_section_eq_edge_sum en fun i => Fin (sz s i)))
    (π : PairedFrameCondition g → Λ) (hm : Moc_101 g → Λ) :
    tensor_comparison (push hm (exists_biquadratic_expansion R))
      (eval_section_eq_edge_sum (E := EquivariantResidueModel g × E ⊕ Moc_101 g)
        (Sum.elim (fun w b => π (marked_residue_condition w.1 (en w.2 b))) fun e b => cond b (hm e) (π (measure_condition_of_local_transfer e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  have : ∀ w : EquivariantResidueModel g × E ⊕ Moc_101 g,
      Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | p)
    exacts [⟨⟨0, log_height_le_of_size_bound _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  choose a ha hR using fun s => (hR s).exists_factorization_of_labels
  refine tensor_comparison.tensor_of_local_factorization (Sum.elim π hm)
    (Sum.elim (fun j _ y => paired_frame_weight (fun s l t => a s l t ((frame_assignment_equiv sz y).1 s))
      (frame_assignment_equiv sz y).2 j) fun p x y => if (frame_assignment_equiv sz y).2 p = x p then 1 else 0) ?_ ?_
  · rintro (j | p) x y y' hy
    · exact transfer_factor_congr (fun s l hl => funext fun t => ha s l t _ _ fun i b hi =>
        hy (.inl (s, i)) b (by simp [hi, hl]))
        fun p hp => congrArg (Fintype.equivFin Q).symm (hy (.inr p) false (by simp [hp]))
    · simp only [Sum.elim_inr]
      rw [show (frame_assignment_equiv sz y).2 p = (frame_assignment_equiv sz y').2 p from
        congrArg (Fintype.equivFin Q).symm (hy (.inr p) true rfl)]
  · intro z
    rw [← (frame_assignment_equiv sz).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply]
    rw [show R = fun s x => ∑ y, ∏ l, (a s l (x l) y : ℚ) from funext fun s => funext (hR s),
      push, biquadratic_expansion_sum]
    refine sum_congr rfl fun distinguished_filtration _ => ?_
    rw [Fintype.sum_eq_single fun p => z (hm p) p]
    · simp [biquadratic_expansion_prod (fun s l t => a s l t (distinguished_filtration s))]
    · intro commute_ad hxe
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hxe
      rw [prod_eq_zero (mem_univ p) (by simp [hp]), mul_zero]

end finite_index_family_2

end Ari_102
