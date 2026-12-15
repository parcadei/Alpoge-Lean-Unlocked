module
public import P.PolynomialSizeBounds_M51912

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1

namespace effective_faltings_cosets_5

private theorem sum_range_eq_nat_rec (h : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.range k, h j = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + h y) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]

private theorem computable_sum_range_1 {h : ℕ → ℕ} (hh : Computable h) :
    Computable fun k => ∑ j ∈ Finset.range k, h j := by
  simp only [sum_range_eq_nat_rec]
  have exists_square_parameter_configuration : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + h p.1 :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) (hh.comp (Computable.fst.comp Computable.snd))
  exact Computable.nat_rec Computable.id (Computable.const 0) exists_square_parameter_configuration

private theorem computable_base_bound {B blockSize_1 : ℕ → ℕ} (hB : Computable B) (hs : Computable blockSize_1) :
    Computable (baseBound_1 B blockSize_1) := by
  have hp : Computable fun k : ℕ => (k + 2) ^ (k + 2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
  have ht : Computable fun j => (B (blockSize_1 j) + 1) * (blockSize_1 j + 1) :=
    Primrec.nat_mul.to_comp.comp (Primrec.nat_add.to_comp.comp (hB.comp hs) (Computable.const 1))
      (Primrec.nat_add.to_comp.comp hs (Computable.const 1))
  exact Primrec.nat_add.to_comp.comp hp
    ((computable_sum_range_1 ht).comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1)))

private theorem computable_parametric_iterate (hj : bombieri_lang_height_conjecture) {G : ℕ → ℕ} (hG : Computable G) (n : ℕ) :
    Computable (jump_1^[n] G) := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact hj _ ih

end effective_faltings_cosets_5

open effective_faltings_cosets_5 in
theorem effective_faltings_coset_estimate : effective_faltings_cosets_5 := by
  intro hj B blockSize_1 hB hs szp_100
  have wed_100 : Computable (vojtaBound_1 B blockSize_1) := computable_parametric_iterate hj (computable_base_bound hB hs) 7
  exact ⟨wed_100, vojtaBound_1 B blockSize_1, faltings_coset_bound (vojtaBound_1 B blockSize_1), wed_100,
    wed_100.comp₂ Primrec.nat_add.to_comp, szp_100.2.1⟩

end w_arith.V.EffectiveForm_1
