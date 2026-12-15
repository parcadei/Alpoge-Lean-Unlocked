module
public import P.DedekindHeightBoundSpec_M66118

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

private theorem primrec_iteration {σ : Type*} [Primcodable σ] {step : σ → σ} {a : σ → ℕ} {b : σ → ℕ → ℕ}
    {F : ℕ → σ → ℕ} (h0 : ∀ s, F 0 s = a s) (hs : ∀ k s, F (k + 1) s = b s (F k (step s)))
    (exists_square_parameter_configuration : Primrec step) (ha : Primrec a) (hb : Primrec₂ b) : Primrec₂ F := by
  have exists_strip_exp_power : Primrec fun p : ℕ × σ => step^[p.1] p.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (exists_square_parameter_configuration.comp₂ Primrec₂.right)
  have hg : Primrec₂ fun (p : ℕ × σ) (q : ℕ × ℕ) => b (step^[p.1 - (q.1 + 1)] p.2) q.2 :=
    hb.comp₂ (exists_strip_exp_power.comp₂ ((Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).pair (Primrec.snd.comp Primrec.fst)).to₂)
      (Primrec.snd.comp Primrec.snd).to₂
  have hG := Primrec.nat_rec (ha.comp exists_strip_exp_power) hg
  have key : ∀ (k : ℕ) (s : σ) (i : ℕ), i ≤ k →
      i.rec (motive := fun _ => ℕ) (a (step^[k] s)) (fun j acc => b (step^[k - (j + 1)] s) acc) =
        F i (step^[k - i] s) := by
    intro k s i
    induction i with
    | zero => intro _; simp [h0]
    | succ i ih =>
      intro hi
      have hki : k - i = (k - (i + 1)) + 1 := by omega
      simp only [ih (by omega), hs, hki, Function.iterate_succ_apply']
  refine (hG.comp (Primrec.fst.pair Primrec.snd) Primrec.fst).of_eq fun p => ?_
  rw [key p.1 p.2 p.1 le_rfl, Nat.sub_self, Function.iterate_zero, id]

attribute [local irreducible] valuation_product_degree_bound integral_height_bound_1 dedekind_exponent_bound height_degree_bound_1 arithmetic_size_bound_2 iteration_bound

private theorem primrec_pullback_blowup_step : Primrec pullback_blowup_step :=
  (primrec_degree_bound_2.comp Primrec.fst).pair ((primrec_height_degree_bound.comp Primrec.fst
    (Primrec.fst.comp Primrec.snd)).pair (Primrec.nat_mul.comp Primrec.fst
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))))

private theorem primrec_ideal_growth_bound : Primrec₂ blowup_step_bound :=
  primrec_iteration (fun _ => rfl) (fun _ _ => rfl) primrec_pullback_blowup_step primrec_auxiliary_height_bound
    (Primrec.nat_max.comp₂ (primrec_auxiliary_height_bound.comp₂ Primrec₂.left) Primrec₂.right)

private theorem primrec_field_growth_bound : Primrec₂ height_iteration_bound := by
  have hc : Primrec fun s : ℕ × ℕ × ℕ => arithmetic_size_bound_2 (dedekind_exponent_bound s.1) (height_degree_bound_1 s.1 s.2.1) +
      iteration_bound (dedekind_exponent_bound s.1) (height_degree_bound_1 s.1 s.2.1 + s.2.1) := by
    have hd := primrec_degree_bound_2.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ))
    have hC := primrec_height_degree_bound.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ)) (Primrec.fst.comp Primrec.snd)
    exact Primrec.nat_add.comp (primrec_number_field_bound.comp hd hC)
      (primrec_iteration_bound.comp hd (Primrec.nat_add.comp hC (Primrec.fst.comp Primrec.snd)))
  refine primrec_iteration (b := fun s x => max (integral_height_bound_1 s.1 s.2.1 s.2.2) (x +
      (arithmetic_size_bound_2 (dedekind_exponent_bound s.1) (height_degree_bound_1 s.1 s.2.1) +
        iteration_bound (dedekind_exponent_bound s.1) (height_degree_bound_1 s.1 s.2.1 + s.2.1))))
    (fun _ => rfl) (fun _ _ => by simp only [height_iteration_bound, Nat.add_assoc]) primrec_pullback_blowup_step primrec_integral_height_bound
    (Primrec.nat_max.comp₂ (primrec_integral_height_bound.comp₂ Primrec₂.left)
      (Primrec.nat_add.comp₂ Primrec₂.right (hc.comp₂ Primrec₂.left)))

private theorem primrec_middle_succ : Primrec fun t : ℕ × ℕ × ℕ => (t.1, t.2.1 + 1, t.2.2) :=
  Primrec.fst.pair ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))

theorem primrec_degree_height_bound : Primrec (fun t : ℕ × ℕ × ℕ => ramification_height_degree_bound t.1 t.2.1 t.2.2) :=
  primrec_ideal_growth_bound.comp Primrec.fst primrec_middle_succ

theorem primrec_dedekind_height_bound : Primrec (fun t : ℕ × ℕ × ℕ => dedekind_height_bound_3 t.1 t.2.1 t.2.2) :=
  primrec_field_growth_bound.comp Primrec.fst primrec_middle_succ

end Corollaries_1
