import P.ScaledMinorFormula_M81853

noncomputable section

namespace w_arith.SearchHeights_1.generator_valuation_comparison_condition

open MvPolynomial V.SchemeSetting_1 V.EffectiveForm_1

theorem primrec_list_map_sum {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β} {g : α → β → ℕ}
    (hf : Primrec f) (hg : Primrec₂ g) : Primrec fun a => ((f a).map (g a)).sum := by
  have hh : Primrec₂ fun (a : α) (p : β × ℕ) => g a p.1 + p.2 :=
    Primrec.nat_add.comp (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have h := Primrec.list_foldr hf (Primrec.const 0) hh
  refine h.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem primrec_size : Primrec size :=
  primrec_list_map_sum Primrec.id
    (Primrec.succ.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))

def theta_table_size (a : List ℕ × The_100) : ℕ :=
  a.2.2.1.length + a.2.2.2.2.1 + a.1.length + 1 + size a.2.1 + (a.2.2.2.1.map size).sum +
    (a.2.2.2.2.2.1.map fun u => size u.1 + size u.2).sum + a.1.length * a.2.2.2.2.1

theorem primrec_theta_table_size : Primrec theta_table_size := by
  have c1 : Primrec fun a : List ℕ × The_100 => a.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have c2 : Primrec fun a : List ℕ × The_100 => a.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have differential_coefficient_eval : Primrec fun a : List ℕ × The_100 => a.2.2.2.1 := Primrec.fst.comp c2
  have cm : Primrec fun a : List ℕ × The_100 => a.2.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp c2)
  have cf : Primrec fun a : List ℕ × The_100 => a.2.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp c2))
  have eq_zero_of_forall_lie_eq_zero : Primrec fun a : List ℕ × The_100 => a.1.length := Primrec.list_length.comp Primrec.fst
  have hQ : Primrec fun a : List ℕ × The_100 => (a.2.2.2.1.map size).sum :=
    primrec_list_map_sum differential_coefficient_eval (primrec_size.comp Primrec.snd)
  have hF : Primrec fun a : List ℕ × The_100 => (a.2.2.2.2.2.1.map fun u => size u.1 + size u.2).sum :=
    primrec_list_map_sum cf (Primrec.nat_add.comp (primrec_size.comp (Primrec.fst.comp Primrec.snd))
      (primrec_size.comp (Primrec.snd.comp Primrec.snd)))
  have hD : Primrec fun a : List ℕ × The_100 => size a.2.1 := primrec_size.comp (Primrec.fst.comp Primrec.snd)
  unfold theta_table_size
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.list_length.comp c1) cm) eq_zero_of_forall_lie_eq_zero)
      (Primrec.const 1)) hD) hQ) hF) (Primrec.nat_mul.comp eq_zero_of_forall_lie_eq_zero cm)

theorem get_default_le_map_sum {α : Type} (l : List α) (d : α) (f : α → ℕ) (hd : f d = 0) (j : ℕ) :
    f (l.getD j d) ≤ (l.map f).sum := by
  by_cases h : j < l.length
  · rw [List.getD_eq_getElem _ _ h]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem h, rfl⟩)
  · rw [List.getD_eq_default _ _ (not_lt.1 h), hd]
    exact Nat.zero_le _

section Bounds

variable (hB : bombieri_lang_height_conjecture_1) {σ : Type}
include hB

theorem effective_form_bound_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (hB σ σ g g' P 0).1 h hP

theorem bounded_of_variable_or_constant (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  have := (hB σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using this

theorem mv_polynomial_mul_bounded_add {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) :=
  (hB σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_prod_variable_pow {ι : Type} (s : Finset ι) (v : ι → σ) (m : ℕ) :
    Bounded_1 (s.card * m) (∏ i ∈ s, (X (v i) : MvPolynomial σ ℤ) ^ m) := by
  have hX : ∀ i, Bounded_1 m ((X (v i) : MvPolynomial σ ℤ) ^ m) := fun i => by
    simpa using (hB σ σ 1 1 (X (v i)) 0).2.2.2.2.2.2.2.1 ((hB σ σ 1 1 0 0).2.2.1 (v i)) m
  exact ((hB σ ι m m 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s _ fun i _ => hX i).2

end Bounds

end w_arith.SearchHeights_1.generator_valuation_comparison_condition
