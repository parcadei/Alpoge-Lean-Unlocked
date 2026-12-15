import P.HeightExponentRecursionBound_M42140

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1

def finite_size_threshold (k b : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    effective_height_bound d n (2 * n)
      (skolem_positivity_bound_of_n_beta n (positivity_bound_1 n d (2 * (2 * b) * torsionBound_1 d))) k
      (2 * (2 * b) + 2 * (2 * b) * torsionBound_1 d + 2)

def combined_finset_bound (B N : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  max (N k H) (finite_size_threshold k (B k H) + 1)

variable {α : Type*} [Primcodable α]

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem primrec_factorial_1 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem computable_nat_add_3 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem com_126 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_polynomial_part_pow {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec_pow.to_comp.comp hf hg

private theorem computable_factorial_1 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrec_factorial_1.to_comp.comp hf

private theorem computable_range_sup {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
    (hF : Computable fun p : α × ℕ => F p.1 p.2) :
    Computable fun a => (Finset.range (N a)).sup (F a) := by
  refine (Computable.nat_rec (h := fun a p => max (F a p.1) p.2) hN (.const 0)
    (Primrec.nat_max.to_comp.comp
      (hF.comp (Computable.pair .fst (Computable.fst.comp .snd)))
      (Computable.snd.comp .snd))).of_eq fun a => ?_
  generalize N a = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ← ih]

private theorem computable_skolem_dimension_bound_comp {d : α → ℕ} (hd : Computable d) :
    Computable fun a => skolem_dimension_bound (d a) := by
  unfold skolem_dimension_bound
  exact com_126 (com_126 (.const 4) (computable_polynomial_part_pow hd (.const 2)))
    (computable_polynomial_part_pow (computable_nat_add_3 (computable_polynomial_part_pow (.const 2)
      (computable_nat_add_3 hd (.const 2))) (.const 1)) (computable_nat_add_3 hd (.const 1)))

private theorem computable_positivity_bound {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => positivity_bound_1 (n a) (d a) (h a) := by
  have hL := computable_skolem_dimension_bound_comp hd
  unfold positivity_bound_1
  exact computable_nat_add_3 (computable_polynomial_part_pow (computable_nat_add_3 (computable_nat_add_3 (com_126
    (com_126 hn hh) hL) (com_126 (.const 2) hn)) (.const 2)) hn)
    (.const 1)

private theorem computable_skolem_positivity_bound {n b : α → ℕ} (hn : Computable n)
    (hb : Computable b) :
    Computable fun a => skolem_positivity_bound_of_n_beta (n a) (b a) := by
  unfold skolem_positivity_bound_of_n_beta
  exact com_126 (computable_factorial_1 hn) (computable_polynomial_part_pow (computable_nat_add_3 hb (.const 1)) hn)

private theorem computable_positivity_threshold {s D : α → ℕ} (hs : Computable s) (hD : Computable D) :
    Computable fun a => positivity_threshold (s a) (D a) := by
  unfold positivity_threshold
  exact computable_nat_add_3 (com_126 (com_126 (.const 2) hs) hD) (.const 1)

private theorem computable_positivity_cutoff {s D : α → ℕ} (hs : Computable s)
    (hD : Computable D) :
    Computable fun a => positivity_cutoff (s a) (D a) := by
  unfold positivity_cutoff
  exact com_126 (computable_nat_add_3 (com_126 hs (computable_nat_add_3 (computable_nat_add_3
    (com_126 (com_126 (.const 2) hs) hD) (com_126 (.const 2) hD))
    (.const 1))) (.const 1)) (computable_nat_add_3 hs (.const 1))

private theorem computable_polynomial_height_bound_1 {s m D h : α → ℕ} (hs : Computable s) (hm : Computable m)
    (hD : Computable D) (hh : Computable h) :
    Computable fun a => skolem_positivity_bound (s a) (m a) (D a) (h a) := by
  have hT := computable_positivity_cutoff hs hD
  unfold skolem_positivity_bound
  exact com_126 hm (computable_nat_add_3 (computable_nat_add_3 (com_126
    (computable_polynomial_part_pow (computable_nat_add_3 hm (.const 1)) hT)
    (computable_nat_add_3 (com_126 hT (computable_nat_add_3 (computable_nat_add_3 hh hD) (.const 1)))
      (.const 1))) hh) (.const 1))

private theorem computable_positivity_height_bound_comp {N T h : α → ℕ} (hN : Computable N) (hT : Computable T)
    (hh : Computable h) : Computable fun a => positivity_height_bound (N a) (T a) (h a) := by
  unfold positivity_height_bound
  exact com_126 (com_126 (computable_factorial_1 hN)
    (computable_polynomial_part_pow (computable_nat_add_3 hT (.const 2)) hN))
    (computable_nat_add_3 (com_126 hN hh) (.const 1))

private theorem computable_torsion_bound {d : α → ℕ} (hd : Computable d) :
    Computable fun a => torsionBound_1 (d a) := by
  unfold torsionBound_1
  exact computable_polynomial_part_pow (com_126 (.const 2) hd) (computable_nat_add_3 hd (.const 1))

private theorem computable_polynomial_height_bound_3 {E h n : α → ℕ} (hE : Computable E) (hh : Computable h)
    (hn : Computable n) : Computable fun a => affine_height_degree_product_bound (E a) (h a) (n a) := by
  unfold affine_height_degree_product_bound
  exact com_126 (computable_nat_add_3 hE (.const 1))
    (computable_nat_add_3 (computable_nat_add_3 hh (com_126 hE hn)) (.const 1))

private theorem computable_degree_height_bound {n H : α → ℕ} (hn : Computable n)
    (hH : Computable H) : Computable fun a => polynomial_height_cutoff_1 (n a) (H a) := by
  unfold polynomial_height_cutoff_1
  exact com_126 (computable_nat_add_3 hn (.const 1))
    (computable_nat_add_3 (computable_nat_add_3 (computable_nat_add_3 hH
      (com_126 (computable_nat_add_3 hn (.const 1)) hn))
      (com_126 (computable_polynomial_part_pow (.const 3) (computable_nat_add_3 hn (.const 1)))
        (computable_nat_add_3 hn (.const 1)))) (.const 1))

private theorem computable_polynomial_size_bound_4 {s D E : α → ℕ} (hs : Computable s)
    (hD : Computable D) (hE : Computable E) :
    Computable fun a => height_exponent_recursion_scale (s a) (D a) (E a) := by
  unfold height_exponent_recursion_scale
  exact com_126 (computable_polynomial_part_pow (com_126 (.const 2) (computable_positivity_threshold hs hD)) hs)
    (com_126 (computable_nat_add_3 (computable_positivity_cutoff hs hD) (.const 1)) hE)

private theorem computable_combined_polynomial_bound_1 {d s m D E h : α → ℕ} (hd : Computable d)
    (hs : Computable s) (hm : Computable m) (hD : Computable D) (hE : Computable E)
    (hh : Computable h) :
    Computable fun a => effective_height_bound (d a) (s a) (m a) (D a) (E a) (h a) := by
  have hn := computable_polynomial_size_bound_4 hs hD hE
  have hH : Computable fun a => polynomial_parameter_bound_2 (s a) (m a) (D a) (E a) (h a) := by
    unfold polynomial_parameter_bound_2
    exact computable_degree_height_bound hn (computable_positivity_height_bound_comp
      (computable_polynomial_part_pow (com_126 (.const 2) (computable_positivity_threshold hs hD)) hs)
      (computable_positivity_cutoff hs hD)
      (computable_polynomial_height_bound_1 hs hm hD (computable_polynomial_height_bound_3 hE hh hn)))
  unfold effective_height_bound
  exact com_126 (computable_nat_add_3 hn (.const 1))
    (computable_polynomial_part_pow (.const 3) (com_126 (com_126 (.const 2) hd) hH))

private theorem computable_torsion_degree_bound : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
    effective_height_bound q.2 q.1.2 (2 * q.1.2)
      (skolem_positivity_bound_of_n_beta q.1.2 (positivity_bound_1 q.1.2 q.2 (2 * (2 * q.1.1.2) * torsionBound_1 q.2)))
      q.1.1.1 (2 * (2 * q.1.1.2) + 2 * (2 * q.1.1.2) * torsionBound_1 q.2 + 2) := by
  have hk : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp .fst)
  have hb : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * (2 * q.1.1.2) :=
    com_126 (.const 2) (com_126 (.const 2)
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have hn : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 := Computable.snd.comp .fst
  have hd : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2 := .snd
  have hT : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => torsionBound_1 q.2 := computable_torsion_bound hd
  have h_loc_2699 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * (2 * q.1.1.2) * torsionBound_1 q.2 :=
    com_126 hb hT
  have h2n : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * q.1.2 := com_126 (.const 2) hn
  have hD : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      skolem_positivity_bound_of_n_beta q.1.2 (positivity_bound_1 q.1.2 q.2 (2 * (2 * q.1.1.2) * torsionBound_1 q.2)) :=
    computable_skolem_positivity_bound hn (computable_positivity_bound hn hd h_loc_2699)
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      2 * (2 * q.1.1.2) + 2 * (2 * q.1.1.2) * torsionBound_1 q.2 + 2 :=
    computable_nat_add_3 (computable_nat_add_3 hb h_loc_2699) (.const 2)
  exact computable_combined_polynomial_bound_1 hd hn h2n hD hk hh

private theorem computable_binary_finset_bound : Computable₂ finite_size_threshold := by
  have combine_arithmetic_bounds : Computable fun q : (ℕ × ℕ) × ℕ => (Finset.range (q.1.1.factorial + 1)).sup fun d =>
      effective_height_bound d q.2 (2 * q.2)
        (skolem_positivity_bound_of_n_beta q.2 (positivity_bound_1 q.2 d (2 * (2 * q.1.2) * torsionBound_1 d))) q.1.1
        (2 * (2 * q.1.2) + 2 * (2 * q.1.2) * torsionBound_1 d + 2) :=
    computable_range_sup (N := fun q : (ℕ × ℕ) × ℕ => q.1.1.factorial + 1)
      (F := fun q d => effective_height_bound d q.2 (2 * q.2)
        (skolem_positivity_bound_of_n_beta q.2 (positivity_bound_1 q.2 d (2 * (2 * q.1.2) * torsionBound_1 d))) q.1.1
        (2 * (2 * q.1.2) + 2 * (2 * q.1.2) * torsionBound_1 d + 2))
      (computable_nat_add_3 (computable_factorial_1 (Computable.fst.comp .fst)) (.const 1))
      computable_torsion_degree_bound
  exact computable_range_sup (N := fun p : ℕ × ℕ => p.1 + 1)
    (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
      effective_height_bound d n (2 * n)
        (skolem_positivity_bound_of_n_beta n (positivity_bound_1 n d (2 * (2 * p.2) * torsionBound_1 d))) p.1
        (2 * (2 * p.2) + 2 * (2 * p.2) * torsionBound_1 d + 2))
    (computable_nat_add_3 .fst (.const 1)) combine_arithmetic_bounds

theorem computable_sign_bound {B N : ℕ → ℕ → ℕ} (hB : Computable₂ B) (hN : Computable₂ N) :
    Computable₂ (combined_finset_bound B N) :=
  Primrec.nat_max.to_comp.comp hN
    (computable_nat_add_3 (computable_binary_finset_bound.comp .fst hB) (.const 1))

end w_arith.Roth_1.Positivity_1
