import P.ExpNatLeThreePow_M77423

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1

def iterated_size_bound (B : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    submodule_height_bound_1 n d (2 * B k H)

def combined_size_bound (B N : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  max (N k H) ((Finset.range (k + 1)).sup (fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    submodule_height_bound n d (2 * B k H) * k * k * 3 ^ (d * (2 * B k H))) + 1)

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

private theorem computable_positivity_index_bound {n k : α → ℕ} (hn : Computable n) (hk : Computable k) :
    Computable fun a => positivity_index_bound_1 (n a) (k a) := by
  unfold positivity_index_bound_1
  exact com_126 (com_126 (.const 16)
    (computable_polynomial_part_pow (computable_nat_add_3 hn (.const 1)) (.const 2)))
    (computable_polynomial_part_pow hk (.const 4))

private theorem computable_positivity_index_bound_2 {n k κ : α → ℕ} (hn : Computable n)
    (hk : Computable k) (hκ : Computable κ) :
    Computable fun a => positivity_index_bound_2 (n a) (k a) (κ a) := by
  have hR := computable_positivity_index_bound hn hk
  unfold positivity_index_bound_2
  exact computable_nat_add_3 (com_126 (com_126 (.const 4) hκ)
    (computable_polynomial_part_pow (computable_nat_add_3 (com_126 (.const 2) hR) (.const 1)) hn))
    (.const 1)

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

private theorem computable_positivity_index_bound_1 {d s m D h : α → ℕ} (hd : Computable d)
    (hs : Computable s) (hm : Computable m) (hD : Computable D) (hh : Computable h) :
    Computable fun a => positivity_index_bound (d a) (s a) (m a) (D a) (h a) := by
  have hB := computable_positivity_threshold hs hD
  have hN : Computable fun a => (2 * positivity_threshold (s a) (D a)) ^ s a :=
    computable_polynomial_part_pow (com_126 (.const 2) hB) hs
  have dif_105 := computable_positivity_height_bound_comp hN (computable_positivity_cutoff hs hD)
    (computable_polynomial_height_bound_1 hs hm hD hh)
  unfold positivity_index_bound
  exact com_126 (computable_nat_add_3 hN (.const 1)) (computable_polynomial_part_pow (.const 3)
    (com_126 (com_126 (.const 2) hd) dif_105))

private theorem computable_torsion_bound {d : α → ℕ} (hd : Computable d) :
    Computable fun a => torsionBound_1 (d a) := by
  unfold torsionBound_1
  exact computable_polynomial_part_pow (com_126 (.const 2) hd) (computable_nat_add_3 hd (.const 1))

private theorem computable_aux_submodule_bound {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => submodule_height_bound_1 (n a) (d a) (h a) := by
  have hL := computable_torsion_bound hd
  have hν : Computable fun a => 2 * h a * torsionBound_1 (d a) :=
    com_126 (com_126 (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * torsionBound_1 (d a) + 2 :=
    computable_nat_add_3 (computable_nat_add_3 (com_126 (.const 2) hh) hν) (.const 2)
  have hδ := computable_positivity_index_bound_1 hd hn (com_126 (.const 2) hn)
    (computable_skolem_positivity_bound hn (computable_positivity_bound hn hd hν)) hc
  have hk : Computable fun a => 4 * n a * 3 ^ (d a * (2 * h a + 2 * h a * torsionBound_1 (d a) + 2)) *
      positivity_index_bound (d a) (n a) (2 * n a)
        (skolem_positivity_bound_of_n_beta (n a) (positivity_bound_1 (n a) (d a) (2 * h a * torsionBound_1 (d a))))
        (2 * h a + 2 * h a * torsionBound_1 (d a) + 2) + 1 :=
    computable_nat_add_3 (com_126 (com_126 (com_126 (.const 4) hn)
      (computable_polynomial_part_pow (.const 3) (com_126 hd hc))) hδ) (.const 1)
  have hR := computable_positivity_index_bound hn hk
  have hW := computable_positivity_index_bound_2 hn hk (computable_polynomial_part_pow (.const 3)
    (com_126 hd (computable_nat_add_3 (com_126 (com_126 hn hR) hν)
      (.const 1))))
  unfold submodule_height_bound_1
  exact com_126 (com_126 (.const 2) hL) (computable_nat_add_3 hW (.const 2))

private theorem computable_submodule_bound_1 {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => submodule_height_bound (n a) (d a) (h a) := by
  have hL := computable_torsion_bound hd
  have hν : Computable fun a => 2 * h a * torsionBound_1 (d a) :=
    com_126 (com_126 (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * torsionBound_1 (d a) + 2 :=
    computable_nat_add_3 (computable_nat_add_3 (com_126 (.const 2) hh) hν) (.const 2)
  have hδ := computable_positivity_index_bound_1 hd hn (com_126 (.const 2) hn)
    (computable_skolem_positivity_bound hn (computable_positivity_bound hn hd hν)) hc
  unfold submodule_height_bound
  exact com_126 (com_126 (.const 4) hδ) (computable_polynomial_part_pow (.const 3) (com_126 hd hh))

theorem computable_derived_bound {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) :
    Computable₂ (iterated_size_bound B) := by
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * B q.1.1.1 q.1.1.2 :=
    com_126 (.const 2) (hB.comp (Computable.fst.comp (Computable.fst.comp .fst))
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have combine_arithmetic_bounds : Computable fun p : (ℕ × ℕ) × ℕ => (Finset.range (p.1.1.factorial + 1)).sup
      fun d => submodule_height_bound_1 p.2 d (2 * B p.1.1 p.1.2) :=
    computable_range_sup (N := fun p : (ℕ × ℕ) × ℕ => p.1.1.factorial + 1)
      (F := fun p d => submodule_height_bound_1 p.2 d (2 * B p.1.1 p.1.2))
      (computable_nat_add_3 (computable_factorial_1 (Computable.fst.comp .fst)) (.const 1))
      (computable_aux_submodule_bound (Computable.snd.comp .fst) .snd hh)
  exact computable_range_sup (N := fun p : ℕ × ℕ => p.1 + 1)
    (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
      submodule_height_bound_1 n d (2 * B p.1 p.2))
    (computable_nat_add_3 .fst (.const 1)) combine_arithmetic_bounds

theorem computable_combined_threshold {B N : ℕ → ℕ → ℕ} (hB : Computable₂ B) (hN : Computable₂ N) :
    Computable₂ (combined_size_bound B N) := by
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * B q.1.1.1 q.1.1.2 :=
    com_126 (.const 2) (hB.comp (Computable.fst.comp (Computable.fst.comp .fst))
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have hk : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp .fst)
  have h_loc_5629 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      submodule_height_bound q.1.2 q.2 (2 * B q.1.1.1 q.1.1.2) * q.1.1.1 * q.1.1.1 *
        3 ^ (q.2 * (2 * B q.1.1.1 q.1.1.2)) :=
    com_126 (com_126 (com_126
      (computable_submodule_bound_1 (Computable.snd.comp .fst) .snd hh) hk) hk)
      (computable_polynomial_part_pow (.const 3) (com_126 .snd hh))
  have combine_arithmetic_bounds : Computable fun p : (ℕ × ℕ) × ℕ => (Finset.range (p.1.1.factorial + 1)).sup
      fun d => submodule_height_bound p.2 d (2 * B p.1.1 p.1.2) * p.1.1 * p.1.1 *
        3 ^ (d * (2 * B p.1.1 p.1.2)) :=
    computable_range_sup (N := fun p : (ℕ × ℕ) × ℕ => p.1.1.factorial + 1)
      (F := fun p d => submodule_height_bound p.2 d (2 * B p.1.1 p.1.2) * p.1.1 * p.1.1 *
        3 ^ (d * (2 * B p.1.1 p.1.2)))
      (computable_nat_add_3 (computable_factorial_1 (Computable.fst.comp .fst)) (.const 1)) h_loc_5629
  have hout : Computable fun p : ℕ × ℕ => (Finset.range (p.1 + 1)).sup fun n =>
      (Finset.range (p.1.factorial + 1)).sup fun d =>
        submodule_height_bound n d (2 * B p.1 p.2) * p.1 * p.1 * 3 ^ (d * (2 * B p.1 p.2)) :=
    computable_range_sup (N := fun p : ℕ × ℕ => p.1 + 1)
      (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
        submodule_height_bound n d (2 * B p.1 p.2) * p.1 * p.1 * 3 ^ (d * (2 * B p.1 p.2)))
      (computable_nat_add_3 .fst (.const 1)) combine_arithmetic_bounds
  exact Primrec.nat_max.to_comp.comp hN (computable_nat_add_3 hout (.const 1))

end w_arith.Roth_1.Positivity_1
