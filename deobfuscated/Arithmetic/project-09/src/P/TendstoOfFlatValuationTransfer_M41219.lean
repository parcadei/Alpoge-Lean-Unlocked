import P.ExistsIterateCloseToConstant_M09754
import P.PrimrecMul_M72790
import P.ExistsUniformTraceBound_M57288

noncomputable section

namespace w_arith.SearchHeights_1.variable_degree_bound

open MvPolynomial V.SchemeSetting_1
open private primrec_transcendence_basis_search primrec_mul_1 primrec_derivation_complexity primrec_search_accepts from
  P.PrimrecMul_M72790

variable {α : Type} [Primcodable α]

def tendsto_of_flat_valuation_transfer : Sea_100 := [(false, [])]

def reindex_search_procedure (f : ℕ → ℕ) (c : Sea_100) : Sea_100 := c.map fun m => (m.1, m.2.map f)

def list_search_procedure (L : List ℕ) (d : ℕ → Sea_100) : Sea_100 := L.foldr (fun i acc => Sea_100.mul (d i) acc) tendsto_of_flat_valuation_transfer

def compose_search (c : Sea_100) (d : ℕ → Sea_100) : Sea_100 := c.flatMap fun m => Sea_100.mul [(m.1, [])] (list_search_procedure m.2 d)

def pair_succ_snd_with_threshold_shift (i k : ℕ) : ℕ :=
  Nat.pair ((Nat.unpair k).1 + min ((Nat.unpair k).1 + 1 - i) 1) ((Nat.unpair k).2 + 1)

def modify_search_procedure (n : ℕ) (c : Sea_100) : Sea_100 :=
  (List.range (n + 1)).flatMap fun i => Sea_100.mul [(Nat.bodd i, [Nat.pair i 0])] (reindex_search_procedure (pair_succ_snd_with_threshold_shift i) c)

def recursive_search_procedure : ℕ → Sea_100
  | 0 => tendsto_of_flat_valuation_transfer
  | n + 1 => modify_search_procedure n (recursive_search_procedure n)

def tangent_finrank_eq_trdeg_of_adjoin_eq_top (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial ℕ ℤ) := Matrix.of fun i j => X (Nat.pair i j)

theorem val_184 {R : Type} [CommRing R] (x : ℕ → R) (p q : Sea_100) :
    Sea_100.val x (p ++ q) = Sea_100.val x p + Sea_100.val x q := by
  simp [Sea_100.val]

theorem sea_101 {β R : Type} [CommRing R] (x : ℕ → R) (L : List β) (g : β → Sea_100) :
    Sea_100.val x (L.flatMap g) = (L.map fun b => Sea_100.val x (g b)).sum := by
  induction L with
  | nil => simp [Sea_100.val]
  | cons b L ih => rw [List.flatMap_cons, val_184, ih, List.map_cons, List.sum_cons]

theorem sea_100 {R : Type} [CommRing R] (x : ℕ → R) (b : Bool) (l : List ℕ) :
    Sea_100.val x [(b, l)] = (if b then -1 else 1) * (l.map x).prod := by
  simp [Sea_100.val]

theorem val_100 {R : Type} [CommRing R] (x : ℕ → R) : Sea_100.val x tendsto_of_flat_valuation_transfer = 1 := by
  simp [tendsto_of_flat_valuation_transfer, Sea_100.val]

theorem eva_100 {R : Type} [CommRing R] (x : ℕ → R) (f : ℕ → ℕ) (c : Sea_100) :
    Sea_100.val x (reindex_search_procedure f c) = Sea_100.val (fun i => x (f i)) c := by
  simp [Sea_100.val, reindex_search_procedure, Function.comp_def]

theorem lis_100 {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem lis_101 {M : Type} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.prod_range_succ, ih]

theorem neg_one_pow_eq_if_odd (i : ℕ) : ((-1 : MvPolynomial ℕ ℤ) ^ i) = if Nat.bodd i then -1 else 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, ih, Nat.bodd_succ]; cases Nat.bodd i <;> simp

theorem suc_101 {n : ℕ} (i : Fin (n + 1)) (i' : Fin n) :
    (i.succAbove i' : ℕ) = (i' : ℕ) + min ((i' : ℕ) + 1 - (i : ℕ)) 1 := by
  rcases lt_or_ge (i' : ℕ) i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    simp only [Fin.val_castSucc]
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    simp only [Fin.val_succ]
    omega

section Laws

variable (hC : bombieri_lang_height_bound_2)
include hC

theorem eval_code_add (p q : Sea_100) : Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (p ++ q) = Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) p + Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).1

theorem eval_aeval_sum_option (p q : Sea_100) : Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (p.fg_adjoin_and_is_transcendence_basis q) = Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) p - Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).2.1

theorem ev_mul_congr (p q : Sea_100) : Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (p.mul q) = Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) p * Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).2.2.1

theorem eval_code_derivative (p : Sea_100) (l : ℕ) : Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (p.derivation_complexity_bound l) = pderiv l (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) p) := (hC p p).2.2.2.1 l

theorem search_accepts_iff_val_eq_zero (p : Sea_100) : p.search_accepts = true ↔ Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) p = 0 := (hC p p).2.2.2.2.1

theorem val_174 {R : Type} [CommRing R] (x : ℕ → R) (p : Sea_100) : p.val x = aeval x (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) p) :=
  (hC p p).2.2.2.2.2.1 R x

theorem eval_code_rename (f : ℕ → ℕ) (c : Sea_100) : Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (reindex_search_procedure f c) = rename f (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) c) := by
  rw [eva_100, val_174 hC, ← aeval_X_left_apply (rename f _), aeval_rename]
  rfl

theorem val_list_prod_1 (L : List ℕ) (d : ℕ → Sea_100) :
    Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (list_search_procedure L d) = (L.map fun i => Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)).prod := by
  induction L with
  | nil => simp [list_search_procedure, val_100]
  | cons i L ih =>
    rw [list_search_procedure, List.foldr_cons, ev_mul_congr hC, ← list_search_procedure, ih, List.map_cons, List.prod_cons]

theorem val_substitution (c : Sea_100) (d : ℕ → Sea_100) :
    Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (compose_search c d) = Sea_100.val (fun i => Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)) c := by
  rw [compose_search, sea_101]
  change _ = (c.map fun m => (if m.1 then -1 else 1) *
    (m.2.map fun i => Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)).prod).sum
  congr 1
  refine List.map_congr_left fun m _ => ?_
  rw [ev_mul_congr hC, val_list_prod_1 hC, sea_100]
  simp

theorem eval_determinant_code (n : ℕ) : Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (recursive_search_procedure n) = (tangent_finrank_eq_trdeg_of_adjoin_eq_top n).det := by
  induction n with
  | zero => simp [recursive_search_procedure, val_100, tangent_finrank_eq_trdeg_of_adjoin_eq_top]
  | succ n ih =>
    rw [recursive_search_procedure, modify_search_procedure, sea_101, lis_100, ← Fin.sum_univ_eq_sum_range, Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : (tangent_finrank_eq_trdeg_of_adjoin_eq_top (n + 1)).submatrix i.succAbove Fin.succ = (rename (pair_succ_snd_with_threshold_shift i)).mapMatrix (tangent_finrank_eq_trdeg_of_adjoin_eq_top n) := by
      ext i' j'
      simp [tangent_finrank_eq_trdeg_of_adjoin_eq_top, pair_succ_snd_with_threshold_shift, suc_101]
    rw [ev_mul_congr hC, sea_100, eval_code_rename hC, ih, hsub, ← AlgHom.map_det, neg_one_pow_eq_if_odd]
    simp [tangent_finrank_eq_trdeg_of_adjoin_eq_top]

end Laws

section Computable

variable {γ : Type} [Primcodable γ]

@[fun_prop] theorem com_103 {f g : γ → Sea_100} (hf : Computable f) (hg : Computable g) :
    Computable fun a => Sea_100.fg_adjoin_and_is_transcendence_basis (f a) (g a) := primrec_transcendence_basis_search.to_comp.comp hf hg

@[fun_prop] theorem com_126 {f g : γ → Sea_100} (hf : Computable f) (hg : Computable g) :
    Computable fun a => Sea_100.mul (f a) (g a) := primrec_mul_1.to_comp.comp hf hg

@[fun_prop] theorem com_110 {f : γ → ℕ} (hf : Computable f) : Computable fun a => Nat.bodd (f a) :=
  Primrec.nat_bodd.to_comp.comp hf

theorem computable_search_accepts : Computable Sea_100.search_accepts := primrec_search_accepts.to_comp

theorem computable_derivative_code : Computable₂ Sea_100.derivation_complexity_bound := primrec_derivation_complexity.to_comp

@[fun_prop] theorem com_117 {f : γ → ℕ → ℕ} (hf : Computable fun x : γ × ℕ => f x.1 x.2)
    {c : γ → Sea_100} (hc : Computable c) : Computable fun a => reindex_search_procedure (f a) (c a) := by
  unfold reindex_search_procedure
  fun_prop

@[fun_prop] theorem com_121 {L : γ → List ℕ} (hL : Computable L) {d : γ → ℕ → Sea_100}
    (hd : Computable fun x : γ × ℕ => d x.1 x.2) : Computable fun a => list_search_procedure (L a) (d a) := by
  unfold list_search_procedure tendsto_of_flat_valuation_transfer
  fun_prop

@[fun_prop] theorem com_122 {c : γ → Sea_100} (hc : Computable c) {d : γ → ℕ → Sea_100}
    (hd : Computable fun x : γ × ℕ => d x.1 x.2) : Computable fun a => compose_search (c a) (d a) := by
  unfold compose_search
  fun_prop

theorem com_115 : Computable fun x : ℕ × ℕ => pair_succ_snd_with_threshold_shift x.1 x.2 := by
  have hu1 : Computable fun x : ℕ × ℕ => (Nat.unpair x.2).1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hu2 : Computable fun x : ℕ × ℕ => (Nat.unpair x.2).2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  exact ind_102.val_166.computable_nat_pair (ind_102.val_166.add hu1 (ind_102.val_166.min (ind_102.val_166.fg_adjoin_and_is_transcendence_basis (ind_102.val_166.add hu1 (Computable.const 1))
    Computable.fst) (Computable.const 1))) (ind_102.val_166.add hu2 (Computable.const 1))

theorem com_116 : Computable fun q : ℕ × Sea_100 => modify_search_procedure q.1 q.2 := by
  have hs := com_115
  refine (ind_102.val_166.com_100 (f := fun q : ℕ × Sea_100 => List.range (q.1 + 1)) (by fun_prop)
    (h := fun q i => Sea_100.mul [(Nat.bodd i, [Nat.pair i 0])] (reindex_search_procedure (pair_succ_snd_with_threshold_shift i) q.2)) ?_).of_eq
    fun q => rfl
  fun_prop

theorem iterate_step_eq_determinant_code (n : ℕ) :
    (fun q : ℕ × Sea_100 => (q.1 + 1, modify_search_procedure q.1 q.2))^[n] (0, tendsto_of_flat_valuation_transfer) = (n, recursive_search_procedure n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, recursive_search_procedure]

theorem computable_determinant_code : Computable recursive_search_procedure := by
  have h := com_116
  have h2 : Computable fun n : ℕ => ((fun q : ℕ × Sea_100 => (q.1 + 1, modify_search_procedure q.1 q.2))^[n] (0, tendsto_of_flat_valuation_transfer)).2 := by
    fun_prop
  exact h2.of_eq fun n => by rw [iterate_step_eq_determinant_code]

@[fun_prop] theorem com_106 {f : γ → ℕ} (hf : Computable f) : Computable fun a => recursive_search_procedure (f a) :=
  computable_determinant_code.comp hf

end Computable

end w_arith.SearchHeights_1.variable_degree_bound
