import P.FgAdjoinAndIsTranscendenceBasis_M41145

namespace ind_102.val_166

attribute [fun_prop] Computable

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem id' : Computable fun a : α => a := Computable.id

@[fun_prop] theorem const (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem comp {f : β → σ} {g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem exi_114 {f : α → β} {g : α → γ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => (f a, g a) := hf.pair hg

@[fun_prop] theorem exists_level_three_translate {f : α → β × γ} (hf : Computable f) : Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem snd {f : α → β × γ} (hf : Computable f) : Computable fun a => (f a).2 :=
  Computable.snd.comp hf

@[fun_prop] theorem computable_fin_apply {n : ℕ} (i : Fin n) : Computable fun f : Fin n → σ => f i :=
  (IntegralFieldRealization.cont_diff_at_complex_linear_apply Primrec.id i).to_comp

theorem exists_rescaled_parameter_bounds {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α → γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

@[fun_prop] theorem computable_fin_of_coordinatewise {n : ℕ} {f : α → Fin n → σ} (hf : ∀ i, Computable fun a => f a i) :
    Computable fun a i => f a i := by
  induction n with
  | zero => exact (Computable.const default).of_eq fun _ => Subsingleton.elim _ _
  | succ n ih =>
    have h := (IntegralFieldRealization.bound_of_adjoint_spectral_condition (α := σ × (Fin n → σ)) Primrec.fst Primrec.snd).to_comp.comp
      ((hf 0).pair (ih fun i => hf i.succ))
    exact h.of_eq fun a => Fin.cons_self_tail (f a)

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem resolution_step_of_smooth : Computable fun a => (f a).succ := Computable.succ.comp hf
@[fun_prop] theorem exists_preimage_of_polynomial_relation : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf
@[fun_prop] theorem natCast : Computable fun a => (f a : ℤ) := IntegralFieldRealization.natCast.to_comp.comp hf
@[fun_prop] theorem computable_realization_comp : Computable fun a => IntegralFieldRealization.computable_realization_comp (f a) := IntegralFieldRealization.primrec_realization_comp.to_comp.comp hf
@[fun_prop] theorem computable_unpair : Computable fun a => (f a).unpair := Computable.unpair.comp hf

@[fun_prop] theorem counting_profile_condition_factorial : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (exists_rescaled_parameter_bounds Primrec.nat_mul (resolution_step_of_smooth (exists_level_three_translate Computable.snd)) (snd Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg
@[fun_prop] theorem add : Computable fun a => f a + g a := exists_rescaled_parameter_bounds Primrec.nat_add hf hg
@[fun_prop] theorem fg_adjoin_and_is_transcendence_basis : Computable fun a => f a - g a := exists_rescaled_parameter_bounds Primrec.nat_sub hf hg
@[fun_prop] theorem mul : Computable fun a => f a * g a := exists_rescaled_parameter_bounds Primrec.nat_mul hf hg
@[fun_prop] theorem hol_100 : Computable fun a => f a / g a := exists_rescaled_parameter_bounds Primrec.nat_div hf hg
@[fun_prop] theorem is_integral_quotient_of_prime_tests : Computable fun a => f a % g a := exists_rescaled_parameter_bounds Primrec.nat_mod hf hg
@[fun_prop] theorem max : Computable fun a => max (f a) (g a) := exists_rescaled_parameter_bounds Primrec.nat_max hf hg
@[fun_prop] theorem min : Computable fun a => min (f a) (g a) := exists_rescaled_parameter_bounds Primrec.nat_min hf hg
@[fun_prop] theorem computable_nat_pair : Computable fun a => Nat.pair (f a) (g a) :=
  exists_rescaled_parameter_bounds Primrec₂.natPair hf hg
@[fun_prop] theorem pow : Computable fun a => f a ^ g a :=
  exists_rescaled_parameter_bounds (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg
@[fun_prop] theorem primrec_int_gcd : Computable fun a => Nat.gcd (f a) (g a) :=
  (IntegralFieldRealization.primrec_gcd Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)

end Nat

section Int
variable {f g : α → ℤ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computable_neg : Computable fun a => -f a := (IntegralFieldRealization.exi_106 Primrec.id).to_comp.comp hf
@[fun_prop] theorem primrec_nat_abs : Computable fun a => (f a).natAbs :=
  (IntegralFieldRealization.primrec_nat_abs Primrec.id).to_comp.comp hf
@[fun_prop] theorem induced_differential_operator : Computable fun a => (f a).toNat := IntegralFieldRealization.localized_indicator_weight_sub_eq.to_comp.comp hf
@[fun_prop] theorem computable_pow_of_computable_exponent_1 {n : α → ℕ} (hn : Computable n) : Computable fun a => f a ^ n a :=
  (IntegralFieldRealization.pow Primrec.fst Primrec.snd).to_comp.comp (hf.pair hn)

include hg
@[fun_prop] theorem computable_pointwise_add : Computable fun a => f a + g a :=
  (IntegralFieldRealization.add Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)
@[fun_prop] theorem ring_submonoid : Computable fun a => f a - g a :=
  (IntegralFieldRealization.fg_adjoin_and_is_transcendence_basis Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)
@[fun_prop] theorem computable_mul_1 : Computable fun a => f a * g a :=
  (IntegralFieldRealization.mul Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)

end Int

@[fun_prop] theorem polynomial_family_assignment {f : α → β} (hf : Computable f) :
    Computable fun a => Encodable.encode (f a) := Computable.encode.comp hf

@[fun_prop] theorem cond_1 {c : α → Bool} {f g : α → σ} (hc : Computable c) (hf : Computable f)
    (hg : Computable g) : Computable fun a => cond (c a) (f a) (g a) := hc.cond hf hg

theorem computable_ite {c : α → Prop} [DecidablePred c] {f g : α → σ} (hc : ComputablePred c)
    (hf : Computable f) (hg : Computable g) : Computable fun a => if c a then f a else g a := by
  simpa [Bool.cond_decide] using hc.decide.cond hf hg

@[fun_prop] theorem iterate {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (snd Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem bound_of_adjoint_spectral_condition {x : α → β} (hx : Computable x) : Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf
@[fun_prop] theorem boundary_relation_append (hg : Computable g) : Computable fun a => f a ++ g a :=
  Computable.list_append.comp hf hg
@[fun_prop] theorem tuple_height : Computable fun a => (f a).length := Computable.list_length.comp hf
@[fun_prop] theorem polarization_comparison : Computable fun a => (f a).reverse := Computable.list_reverse.comp hf
@[fun_prop] theorem chart_comparison_of_graded_generators : Computable fun a => (f a).tail := Primrec.list_tail.to_comp.comp hf

@[fun_prop] theorem computable_list_get_default {n : α → ℕ} {d : α → β} (hn : Computable n) (hd : Computable d) :
    Computable fun a => (f a).getD (n a) (d a) :=
  (Computable.option_getD (Computable.list_getElem?.comp hf hn) hd).of_eq fun a => by simp

@[fun_prop] theorem computable_idx_of [DecidableEq β] {x : α → β} (hx : Computable x) :
    Computable fun a => (f a).idxOf (x a) := exists_rescaled_parameter_bounds Primrec.list_idxOf hx hf

@[fun_prop] theorem foldl {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (exists_level_three_translate Computable.snd))
      (snd Computable.snd)
      (hh.comp ((exists_level_three_translate Computable.fst).pair ((snd (snd Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (tuple_height hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem foldr {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (foldl (polarization_comparison hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((snd Computable.snd).pair (exists_level_three_translate Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem map {h : α → β → σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (foldr hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (bound_of_adjoint_spectral_condition (snd Computable.snd) (hh.comp (Computable.fst.pair (exists_level_three_translate Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] theorem com_100 {h : α → β → List σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).flatMap (h a) :=
  (foldr hf (h := fun a b l => h a b ++ l) (s := fun _ => [])
    (boundary_relation_append (hh.comp (Computable.fst.pair (exists_level_three_translate Computable.snd))) (snd Computable.snd))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] theorem computable_filter {h : α → β → Bool} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).filter (h a) :=
  (foldr hf (h := fun a b l => bif h a b then b :: l else l) (s := fun _ => [])
    (cond_1 (hh.comp (Computable.fst.pair (exists_level_three_translate Computable.snd)))
      (bound_of_adjoint_spectral_condition (snd Computable.snd) (exists_level_three_translate Computable.snd)) (snd Computable.snd))
    (Computable.const _)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih => cases h2 : h a b <;> simp [h2, ← ih]

@[fun_prop] theorem computable_sublists : Computable fun a => (f a).sublists' :=
  (foldr hf (h := fun _ b (l : List (List β)) => l ++ l.map fun x => b :: x) (s := fun _ => [[]])
    (by fun_prop) (Computable.const _)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih => simp [List.sublists'_cons, ← ih]

end List

@[fun_prop] theorem computable_list_sum_3 {f : α → List ℕ} (hf : Computable f) : Computable fun a => (f a).sum :=
  (foldr hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

@[fun_prop] theorem computable_list_sum_2 {f : α → List ℤ} (hf : Computable f) : Computable fun a => (f a).sum :=
  (foldr hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

@[fun_prop] theorem computable_replicate {n : α → ℕ} {x : α → β} (hn : Computable n) (hx : Computable x) :
    Computable fun a => List.replicate (n a) (x a) :=
  (map (exists_preimage_of_polynomial_relation hn) (h := fun a _ => x a) (by fun_prop)).of_eq fun a => by simp

section Pred
variable {p q : α → Prop}

theorem comp_pow_eq_pow_comp {p : β → Prop} (hp : ComputablePred p) {g : α → β} (hg : Computable g) :
    ComputablePred fun a => p (g a) := by
  classical
  exact (hp.decide.comp hg).computablePred

theorem eventually_mono (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ∧ q a := by
  classical
  exact Computable.computablePred ((exists_rescaled_parameter_bounds Primrec.and hp.decide hq.decide).of_eq fun a => by simp)

theorem computable_pred_or (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ∨ q a :=
  (eventually_mono hp.not hq.not).not.of_eq fun _ => by tauto

theorem computable_pred_imp (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a → q a :=
  (eventually_mono hp hq.not).not.of_eq fun _ => by tauto

theorem computable_iff_1 (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ↔ q a :=
  (eventually_mono (computable_pred_imp hp hq) (computable_pred_imp hq hp)).of_eq fun _ => by tauto

theorem computable_pred_eq {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a = g a :=
  comp_pow_eq_pow_comp (PrimrecPred.computablePred (Primrec.eq (α := β))) (hf.pair hg)

theorem pow_le_restrict_scalars {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ≤ g a :=
  comp_pow_eq_pow_comp (PrimrecPred.computablePred Primrec.nat_le) (hf.pair hg)

theorem prod_lt_prod_iff {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a < g a := pow_le_restrict_scalars (resolution_step_of_smooth hf) hg

theorem pow_dvd_of_integral_evaluations {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ∣ g a :=
  (computable_pred_eq (is_integral_quotient_of_prime_tests hg hf) (const 0)).of_eq fun _ => (Nat.dvd_iff_mod_eq_zero ..).symm

theorem computable_pred_dvd {f g : α → ℤ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ∣ g a :=
  (pow_dvd_of_integral_evaluations (primrec_nat_abs hf) (primrec_nat_abs hg)).of_eq fun _ => Int.natAbs_dvd_natAbs

theorem computable_pred_forall_mem_list {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2) {l : α → List β}
    (hl : Computable l) : ComputablePred fun a => ∀ b ∈ l a, r a b := by
  classical
  exact (computable_pred_eq (computable_filter hl (h := fun a b => decide (r a b)) hr.decide) hl).of_eq fun a => by simp

theorem computable_pred_exists_mem_list {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2) {l : α → List β}
    (hl : Computable l) : ComputablePred fun a => ∃ b ∈ l a, r a b :=
  (computable_pred_forall_mem_list (r := fun a b => ¬ r a b) hr.not hl).not.of_eq fun _ => by simp

theorem eval_pair_mem_of_variables_mem {x : α → β} {l : α → List β} (hx : Computable x) (hl : Computable l) :
    ComputablePred fun a => x a ∈ l a :=
  (computable_pred_exists_mem_list (r := fun a b => b = x a) (computable_pred_eq (by fun_prop) (by fun_prop)) hl).of_eq fun _ => by simp

theorem computable_pred_forall_finite {ι : Type} [Finite ι] {r : ι → α → Prop} (hr : ∀ i, ComputablePred (r i)) :
    ComputablePred fun a => ∀ i, r i a := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ComputablePred fun a => ∀ i ∈ s, r i a from
    (this Finset.univ).of_eq fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (computable_pred_eq (const 0) (const 0)).of_eq fun _ => by simp
  | insert i s _ ih => exact (eventually_mono (hr i) ih).of_eq fun _ => by simp

theorem computable_pred_prime_comp {f : α → ℕ} (hf : Computable f) : ComputablePred fun a => (f a).Prime :=
  (eventually_mono (pow_le_restrict_scalars (const 2) hf) (computable_pred_forall_mem_list (r := fun a m => m ∣ f a → m = 1)
    (computable_pred_imp (pow_dvd_of_integral_evaluations (by fun_prop) (by fun_prop)) (computable_pred_eq (by fun_prop) (by fun_prop))) (exists_preimage_of_polynomial_relation hf))).of_eq
    fun _ => by simp [Nat.prime_def_lt]

end Pred

example (R : ℕ → List β) (hR : Computable R) (d : β) :
    Computable fun x : (ℕ × ℕ) × List β × (Fin 2 → Fin 2 → ℤ × ℤ) =>
      ((R (x.1.1 + 2)).map fun z => (z, x.2.1.getD x.1.2 d, (x.2.2 0 1).1 * 2),
        fun i j : Fin 2 => x.2.2 j i, [x.1.1, x.1.2.factorial]) := by
  fun_prop

end ind_102.val_166
