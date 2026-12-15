import Mathlib
set_option autoImplicit false

namespace RecursiveComplexity.RecursiveSequences
open Filter

def Num_100 (P : ℕ → (ℕ → Prop) → Prop) : Prop := ∃ (b : ℕ → ℕ) (p : ℕ → ℕ → Prop), Primrec b ∧ PrimrecRel p ∧
  ∀ e t u, (∀ a < b e, t a ↔ u / 2 ^ a % 2 = 1) → (P e t ↔ p e u)

variable {P Q : ℕ → (ℕ → Prop) → Prop} {f : ℕ → ℕ}

theorem primrec_two_pow_1 : Primrec fun a : ℕ => 2 ^ a := (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2) .id

theorem Num_100.measure_singleton_eq_zero (hf : Primrec f) : Num_100 fun e t => t (f e) :=
  ⟨fun e => f e + 1, fun e u => u / 2 ^ f e % 2 = 1, Primrec.succ.comp hf, Primrec.eq.comp (Primrec.nat_mod.comp
    (Primrec.nat_div.comp .snd (primrec_two_pow_1.comp (hf.comp .fst))) (.const 2)) (.const 1), fun _ _ _ h => h _ (Nat.lt_succ_self _)⟩

theorem Num_100.prime_power_window_not : Num_100 P → Num_100 fun e t => ¬ P e t
  | ⟨b, p, hb, hp, h⟩ => ⟨b, fun e u => ¬ p e u, hb, PrimrecPred.not hp, fun e t u k => not_congr (h e t u k)⟩

theorem Num_100.eve_100 : Num_100 P → Num_100 Q → Num_100 fun e t => P e t ∧ Q e t
  | ⟨b, p, hb, hp, h⟩, ⟨b', p', hb', hp', h'⟩ => ⟨fun e => b e + b' e, fun e u => p e u ∧ p' e u, Primrec.nat_add.comp hb hb',
    PrimrecPred.and hp hp', fun e t u k => and_congr (h e t u fun a l => k a (Nat.lt_add_right _ l))
      (h' e t u fun a l => k a (Nat.lt_add_left _ l))⟩

theorem Num_100.comp (hf : Primrec f) : Num_100 P → Num_100 fun e t => P (f e) t
  | ⟨b, p, hb, hp, h⟩ => ⟨fun e => b (f e), fun e u => p (f e) u, hb.comp hf, hp.comp (hf.comp .fst) .snd, fun e => h (f e)⟩

theorem Num_100.congr (h : Num_100 P) (e : ∀ e t, P e t ↔ Q e t) : Num_100 Q :=
  (funext fun a => funext fun t => propext (e a t) : P = Q) ▸ h

theorem Num_100.projective_point_condition_mono (h : Num_100 P) (h' : Num_100 Q) : Num_100 fun e t => P e t → Q e t :=
  (h.eve_100 h'.prime_power_window_not).prime_power_window_not.congr fun _ _ => by tauto

theorem Num_100.iff (h : Num_100 P) (h' : Num_100 Q) : Num_100 fun e t => P e t ↔ Q e t :=
  ((h.projective_point_condition_mono h').eve_100 (h'.projective_point_condition_mono h)).congr fun _ _ => iff_iff_implies_and_implies.symm

theorem Num_100.true : Num_100 fun _ _ => True := ((Num_100.measure_singleton_eq_zero .id).projective_point_condition_mono (Num_100.measure_singleton_eq_zero .id)).congr fun _ _ => by simp

theorem Num_100.exists_computable_counterexample_bound (h : Num_100 P) (H : ∀ k t, ∃ e, ¬ P (Nat.pair k e) t) :
    ∃ G : ℕ → ℕ, Computable G ∧ ∀ k t, ∃ e ≤ G k, ¬ P (Nat.pair k e) t := by
  classical
  obtain ⟨b, p, hb, hp, h⟩ := h
  let R : ℕ → ℕ → Prop := fun k n => ∀ u < 2 ^ n, ∃ e < n, b (Nat.pair k e) ≤ n ∧ ¬ p (Nat.pair k e) u
  have h1 : PrimrecRel fun (e : ℕ) (y : ℕ × ℕ × ℕ) => b (Nat.pair y.2.1 e) ≤ y.2.2 ∧ ¬ p (Nat.pair y.2.1 e) y.1 :=
    have a : Primrec fun x : ℕ × ℕ × ℕ × ℕ => Nat.pair x.2.2.1 x.1 :=
      Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp .snd)) .fst
    PrimrecPred.and (Primrec.nat_le.comp (hb.comp a) (Primrec.snd.comp (Primrec.snd.comp .snd)))
      (PrimrecPred.not (hp.comp a (Primrec.fst.comp .snd)))
  have h2 : PrimrecRel fun (u : ℕ) (y : ℕ × ℕ) => ∃ e < y.2, b (Nat.pair y.1 e) ≤ y.2 ∧ ¬ p (Nat.pair y.1 e) u :=
    (h1.exists_mem_list.comp (Primrec.list_range.comp (Primrec.snd.comp .snd)) .id).of_eq fun _ => by simp
  have h3 : PrimrecPred fun y : ℕ × ℕ => R y.1 y.2 := 
    (h2.forall_mem_list.comp (Primrec.list_range.comp (primrec_two_pow_1.comp .snd)) .id).of_eq fun _ => by simp [R]
  have ex : ∀ k, ∃ n, R k n := fun k => by
    by_contra eva_108
    simp only [R, not_exists, not_forall, not_and, not_not] at eva_108
    choose u _ hu using eva_108
    obtain ⟨e, he⟩ := H k fun a => ∀ᶠ n in hyperfilter ℕ, u n / 2 ^ a % 2 = 1
    have e1 : ∀ᶠ n in hyperfilter ℕ, ∀ a ∈ Set.Iio (b (Nat.pair k e)),
        ((∀ᶠ n in hyperfilter ℕ, u n / 2 ^ a % 2 = 1) ↔ u n / 2 ^ a % 2 = 1) :=
      (eventually_all_finite (Set.finite_Iio _)).2 fun a _ => by
        by_cases c : ∀ᶠ n in hyperfilter ℕ, u n / 2 ^ a % 2 = 1
        · exact c.mono fun n h => iff_of_true c h
        · exact (Ultrafilter.eventually_not.2 c).mono fun n h => iff_of_false c h
    obtain ⟨n, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := (e1.and (Nat.hyperfilter_le_atTop
      ((eventually_gt_atTop e).and (eventually_ge_atTop (b (Nat.pair k e)))))).exists
    exact he ((h _ _ _ n1).2 (hu n e power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power))
  refine ⟨fun k => Nat.find (ex k), Computable.find h3.computablePred ex, fun k t => ?_⟩
  obtain ⟨e, e1, e2, spe_100⟩ := Nat.find_spec (ex k) (Nat.ofBits fun a : Fin (Nat.find (ex k)) => decide (t a))
    (Nat.ofBits_lt_two_pow _)
  refine ⟨e, e1.le, fun c => spe_100 ((h _ _ _ fun a l => ?_).1 c)⟩
  have := Nat.testBit_ofBits_lt (fun a : Fin (Nat.find (ex k)) => decide (t a)) a (l.trans_le e2)
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide] at this
  exact this.symm

def height_bound_of_cm_count (e i : ℕ) : ℕ := ((fun e : ℕ => e.unpair.2)^[i] e).unpair.1
theorem decode_coordinate_succ (e i : ℕ) : height_bound_of_cm_count e (i + 1) = height_bound_of_cm_count e.unpair.2 i := rfl
@[simp] theorem decode_pair_first (x e : ℕ) : height_bound_of_cm_count (Nat.pair x e) 0 = x := by simp [height_bound_of_cm_count]
@[simp] theorem decode_pair_succ (x e i : ℕ) : height_bound_of_cm_count (Nat.pair x e) (i + 1) = height_bound_of_cm_count e i := by rw [decode_coordinate_succ, Nat.unpair_pair]
theorem decode_coordinate_le (e i : ℕ) : height_bound_of_cm_count e i ≤ e := by
  induction i generalizing e with
  | zero => exact Nat.unpair_left_le e
  | succ i ih => exact (ih _).trans (Nat.unpair_right_le e)
theorem primrec_unpair_snd_1 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp .unpair
theorem primrec_height_bound_1 (i : ℕ) : Primrec fun e => height_bound_of_cm_count e i := by
  induction i with
  | zero => exact Primrec.fst.comp .unpair
  | succ i ih => exact ih.comp primrec_unpair_snd_1

variable {U : Type}
abbrev OrthogonalMatrixSplitting (U : Type) : Type := ((ℕ → U) → U) × (U → U → Prop)
def val (D : ℕ → OrthogonalMatrixSplitting U) (B : U) : ℕ → U
  | 0 => B
  | n + 1 => (D n.unpair.1).1 fun i => val D B (height_bound_of_cm_count n.unpair.2 i)
decreasing_by exact Nat.lt_succ_of_le ((decode_coordinate_le _ _).trans (Nat.unpair_right_le _))
def coordinate_field_condition_matrix (c e : ℕ) : ℕ := Nat.pair c e + 1
def prime_power_window_of_primrec (c x y : ℕ) : ℕ := Nat.pair c (Nat.pair x y)
def compatibility_of_iteration (D : ℕ → OrthogonalMatrixSplitting U) (B : U) (a : ℕ) : Prop := (D a.unpair.1).2 (val D B a.unpair.2.unpair.1) (val D B a.unpair.2.unpair.2)
theorem place_val_zero (D : ℕ → OrthogonalMatrixSplitting U) (B : U) : val D B 0 = B := by rw [val]
theorem val_coordinate_field_matrix {D : ℕ → OrthogonalMatrixSplitting U} {c : ℕ} {y : OrthogonalMatrixSplitting U} (h : D c = y) (B : U) (e : ℕ) :
    val D B (coordinate_field_condition_matrix c e) = y.1 fun i => val D B (height_bound_of_cm_count e i) := by rw [coordinate_field_condition_matrix, val, Nat.unpair_pair, h]
theorem encoded_relation_iff {D : ℕ → OrthogonalMatrixSplitting U} {c : ℕ} {y : OrthogonalMatrixSplitting U} (h : D c = y) (B : U) (x x' : ℕ) :
    compatibility_of_iteration D B (prime_power_window_of_primrec c x x') ↔ y.2 (val D B x) (val D B x') := by simp only [compatibility_of_iteration, prime_power_window_of_primrec, Nat.unpair_pair, h]
theorem primrec_coordinate_matrix (c : ℕ) (hf : Primrec f) : Primrec fun e => coordinate_field_condition_matrix c (f e) := Primrec.succ.comp (Primrec₂.natPair.comp (.const c) hf)
theorem primrec_nested_pair {g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun e => Nat.pair (f e) (Nat.pair (g e) 0) :=
  Primrec₂.natPair.comp hf (Primrec₂.natPair.comp hg (.const 0))
theorem Num_100.prime_power_window_of_primrec (c : ℕ) {g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Num_100 fun e t => t (prime_power_window_of_primrec c (f e) (g e)) :=
  .measure_singleton_eq_zero (Primrec₂.natPair.comp (.const c) (Primrec₂.natPair.comp hf hg))

def AffineRelationSystem (C : (OrthogonalMatrixSplitting U → ℕ) → (ℕ → Prop) → Prop) (C₀ : (OrthogonalMatrixSplitting U → ℕ) → (ℕ → OrthogonalMatrixSplitting U) → U → Prop) : Prop :=
  ∃ S : Set (OrthogonalMatrixSplitting U), S.Finite ∧ ∀ c, ∃ P, Num_100 P ∧ (∀ t, (∀ e, P e t) → C c t) ∧
    ∀ D B, (∀ y ∈ S, D (c y) = y) → (∀ e, P e (compatibility_of_iteration D B)) ∧ C₀ c D B
variable {C C' : (OrthogonalMatrixSplitting U → ℕ) → (ℕ → Prop) → Prop} {C₀ C₀' : (OrthogonalMatrixSplitting U → ℕ) → (ℕ → OrthogonalMatrixSplitting U) → U → Prop}
theorem AffineRelationSystem.mono (h : AffineRelationSystem C C₀) (i : ∀ c t, C c t → C' c t) (i₀ : ∀ c D B, C₀ c D B → C₀' c D B) : AffineRelationSystem C' C₀' :=
  h.imp fun _ h => ⟨h.1, fun c => (h.2 c).imp fun _ h => ⟨h.1, fun t k => i c t (h.2.1 t k), fun D B k =>
    ⟨(h.2.2 D B k).1, i₀ c D B (h.2.2 D B k).2⟩⟩⟩
theorem AffineRelationSystem.eve_100 : AffineRelationSystem C C₀ → AffineRelationSystem C' C₀' → AffineRelationSystem (fun c t => C c t ∧ C' c t) fun c D B => C₀ c D B ∧ C₀' c D B
  | ⟨S, f, h⟩, ⟨S', f', h'⟩ => ⟨S ∪ S', f.union f', fun c =>
    let ⟨_, a, b, d⟩ := h c
    let ⟨_, a', b', d'⟩ := h' c
    ⟨_, a.eve_100 a', fun t k => ⟨b t fun e => (k e).1, b' t fun e => (k e).2⟩, fun D B k =>
      have r := d D B fun y m => k y (.inl m)
      have r' := d' D B fun y m => k y (.inr m)
      ⟨fun e => ⟨r.1 e, r'.1 e⟩, r.2, r'.2⟩⟩⟩
theorem AffineRelationSystem.sym (y : OrthogonalMatrixSplitting U) : AffineRelationSystem (fun _ _ => True) fun c D _ => D (c y) = y :=
  ⟨{y}, Set.finite_singleton y, fun _ => ⟨_, .true, fun _ _ => trivial, fun _ _ k => ⟨fun _ => trivial, k y rfl⟩⟩⟩
theorem AffineRelationSystem.triv (h : ∀ c t, C c t) (h₀ : ∀ c D B, C₀ c D B) : AffineRelationSystem C C₀ :=
  ⟨∅, Set.finite_empty, fun c => ⟨_, .true, fun t _ => h c t, fun D B _ => ⟨fun _ => trivial, h₀ c D B⟩⟩⟩
theorem AffineRelationSystem.affine_relation_system_and (h : AffineRelationSystem C C₀) {A : (OrthogonalMatrixSplitting U → ℕ) → ℕ → (ℕ → Prop) → Prop} (g : ∀ c, Num_100 (A c))
    (s : ∀ c D B, C₀ c D B → ∀ e, A c e (compatibility_of_iteration D B)) : AffineRelationSystem (fun c t => C c t ∧ ∀ e, A c e t) C₀ :=
  h.imp fun _ h => ⟨h.1, fun c =>
    let ⟨_, a, b, d⟩ := h.2 c
    ⟨_, a.eve_100 (g c), fun t k => ⟨b t fun e => (k e).1, fun e => (k e).2⟩, fun D B k =>
      ⟨fun e => ⟨(d D B k).1 e, s c D B (d D B k).2 e⟩, (d D B k).2⟩⟩⟩
theorem AffineRelationSystem.differential_elimination_bound [Nonempty U] (h : AffineRelationSystem C C₀) : ∃ c D P, Num_100 P ∧ (∀ t, (∀ e, P e t) → C c t) ∧
    ∀ B, (∀ e, P e (compatibility_of_iteration D B)) ∧ C₀ c D B := by
  obtain ⟨S, f, h⟩ := h
  obtain ⟨D, hD⟩ := Set.countable_iff_exists_subset_range.1 f.countable
  obtain ⟨P, a, b, d⟩ := h (Function.invFun D)
  exact ⟨_, D, P, a, b, fun B => d D B fun y m => Function.invFun_eq (hD m)⟩

theorem invariant_quotient_out {β : Type} {r : ℕ → ℕ → Prop} (h : ℕ → β) (H : ∀ x y, r x y → h x = h y) (x : ℕ) :
    h (Quot.mk r x).out = h x := congrArg (Quot.lift h H) (Quot.out_eq (Quot.mk r x))
theorem forall_triples_of_forall_codes {A : ℕ → ℕ → ℕ → Prop} (h : ∀ e, A (height_bound_of_cm_count e 0) (height_bound_of_cm_count e 1) (height_bound_of_cm_count e 2)) (x y z : ℕ) : A x y z := by
  simpa using h (Nat.pair x (Nat.pair y (Nat.pair z 0)))
end RecursiveComplexity.RecursiveSequences
