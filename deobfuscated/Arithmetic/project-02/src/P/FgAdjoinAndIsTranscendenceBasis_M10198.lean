import P.ModelLiftingPrinciples_M15797

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition

variable {L : Type} [Field L]

private def laurent_order_condition_3 (d : ℤ) (c : L⸨X⸩) : Prop := ∀ n, c.coeff n ≠ 0 → -d ≤ n ∧ n ≤ 0

private lemma laurent_bound_zero (d : ℤ) : laurent_order_condition_3 d (0 : L⸨X⸩) := by
  intro n hn
  simp at hn

private lemma laurent_order_condition_3.add {d : ℤ} {c c' : L⸨X⸩} (h : laurent_order_condition_3 d c) (h' : laurent_order_condition_3 d c') :
    laurent_order_condition_3 d (c + c') := by
  intro n hn
  rw [HahnSeries.coeff_add] at hn
  by_cases h1 : c.coeff n = 0
  · rw [h1, zero_add] at hn
    exact h' n hn
  · exact h n h1

private lemma laurent_order_condition_3.exi_106 {d : ℤ} {c : L⸨X⸩} (h : laurent_order_condition_3 d c) : laurent_order_condition_3 d (-c) := by
  intro n hn
  rw [HahnSeries.coeff_neg, neg_ne_zero] at hn
  exact h n hn

private lemma laurent_order_condition_3.mono {d d' : ℤ} (hd : d ≤ d') {c : L⸨X⸩} (h : laurent_order_condition_3 d c) :
    laurent_order_condition_3 d' c := by
  intro n hn
  obtain ⟨h1, h2⟩ := h n hn
  exact ⟨by linarith, h2⟩

private lemma laurent_order_condition_3.mul {d d' : ℤ} {c c' : L⸨X⸩} (h : laurent_order_condition_3 d c) (h' : laurent_order_condition_3 d' c') :
    laurent_order_condition_3 (d + d') (c * c') := by
  intro n hn
  obtain ⟨p, hp, q, hq, hpq⟩ := HahnSeries.support_mul_subset ((HahnSeries.mem_support _ _).2 hn)
  obtain ⟨hp1, hp2⟩ := h p hp
  obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := h' q hq
  subst hpq
  constructor <;> linarith

private lemma laurent_order_condition_3.smul (r : L) {d : ℤ} {c : L⸨X⸩} (h : laurent_order_condition_3 d c) :
    laurent_order_condition_3 d (r • c) := by
  intro n hn
  rw [HahnSeries.coeff_smul, smul_eq_mul] at hn
  exact h n (right_ne_zero_of_mul hn)

private lemma negative_single_laurent_condition (k : ℕ) (r : L) :
    laurent_order_condition_3 k (HahnSeries.single (-(k : ℤ)) r : L⸨X⸩) := by
  intro n hn
  rw [HahnSeries.coeff_single] at hn
  split_ifs at hn with h
  · subst h
    constructor <;> simp
  · exact absurd rfl hn

private lemma laurent_bound_one : laurent_order_condition_3 0 (1 : L⸨X⸩) := by
  intro n hn
  rw [HahnSeries.coeff_one] at hn
  split_ifs at hn with h
  · subst h
    simp
  · exact absurd rfl hn

private def weighted_laurent_condition {ι : Type} [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) (d : ℤ) (z : L⸨X⸩) :
    Prop :=
  ∃ c : ι → L⸨X⸩, z = ∑ i, c i * m i ∧ ∀ i, laurent_order_condition_3 (d - w i) (c i)

private def weighted_laurent_condition_1 {ι : Type} [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) : Prop :=
  ∀ i j, weighted_laurent_condition m w (w i + w j) (m i * m j)

section Span

variable {ι : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ}

private lemma weighted_laurent_zero (d : ℤ) : weighted_laurent_condition m w d 0 := by
  exact ⟨0, by simp, fun _ => laurent_bound_zero _⟩

private lemma weighted_laurent_condition.add {d : ℤ} {z z' : L⸨X⸩} (h : weighted_laurent_condition m w d z)
    (h' : weighted_laurent_condition m w d z') : weighted_laurent_condition m w d (z + z') := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨c', rfl, hc'⟩ := h'
  exact ⟨c + c', by simp [add_mul, Finset.sum_add_distrib], fun i => (hc i).add (hc' i)⟩

private lemma weighted_laurent_condition.exi_106 {d : ℤ} {z : L⸨X⸩} (h : weighted_laurent_condition m w d z) :
    weighted_laurent_condition m w d (-z) := by
  obtain ⟨c, rfl, hc⟩ := h
  exact ⟨-c, by simp [Finset.sum_neg_distrib], fun i => (hc i).exi_106⟩

private lemma weighted_laurent_condition.fg_adjoin_and_is_transcendence_basis {d : ℤ} {z z' : L⸨X⸩} (h : weighted_laurent_condition m w d z)
    (h' : weighted_laurent_condition m w d z') : weighted_laurent_condition m w d (z - z') := by
  rw [sub_eq_add_neg]
  exact h.add h'.exi_106

private lemma weighted_laurent_condition.mono {d d' : ℤ} (hd : d ≤ d') {z : L⸨X⸩} (h : weighted_laurent_condition m w d z) :
    weighted_laurent_condition m w d' z := by
  obtain ⟨c, hz, hc⟩ := h
  exact ⟨c, hz, fun i => (hc i).mono (by linarith)⟩

private lemma weighted_laurent_condition.smul (r : L) {d : ℤ} {z : L⸨X⸩} (h : weighted_laurent_condition m w d z) :
    weighted_laurent_condition m w d (r • z) := by
  obtain ⟨c, rfl, hc⟩ := h
  refine ⟨r • c, ?_, fun i => (hc i).smul r⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]

private lemma weighted_laurent_condition.pol_100 {κ : Type} (s : Finset κ) {d : ℤ} (z : κ → L⸨X⸩)
    (h : ∀ k ∈ s, weighted_laurent_condition m w d (z k)) : weighted_laurent_condition m w d (∑ k ∈ s, z k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weighted_laurent_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma weighted_laurent_condition.weighted_laurent_mul_1 {a d : ℤ} {p z : L⸨X⸩} (hp : laurent_order_condition_3 a p)
    (hz : weighted_laurent_condition m w d z) : weighted_laurent_condition m w (a + d) (p * z) := by
  obtain ⟨c, rfl, hc⟩ := hz
  refine ⟨fun i => p * c i, by simp [Finset.mul_sum, mul_assoc], fun i => ?_⟩
  have := hp.mul (hc i)
  rwa [← add_sub_assoc] at this

private lemma weighted_laurent_condition_apply (i : ι) : weighted_laurent_condition m w (w i) (m i) := by
  classical
  refine ⟨Pi.single i 1, by simp [Pi.single_apply], fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simpa using laurent_bound_one
  · rw [Pi.single_eq_of_ne hj]
    exact laurent_bound_zero _

private lemma weighted_laurent_condition.mul (hm : weighted_laurent_condition_1 m w) {d d' : ℤ} {z z' : L⸨X⸩}
    (hz : weighted_laurent_condition m w d z) (hz' : weighted_laurent_condition m w d' z') :
    weighted_laurent_condition m w (d + d') (z * z') := by
  obtain ⟨c, rfl, hc⟩ := hz
  obtain ⟨c', rfl, hc'⟩ := hz'
  rw [Finset.sum_mul_sum]
  refine weighted_laurent_condition.pol_100 _ _ fun i _ => weighted_laurent_condition.pol_100 _ _ fun j _ => ?_
  have h := weighted_laurent_condition.weighted_laurent_mul_1 ((hc i).mul (hc' j)) (hm i j)
  have e : c i * m i * (c' j * m j) = c i * c' j * (m i * m j) := by ring
  rw [e]
  exact h.mono (by linarith)

private lemma weighted_laurent_condition.pow (hm : weighted_laurent_condition_1 m w) (h1 : weighted_laurent_condition m w 0 1)
    {d : ℤ} {z : L⸨X⸩} (hz : weighted_laurent_condition m w d z) (n : ℕ) :
    weighted_laurent_condition m w (n * d) (z ^ n) := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    exact (weighted_laurent_condition.mul hm ih hz).mono (by push_cast; linarith)

end Span

private structure WeightedLaurentFamily (L : Type) [Field L] where
  ι : Type
  [fintype : Fintype ι]
  m : ι → L⸨X⸩
  w : ι → ℕ
  finite_weight_condition_7 : weighted_laurent_condition_1 m w
  one_mem : weighted_laurent_condition m w 0 1

attribute [local instance] WeightedLaurentFamily.fintype

private def WeightedLaurentFamily.point_lies_in_open (F : WeightedLaurentFamily L) (d : ℤ) (z : L⸨X⸩) : Prop :=
  weighted_laurent_condition F.m F.w d z

private lemma exists_singleton_laurent_frame :
    ∃ F : WeightedLaurentFamily L, Fintype.card F.ι = 1 ∧
      ∀ k : ℕ, F.point_lies_in_open k (HahnSeries.single (-(k : ℤ)) 1 : L⸨X⸩) := by
  have h1 : weighted_laurent_condition (fun _ : Unit => (1 : L⸨X⸩)) (fun _ => 0) 0 1 :=
    ⟨fun _ => 1, by simp, fun _ => by simpa using laurent_bound_one⟩
  refine ⟨WeightedLaurentFamily.mk Unit (fun _ => 1) (fun _ => 0) (fun _ _ => by simpa using h1) h1,
    by simp, fun k => ?_⟩
  exact ⟨fun _ => HahnSeries.single (-(k : ℤ)) 1, by simp, fun _ => by simpa using negative_single_laurent_condition k 1⟩

private lemma weighted_laurent_condition.weighted_laurent_linear_combination {ι κ : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ} (s : Finset κ)
    {d : ℤ} (e : κ → ℤ) (c y : κ → L⸨X⸩) (hc : ∀ k ∈ s, laurent_order_condition_3 (d - e k) (c k))
    (hy : ∀ k ∈ s, weighted_laurent_condition m w (e k) (y k)) : weighted_laurent_condition m w d (∑ k ∈ s, c k * y k) := by
  refine weighted_laurent_condition.pol_100 s (fun k => c k * y k) fun k hk => ?_
  have := (hy k hk).weighted_laurent_mul_1 (hc k hk)
  rwa [sub_add_cancel] at this

private def indexed_laurent_term {ι : Type} (m : ι → L⸨X⸩) (v : L⸨X⸩) (a : ℕ) (p : ι × Fin a) : L⸨X⸩ :=
  m p.1 * v ^ (p.2 : ℕ)

private def indexed_variable_weight {ι : Type} (w : ι → ℕ) (a b : ℕ) (p : ι × Fin a) : ℕ := w p.1 + p.2 * b

section Adjoin

variable {ι : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ} {a b : ℕ} {v : L⸨X⸩}

private lemma weighted_laurent_condition.weighted_condition_mul_pow {d : ℤ} {z : L⸨X⸩} (hz : weighted_laurent_condition m w d z) {k : ℕ}
    (hk : k < a) :
    weighted_laurent_condition (indexed_laurent_term m v a) (indexed_variable_weight w a b) (d + k * b) (z * v ^ k) := by
  obtain ⟨c, rfl, hc⟩ := hz
  have hsum : (∑ i, c i * m i) * v ^ k = ∑ i, c i * indexed_laurent_term m v a (i, ⟨k, hk⟩) := by
    rw [Finset.sum_mul]
    simp only [indexed_laurent_term, mul_assoc]
  rw [hsum]
  refine weighted_laurent_condition.weighted_laurent_linear_combination _ (fun i => ((indexed_variable_weight w a b (i, ⟨k, hk⟩) : ℕ) : ℤ)) c
    (fun i => indexed_laurent_term m v a (i, ⟨k, hk⟩)) (fun i _ => (hc i).mono (le_of_eq ?_))
    (fun i _ => weighted_laurent_condition_apply _)
  simp only [indexed_variable_weight]
  push_cast
  ring

private lemma weighted_laurent_condition.exists_equivariant_family_extension (ha : 0 < a) {d : ℤ} {z : L⸨X⸩} (hz : weighted_laurent_condition m w d z) :
    weighted_laurent_condition (indexed_laurent_term m v a) (indexed_variable_weight w a b) d z := by
  simpa using hz.weighted_condition_mul_pow (v := v) (b := b) ha

private lemma weighted_laurent_condition.weighted_laurent_mul (hm : weighted_laurent_condition_1 m w) {d d' : ℤ} {p z : L⸨X⸩}
    (hp : weighted_laurent_condition m w d p) (hz : weighted_laurent_condition (indexed_laurent_term m v a) (indexed_variable_weight w a b) d' z) :
    weighted_laurent_condition (indexed_laurent_term m v a) (indexed_variable_weight w a b) (d + d') (p * z) := by
  obtain ⟨c, rfl, hc⟩ := hz
  rw [Finset.mul_sum]
  have h_loc_5629 : ∀ q : ι × Fin a,
      p * (c q * indexed_laurent_term m v a q) = c q * ((p * m q.1) * v ^ (q.2 : ℕ)) := by
    intro q
    simp only [indexed_laurent_term]
    ring
  simp only [h_loc_5629]
  refine weighted_laurent_condition.weighted_laurent_linear_combination _ (fun q => d + ((indexed_variable_weight w a b q : ℕ) : ℤ)) c
    (fun q => (p * m q.1) * v ^ (q.2 : ℕ)) (fun q _ => (hc q).mono (le_of_eq (by ring))) (fun q _ => ?_)
  have h1 := (weighted_laurent_condition.mul hm hp (weighted_laurent_condition_apply q.1)).weighted_condition_mul_pow (v := v) (b := b) q.2.2
  refine h1.mono (le_of_eq ?_)
  simp only [indexed_variable_weight]
  push_cast
  ring

private lemma weighted_laurent_pow (hm : weighted_laurent_condition_1 m w) (h1 : weighted_laurent_condition m w 0 1) (ha : 0 < a)
    {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : weighted_laurent_condition m w a u)
    (hP : matrix_local_bound a b u v P) :
    weighted_laurent_condition (indexed_laurent_term m v a) (indexed_variable_weight w a b) (a * b) (v ^ a) := by
  obtain ⟨hP0, hP1⟩ := hP
  set G := P - X 1 ^ a + X 0 ^ b with hG
  have wed_100 : v ^ a = u ^ b - aeval ![u, v] G := by
    have hPG : P = G + X 1 ^ a - X 0 ^ b := by rw [hG]; ring
    rw [hPG] at hP0
    simp only [map_add, map_sub, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hP0
    linear_combination hP0
  rw [wed_100]
  refine weighted_laurent_condition.fg_adjoin_and_is_transcendence_basis ?_ ?_
  · have := (weighted_laurent_condition.pow hm h1 hu b).exists_equivariant_family_extension (v := v) (b := b) ha
    exact this.mono (le_of_eq (by ring))
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine weighted_laurent_condition.pol_100 _ _ fun n hn => ?_
    have hw := hP1 n hn
    have hn1 : n 1 < a := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_left _ _) hw)
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [LaurentSeries.algebraMap_apply L, HahnSeries.C_mul_eq_smul]
    have := (weighted_laurent_condition.pow hm h1 hu (n 0)).weighted_condition_mul_pow (v := v) (b := b) hn1
    refine weighted_laurent_condition.smul _ (this.mono ?_)
    exact_mod_cast hw.le

private lemma weighted_laurent_condition.weighted_laurent_change_weights (hm : weighted_laurent_condition_1 m w) (h1 : weighted_laurent_condition m w 0 1)
    (ha : 0 < a) {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : weighted_laurent_condition m w a u)
    (hP : matrix_local_bound a b u v P) {d : ℤ} {z : L⸨X⸩}
    (hz : weighted_laurent_condition (indexed_laurent_term m v a) (indexed_variable_weight w a b) d z) :
    weighted_laurent_condition (indexed_laurent_term m v a) (indexed_variable_weight w a b) (d + b) (v * z) := by
  have hva := weighted_laurent_pow hm h1 ha hu hP
  obtain ⟨c, rfl, hc⟩ := hz
  rw [Finset.mul_sum]
  have h_loc_5629 : ∀ q : ι × Fin a,
      v * (c q * indexed_laurent_term m v a q) = c q * (m q.1 * v ^ ((q.2 : ℕ) + 1)) := by
    intro q
    simp only [indexed_laurent_term]
    ring
  simp only [h_loc_5629]
  refine weighted_laurent_condition.weighted_laurent_linear_combination _ (fun q => ((indexed_variable_weight w a b q : ℕ) : ℤ) + b) c
    (fun q => m q.1 * v ^ ((q.2 : ℕ) + 1)) (fun q _ => (hc q).mono (le_of_eq (by ring))) (fun q _ => ?_)
  obtain ⟨i, k, hk⟩ := q
  rcases Nat.lt_or_ge (k + 1) a with hk' | hk'
  · have := weighted_laurent_condition_apply (m := indexed_laurent_term m v a) (w := indexed_variable_weight w a b) (i, ⟨k + 1, hk'⟩)
    refine (this.mono (le_of_eq ?_) : _)
    simp only [indexed_variable_weight]
    push_cast
    ring
  · have hka : k + 1 = a := by omega
    have := weighted_laurent_condition.weighted_laurent_mul     hm (weighted_laurent_condition_apply i) hva
    show weighted_laurent_condition _ _ _ (m       i * v ^ (k + 1))
    rw [hka]
    refine this.mono (le_of_eq ?_)
    simp only [indexed_variable_weight]
    rw [← hka]
    push_cast
    ring

private lemma weighted_laurent_condition.weighted_laurent_polynomial_extension (hm : weighted_laurent_condition_1 m w) (h1 : weighted_laurent_condition m w 0 1)
    (ha : 0 < a) {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : weighted_laurent_condition m w a u)
    (hP : matrix_local_bound a b u v P) (n : ℕ) {d : ℤ} {z : L⸨X⸩}
    (hz : weighted_laurent_condition (indexed_laurent_term m v a) (indexed_variable_weight w a b) d z) :
    weighted_laurent_condition (indexed_laurent_term m v a) (indexed_variable_weight w a b) (d + n * b) (v ^ n * z) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    have := weighted_laurent_condition.weighted_laurent_change_weights hm h1 ha hu hP ih
    rw [pow_succ', mul_assoc]
    refine this.mono (le_of_eq ?_)
    push_cast
    ring

end Adjoin

private lemma WeightedLaurentFamily.exists_family_card_mul (F : WeightedLaurentFamily L) {a b : ℕ} (ha : 0 < a)
    {u v : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : F.point_lies_in_open a u) (hP : matrix_local_bound a b u v P) :
    ∃ F' : WeightedLaurentFamily L, Fintype.card F'.ι = Fintype.card F.ι * a ∧
      (∀ d z, F.point_lies_in_open d z → F'.point_lies_in_open d z) ∧ F'.point_lies_in_open b v := by
  refine ⟨@WeightedLaurentFamily.mk L _ (F.ι × Fin a) inferInstance (indexed_laurent_term F.m v a)
    (indexed_variable_weight F.w a b) ?_ ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, k, hk⟩ ⟨j, l, hl⟩
    have h := weighted_laurent_condition.weighted_laurent_polynomial_extension F.finite_weight_condition_7 F.one_mem ha hu hP l
      ((F.finite_weight_condition_7 i j).weighted_condition_mul_pow (v := v) (b := b) hk)
    have he : indexed_laurent_term F.m v a (i, ⟨k, hk⟩) * indexed_laurent_term F.m v a (j, ⟨l, hl⟩) =
        v ^ l * (F.m i * F.m j * v ^ k) := by
      simp only [indexed_laurent_term]
      ring
    rw [he]
    refine h.mono (le_of_eq ?_)
    simp only [indexed_variable_weight]
    push_cast
    ring
  · exact F.one_mem.exists_equivariant_family_extension ha
  · simp [Fintype.card_prod, Fintype.card_fin]
  · intro d z hz
    exact weighted_laurent_condition.exists_equivariant_family_extension ha hz
  · have := weighted_laurent_condition.weighted_laurent_change_weights F.finite_weight_condition_7 F.one_mem ha hu hP (F.one_mem.exists_equivariant_family_extension ha)
    show weighted_laurent_condition _ _ _ _
    simpa using this

private lemma frame_open_condition_induction {g : ℕ} (C : FixedPairDecomposition L g) (hg : 0 < g) (hC : C.LaurentChainConditions) :
    ∀ n ≤ 2 * g, ∃ F : WeightedLaurentFamily L, Fintype.card F.ι ≤ (2 * g) ^ (n + 1) ∧
      F.point_lies_in_open (2 * g : ℕ) (C.f (2 * g)) ∧ F.point_lies_in_open (2 * g + 1 : ℕ) (C.f (2 * g + 1)) ∧
      ∀ h < n, F.point_lies_in_open (2 * g + 1 : ℕ) (C.f (2 * g + 1) + C.f h) := by
  have ha : 0 < 2 * g := by omega
  have hb : 0 < 2 * g + 1 := by omega
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨F₀, h_le_7842, h_loc_6107⟩ := exists_singleton_laurent_frame (L := L)
    have hu : F₀.point_lies_in_open (2 * g : ℕ) (C.f (2 * g)) := by
      rw [hC.base.2.2]
      exact h_loc_6107 (2 * g)
    obtain ⟨P, hP⟩ := (hC.chain (2 * g) ⟨le_rfl, by omega⟩).2
    obtain ⟨F, hcard, hsub, wed_100⟩ := F₀.exists_family_card_mul ha hu hP
    refine ⟨F, ?_, hsub _ _ hu, wed_100, fun h hh => absurd hh (Nat.not_lt_zero _)⟩
    rw [hcard, h_le_7842]
    simp
  | succ n ih =>
    intro hn
    obtain ⟨F, hcard, hu, hy, hei_109⟩ := ih (by omega)
    obtain ⟨P, hP⟩ := (hC.low n (by omega)).2
    obtain ⟨F', h_loc_11165, hsub, wed_100⟩ := F.exists_family_card_mul ha hu hP
    refine ⟨F', ?_, hsub _ _ hu, hsub _ _ hy, fun h hh => ?_⟩
    · rw [h_loc_11165, pow_succ]
      exact Nat.mul_le_mul_right _ hcard
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hh | rfl
      · exact hsub _ _ (hei_109 h hh)
      · exact wed_100

private lemma initial_frame_open_conditions {g : ℕ} (C : FixedPairDecomposition L g) (hg : 0 < g) (hC : C.LaurentChainConditions) :
    ∀ n ≤ 2 * g, ∃ F : WeightedLaurentFamily L, Fintype.card F.ι ≤ (2 * g) ^ (2 * g + 1) * (4 * g) ^ n ∧
      F.point_lies_in_open (2 * g : ℕ) (C.f (2 * g)) ∧ (∀ h < 2 * g, F.point_lies_in_open (2 * g + 1 : ℕ) (C.f (2 * g + 1) + C.f h)) ∧
      ∀ j, 2 * g + 1 ≤ j → j ≤ 2 * g + 1 + n → F.point_lies_in_open j (C.f j) := by
  have hei_109 := frame_open_condition_induction C hg hC (2 * g) le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨F, hcard, hu, hy, hl⟩ := hei_109
    refine ⟨F, by simpa using hcard, hu, hl, fun j hj hj' => ?_⟩
    obtain rfl : j = 2 * g + 1 := by omega
    exact hy
  | succ n ih =>
    intro hn
    obtain ⟨F, hcard, hu, hl, hc⟩ := ih (by omega)
    have hj : 2 * g + 1 + n ∈ Set.Icc (2 * g) (4 * g) := ⟨by omega, by omega⟩
    obtain ⟨P, hP⟩ := (hC.chain _ hj).2
    obtain ⟨F', h_loc_11165, hsub, wed_100⟩ :=
      F.exists_family_card_mul (by omega) (hc (2 * g + 1 + n) (by omega) le_rfl) hP
    refine ⟨F', ?_, hsub _ _ hu, fun h hh => hsub _ _ (hl h hh), fun j hj1 hj2 => ?_⟩
    · rw [h_loc_11165, pow_succ (4 * g) n, ← mul_assoc]
      exact Nat.mul_le_mul hcard (by omega)
    · rcases Nat.lt_or_ge j (2 * g + 1 + n + 1) with h | h
      · exact hsub _ _ (hc j hj1 (by omega))
      · obtain rfl : j = 2 * g + 1 + n + 1 := by omega
        exact wed_100

private lemma uniform_frame_open_bounds {g : ℕ} (C : FixedPairDecomposition L g) (hg : 0 < g) (hC : C.LaurentChainConditions) :
    ∃ F : WeightedLaurentFamily L, Fintype.card F.ι ≤ (4 * g) ^ (4 * g + 1) ∧
      ∀ l ≤ 8 * g + 2, F.point_lies_in_open (4 * g + 1 + 2 * g * l : ℕ) (C.f l) := by
  obtain ⟨F, hcard, hu, hl, hc⟩ := initial_frame_open_conditions C hg hC (2 * g) le_rfl
  have hle : ∀ d, d ≤ 4 * g + 1 → ∀ l, ((d : ℕ) : ℤ) ≤ ((4 * g + 1 + 2 * g * l : ℕ) : ℤ) :=
    fun d hd l => Nat.cast_le.2 (le_trans hd (Nat.le_add_right _ _))
  have key : ∀ l, F.point_lies_in_open (4 * g + 1 + 2 * g * l : ℕ) (C.f l) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
    by_cases h1 : l < 2 * g
    · have := weighted_laurent_condition.fg_adjoin_and_is_transcendence_basis (hl l h1) (hc (2 * g + 1) le_rfl (by omega))
      rw [add_sub_cancel_left] at this
      exact weighted_laurent_condition.mono (hle _ (by omega) l) this
    by_cases h2 : l = 2 * g
    · subst h2
      exact weighted_laurent_condition.mono (hle _ (by omega) _) hu
    by_cases h3 : l ≤ 4 * g + 1
    · exact weighted_laurent_condition.mono (hle _ h3 l) (hc l (by omega) (by omega))
    rw [hC.high l (by omega)]
    have height_bound_prod : F.point_lies_in_open (4 * g + 1 + 2 * g * l : ℕ) (C.f (2 * g) * C.f (l - 2 * g)) := by
      refine weighted_laurent_condition.mono ?_ (weighted_laurent_condition.mul F.finite_weight_condition_7 hu (ih _ (by omega)))
      have h4 : 2 * g * (l - 2 * g) + 2 * g ≤ 2 * g * l := by
        rw [← mul_add_one]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [← Nat.cast_add]
      exact Nat.cast_le.2 (by omega)
    refine weighted_laurent_condition.fg_adjoin_and_is_transcendence_basis height_bound_prod (weighted_laurent_condition.pol_100 _ _ fun k hk => weighted_laurent_condition.smul _ ?_)
    have hk' : k < l := Finset.mem_range.1 hk
    refine weighted_laurent_condition.mono (Nat.cast_le.2 ?_) (ih k hk')
    have : 2 * g * k ≤ 2 * g * l := Nat.mul_le_mul_left _ hk'.le
    omega
  refine ⟨F, ?_, fun l _ => key l⟩
  calc Fintype.card F.ι ≤ (2 * g) ^ (2 * g + 1) * (4 * g) ^ (2 * g) := hcard
    _ ≤ (4 * g) ^ (2 * g + 1) * (4 * g) ^ (2 * g) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (4 * g) ^ (4 * g + 1) := by
      rw [← pow_add]
      congr 1
      omega

private lemma quadratic_factor_le_double_ex {g N : ℕ} (hN : N ≤ (4 * g) ^ (4 * g + 1)) :
    N * (4 * g + 2) ^ 2 ≤ ex (ex (4 * g)) := by
  have hE : ∀ k, 1 ≤ k → k ≤ 4 * g + 2 → (4 * g + 2) ^ k ≤ ex (4 * g) := fun k hk hk' => by
    unfold ex
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : N ≤ ex (4 * g) :=
    hN.trans ((Nat.pow_le_pow_left (by omega) _).trans (hE _ (by omega) (by omega)))
  have h2 : (4 * g + 2) ^ 2 ≤ ex (4 * g) := hE 2 (by omega) (by omega)
  calc N * (4 * g + 2) ^ 2 ≤ ex (4 * g) * ex (4 * g) := Nat.mul_le_mul h1 h2
    _ ≤ (ex (4 * g) + 2) ^ 2 := by nlinarith
    _ ≤ ex (ex (4 * g)) := by
      unfold ex
      exact Nat.pow_le_pow_right (by omega) (by omega)

theorem finite_log_bound_of_estimate_holds : finite_log_bound_of_estimate := by
  intro house_zero_2 L _ g C hg hC i hi j hj
  obtain ⟨F, hcard, hf⟩ := uniform_frame_open_bounds C hg hC
  have h_mem_588 : F.point_lies_in_open ((4 * g + 2) ^ 2 : ℕ) (C.com_108 i j) := by
    unfold FixedPairDecomposition.com_108
    refine weighted_laurent_condition.fg_adjoin_and_is_transcendence_basis ?_ (weighted_laurent_condition.pol_100 _ _ fun l hl => weighted_laurent_condition.smul _ ?_)
    · refine weighted_laurent_condition.mono ?_ (weighted_laurent_condition.mul F.finite_weight_condition_7 (hf i (by omega)) (hf j (by omega)))
      push_cast
      nlinarith
    · have hl' : l ≤ 8 * g + 2 := by simp at hl; omega
      refine weighted_laurent_condition.mono ?_ (hf      l hl')
      push_cast
      nlinarith
  have hmul : ∀ k, weighted_laurent_condition F.m F.w (F.w k + (4 * g + 2) ^ 2 : ℕ) (C.com_108 i j * F.m k) := by
    intro k
    refine weighted_laurent_condition.mono ?_ (weighted_laurent_condition.mul F.finite_weight_condition_7 h_mem_588 (weighted_laurent_condition_apply k))
    push_cast
    omega
  choose A hA h_mem_1346 using hmul
  have eva_108 : ∃ k, F.m k ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    obtain ⟨c, hc, -⟩ := F.one_mem
    simp [hcon] at hc
  have key := house_zero_2 L F.ι F.m F.w (C.com_108 i j) ((4 * g + 2) ^ 2) (Matrix.of A) eva_108
    (fun k => by simpa using hA k) (fun k l n hn => by
      have := h_mem_1346 k l n (by simpa using hn)
      push_cast at this ⊢
      omega)
  calc (C.com_108 i j).order ≤ (Fintype.card F.ι * (4 * g + 2) ^ 2 : ℕ) := by exact_mod_cast key
    _ ≤ (ex (ex (4 * g)) : ℕ) := by exact_mod_cast quadratic_factor_le_double_ex hcard

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition
