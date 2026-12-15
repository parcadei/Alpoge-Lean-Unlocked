import P.SeparatingFormFamily_M29179

noncomputable section

namespace w_arith.distance_configuration_condition

open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1
open Equiv

namespace ValuationDeterminants

section
theorem weight_le_of_valuation_le {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ eta_100 a < eta_100 b ∨ (eta_100 a = eta_100 b ∧ sum_109 b ≤ sum_109
    a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
      WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem eq_of_coordinates_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : eta_100 a = eta_100 b) (h' : sum_109 a = sum_109 b) : a = b :=
  le_antisymm ((weight_le_of_valuation_le ha hb).2 (.inr ⟨h, h'.ge⟩)) ((weight_le_of_valuation_le hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem lt_iff_lex_of_ne_zero {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ eta_100 a < eta_100 b ∨ (eta_100 a = eta_100 b ∧ sum_109 b < sum_109
    a) := by
  rw [← not_le, weight_le_of_valuation_le hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (eta_100 a) (eta_100 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem val_131 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, eta_100, WithZero.coe_ne_zero, dif_neg, not_false_eq_true,
      WithZero.unzero_coe]
  rfl

theorem mul_103 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, sum_109, WithZero.coe_ne_zero, dif_neg, not_false_eq_true,
      WithZero.unzero_coe]
  exact neg_add _ _

theorem multiplier_one : eta_100 1 = 0 := by have := val_131 one_ne_zero one_ne_zero; simp at this; exact this
theorem order_one_of_is_big_o : sum_109 1 = 0 := by have := mul_103 one_ne_zero one_ne_zero; simp at this; exact this
theorem matrix_bounds_of_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero => simp [multiplier_one]
  | succ n h => rw [pow_succ, val_131 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem sum_compl_coordinates_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : sum_109 (a ^ n) = n * sum_109 a := by
  induction n with
  | zero => simp [order_one_of_is_big_o]
  | succ n h => rw [pow_succ, mul_103 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem exists_value_weight_order_zero (r : ℝ) : ∃ Y : Γ, Y ≠ 0 ∧ eta_100 Y = r ∧ sum_109 Y = 0 :=
  ⟨((Multiplicative.ofAdd (toLex (r, 0)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, by
      simp [eta_100], by simp [sum_109]⟩

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem bounded_multi_indices_finite (N : ℕ) (L : List F) : (bounded_multi_indices N L).Finite := by
  have h : {e : Fin L.length → ℤ | ∀ i, e i ∈ Set.Icc (-(N : ℤ)) N}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine (h.image fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

theorem mem_generated_set_of_mem_list {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) : a ∈ bounded_multi_indices N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem quotient_mem_bounded_indices {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L) (hb : b ∈ L) (h0 : b
    ≠ 0) :
    a / b ∈ bounded_multi_indices N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem finite_adapted_coordinates (u : Fin 4 → F) : (LevelSeven_1.exists_valuation_adapted_coordinates u).Finite :=
  ((Set.finite_range u).union (Set.finite_range fun c : Fin 4 × Fin 4 => u c.1 + u c.2)).subset <|
      by
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    exacts [.inl ⟨i, rfl⟩, .inr ⟨(i, j), rfl⟩]

theorem coordinate_mem_relation_space (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ LevelSeven_1.exists_finite_bihomogeneous_relations
    D δ u := by
  unfold LevelSeven_1.exists_finite_bihomogeneous_relations
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i,
      rfl⟩)))

theorem valuation_exponent_eq_of_agree {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w v :
    Valuation F Γ}
    (h : ∀ g ∈ LevelSeven_1.valuation_monomial_lt_comparison D δ u, sum_109 (w g) = sum_109 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) (i : Fin 4) : valuation_pow_degree_le_of_total_degree_le w u i
        = valuation_pow_degree_le_of_total_degree_le v u i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have wed_100 : n746359 v u = v (u j) := by
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup (f := fun i => v (u i))
        (Finset.mem_univ j))
    have h1 := (h _ (quotient_mem_bounded_indices (by norm_num) (coordinate_mem_relation_space D δ u k) (coordinate_mem_relation_space D δ u j) (hu
        j))).2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu j])), div_le_one₀ (zero_lt_iff.2
        (by simp [hu j]))] at h1
    exact h1 (hj ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k))
  have e := fun k => (h _ (mem_generated_set_of_mem_list (by norm_num) (coordinate_mem_relation_space D δ u k))).1
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [wed_100, show n746359 w u = w (u j) from hj, e, e]

variable {D : Derivation K F F}

theorem directional_lt_of_weight_lt {p : ℕ} (S : DirectionalValuationData p K F D) (d : S.Dir) {g h : F} (H : S.wei_121 g < S.wei_121 h) : S.w d g
    < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [lt_iff_lex_of_ne_zero (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]; exact lt_irrefl _)

theorem eq_zero_of_finsum_nonpos {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i) (hs : ∑ᶠ
    i, f i ≤ 0)
    (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T)

theorem vertex_induction (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x)
    (y : C.V) :
    P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem coordinate_maps_independent_of_proof (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (eta_100 (val ⟨x, d⟩)) → (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ eta_100 (val ⟨x, d'⟩) =
        eta_100 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ sum_109 (val ⟨x, d'⟩)) → ∀ d', sum_109 (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ eta_100 (val e') = eta_100 (val e) -
        l * sum_109 (val e))
    (h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ sum_109 (val e)) {e0} (n0 : val e0 ≠ 0) (exi_122 : b (eta_100 (val e0))) :
    ∃ Y, Y ≠ 0 ∧ sum_109 Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A : Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (eta_100 (val ⟨x, d⟩))}
  let m : C.V → ℝ := fun x => if h : x ∈ A then eta_100 (val ⟨x, h.choose⟩) else 0
  have hm : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (eta_100 (val ⟨x, d⟩)) → m x = eta_100 (val ⟨x, d⟩) := fun x d n c => by
    have h : x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, evr_100⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, exi_122⟩
  rw [hm x0 d0 n1 evr_100] at hx
  set M := eta_100 (val ⟨x0, d0⟩)
  have top : ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ eta_100 (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ eta_100 (val ⟨x, d⟩) = M ∧ sum_109 (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ evr_100)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have : (sum_109 (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < eta_100 (val e') := by rw [el, (p d').2, c]; nlinarith
      have map_polynomial_family_comp := hb _ _ evr_100 lt.le
      exact absurd (hm e'.1 e'.2 n' map_polynomial_family_comp ▸ hx e'.1 ⟨e'.2, n', map_polynomial_family_comp⟩) (not_le.2 lt)
    · exact h
  have all := vertex_induction C (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ eta_100 (val ⟨x, d⟩) = M) (fun e e' he h =>
      by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show sum_109 (val e) = 0 from o, show eta_100 (val e) = M from c]; simp⟩) ⟨d0,
        n1, rfl⟩
  have zero_dependent_over_transport := (top _ (all x0) d0).2.2
  exact ⟨_, n1, zero_dependent_over_transport, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; eq_of_coordinates_eq n n1 c (o.trans
      zero_dependent_over_transport.symm)⟩

theorem log_value_edge_change {e e'} (he : C.Edge e e') {g : F} (hg : g ∈ T ((C.S e.1).δ e.2) (C.q e.1 e.2))
    (n : (C.S e.1).w e.2 g ≠ 0) : (C.S e'.1).w e'.2 g ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      eta_100 ((C.S e'.1).w e'.2 g) = eta_100 ((C.S e.1).w e.2 g) - l * sum_109 ((C.S e.1).w e.2 g) :=
  have ⟨_, _, l, hl, h⟩ := C.edge e e' he
  ⟨by simpa using n, l, hl, (h g hg).2.1⟩

theorem generic_fiberwise_relations_comp_perm {u : Fin 4 → F} (s : LevelSeven_1.Com_101 D u) (σ : Equiv.Perm (Fin 4)) : LevelSeven_1.Com_101 D (u ∘ σ)
    where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  mat_109 := have ⟨i, j, h⟩ := s.mat_109; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem nonempty_direction {u : Fin 4 → F} (s : LevelSeven_1.Com_101 D u) (hB : LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B) (x : C.V) : Nonempty
    (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.mat_109
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  vertex_induction C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem valuation_permuted_product (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    exists_fixed_tripotent_of_idempotent w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold exists_fixed_tripotent_of_idempotent
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring
end

theorem coordinate_max_iff_forall_le {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : DirectionalValuationData 2 K F D) (hS : ¬ TranslatedFrame u S) (d : S.Dir)
    (k : Fin 4) : S.wei_121 (u k) = n746359 S.wei_121 u ↔ ∀ m, S.w d (u m) ≤ S.w d (u k) := by
  have h1 : ∀ c : K, S.wei_121 (algebraMap K F c) ≤ 1 → S.w d (algebraMap K F c) ≤ 1 := by
    intro c h
    rcases eq_or_ne (algebraMap K F c) 0 with h0 | h0
    · simp [h0]
    have n0 : S.wei_121 (algebraMap K F c) ≠ 0 := by simpa using h0
    have nd : S.w d (algebraMap K F c) ≠ 0 := by simpa using h0
    rw [weight_le_of_valuation_le n0 one_ne_zero] at h
    rw [weight_le_of_valuation_le nd one_ne_zero, S.size, S.const, order_one_of_is_big_o]
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨h.1, le_rfl⟩
  have h2 : ∀ g, S.wei_121 g < 1 → S.w d g < 1 := fun g h => by
    simpa using directional_lt_of_weight_lt S d (g := g) (h := 1) (by simpa using h)
  have hle : ∀ m, S.wei_121 (u m) ≤ n746359 S.wei_121 u := fun m =>
    Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ m)
  have pos : ∀ m, 0 < S.w d (u m) := fun m => zero_lt_iff.2 (by simpa using hu m)
  unfold TranslatedFrame at hS
  push Not at hS
  constructor
  · intro hk m
    by_cases hm : S.wei_121 (u m) = n746359 S.wei_121 u
    · obtain ⟨c, hc⟩ := hS k m hk
      have g1 : S.wei_121 (u m / u k) = 1 := by
        rw [map_div₀, hm, hk, div_self]
        rw [← hk]; simpa using hu k
      have c1 : S.wei_121 (algebraMap K F c) ≤ 1 := by
        have := S.wei_121.map_sub (u m / u k) (u m / u k - algebraMap K F c)
        rw [sub_sub_cancel, g1] at this
        exact this.trans (max_le le_rfl hc.le)
      have := S.w d |>.map_add (u m / u k - algebraMap K F c) (algebraMap K F c)
      rw [sub_add_cancel] at this
      have h3 := this.trans (max_le (h2 _ hc).le (h1 c c1))
      rwa [map_div₀, div_le_one₀ (pos k)] at h3
    · have lt : S.wei_121 (u m) < S.wei_121 (u k) := hk ▸ lt_of_le_of_ne (hle m) hm
      exact (directional_lt_of_weight_lt S d lt).le
  · intro h
    by_contra hk
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.wei_121 (u i)
    have lt : S.wei_121 (u k) < S.wei_121 (u i) := by
      have : S.wei_121 (u i) = n746359 S.wei_121 u := hi.symm
      exact this ▸ lt_of_le_of_ne (hle k) hk
    exact absurd (h i) (not_le.2 (directional_lt_of_weight_lt S d lt))

theorem rooted_valuation_family_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) {B : Set F} (hB : valuation_domain_1 D u ⊆ B)
    (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u) : ∃ x, TranslatedFrame u (C.S x) := by
  by_contra hno
  push Not at hno
  have hu := hs.ne
  have hmem : ∀ (δ : F → F) (m k : Fin 4), u m / u k ∈ valuation_set D δ u := fun δ m k =>
    quotient_mem_bounded_indices (by norm_num) (List.mem_append_left _ (coordinate_mem_relation_space D δ u m))
      (List.mem_append_left _ (coordinate_mem_relation_space D δ u k)) (hu k)
  have conv : ∀ (w : Valuation F Γ) (m k : Fin 4), w (u m / u k) ≤ 1 ↔ w (u m) ≤ w (u k) :=
    fun w m k => by rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hu k))]
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (C.S C.root).wei_121 (u i)
  have top : ∀ x, (C.S x).wei_121 (u i) = n746359 (C.S x).wei_121 u := by
    intro x
    refine vertex_induction C (fun x => (C.S x).wei_121 (u i) = n746359 (C.S x).wei_121 u) (fun e e' he h => ?_)
      (x := C.root) hi.symm x
    obtain ⟨-, -, len, -, H⟩ := C.edge e e' he
    have a := (coordinate_max_iff_forall_le hu _ (hno e.1) e.2 i).1 h
    refine (coordinate_max_iff_forall_le hu _ (hno e'.1) e'.2 i).2 fun m => ?_
    exact (conv _ m i).1 (((H _ (hmem _ m i)).2.2).1 ((conv _ m i).2 (a m)))
  have hD : ∀ m, D (u i / u m) = 0 := by
    intro m
    by_contra hD
    obtain ⟨x, d, lt⟩ := C.full _ (hB (.inl (.inl ⟨i, rfl⟩))) _ (hB (.inl (.inl ⟨m, rfl⟩))) hD
    exact absurd ((coordinate_max_iff_forall_le hu _ (hno x) d i).1 (top x) m) (not_le.2 lt)
  obtain ⟨a, b, hab⟩ := hs.mat_109
  apply hab
  have e : u a / u b = (u i / u b) / (u i / u a) := by
    have := hu a; have := hu b; have := hu i; field_simp
  rw [e, Derivation.leibniz_div, hD, hD]
  simp

theorem shifted_product_comparison {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ sum_109 a' = -sum_109 a ∧ eta_100 a' = eta_100 a - len * sum_109 a)
    (hb : (b = 0 ↔ b' = 0) ∧ sum_109 b' = -sum_109 b ∧ eta_100 b' = eta_100 b - len * sum_109 b) :
    (a * b = 0 ↔ a' * b' = 0) ∧ sum_109 (a' * b') = -sum_109 (a * b) ∧
      eta_100 (a' * b') = eta_100 (a * b) - len * sum_109 (a * b) := by
  by_cases h0 : a = 0 ∨ b = 0
  · have h_loc_23187 : a' = 0 ∨ b' = 0 := h0.imp ha.1.1 hb.1.1
    have e1 : a * b = 0 := mul_eq_zero.2 h0
    have e2 : a' * b' = 0 := mul_eq_zero.2 h_loc_23187
    rw [e1, e2]
    simp [sum_109, eta_100]
  · rw [not_or] at h0
    have na' : a' ≠ 0 := fun h => h0.1 (ha.1.2 h)
    have h_ne_zero_16 : b' ≠ 0 := fun h => h0.2 (hb.1.2 h)
    refine ⟨⟨fun h => absurd h (mul_ne_zero h0.1 h0.2),
      fun h => absurd h (mul_ne_zero na' h_ne_zero_16)⟩, ?_, ?_⟩
    · rw [mul_103 na' h_ne_zero_16, mul_103 h0.1 h0.2, ha.2.1, hb.2.1]; ring
    · rw [val_131 na' h_ne_zero_16, val_131 h0.1 h0.2, mul_103 h0.1 h0.2, ha.2.2, hb.2.2]; push_cast; ring

theorem log_value_pow_congr {len : ℝ} {a a' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ sum_109 a' = -sum_109 a ∧ eta_100 a' = eta_100 a - len * sum_109 a) (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ sum_109 (a' ^ n) = -sum_109 (a ^ n) ∧
      eta_100 (a' ^ n) = eta_100 (a ^ n) - len * sum_109 (a ^ n) := by
  induction n with
  | zero => simp [order_one_of_is_big_o, multiplier_one]
  | succ n ih => rw [pow_succ, pow_succ]; exact shifted_product_comparison ih ha

theorem edge_value_comparison {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ sum_109 a' = -sum_109 a ∧ eta_100 a' = eta_100 a - len * sum_109 a)
    (hb : (b = 0 ↔ b' = 0) ∧ sum_109 b' = -sum_109 b ∧ eta_100 b' = eta_100 b - len * sum_109 b) (nb : b ≠ 0) :
    (a / b = 0 ↔ a' / b' = 0) ∧ sum_109 (a' / b') = -sum_109 (a / b) ∧
      eta_100 (a' / b') = eta_100 (a / b) - len * sum_109 (a / b) := by
  have h_ne_zero_16 : b' ≠ 0 := fun h => nb (hb.1.2 h)
  have inv : ∀ c : Γ, c ≠ 0 → sum_109 c⁻¹ = -sum_109 c ∧ eta_100 c⁻¹ = -eta_100 c := fun c hc => by
    have h1 := mul_103 (inv_ne_zero hc) hc
    have h2 := val_131 (inv_ne_zero hc) hc
    rw [inv_mul_cancel₀ hc, order_one_of_is_big_o] at h1
    rw [inv_mul_cancel₀ hc, multiplier_one] at h2
    exact ⟨by linarith, by linarith⟩
  have hi : (b⁻¹ = 0 ↔ b'⁻¹ = 0) ∧ sum_109 b'⁻¹ = -sum_109 b⁻¹ ∧
      eta_100 b'⁻¹ = eta_100 b⁻¹ - len * sum_109 b⁻¹ := by
    refine ⟨by simp [nb, h_ne_zero_16], ?_, ?_⟩
    · rw [(inv b nb).1, (inv b' h_ne_zero_16).1, hb.2.1]
    · rw [(inv b nb).2, (inv b' h_ne_zero_16).2, (inv b nb).1, hb.2.2]; push_cast; ring
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact shifted_product_comparison ha hi

theorem edge_order_reversal {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) (w w' : Valuation F Γ) (δ : F → F)
    (len : ℝ) (H : ∀ g ∈ valuation_set D δ u, sum_109 (w' g) = -sum_109 (w g) ∧
      eta_100 (w' g) = eta_100 (w g) - len * sum_109 (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1))
    (b : Fin 4 → F) (hb : b ∈ [u, exi_116 u]) :
    sum_109 (distinguished_group_element D w' δ b) = -sum_109 (distinguished_group_element D w δ b) ∧
      eta_100 (distinguished_group_element D w' δ b) = eta_100 (distinguished_group_element D w δ b) - len * sum_109 (distinguished_group_element D w δ b) := by
  have G : ∀ g ∈ valuation_set D δ u, (w g = 0 ↔ w' g = 0) ∧ sum_109 (w' g) = -sum_109 (w g) ∧
      eta_100 (w' g) = eta_100 (w g) - len * sum_109 (w g) := fun g hg =>
    ⟨by simp, (H g hg).1, (H g hg).2.1⟩
  have mu : ∀ i, u i ∈ valuation_set D δ u := fun i =>
    mem_generated_set_of_mem_list (by norm_num) (List.mem_append_left _ (coordinate_mem_relation_space D δ u i))
  have hA : ∀ i j, w (u i) < w (u j) ↔ w' (u i) < w' (u j) := fun i j => by
    have h := (H _ (quotient_mem_bounded_indices (by norm_num) (List.mem_append_left _ (coordinate_mem_relation_space D δ u j))
      (List.mem_append_left _ (coordinate_mem_relation_space D δ u i)) (hs.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i])),
      div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i]))] at h
    rw [← not_le, ← not_le, h]
  have hB : ∀ i j, w (u i) ≤ w (u j) ↔ w' (u i) ≤ w' (u j) := fun i j => by
    rw [← not_lt, ← not_lt, hA]
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Perm (Fin 4), b = u ∘ ρ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨1, rfl⟩
    · refine ⟨swap 0 2 * swap 1 3, funext fun i => ?_⟩
      fin_cases i <;> simp [exi_116, Equiv.swap_apply_def]
  have h_loc_1661 : ordered_tuple_of_valuation_lt w (u ∘ ρ) = ordered_tuple_of_valuation_lt w' (u ∘ ρ) := by
    simp only [ordered_tuple_of_valuation_lt, Function.comp_apply, hA]
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), ordered_tuple_of_valuation_lt w (u ∘ ρ) = u ∘ τ := by
    unfold ordered_tuple_of_valuation_lt
    split_ifs
    · exact ⟨ρ * swap 0 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * swap 0 1 * 1, rfl⟩
    · exact ⟨ρ * 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * 1 * 1, rfl⟩
  unfold distinguished_group_element
  rw [← h_loc_1661, hτ]
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w ((u ∘ τ) i)
  have hn : n746359 w (u ∘ τ) = w (u (τ k)) := hk
  have hn' : n746359 w' (u ∘ τ) = w' (u (τ k)) :=
    le_antisymm (Finset.sup_le fun i _ => (hB _ _).1
      (hk ▸ Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ i)))
      (Finset.le_sup (f := fun i => w' ((u ∘ τ) i)) (Finset.mem_univ k))
  have my : ∀ c ∈ ({1 / 7, 0} : Set F), derivation_expansion_with_integral_remainder D δ (u ∘ τ) c ∈ valuation_set D δ u := fun c hc => by
    refine mem_generated_set_of_mem_list (by norm_num) (List.mem_append_right _ (List.mem_flatMap.2
      ⟨⇑τ, by simp, ?_⟩))
    rcases hc with rfl | rfl <;> simp
  unfold distinguished_value_2
  rw [hn, hn']
  simp only [Function.comp_apply, map_mul, map_pow, hA]
  have gy := G _ (my (if w' (u (τ 0)) < w' (u (τ 1)) then 1 / 7 else 0) (by split_ifs <;> simp))
  have r := edge_value_comparison (shifted_product_comparison (shifted_product_comparison (G _ (mu (τ 0)))
    (G _ (mu (τ 1)))) (log_value_pow_congr gy 4)) (log_value_pow_congr (G _ (mu (τ k))) 2)
    (pow_ne_zero _ (by simp [hs.ne]))
  exact ⟨r.2.1, r.2.2⟩

theorem rooted_direction_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) {B : Set F}
    (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e') :
    ∃ len : ℝ, 0 < len ∧ ∀ b ∈ [u, exi_116 u],
      sum_109 (distinguished_group_element D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b) = -sum_109 (distinguished_group_element D ((C.S e.1).w e.2) ((C.S e.1).δ
               e.2) b) ∧
      eta_100 (distinguished_group_element D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b) = eta_100 (distinguished_group_element D ((C.S e.1).w e.2) ((C.S e.1).δ
               e.2) b) - len * sum_109 (distinguished_group_element D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) b) := by
  obtain ⟨hδ, -, len, hlen, H⟩ := C.edge e e' he
  refine ⟨len, hlen, fun b hb => ?_⟩
  rw [← hδ]
  exact edge_order_reversal hs _ _ _ len (fun g hg => H g hg) b hb

theorem ordering_commutes_with_transform {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w (exi_116 u) = exi_116 (ordered_tuple_of_valuation_lt w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [ordered_tuple_of_valuation_lt, exi_116, h1, h2, Equiv.swap_apply_def]

theorem frame_units_in_subring {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (R : Subalgebra K F) (w : Valuation F Γ) (δ : F → F)
    (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R ∧ 0 ≤ sum_109 (w g)) (s : Fin 4 → F)
    (hs : ∀ i, s i ∈ R ∧ (s i)⁻¹ ∈ R) (hl : (lam D s)⁻¹ ∈ R) : 0 ≤ sum_109 (distinguished_value_2 D w δ s) := by
  have hc : ∀ c : K, algebraMap K F c ∈ R := R.algebraMap_mem
  have h2 : (2 : F) ∈ R := by have := hc 2; rwa [map_ofNat] at this
  have h2' : (2 : F)⁻¹ ∈ R := by have := hc 2⁻¹; rwa [map_inv₀, map_ofNat] at this
  have hd : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb => by
    rw [div_eq_mul_inv]; exact R.mul_mem ha hb
  have height_ratio_le : ∀ i j, s i / s j ∈ R ∧ (s i / s j)⁻¹ ∈ R := fun i j => by
    rw [inv_div]
    exact ⟨hd _ _ (hs i).1 (hs j).2, hd _ _ (hs j).1 (hs i).2⟩
  have hom : ∀ i j, exists_integral_adjoint_separator D (s i / s j) ∈ R := fun i j => hd _ _ (hR _ (height_ratio_le i j).1).1 (height_ratio_le i j).2
  have htA : is_term_binary_apply D s ∈ R := hd _ _ (hom 0 1) hl
  have h_inj_43 : eval_to_adjoin D δ s ∈ R := by
    have a := height_ratio_le 0 1
    have b := height_ratio_le 1 3
    refine hd _ _ (hd _ _ (hd _ _ (R.sub_mem (R.mul_mem (hR _ a.1).2.1 (hR _ b.1).1)
      (R.mul_mem (hR _ b.1).2.1 (hR _ a.1).1)) ?_) h2') hl
    rw [mul_inv]; exact R.mul_mem a.2 b.2
  have hyc : ∀ c : F, c ∈ R → derivation_expansion_with_integral_remainder D δ s c ∈ R := fun c hc' => by
    have b := height_ratio_le 1 3
    exact R.add_mem (R.sub_mem (hR _ htA).2.1 (hd _ _ (R.mul_mem (hd _ _ (hR _ b.1).2.1 b.2)
      (hR _ htA).1) hl)) (R.mul_mem (R.mul_mem (R.mul_mem hc' htA) h2) h_inj_43)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (s i)
  unfold distinguished_value_2
  rw [show n746359 w s = w (s j) from hj, ← map_pow, ← map_div₀]
  refine (hR _ (hd _ _ (R.mul_mem (R.mul_mem (hs 0).1 (hs 1).1) (R.pow_mem (hyc _ ?_) 4)) ?_)).2.2
  · split_ifs
    · have := hc (1 / 7); rwa [map_div₀, map_one, map_ofNat] at this
    · exact R.zero_mem
  · rw [← inv_pow]; exact R.pow_mem (hs j).2 2

theorem valuation_test_set_criterion {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) (hu : four_integer_conditions K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : valuation_domain_1 D u ⊆ B) (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u) {L Θ : Γ}
    (hN : ∀ x, valuation_pair_condition_1 u (C.S x) L Θ) (int_109 : ∀ x, value_group_condition_1 u (C.S x) Θ) (h_subset_72 : directional_valuation_identity) (x : C.V) (d : (C.S
        x).Dir)
    (hd : ¬ ∃ e', C.Edge ⟨x, d⟩ e') : ∀ b ∈ [u, exi_116 u], 0 ≤ sum_109 (distinguished_group_element D ((C.S x).w d) ((C.S x).δ d)
        b) := by
  intro b hb
  have hb' : b = u ∨ b = exi_116 u := by simpa using hb
  rcases C.kinds x d with h | h | h
  · exact absurd h hd
  · obtain ⟨R, hB', hR⟩ := h
    have hlist : ∀ i, ∃ k, b i = u k := fun i => by
      rcases hb' with rfl | rfl
      · exact ⟨i, rfl⟩
      · fin_cases i
        exacts [⟨2, by simp [exi_116]⟩, ⟨3, by simp [exi_116]⟩, ⟨0, by simp [exi_116]⟩,
          ⟨1, by simp [exi_116]⟩]
    have h_loc_1661 : ∀ i, ∃ k, ordered_tuple_of_valuation_lt ((C.S x).w d) b i = u k := fun i => by
      simp only [ordered_tuple_of_valuation_lt, Function.comp_apply]; exact hlist _
    have hu' : ∀ k, u k ∈ R ∧ (u k)⁻¹ ∈ R := fun k =>
      hB' _ (hB (Set.mem_union_left _ (Or.inl ⟨k, rfl⟩)))
    obtain ⟨a, ha⟩ := h_loc_1661 1
    obtain ⟨c, hc⟩ := h_loc_1661 3
    have hl : lam D (ordered_tuple_of_valuation_lt ((C.S x).w d) b) = exists_integral_adjoint_separator D (u a / u c) := by unfold lam; rw [ha, hc]
    refine frame_units_in_subring R _ _ (fun g hg => ⟨(hR g hg).1, (hR g hg).2.1, (hR g hg).2.2.2⟩) _
      (fun i => ?_) ?_
    · obtain ⟨k, hk⟩ := h_loc_1661 i; rw [hk]; exact hu' k
    · rw [hl]; exact (hB' _ (hB (Set.mem_union_right _ (Or.inl ⟨a, c, rfl⟩)))).2
  · have h2 := h_subset_72 K F D u hs (C.S x) L Θ (hN x) hu d (C.q x d) h
    unfold distinguished_group_element
    rcases hb' with rfl | rfl
    · exact (h2 _ (by simp)).2.1
    · rw [ordering_commutes_with_transform]; exact (h2 _ (by simp)).2.1

theorem two_ne_zero_of_char_zero_3 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  intro h
  apply two_ne_zero (α := K)
  apply (algebraMap K F).injective
  rw [map_ofNat, h, map_zero]

theorem normalized_square_ratio_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (g : F) (a : Fin 4 → F) : sum_109 (S.wei_121 g / n746359 S.wei_121 a ^ 2) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    fun i => S.wei_121 (a i)
  unfold n746359
  rw [hi, ← map_pow, ← map_div₀]
  exact S.sum_compl_eq_zero_1 _

theorem jet_order_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (u : Fin 4 → F) : sum_109 (analytic_jet_coordinates D S.wei_121 S.δ0 u) = 0 := by
  unfold analytic_jet_coordinates
  rcases max_choice (distinguished_group_element D S.wei_121 S.δ0 u) (distinguished_group_element D S.wei_121 S.δ0 (exi_116 u)) with h | h <;> rw [h] <;>
    · unfold distinguished_group_element distinguished_value_2; exact normalized_square_ratio_order_zero S _ _

theorem log_value_le_max_left {a Y : Γ} (ha : a ≠ 0) : eta_100 a ≤ eta_100 (max a Y) := by
  have hm : max a Y ≠ 0 := ((zero_lt_iff.2 ha).trans_le (le_max_left _ _)).ne'
  rcases (weight_le_of_valuation_le ha hm).1 (le_max_left _ _) with h | h
  · exact h.le
  · exact h.1.le

theorem valuation_two_constant {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u)
    (y z : C.V) : (C.S y).wei_121 2 = (C.S z).wei_121 2 := by
  have h2 := two_ne_zero_of_char_zero_3 (K := K) (F := F)
  have hc : ∀ x d, sum_109 ((C.S x).w d 2) = 0 := fun x d => by
    have := (C.S x).const d 2
    rwa [map_ofNat] at this
  refine vertex_induction C (fun x => (C.S x).wei_121 2 = (C.S z).wei_121 2) (fun e e' he h => ?_) rfl y
  have hm : (2 : F) ∈ valuation_set D ((C.S e.1).δ e.2) u := by
    unfold valuation_set
    exact mem_generated_set_of_mem_list (by norm_num) (List.mem_append_left _ (by unfold LevelSeven_1.exists_finite_bihomogeneous_relations; simp))
  have n : (C.S e.1).w e.2 2 ≠ 0 := by simpa using h2
  obtain ⟨-, l, -, hl⟩ := log_value_edge_change C he hm n
  rw [← h]
  refine eq_of_coordinates_eq (by simpa using h2) (by simpa using h2) ?_ (by rw [(C.S _).sum_compl_eq_zero_1, (C.S _).sum_compl_eq_zero_1])
  rw [← (C.S e'.1).size e'.2, hl, hc, (C.S e.1).size]
  simp


theorem four_term_exceptional_set {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) (hu : four_integer_conditions K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : valuation_domain_1 D u ⊆ B) (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u) {L Θ : Γ}
    (hN : ∀ x, valuation_pair_condition_1 u (C.S x) L Θ) (int_109 : ∀ x, value_group_condition_1 u (C.S x) Θ) (h_le_2627 : invariant_family_valued_field_condition) (h_subset_72 : directional_valuation_identity) (x : C.V)
    (hx : ∀ y, analytic_jet_coordinates D (C.S y).wei_121 (C.S y).δ0 u ≤ analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u) : value_group_condition_2 u (C.S x) Θ := by
  have h2 := two_ne_zero_of_char_zero_3 (K := K) (F := F)
  have hw := valuation_two_constant C
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have adj_101 : (C.S x).wei_121 2 ^ 4 * Θ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simpa using h2)) (pow_ne_zero _ hΘ)
  have h_loc_2078 : ∀ y, (C.S y).wei_121 2 ^ 4 * Θ ^ 2 = (C.S x).wei_121 2 ^ 4 * Θ ^ 2 := fun y => by rw [hw y x]
  obtain ⟨z, hz⟩ := rooted_valuation_family_bound hs hB C
  have h_le_1485 : (C.S x).wei_121 2 ^ 4 * Θ ^ 2 ≤ analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u :=
    (h_loc_2078 z).symm.le.trans (((h_le_2627 K F D u hs (C.S z) L Θ (hN z) (int_109 z)).1 hz).trans (hx z))
  have first_period_eq : analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u ≠ 0 := ((zero_lt_iff.2 adj_101).trans_le h_le_1485).ne'
  have h_loc_189 := jet_order_eq_zero (C.S x) u
  have key : ∀ y, ∃ Y : Γ, Y ≠ 0 ∧ ∀ d, ∀ b ∈ [u, exi_116 u],
      eta_100 (max (distinguished_group_element D ((C.S y).w d) ((C.S y).δ d) b) Y) ≤ eta_100 (analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u) := by
    intro y
    obtain ⟨Y, h_mem_1528, -, h_lt_234, hY⟩ := (h_le_2627 K F D u hs (C.S y) L Θ (hN y) (int_109 y)).2
    refine ⟨Y, h_mem_1528, fun d b hb => ?_⟩
    rw [hY d b hb]
    have hyb : distinguished_group_element D (C.S y).wei_121 (C.S y).δ0 b ≤ analytic_jet_coordinates D (C.S y).wei_121 (C.S y).δ0 u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hle : max (distinguished_group_element D (C.S y).wei_121 (C.S y).δ0 b) Y ≤ analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u :=
      max_le (hyb.trans (hx y)) (h_lt_234.le.trans (max_le (hx y) ((h_loc_2078 y).le.trans h_le_1485)))
    have hm0 : max (distinguished_group_element D (C.S y).wei_121 (C.S y).δ0 b) Y ≠ 0 :=
      ((zero_lt_iff.2 h_mem_1528).trans_le (le_max_right _ _)).ne'
    rcases (weight_le_of_valuation_le hm0 first_period_eq).1 hle with h | h
    · exact h.le
    · exact h.1.le
  refine ⟨h_le_1485, fun d => ?_⟩
  have hb : ∀ b ∈ [u, exi_116 u],
      distinguished_group_element D ((C.S x).w d) ((C.S x).δ d) b ≤ analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u := by
    intro b hb
    by_contra hlt
    rw [not_le] at hlt
    have ha : distinguished_group_element D ((C.S x).w d) ((C.S x).δ d) b ≠ 0 := (zero_le.trans_lt hlt).ne'
    obtain ⟨Y, -, hY⟩ := key x
    have l1 := (log_value_le_max_left (Y := Y) ha).trans (hY d b hb)
    rcases (lt_iff_lex_of_ne_zero first_period_eq ha).1 hlt with h | ⟨heq, ho⟩
    · linarith
    rw [h_loc_189] at ho
    by_cases he : ∃ e', C.Edge ⟨x, d⟩ e'
    · obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := he
      obtain ⟨len, hlen, hB'⟩ := rooted_direction_comparison hs C ⟨x, d⟩ e' lie_bracket_eq_zero_of_ne
      obtain ⟨ho', hl'⟩ := hB' b hb
      dsimp only at ho' hl'
      have ha' : distinguished_group_element D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b ≠ 0 := by
        intro h0
        rw [h0, show sum_109 (0 : Γ) = 0 by simp [sum_109]] at ho'
        omega
      obtain ⟨Y', -, hY'⟩ := key e'.1
      have exists_square_decomposition_of_quartic := (log_value_le_max_left (Y := Y') ha').trans (hY' e'.2 b hb)
      have hr : ((sum_109 (distinguished_group_element D ((C.S x).w d) ((C.S x).δ d) b) : ℤ) : ℝ) < 0 := by exact_mod_cast ho
      have := mul_neg_of_pos_of_neg hlen hr
      linarith
    · exact absurd (valuation_test_set_criterion hs hu hB C hN int_109 h_subset_72 x d he b hb) (not_le.2 ho)
  exact max_le (hb u (by simp)) (hb (exi_116 u) (by simp))

theorem exists_distinguished_value {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : ∃ g, distinguished_group_element D w δ b = w g := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w (ordered_tuple_of_valuation_lt w b i)
  unfold distinguished_group_element distinguished_value_2
  refine ⟨ordered_tuple_of_valuation_lt w b 0 * ordered_tuple_of_valuation_lt w b 1 * derivation_expansion_with_integral_remainder D δ (ordered_tuple_of_valuation_lt w b)
    (if w (ordered_tuple_of_valuation_lt w b 0) < w (ordered_tuple_of_valuation_lt w b 1) then 1 / 7 else 0) ^ 4 / ordered_tuple_of_valuation_lt w b j ^ 2, ?_⟩
  rw [map_div₀, map_pow]
  unfold n746359
  rw [hj]

theorem distinguished_ne_zero_of_same_order {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w w' : Valuation F Γ} (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hc : ∀ i j, w (b i) < w (b j) ↔ w' (b i) < w' (b j)) (h : distinguished_group_element D w δ b ≠ 0) :
    distinguished_group_element D w' δ b ≠ 0 := by
  have hs : ordered_tuple_of_valuation_lt w b = ordered_tuple_of_valuation_lt w' b := by unfold ordered_tuple_of_valuation_lt; simp only [hc 1 0, hc 3 2]
  obtain ⟨com_109, e0⟩ : ∃ k, ordered_tuple_of_valuation_lt w' b 0 = b k := ⟨_, rfl⟩
  obtain ⟨shifted_commutator_sandwich_eq_zero, e1⟩ : ∃ k, ordered_tuple_of_valuation_lt w' b 1 = b k := ⟨_, rfl⟩
  unfold distinguished_group_element distinguished_value_2 at h ⊢
  rw [hs, e0, e1] at h
  simp only [hc com_109 shifted_commutator_sandwich_eq_zero] at h
  rw [e0, e1]
  refine div_ne_zero (fun h0 => h ?_) (pow_ne_zero _ ?_)
  · rw [map_eq_zero] at h0
    rw [h0, map_zero, zero_div]
  · unfold n746359
    refine (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w' (ordered_tuple_of_valuation_lt w' b i)) (Finset.mem_univ 0))).ne'
    simpa [e0, zero_lt_iff] using hb com_109

theorem level_seven_family_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u)
    (hu : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F} (hB : valuation_domain_1 D u ⊆ B)
    (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u) {L Θ : Γ} (hN : ∀ x, valuation_pair_condition_1 u (C.S x) L Θ)
    (int_109 : ∀ x, value_group_condition_1 u (C.S x) Θ) (h_le_2627 : invariant_family_valued_field_condition) (h_loc_23447 : directional_group_element_eq_analytic_jet) (h_subset_72 : directional_valuation_identity)
    (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (hx : ∀ y, analytic_jet_coordinates D (C.S y).wei_121 (C.S y).δ0 u ≤ analytic_jet_coordinates D (C.S e.1).wei_121 (C.S e.1).δ0 u)
    (hnm : ¬ TranslatedFrame u (C.S e.1)) :
    analytic_jet_coordinates D (C.S e'.1).wei_121 (C.S e'.1).δ0 u = analytic_jet_coordinates D (C.S e.1).wei_121 (C.S e.1).δ0 u := by
  obtain ⟨x, d⟩ := e
  obtain ⟨y, d'⟩ := e'
  dsimp only at hx hnm ⊢
  set M := analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u with hM
  have hT := four_term_exceptional_set hs hu hB C hN int_109 h_le_2627 h_subset_72 x hx
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have exists_norm_reduction : ∀ w : Valuation F Γ, w 2 ≠ 0 := fun w => (map_ne_zero w).2 h2
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have h_le_2507 : (C.S x).wei_121 2 ^ 4 * Θ ^ 2 ≤ M := hT.1
  have first_period_eq : M ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 4 (exists_norm_reduction _)) (pow_ne_zero 2 hΘ)
    (le_antisymm (h0 ▸ h_le_2507) zero_le')
  have representation_eq_blocks : ∀ z : C.V, ∀ b, sum_109 (distinguished_group_element D (C.S z).wei_121 (C.S z).δ0 b) = 0 := fun z b => by
    obtain ⟨g, hg⟩ := exists_distinguished_value D (C.S z).wei_121 (C.S z).δ0 b
    rw [hg]
    exact (C.S z).sum_compl_eq_zero_1 g
  obtain ⟨b, dedekind_bound_of_eliminant, hb⟩ : ∃ b ∈ [u, exi_116 u], distinguished_group_element D (C.S x).wei_121 (C.S x).δ0 b = M := by
    rcases max_choice (distinguished_group_element D (C.S x).wei_121 (C.S x).δ0 u) (distinguished_group_element D (C.S x).wei_121 (C.S x).δ0 (exi_116 u))
      with h | h
    · exact ⟨u, by simp, by simp only [hM, analytic_jet_coordinates]; exact h.symm⟩
    · exact ⟨exi_116 u, by simp, by simp only [hM, analytic_jet_coordinates]; exact h.symm⟩
  have hMod : sum_109 M = 0 := hb ▸ representation_eq_blocks x b
  have exists_chain_preimage := h_loc_23447 K F D u hs (C.S x) L Θ (hN x) (int_109 x) hT hnm b dedekind_bound_of_eliminant hb d
  obtain ⟨len, -, hBe⟩ := rooted_direction_comparison hs C ⟨x, d⟩ ⟨y, d'⟩ he
  obtain ⟨h_loc_7076, h_le_2981⟩ := hBe b dedekind_bound_of_eliminant
  dsimp only at h_loc_7076 h_le_2981
  rw [exists_chain_preimage, hMod] at h_loc_7076 h_le_2981
  simp only [neg_zero, Int.cast_zero, mul_zero, sub_zero] at h_loc_7076 h_le_2981
  obtain ⟨hδ, -, l, -, hg⟩ := C.edge ⟨x, d⟩ ⟨y, d'⟩ he
  have prime_measure_eq_3 : (C.S x).δ d = (C.S y).δ d' := hδ
  have hbu : ∀ i, ∃ k, b i = u k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at dedekind_bound_of_eliminant
    rcases dedekind_bound_of_eliminant with rfl | rfl
    · exact fun i => ⟨i, rfl⟩
    · intro i; fin_cases i
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have hne_101 : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hbu i
    rw [hk]
    exact hs.ne k
  have hmem : ∀ i j, b j / b i ∈ valuation_set D ((C.S x).δ d) u := fun i j => by
    obtain ⟨k, hk⟩ := hbu i
    obtain ⟨k', hk'⟩ := hbu j
    rw [hk, hk']
    exact quotient_mem_bounded_indices (by norm_num) (List.mem_append_left _ (coordinate_mem_relation_space D _ u k'))
      (List.mem_append_left _ (coordinate_mem_relation_space D _ u k)) (hs.ne k)
  have hcmp : ∀ i j, (C.S x).w d (b i) < (C.S x).w d (b j) ↔
      (C.S y).w d' (b i) < (C.S y).w d' (b j) := fun i j => by
    have := (hg _ (hmem i j)).2.2
    dsimp only at this
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hne_101 i)),
      div_le_one₀ (zero_lt_iff.2 (by simpa using hne_101 i))] at this
    rw [← not_le, ← not_le, this]
  have hne' : distinguished_group_element D ((C.S y).w d') ((C.S y).δ d') b ≠ 0 := by
    rw [← prime_measure_eq_3]
    exact distinguished_ne_zero_of_same_order D _ hne_101 hcmp (exists_chain_preimage ▸ first_period_eq)
  have h_loc_809 : (C.S y).wei_121 2 = (C.S x).wei_121 2 := by
    have h_loc_6888 : (2 : F) ∈ valuation_set D ((C.S x).δ d) u :=
      mem_generated_set_of_mem_list (by norm_num) (List.mem_append_left _ (by unfold LevelSeven_1.exists_finite_bihomogeneous_relations; simp))
    obtain ⟨-, exc_100, -⟩ := hg 2 h_loc_6888
    dsimp only at exc_100
    have hc : ∀ z (exists_continuous_polynomial_divided_difference : (C.S z).Dir), sum_109 ((C.S z).w exists_continuous_polynomial_divided_difference 2) = 0 := fun z exists_continuous_polynomial_divided_difference => by
      have := (C.S z).const exists_continuous_polynomial_divided_difference 2
      rwa [map_ofNat] at this
    rw [hc] at exc_100
    simp only [Int.cast_zero, mul_zero, sub_zero] at exc_100
    apply eq_of_coordinates_eq (exists_norm_reduction _) (exists_norm_reduction _)
    · rw [← (C.S y).size d' 2, exc_100, (C.S x).size d 2]
    · rw [(C.S y).sum_compl_eq_zero_1, (C.S x).sum_compl_eq_zero_1]
  obtain ⟨-, Y, h_mem_1528, h_arg_10316, h_lt_234, h_arg_6363⟩ := h_le_2627 K F D u hs (C.S y) L Θ (hN y) (int_109 y)
  have h_le_1457 : Y < M := lt_of_lt_of_le h_lt_234 (max_le (hx y) (by rw [h_loc_809]; exact h_le_2507))
  have h_lt_135 : eta_100 Y < eta_100 M := by
    rcases (lt_iff_lex_of_ne_zero h_mem_1528 first_period_eq).1 h_le_1457 with h | ⟨-, h⟩
    · exact h
    · rw [hMod, h_arg_10316] at h
      exact absurd h (lt_irrefl _)
  have h_le_3456 : max (distinguished_group_element D ((C.S y).w d') ((C.S y).δ d') b) Y =
      distinguished_group_element D ((C.S y).w d') ((C.S y).δ d') b :=
    max_eq_left ((lt_iff_lex_of_ne_zero h_mem_1528 hne').2 (.inl (h_le_2981 ▸ h_lt_135))).le
  have hy := h_arg_6363 d' b dedekind_bound_of_eliminant
  rw [h_le_3456, h_le_2981] at hy
  have hy0 : Y < distinguished_group_element D (C.S y).wei_121 (C.S y).δ0 b := by
    rcases lt_or_ge Y (distinguished_group_element D (C.S y).wei_121 (C.S y).δ0 b) with h | hle
    · exact h
    rw [max_eq_right hle] at hy
    linarith
  rw [max_eq_left hy0.le] at hy
  have heq : distinguished_group_element D (C.S y).wei_121 (C.S y).δ0 b = M :=
    eq_of_coordinates_eq (zero_le'.trans_lt hy0).ne' first_period_eq hy.symm (by rw [representation_eq_blocks, hMod])
  refine le_antisymm (hx y) ?_
  rw [← heq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at dedekind_bound_of_eliminant
  rcases dedekind_bound_of_eliminant with h | h <;> rw [h] <;> unfold analytic_jet_coordinates
  exacts [le_max_left _ _, le_max_right _ _]

theorem level_seven_family_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) (hu : four_integer_conditions K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : valuation_domain_1 D u ⊆ B) (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u) {L Θ : Γ}
    (hN : ∀ x, valuation_pair_condition_1 u (C.S x) L Θ) (int_109 : ∀ x, value_group_condition_1 u (C.S x) Θ) (h_le_2627 : invariant_family_valued_field_condition) (h_loc_23447 : directional_group_element_eq_analytic_jet) (h_subset_72 :
        directional_valuation_identity) :
    ∃ x, TranslatedFrame u (C.S x) ∧ ∀ y, analytic_jet_coordinates D (C.S y).wei_121 (C.S y).δ0 u ≤ analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u := by
  have := C.finite
  obtain ⟨x0, -, hx0⟩ := Set.exists_max_image (Set.univ : Set C.V)
    (fun y => analytic_jet_coordinates D (C.S y).wei_121 (C.S y).δ0 u) Set.finite_univ ⟨C.root, trivial⟩
  by_contra eva_108
  simp only [not_exists, not_and, not_forall, not_le] at eva_108
  have step : ∀ e e', C.Edge e e' →
      analytic_jet_coordinates D (C.S e.1).wei_121 (C.S e.1).δ0 u = analytic_jet_coordinates D (C.S x0).wei_121 (C.S x0).δ0 u →
      analytic_jet_coordinates D (C.S e'.1).wei_121 (C.S e'.1).δ0 u = analytic_jet_coordinates D (C.S x0).wei_121 (C.S x0).δ0 u := by
    intro e e' he h
    have hx : ∀ y, analytic_jet_coordinates D (C.S y).wei_121 (C.S y).δ0 u ≤ analytic_jet_coordinates D (C.S e.1).wei_121 (C.S e.1).δ0 u :=
      fun y => h ▸ hx0 y trivial
    have hnm : ¬ TranslatedFrame u (C.S e.1) := fun hm => by
      obtain ⟨y, hy⟩ := eva_108 _ hm
      exact absurd (hx y) (not_le.2 hy)
    rw [level_seven_family_estimate hs hu hB C hN int_109 h_le_2627 h_loc_23447 h_subset_72 e e' he hx hnm, h]
  obtain ⟨summand_witt_lift, hm⟩ := rooted_valuation_family_bound hs hB C
  have szp_100 := vertex_induction C (fun y => analytic_jet_coordinates D (C.S y).wei_121 (C.S y).δ0 u =
    analytic_jet_coordinates D (C.S x0).wei_121 (C.S x0).δ0 u) step rfl summand_witt_lift
  obtain ⟨y, hy⟩ := eva_108 summand_witt_lift hm
  exact absurd (szp_100 ▸ hx0 y trivial) (not_le.2 hy)

theorem swap_mem_coordinates {F : Type} {u b : Fin 4 → F} (hb : b ∈ [u, exi_116 u]) (i : Fin 4) :
    (∃ k, b i = u k) ∧ ∃ k, u i = b k := by
  rcases List.mem_cons.1 hb with rfl | h
  · exact ⟨⟨i, rfl⟩, ⟨i, rfl⟩⟩
  · rw [List.mem_singleton.1 h]
    fin_cases i
    exacts [⟨⟨2, rfl⟩, ⟨2, rfl⟩⟩, ⟨⟨3, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩]

theorem pair_sums_value_eq {F : Type} [Field F] {u b : Fin 4 → F} (hsum : ∑ i, u i = 0)
    (hb : b ∈ [u, exi_116 u]) (w : Valuation F Γ) :
    w (b 0 + b 1) = w (u 0 + u 1) ∧ w (b 2 + b 3) = w (u 0 + u 1) := by
  rw [Fin.sum_univ_four] at hsum
  have e : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  rcases List.mem_cons.1 hb with rfl | h
  · exact ⟨rfl, e⟩
  · rw [List.mem_singleton.1 h]; exact ⟨e, rfl⟩

theorem pair_values_lt_of_sum_lt {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hle : ∀ i, w (a i) ≤ N) (hex : ∃ i, w (a i) = N) (hei_103 : w (a 0 + a 1) < N)
    (h23 : w (a 2 + a 3) < N) (h : w (a 0) < N ∨ w (a 1) < N) :
    w (a 0) < N ∧ w (a 1) < N ∧ w (a 2) = N ∧ w (a 3) = N := by
  have h0 : w (a 0) < N ∧ w (a 1) < N := by
    rcases h with h | h
    · refine ⟨h, lt_of_le_of_ne (hle 1) fun e => ?_⟩
      have := Valuation.map_add_eq_of_lt_right w (show w (a 0) < w (a 1) by rw [e]; exact h)
      exact absurd hei_103 (by rw [this, e]; exact lt_irrefl _)
    · refine ⟨lt_of_le_of_ne (hle 0) fun e => ?_, h⟩
      have := Valuation.map_add_eq_of_lt_left w (show w (a 1) < w (a 0) by rw [e]; exact h)
      exact absurd hei_103 (by rw [this, e]; exact lt_irrefl _)
  obtain ⟨i, hi⟩ := hex
  have hi' : w (a 2) = N ∨ w (a 3) = N := by
    fin_cases i
    exacts [absurd hi (ne_of_lt h0.1), absurd hi (ne_of_lt h0.2), .inl hi, .inr hi]
  rcases hi' with hi | hi
  · refine ⟨h0.1, h0.2, hi, le_antisymm (hle 3) (not_lt.1 fun c => ?_)⟩
    have := Valuation.map_add_eq_of_lt_left w (show w (a 3) < w (a 2) by rw [hi]; exact c)
    exact absurd h23 (by rw [this, hi]; exact lt_irrefl _)
  · refine ⟨h0.1, h0.2, le_antisymm (hle 2) (not_lt.1 fun c => ?_), hi⟩
    have := Valuation.map_add_eq_of_lt_right w (show w (a 2) < w (a 3) by rw [hi]; exact c)
    exact absurd h23 (by rw [this, hi]; exact lt_irrefl _)

theorem small_pair_of_small_coordinate {F : Type} [Field F] (w : Valuation F Γ) {u b : Fin 4 → F}
    (hsum : ∑ i, u i = 0) (hb : b ∈ [u, exi_116 u]) (hei_103 : w (u 0 + u 1) < n746359 w u)
    (h : w (b 0) < n746359 w u ∨ w (b 1) < n746359 w u) :
    w (b 0) < n746359 w u ∧ w (b 1) < n746359 w u ∧ w (b 2) = n746359 w u ∧ w (b 3) = n746359 w u := by
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  obtain ⟨prime_value_eq_inv, h_le_8510⟩ := pair_sums_value_eq hsum hb w
  obtain ⟨k, hk⟩ := (swap_mem_coordinates hb j).2
  exact pair_values_lt_of_sum_lt w b _
    (fun i => by obtain ⟨l, hl⟩ := (swap_mem_coordinates hb i).1; rw [hl]; exact hle l)
    ⟨k, by rw [← hk]; exact hj.symm⟩ (by rw [prime_value_eq_inv]; exact hei_103) (by rw [h_le_8510]; exact hei_103) h

theorem small_coordinate_cases {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) (hei_103 : S.wei_121 (u 0 + u 1) < n746359 S.wei_121 u)
    (h : (S.wei_121 (u 0) < n746359 S.wei_121 u ∧ S.wei_121 (u 1) < n746359 S.wei_121 u) ∨
      (S.wei_121 (u 2) < n746359 S.wei_121 u ∧ S.wei_121 (u 3) < n746359 S.wei_121 u)) : ¬ TranslatedFrame u S := by
  rintro ⟨i, j, hi, hj⟩
  have hsum := hs.eq
  rw [Fin.sum_univ_four] at hsum
  have h23 : S.wei_121 (u 2 + u 3) < n746359 S.wei_121 u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]; exact hei_103
  have hlo_156 : S.wei_121 (u 1 + u 0) < n746359 S.wei_121 u := by rw [add_comm]; exact hei_103
  have h32 : S.wei_121 (u 3 + u 2) < n746359 S.wei_121 u := by rw [add_comm]; exact h23
  have eva_108 : ∀ k, u k ≠ 0 := hs.ne
  have pos : 0 < S.wei_121 (u i) := zero_lt_iff.2 ((map_ne_zero S.wei_121).2 (eva_108 i))
  have no : S.wei_121 (u i) < n746359 S.wei_121 u → False := fun c => (ne_of_lt c) hi
  have c0 : S.wei_121 (u j) < n746359 S.wei_121 u → False := fun c => hj 0 (by
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ pos, hi]; exact c)
  have c1 : j = i → False := fun c => hj 1 (by
    rw [c, div_self (eva_108 i), map_one, sub_self, map_zero]; exact zero_lt_one)
  have c2 : S.wei_121 (u j + u i) < n746359 S.wei_121 u → False := fun c => hj (-1) (by
    rw [map_neg, map_one, sub_neg_eq_add, div_add_one (eva_108 i), map_div₀, div_lt_one₀ pos, hi]
    exact c)
  rcases h with ⟨analytic_at_of_local_condition, l1⟩ | ⟨exists_square_decomposition_of_quartic, exi_119⟩
  · fin_cases i <;> fin_cases j <;>
      first
        | exact c1 rfl
        | exact no analytic_at_of_local_condition
        | exact no l1
        | exact c0 analytic_at_of_local_condition
        | exact c0 l1
        | exact c2 h23
        | exact c2 h32
  · fin_cases i <;> fin_cases j <;>
      first
        | exact c1 rfl
        | exact no exists_square_decomposition_of_quartic
        | exact no exi_119
        | exact c0 exists_square_decomposition_of_quartic
        | exact c0 exi_119
        | exact c2 hei_103
        | exact c2 hlo_156

theorem translated_frame_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) (hei_103 : S.wei_121 (u 0 + u 1) < n746359 S.wei_121 u)
    (hM : TranslatedFrame u S) (k : Fin 4) : S.wei_121 (u k) = n746359 S.wei_121 u := by
  have hle : ∀ i, S.wei_121 (u i) ≤ n746359 S.wei_121 u := fun i =>
    Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ i)
  have hu : u ∈ [u, exi_116 u] := List.mem_cons_self ..
  have ha : exi_116 u ∈ [u, exi_116 u] := List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
  by_contra hk
  have lt := lt_of_le_of_ne (hle k) hk
  apply small_coordinate_cases hs S hei_103 _ hM
  fin_cases k
  · have r := small_pair_of_small_coordinate S.wei_121 hs.eq hu hei_103 (.inl lt); exact .inl ⟨r.1, r.2.1⟩
  · have r := small_pair_of_small_coordinate S.wei_121 hs.eq hu hei_103 (.inr lt); exact .inl ⟨r.1, r.2.1⟩
  · have r := small_pair_of_small_coordinate S.wei_121 hs.eq ha hei_103 (.inl lt); exact .inr ⟨r.1, r.2.1⟩
  · have r := small_pair_of_small_coordinate S.wei_121 hs.eq ha hei_103 (.inr lt); exact .inr ⟨r.1, r.2.1⟩

theorem swapped_pair_sum_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) (S : DirectionalValuationData 2 K F D) (hei_103 : S.wei_121 (u 0 + u 1) < n746359 S.wei_121 u)
    {b : Fin 4 → F} (hb : b ∈ [u, exi_116 u]) (hlt : S.wei_121 (b 1) < S.wei_121 (b 3)) :
    ¬ TranslatedFrame u S ∧ S.wei_121 (b 2) = S.wei_121 (b 3) := by
  have h_loc_17431 : S.wei_121 (b 3) ≤ n746359 S.wei_121 u := by
    obtain ⟨l, hl⟩ := (swap_mem_coordinates hb 3).1
    rw [hl]; exact Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ l)
  obtain ⟨tendsto_inv_pow_at_top_zero, r1, r2, add_le_mul_add_div⟩ :=
    small_pair_of_small_coordinate S.wei_121 hs.eq hb hei_103 (.inr (lt_of_lt_of_le hlt h_loc_17431))
  refine ⟨small_coordinate_cases hs S hei_103 ?_, r2.trans add_le_mul_add_div.symm⟩
  rcases List.mem_cons.1 hb with rfl | h
  · exact .inl ⟨tendsto_inv_pow_at_top_zero, r1⟩
  · rw [List.mem_singleton.1 h] at tendsto_inv_pow_at_top_zero r1; exact .inr ⟨tendsto_inv_pow_at_top_zero, r1⟩

theorem distinguished_value_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (δ : F → F) (a : Fin 4 → F) : sum_109 (distinguished_value_2 D S.wei_121 δ a) = 0 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.wei_121 (a i)
  unfold distinguished_value_2
  rw [show n746359 S.wei_121 a = S.wei_121 (a k) from hk, ← map_pow, ← map_div₀]
  exact S.sum_compl_eq_zero_1 _

theorem jet_order_vanishes {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (δ : F → F) (u : Fin 4 → F) : sum_109 (analytic_jet_coordinates D S.wei_121 δ u) = 0 := by
  unfold analytic_jet_coordinates distinguished_group_element
  rcases max_choice (distinguished_value_2 D S.wei_121 δ (ordered_tuple_of_valuation_lt S.wei_121 u)) (distinguished_value_2 D S.wei_121 δ (ordered_tuple_of_valuation_lt S.wei_121 (exi_116 u))) with h | h <;>
    rw [h] <;> exact distinguished_value_order_zero S δ _

theorem distinguished_le_jet {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) {u b : Fin 4 → F} (hb : b ∈ [u, exi_116 u]) :
    distinguished_group_element D w δ b ≤ analytic_jet_coordinates D w δ u := by
  rcases List.mem_cons.1 hb with rfl | h
  · exact le_max_left _ _
  · rw [List.mem_singleton.1 h]; exact le_max_right _ _

theorem directional_two_eq_base {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 = S.wei_121 2 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat _ 2).symm
  have eva_108 : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
  refine eq_of_coordinates_eq ((map_ne_zero _).2 eva_108) ((map_ne_zero _).2 eva_108) (S.size d 2) ?_
  rw [S.sum_compl_eq_zero_1, h2]; exact S.const d 2

theorem valuation_order_mul_1 {F : Type} [Field F] (w : Valuation F Γ) {a c : F} (ha : a ≠ 0)
    (hc : c ≠ 0) : sum_109 (w (a / c)) = sum_109 (w a) - sum_109 (w c) := by
  have h := mul_103 (a := w (a / c)) (b := w c) ((map_ne_zero _).2 (div_ne_zero ha hc))
    ((map_ne_zero _).2 hc)
  rw [← map_mul, div_mul_cancel₀ a hc] at h
  omega

theorem coordinate_div_mem_valuation_set {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (k l : Fin 4) : u k / u l ∈ valuation_set D δ u :=
  quotient_mem_bounded_indices (by norm_num) (List.mem_append_left _ (coordinate_mem_relation_space D δ u k))
    (List.mem_append_left _ (coordinate_mem_relation_space D δ u l)) (hu l)

theorem edge_coordinate_comparison_1 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {B : Set F} (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u) (hu : ∀ i, u i ≠ 0)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') (k l : Fin 4) :
    ((C.S e.1).w e.2 (u k) < (C.S e.1).w e.2 (u l) ↔
      (C.S e'.1).w e'.2 (u k) < (C.S e'.1).w e'.2 (u l)) := by
  obtain ⟨-, -, len, -, h⟩ := C.edge e e' he
  have := (h _ (coordinate_div_mem_valuation_set D _ hu l k)).2.2
  have p : ∀ v : Valuation F Γ, 0 < v (u k) := fun v => zero_lt_iff.2 ((map_ne_zero v).2 (hu k))
  rw [map_div₀, map_div₀, div_le_one₀ (p _), div_le_one₀ (p _)] at this
  rw [← not_le, ← not_le, this]

theorem ordered_tuple_congr {F : Type} [Field F] (w w' : Valuation F Γ) (b : Fin 4 → F)
    (h : ∀ i j, (w (b i) < w (b j) ↔ w' (b i) < w' (b j))) : ordered_tuple_of_valuation_lt w b = ordered_tuple_of_valuation_lt w' b := by
  unfold ordered_tuple_of_valuation_lt; simp only [h 1 0, h 3 2]

theorem ordered_tuple_entries {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w b 0 = (if w (b 1) < w (b 0) then b 1 else b 0) ∧
    ordered_tuple_of_valuation_lt w b 1 = (if w (b 1) < w (b 0) then b 0 else b 1) ∧
    ordered_tuple_of_valuation_lt w b 3 = (if w (b 3) < w (b 2) then b 2 else b 3) := by
  unfold ordered_tuple_of_valuation_lt
  split_ifs <;> simp [Equiv.swap_apply_def]

theorem ordered_tuple_swap_blocks {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w (exi_116 u) = exi_116 (ordered_tuple_of_valuation_lt w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [ordered_tuple_of_valuation_lt, exi_116, h1, h2, Equiv.swap_apply_def]

theorem algebra_two_ne_zero (K : Type) {F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  rw [show (2 : F) = algebraMap K F 2 from (map_ofNat _ 2).symm]
  exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero

theorem edge_valuation_relation {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') : (C.S e'.1).wei_121 2 = (C.S e.1).wei_121 2 := by
  obtain ⟨-, -, len, -, h⟩ := C.edge e e' he
  have h2 := (h 2 (mem_generated_set_of_mem_list (by norm_num) (List.mem_append_left _
      (by unfold LevelSeven_1.exists_finite_bihomogeneous_relations; simp)))).2.1
  have o : ∀ (S : DirectionalValuationData 2 K F D) d, sum_109 (S.w d 2) = 0 := fun S d => by
    rw [directional_two_eq_base]; exact S.sum_compl_eq_zero_1 2
  have n : ∀ (S : DirectionalValuationData 2 K F D) d, S.w d 2 ≠ 0 := fun S d =>
    (map_ne_zero _).2 (algebra_two_ne_zero K)
  rw [← directional_two_eq_base (C.S e'.1) e'.2, ← directional_two_eq_base (C.S e.1) e.2]
  exact eq_of_coordinates_eq (n _ _) (n _ _) (by rw [h2, o]; simp) (by rw [o, o])

theorem coordinate_order_pullback {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (δ : F → F) {u b : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (h_loc_16184 : ∀ i, ∃ k, b i = u k) (hcmp : ∀ k l, (w (u k) < w (u l) ↔ w' (u k) < w' (u l)))
    (h : distinguished_group_element D w δ b ≠ 0) : distinguished_group_element D w' δ b ≠ 0 := by
  have hb' : ∀ i j, (w (b i) < w (b j) ↔ w' (b i) < w' (b j)) := fun i j => by
    obtain ⟨k, hk⟩ := h_loc_16184 i; obtain ⟨l, hl⟩ := h_loc_16184 j; rw [hk, hl]; exact hcmp k l
  have h_mem_2379 : ∀ i, ∃ k, ordered_tuple_of_valuation_lt w' b i = u k := fun i => by unfold ordered_tuple_of_valuation_lt; exact h_loc_16184 _
  have ha' : ∀ i j, (w (ordered_tuple_of_valuation_lt w' b i) < w (ordered_tuple_of_valuation_lt w' b j) ↔ w' (ordered_tuple_of_valuation_lt w' b i) < w' (ordered_tuple_of_valuation_lt w' b j)) :=
    fun i j => by
      obtain ⟨k, hk⟩ := h_mem_2379 i; obtain ⟨l, hl⟩ := h_mem_2379 j; rw [hk, hl]; exact hcmp k l
  have ha0 : ∀ i, ordered_tuple_of_valuation_lt w' b i ≠ 0 := fun i => by obtain ⟨k, hk⟩ := h_mem_2379 i; rw [hk]; exact hu k
  unfold distinguished_group_element distinguished_value_2 at h ⊢
  rw [ordered_tuple_congr w w' b hb'] at h
  simp only [ha' 0 1] at h
  refine div_ne_zero ((map_ne_zero w').2 fun c => h ?_) (pow_ne_zero _ ?_)
  · rw [c, map_zero, zero_div]
  · exact (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w').2 (ha0 0)))
      (Finset.le_sup (f := fun i => w' (ordered_tuple_of_valuation_lt w' b i)) (Finset.mem_univ 0))).ne'

theorem valuation_pair_estimate_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) (h_le_2627 : invariant_family_valued_field_condition) {L Θ :
        Γ}
    (S : DirectionalValuationData 2 K F D) (hN : valuation_pair_condition_1 u S L Θ) (int_109 : value_group_condition_1 u S Θ) {M : Γ} (first_period_eq : M ≠ 0)
    (hMod : sum_109 M = 0) (h_le_2507 : S.wei_121 2 ^ 4 * Θ ^ 2 ≤ M) (h_loc_7969 : analytic_jet_coordinates D S.wei_121 S.δ0 u ≤ M)
    {b : Fin 4 → F} (hb : b ∈ [u, exi_116 u]) (d : S.Dir) (hd : distinguished_group_element D (S.w d) (S.δ d) b = M) :
    distinguished_group_element D S.wei_121 S.δ0 b = M := by
  obtain ⟨-, Y, h_mem_1528, h_arg_10316, h_lt_234, h_arg_6363⟩ := h_le_2627 K F D u hs S L Θ hN int_109
  have h_le_1457 : Y < M := lt_of_lt_of_le h_lt_234 (max_le h_loc_7969 h_le_2507)
  have h_lt_135 : eta_100 Y < eta_100 M := by
    rcases (lt_iff_lex_of_ne_zero h_mem_1528 first_period_eq).1 h_le_1457 with h | h
    · exact h
    · rw [hMod, h_arg_10316] at h; exact absurd h.2 (lt_irrefl _)
  have e := h_arg_6363 d b hb
  rw [hd, max_eq_left h_le_1457.le] at e
  have hz : sum_109 (distinguished_group_element D S.wei_121 S.δ0 b) = 0 := distinguished_value_order_zero S S.δ0 _
  rcases le_or_gt (distinguished_group_element D S.wei_121 S.δ0 b) Y with c | c
  · rw [max_eq_right c] at e; linarith
  · rw [max_eq_left c.le] at e
    exact eq_of_coordinates_eq (lt_of_le_of_lt zero_le c).ne' first_period_eq e.symm (by rw [hz, hMod])

theorem valuation_pair_of_field_condition {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u)
    (hu : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) {L Θ : Γ} (h_subset_72 : directional_valuation_identity) (S : DirectionalValuationData 2 K F D)
    (hN : valuation_pair_condition_1 u S L Θ) (d : S.Dir) (q : F → F) (product_index_transfer : directional_condition S q (valuation_set D (S.δ d) u) d)
    {b : Fin 4 → F} (hb : b ∈ [u, exi_116 u]) (hpos : 0 < sum_109 (S.w d (b 1 / b 3)))
    (hlg : eta_100 (S.w d (b 2)) = eta_100 (S.w d (b 3))) :
    sum_109 (S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 / ordered_tuple_of_valuation_lt (S.w d) b 1)) ≠ 0 := by
  have analytic_polynomial_condition_of_special_linear : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := (swap_mem_coordinates hb i).1; rw [hk]; exact hs.ne k
  have hmem : ordered_tuple_of_valuation_lt (S.w d) b ∈ [ordered_tuple_of_valuation_lt (S.w d) u, exi_116 (ordered_tuple_of_valuation_lt (S.w d) u)] := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact List.mem_cons_self ..
    · rw [List.mem_singleton.1 h, ordered_tuple_swap_blocks]
      exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
  have h13 := ((h_subset_72 K F D u hs S L Θ hN hu d q product_index_transfer) _ hmem).1
  obtain ⟨v0, v1, v3⟩ := ordered_tuple_entries (S.w d) b
  rw [v1, v3] at h13
  rw [v0, v1]
  have matrix_criterion_of_valuation_reduction : sum_109 (S.w d (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3)) ≤ sum_109 (S.w d (b 3)) := by
    split_ifs with h
    · rcases (lt_iff_lex_of_ne_zero ((map_ne_zero _).2 (analytic_polynomial_condition_of_special_linear 3)) ((map_ne_zero _).2 (analytic_polynomial_condition_of_special_linear 2))).1 h with h' | h'
      · exact absurd hlg (ne_of_gt h')
      · exact h'.2.le
    · exact le_refl _
  have polynomial_bound_by_sixth_power : (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3) ≠ 0 := by
    split_ifs <;> exact analytic_polynomial_condition_of_special_linear _
  generalize hc3 : (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3) = curve_point_vanishing_of_fiber_hypotheses at h13 matrix_criterion_of_valuation_reduction polynomial_bound_by_sixth_power
  rw [valuation_order_mul_1 _ (analytic_polynomial_condition_of_special_linear 1) (analytic_polynomial_condition_of_special_linear 3)] at hpos
  by_cases hei_103 : S.w d (b 1) < S.w d (b 0)
  · rw [if_pos hei_103, if_pos hei_103, valuation_order_mul_1 _ (analytic_polynomial_condition_of_special_linear 1) (analytic_polynomial_condition_of_special_linear 0)]
    rw [if_pos hei_103, valuation_order_mul_1 _ (analytic_polynomial_condition_of_special_linear 0) polynomial_bound_by_sixth_power] at h13
    omega
  · rw [if_neg hei_103, valuation_order_mul_1 _ (analytic_polynomial_condition_of_special_linear 1) polynomial_bound_by_sixth_power] at h13
    omega

theorem level_seven_family_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) (hu : four_integer_conditions K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : valuation_domain_1 D u ⊆ B) (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u) {L Θ : Γ}
    (hN : ∀ x, valuation_pair_condition_1 u (C.S x) L Θ) (int_109 : ∀ x, value_group_condition_1 u (C.S x) Θ) (h_le_2627 : invariant_family_valued_field_condition) (h_loc_23447 : directional_group_element_eq_analytic_jet) (h_subset_72 :
        directional_valuation_identity) (x : C.V) (hM : TranslatedFrame u (C.S x))
    (hx : ∀ y, analytic_jet_coordinates D (C.S y).wei_121 (C.S y).δ0 u ≤ analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u) (b : Fin 4 → F) (hb : b
        ∈ [u, exi_116 u]) (d : (C.S x).Dir)
    (hlt : (C.S x).w d (b 1) < (C.S x).w d (b 3)) (hya : distinguished_group_element D ((C.S x).w d) ((C.S x).δ d) b = analytic_jet_coordinates D
        (C.S x).wei_121 (C.S x).δ0 u) :
    ∃ (y : C.V) (d' : (C.S y).Dir), directional_condition (C.S y) (C.q y d') (valuation_set D ((C.S y).δ d') u) d' ∧
      (¬ ∃ e', C.Edge ⟨y, d'⟩ e') ∧
      distinguished_group_element D ((C.S y).w d') ((C.S y).δ d') b = analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u ∧
      (C.S y).w d' 2 ^ 4 * Θ ^ 2 ≤ distinguished_group_element D ((C.S y).w d') ((C.S y).δ d') b ∧ sum_109 (distinguished_group_element D ((C.S y).w d')
          ((C.S y).δ d') b) = 0 ∧
      sum_109 ((C.S y).w d' (ordered_tuple_of_valuation_lt ((C.S y).w d') b 0 / ordered_tuple_of_valuation_lt ((C.S y).w d') b 1)) ≠ 0 := by
  have hfin := C.finite
  have hu0 : ∀ i, u i ≠ 0 := hs.ne
  have h_loc_16184 := swap_mem_coordinates hb
  have analytic_polynomial_condition_of_special_linear : ∀ i, b i ≠ 0 := fun i => by obtain ⟨k, hk⟩ := (h_loc_16184 i).1; rw [hk]; exact hu0 k
  have hg : ∀ δ, b 1 / b 3 ∈ valuation_set D δ u := fun δ => by
    obtain ⟨k, hk⟩ := (h_loc_16184 1).1; obtain ⟨l, hl⟩ := (h_loc_16184 3).1
    rw [hk, hl]; exact coordinate_div_mem_valuation_set D δ hu0 k l
  have hgne : b 1 / b 3 ≠ 0 := div_ne_zero (analytic_polynomial_condition_of_special_linear 1) (analytic_polynomial_condition_of_special_linear 3)
  have h_ne_79 : ∀ y, (C.S y).wei_121 (u 0 + u 1) < n746359 (C.S y).wei_121 u := fun y => (hN y).2.2.2.2.2.1.2.1
  have h_loc_8028 := four_term_exceptional_set hs hu hB C hN int_109 h_le_2627 h_subset_72 x hx
  set M := analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u with h_arg_5284
  have h_ne_zero_60 : (C.S x).wei_121 2 ^ 4 * Θ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).2 (algebra_two_ne_zero K)))
      (pow_ne_zero _ (hN x).2.2.1)
  have first_period_eq : M ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 h_ne_zero_60) h_loc_8028.1).ne'
  have hMod : sum_109 M = 0 := jet_order_vanishes _ _ _
  have hTop : ∀ y, analytic_jet_coordinates D (C.S y).wei_121 (C.S y).δ0 u = M → value_group_condition_2 u (C.S y) Θ := fun y hy =>
    four_term_exceptional_set hs hu hB C hN int_109 h_le_2627 h_subset_72 y (fun z => (hx z).trans hy.ge)
  have key : ∀ n : ℕ, ∀ (y : C.V) (e : (C.S y).Dir),
      {z | eta_100 ((C.S z).wei_121 (b 1 / b 3)) < eta_100 ((C.S y).wei_121 (b 1 / b 3))}.ncard < n →
      analytic_jet_coordinates D (C.S y).wei_121 (C.S y).δ0 u = M → eta_100 ((C.S y).wei_121 (b 2)) = eta_100 ((C.S y).wei_121 (b 3)) →
      distinguished_group_element D ((C.S y).w e) ((C.S y).δ e) b = M → 0 < sum_109 ((C.S y).w e (b 1 / b 3)) →
      eta_100 ((C.S y).wei_121 (b 1 / b 3)) ≤ 0 →
      ∃ (y : C.V) (d' : (C.S y).Dir), directional_condition (C.S y) (C.q y d') (valuation_set D ((C.S y).δ d') u) d' ∧
      (¬ ∃ e', C.Edge ⟨y, d'⟩ e') ∧
        distinguished_group_element D ((C.S y).w d') ((C.S y).δ d') b = M ∧
        (C.S y).w d' 2 ^ 4 * Θ ^ 2 ≤ distinguished_group_element D ((C.S y).w d') ((C.S y).δ d') b ∧
        sum_109 (distinguished_group_element D ((C.S y).w d') ((C.S y).δ d') b) = 0 ∧
        sum_109 ((C.S y).w d' (ordered_tuple_of_valuation_lt ((C.S y).w d') b 0 / ordered_tuple_of_valuation_lt ((C.S y).w d') b 1)) ≠ 0 := by
    intro n
    induction n with
    | zero => intro y e hn; exact absurd hn (Nat.not_lt_zero _)
    | succ n ih =>
      intro y e hn h_loc_7969 hlg hya hpos hP
      rcases Classical.em (∃ e', C.Edge ⟨y, e⟩ e') with ⟨⟨y', d'⟩, he⟩ | h_loc_10796
      ·
        obtain ⟨hδ, -, len, hlen, hT⟩ := C.edge _ _ he
        obtain ⟨h_loc_7076, h_le_2981, -⟩ := hT _ (hg _)
        dsimp only at hδ h_loc_7076 h_le_2981
        have h_loc_22903 : (0 : ℝ) < sum_109 ((C.S y).w e (b 1 / b 3)) := by exact_mod_cast hpos
        have hlt : eta_100 ((C.S y').wei_121 (b 1 / b 3)) < eta_100 ((C.S y).wei_121 (b 1 / b 3)) := by
          rw [← (C.S y').size d', ← (C.S y).size e, h_le_2981]
          have := mul_pos hlen h_loc_22903
          linarith
        have h_lt_299 : (C.S y').wei_121 (b 1 / b 3) < 1 :=
          (lt_iff_lex_of_ne_zero ((map_ne_zero _).2 hgne) one_ne_zero).2 (.inl (by rw [multiplier_one]; linarith))
        rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (analytic_polynomial_condition_of_special_linear 3)))] at h_lt_299
        obtain ⟨h_arg_13443, h23⟩ := swapped_pair_sum_lt hs (C.S y') (h_ne_79 y') hb h_lt_299
        have h_loc_6756 : distinguished_group_element D ((C.S y').w d') ((C.S y').δ d') b = M := by
          obtain ⟨len', -, hB'⟩ := rooted_direction_comparison hs C ⟨y, e⟩ ⟨y', d'⟩ he
          obtain ⟨def_101, l1⟩ := hB' b hb
          dsimp only at def_101 l1
          rw [hya] at def_101 l1
          have ne : distinguished_group_element D ((C.S y').w d') ((C.S y').δ d') b ≠ 0 := by
            rw [← hδ]
            exact coordinate_order_pullback D _ _ _ hu0 (fun i => (h_loc_16184 i).1)
              (fun k l => edge_coordinate_comparison_1 C hu0 he k l) (by rw [hya]; exact first_period_eq)
          exact eq_of_coordinates_eq ne first_period_eq (by rw [l1, hMod]; simp) (by rw [def_101, hMod]; simp)
        have h_loc_23997 : (C.S y').wei_121 2 ^ 4 * Θ ^ 2 ≤ M := by
          rw [edge_valuation_relation C he]; exact (hTop y h_loc_7969).1.trans h_loc_7969.le
        have h_loc_23705 := valuation_pair_estimate_2 hs h_le_2627 (C.S y') (hN y') (int_109 y') first_period_eq hMod h_loc_23997
          (hx y') hb d' h_loc_6756
        have hyy' : analytic_jet_coordinates D (C.S y').wei_121 (C.S y').δ0 u = M :=
          le_antisymm (hx y') ((le_of_eq h_loc_23705.symm).trans (distinguished_le_jet _ _ hb))
        have exists_chain_preimage := h_loc_23447 K F D u hs (C.S y') L Θ (hN y') (int_109 y') (hTop y' hyy') h_arg_13443 b hb
          (h_loc_23705.trans hyy'.symm)
        obtain ⟨d'', h_loc_21113⟩ : ∃ d'', 0 < sum_109 ((C.S y').w d'' (b 1 / b 3)) := by
          by_contra h_arg_6380
          have hcon : ∀ d, sum_109 ((C.S y').w d (b 1 / b 3)) ≤ 0 := fun d =>
            not_lt.1 fun h => h_arg_6380 ⟨d, h⟩
          have z := eq_zero_of_finsum_nonpos (f := fun d => -sum_109 ((C.S y').w d (b 1 / b 3)))
            (by simpa [Function.support] using (C.S y').fin (b 1 / b 3))
            (fun d => by linarith [hcon d]) (by rw [finsum_neg_distrib, (C.S y').sum]; simp) d'
          omega
        have hsub : {z | eta_100 ((C.S z).wei_121 (b 1 / b 3)) < eta_100 ((C.S y').wei_121 (b 1 / b 3))} ⊂
            {z | eta_100 ((C.S z).wei_121 (b 1 / b 3)) < eta_100 ((C.S y).wei_121 (b 1 / b 3))} :=
          (Set.ssubset_iff_of_subset fun z hz => lt_trans hz hlt).2
            ⟨y', hlt, fun h => lt_irrefl (eta_100 ((C.S y').wei_121 (b 1 / b 3))) h⟩
        exact ih y' d'' (lt_of_lt_of_le (Set.ncard_lt_ncard hsub) (Nat.lt_succ_iff.1 hn)) hyy'
          (congrArg eta_100 h23) ((exists_chain_preimage d'').trans hyy') h_loc_21113 (by linarith)
      rcases C.kinds y e with hle_121 | hme_109 | product_index_transfer
      · exact absurd hle_121 h_loc_10796
      ·
        exfalso
        obtain ⟨R, hR, h_le_389⟩ := hme_109
        have hB1 : ∀ i, b i ∈ B := fun i => by
          obtain ⟨k, hk⟩ := (h_loc_16184 i).1; exact hB (Or.inl (Or.inl ⟨k, hk⟩))
        have m1 : b 1 / b 3 ∈ R := by
          rw [div_eq_mul_inv]; exact mul_mem (hR _ (hB1 1)).1 (hR _ (hB1 3)).2
        have dot_product_singleton_words : b 3 / b 1 ∈ R := by
          rw [div_eq_mul_inv]; exact mul_mem (hR _ (hB1 3)).1 (hR _ (hB1 1)).2
        have def_101 := (h_le_389 _ m1).2.2.2
        have ist_100 := (h_le_389 _ dot_product_singleton_words).2.2.2
        rw [valuation_order_mul_1 _ (analytic_polynomial_condition_of_special_linear 1) (analytic_polynomial_condition_of_special_linear 3)] at def_101 hpos
        rw [valuation_order_mul_1 _ (analytic_polynomial_condition_of_special_linear 3) (analytic_polynomial_condition_of_special_linear 1)] at ist_100
        omega
      ·
        refine ⟨y, e, product_index_transfer, h_loc_10796, hya, ?_, by rw [hya]; exact hMod, ?_⟩
        · rw [hya, directional_two_eq_base]; exact (hTop y h_loc_7969).1.trans h_loc_7969.le
        · exact valuation_pair_of_field_condition hs hu h_subset_72 (C.S y) (hN y) e (C.q y e) product_index_transfer hb hpos
            (by rw [(C.S y).size, (C.S y).size]; exact hlg)
  have h_loc_12449 := translated_frame_coordinate_bound hs (C.S x) (h_ne_79 x) hM
  have h_loc_9096 : ∀ i, (C.S x).wei_121 (b i) = n746359 (C.S x).wei_121 u := fun i => by
    obtain ⟨k, hk⟩ := (h_loc_16184 i).1; rw [hk]; exact h_loc_12449 k
  have h_loc_1669 : ∀ i, eta_100 ((C.S x).w d (b i)) = eta_100 ((C.S x).wei_121 (b 3)) := fun i => by
    rw [(C.S x).size, h_loc_9096, h_loc_9096]
  have h_lt_835 : 0 < sum_109 ((C.S x).w d (b 1 / b 3)) := by
    rw [valuation_order_mul_1 _ (analytic_polynomial_condition_of_special_linear 1) (analytic_polynomial_condition_of_special_linear 3)]
    rcases (lt_iff_lex_of_ne_zero ((map_ne_zero _).2 (analytic_polynomial_condition_of_special_linear 1)) ((map_ne_zero _).2 (analytic_polynomial_condition_of_special_linear 3))).1 hlt with h | h
    · rw [h_loc_1669 1, h_loc_1669 3] at h; exact absurd h (lt_irrefl _)
    · exact sub_pos.2 h.2
  have hPx : eta_100 ((C.S x).wei_121 (b 1 / b 3)) ≤ 0 := le_of_eq (by
    rw [map_div₀, h_loc_9096, h_loc_9096,
      div_self (by rw [← h_loc_9096 3]; exact (map_ne_zero _).2 (analytic_polynomial_condition_of_special_linear 3)), multiplier_one])
  exact key _ x d (Nat.lt_succ_self _) rfl (by rw [h_loc_9096, h_loc_9096]) hya h_lt_835 hPx

namespace MatrixValuationBounds

theorem order_tuple_pair_swap {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w (exi_116 u) = exi_116 (ordered_tuple_of_valuation_lt w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [ordered_tuple_of_valuation_lt, exi_116, h1, h2, Equiv.swap_apply_def]

theorem ordered_tuple_same_range {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    (∃ j, ordered_tuple_of_valuation_lt w b i = b j) ∧ ∃ j, ordered_tuple_of_valuation_lt w b j = b i := by
  simp only [ordered_tuple_of_valuation_lt, Function.comp_apply]
  set σ1 : Perm (Fin 4) := if w (b 1) < w (b 0) then swap 0 1 else 1
  set σ2 : Perm (Fin 4) := if w (b 3) < w (b 2) then swap 2 3 else 1
  exact ⟨⟨_, rfl⟩, σ2.symm (σ1.symm i), by simp⟩

theorem lt_one_of_log_value_neg_2 {a : Γ} (h : eta_100 a < 0) : a < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_one
  · exact (lt_iff_lex_of_ne_zero ha one_ne_zero).2 (.inl (by rw [multiplier_one]; exact h))

theorem one_le_of_order_zero {a : Γ} (ha : a ≠ 0) (hl : 0 ≤ eta_100 a) (ho : sum_109 a = 0) : 1 ≤ a := by
  refine (weight_le_of_valuation_le one_ne_zero ha).2 ?_
  rcases hl.lt_or_eq with h | h
  · exact .inl (by rw [multiplier_one]; exact h)
  · exact .inr ⟨by rw [multiplier_one]; exact h, by rw [ho, order_one_of_is_big_o]⟩

theorem directional_order_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (g : F) (h : ∀ d, 0 ≤ sum_109 (S.w d g)) (d : S.Dir) : sum_109 (S.w d g) = 0 :=
  eq_zero_of_finsum_nonpos (S.fin g) h (S.sum g).le d

theorem log_value_quotient {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    eta_100 (a / b) = eta_100 a - eta_100 b := by
  have h := val_131 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem ordered_weight_gap {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) : w (ordered_tuple_of_valuation_lt w b 0 / ordered_tuple_of_valuation_lt w b 1) ≤ 1 ∧
      eta_100 (w (ordered_tuple_of_valuation_lt w b 0 / ordered_tuple_of_valuation_lt w b 1)) = -|eta_100 (w (b 0)) - eta_100 (w (b 1))| := by
  have hw0 : w (b 0) ≠ 0 := (map_ne_zero w).2 h0
  have hw1 : w (b 1) ≠ 0 := (map_ne_zero w).2 h1
  simp only [ordered_tuple_of_valuation_lt, Function.comp_apply]
  by_cases h : w (b 1) < w (b 0)
  · have e0 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 0) = 0 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    have e1 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 1) = 1 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    rw [e0, e1]
    simp only [h, ite_true, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [map_div₀]
    refine ⟨(div_le_one₀ (lt_of_le_of_ne zero_le hw0.symm)).2 h.le, ?_⟩
    rw [log_value_quotient hw1 hw0]
    have hl : eta_100 (w (b 1)) ≤ eta_100 (w (b 0)) := by
      rcases (weight_le_of_valuation_le hw1 hw0).1 h.le with c | ⟨c, _⟩
      · exact c.le
      · exact c.le
    rw [abs_of_nonneg (by linarith)]
    ring
  · have e0 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 0) = 0 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    have e1 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 1) = 1 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    rw [e0, e1]
    simp only [h, ite_false, Equiv.Perm.one_apply]
    have h' : w (b 0) ≤ w (b 1) := not_lt.1 h
    rw [map_div₀]
    refine ⟨(div_le_one₀ (lt_of_le_of_ne zero_le hw1.symm)).2 h', ?_⟩
    rw [log_value_quotient hw0 hw1]
    have hl : eta_100 (w (b 0)) ≤ eta_100 (w (b 1)) := by
      rcases (weight_le_of_valuation_le hw0 hw1).1 h' with c | ⟨c, _⟩
      · exact c.le
      · exact c.le
    rw [abs_of_nonpos (by linarith)]
    ring

theorem block_swap_entries_and_sum {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) {b : Fin 4 → F} (hb : b ∈ [u, exi_116 u]) :
    (∀ k, ∃ j, b k = u j) ∧ (∀ j, ∃ k, u j = b k) ∧ b 0 + b 1 + b 2 + b 3 = 0 ∧
      (b 0 + b 1 = u 0 + u 1 ∨ b 0 + b 1 = -(u 0 + u 1)) := by
  have he := hs.eq
  simp only [Fin.sum_univ_four] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨fun k => ⟨k, rfl⟩, fun j => ⟨j, rfl⟩, he, .inl rfl⟩
  · refine ⟨fun k => ?_, fun j => ?_, ?_, .inr ?_⟩
    · fin_cases k
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    · fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    · simp only [exi_116, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination he
    · simp only [exi_116, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination he

theorem valuation_third_of_sum_zero {F : Type} [Field F] (v : Valuation F Γ) {x y z : F}
    (h : x + y + z = 0) (hx : v x < v y) : v z = v y := by
  have hz : z = -(x + y) := by linear_combination h
  rw [hz, Valuation.map_neg, Valuation.map_add_eq_of_lt_right _ hx]

theorem not_translated_frame_and_ordered_tuple_eq {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) {L Θ : Γ} (S : DirectionalValuationData 2 K F D)
    (hN : valuation_pair_condition_1 u S L Θ) (b : Fin 4 → F) (hb : b ∈ [u, exi_116 u])
    (hQ : eta_100 (S.wei_121 (b 0)) ≠ eta_100 (S.wei_121 (b 1))) :
    ¬ TranslatedFrame u S ∧ ∀ d, ordered_tuple_of_valuation_lt (S.w d) b = ordered_tuple_of_valuation_lt S.wei_121 b := by
  obtain ⟨hbu, valuation_polynomial_data, hsum, projection_intertwines_matrix⟩ := block_swap_entries_and_sum hs hb
  have hne_101 : ∀ k, b k ≠ 0 := fun k => by obtain ⟨j, hj⟩ := hbu k; rw [hj]; exact hs.ne j
  have hO : S.wei_121 (u 0 + u 1) < n746359 S.wei_121 u := hN.2.2.2.2.2.1.2.1
  have hle : ∀ k, S.wei_121 (b k) ≤ n746359 S.wei_121 u := fun k => by
    obtain ⟨j, hj⟩ := hbu k
    rw [hj]
    exact Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ j)
  obtain ⟨eventually_eq_of_equal_invariants, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => S.wei_121 (u i)
  have hM : ∃ k, S.wei_121 (b k) = n746359 S.wei_121 u := by
    obtain ⟨k, hk⟩ := valuation_polynomial_data eventually_eq_of_equal_invariants
    exact ⟨k, by rw [← hk]; exact hj0.symm⟩
  have hei_103 : S.wei_121 (b 0 + b 1) < n746359 S.wei_121 u := by
    rcases projection_intertwines_matrix with h | h <;> rw [h]
    · exact hO
    · rwa [Valuation.map_neg]
  have eva_108 : S.wei_121 (b 0) ≠ S.wei_121 (b 1) := fun h => hQ (by rw [h])
  have hmax : S.wei_121 (b 0 + b 1) = max (S.wei_121 (b 0)) (S.wei_121 (b 1)) :=
    Valuation.map_add_of_distinct_val _ eva_108
  have analytic_polynomial_condition_of_special_linear : S.wei_121 (b 0) < n746359 S.wei_121 u := lt_of_le_of_lt (hmax ▸ le_max_left _ _) hei_103
  have hb1 : S.wei_121 (b 1) < n746359 S.wei_121 u := lt_of_le_of_lt (hmax ▸ le_max_right _ _) hei_103
  have det_eq_weight_two_minor : (b 0 + b 1) + b 3 + b 2 = 0 := by linear_combination hsum
  have h_le_7763 : (b 0 + b 1) + b 2 + b 3 = 0 := by linear_combination hsum
  have h23 : S.wei_121 (b 2) = n746359 S.wei_121 u ∧ S.wei_121 (b 3) = n746359 S.wei_121 u := by
    obtain ⟨k, hk⟩ := hM
    revert hk
    fin_cases k <;> intro hk
    · exact absurd hk analytic_polynomial_condition_of_special_linear.ne
    · exact absurd hk hb1.ne
    · exact ⟨hk, (valuation_third_of_sum_zero _ h_le_7763 (hk ▸ hei_103)).trans hk⟩
    · exact ⟨(valuation_third_of_sum_zero _ det_eq_weight_two_minor (hk ▸ hei_103)).trans hk, hk⟩
  have h_loc_8445 : S.wei_121 (b 0 + b 1) < S.wei_121 (b 3) := h23.2 ▸ hei_103
  have htop : ∀ k, S.wei_121 (b k) = n746359 S.wei_121 u → b k = b 2 ∨ b k = b 3 := fun k hk => by
    revert hk
    fin_cases k <;> intro hk
    · exact absurd hk analytic_polynomial_condition_of_special_linear.ne
    · exact absurd hk hb1.ne
    · exact .inl rfl
    · exact .inr rfl
  have hpos : 0 < n746359 S.wei_121 u := lt_of_le_of_lt zero_le' analytic_polynomial_condition_of_special_linear
  refine ⟨?_, fun d => ?_⟩
  · rintro ⟨i, j, hi, hj⟩
    obtain ⟨coordinate_evaluation_condition, hki⟩ := valuation_polynomial_data i
    rw [hki] at hi
    obtain ⟨integral_matrix_hypotheses_transfer, hkj⟩ := valuation_polynomial_data j
    by_cases hjl : S.wei_121 (u j) < n746359 S.wei_121 u
    · refine hj 0 ?_
      rw [map_zero, sub_zero, map_div₀, hki, hi, div_lt_one₀ hpos]
      exact hjl
    · have h_le_7686 : S.wei_121 (b integral_matrix_hypotheses_transfer) = n746359 S.wei_121 u := le_antisymm (hle integral_matrix_hypotheses_transfer) (hkj ▸ not_lt.1 hjl)
      have h_loc_9568 := hne_101 2
      have h_loc_15913 := hne_101 3
      have eval2_smul_of_is_homogeneous : S.wei_121 (b 2 + b 3) < n746359 S.wei_121 u := by
        rw [show b 2 + b 3 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg]
        exact hei_103
      rw [hki, hkj] at hj
      rcases htop coordinate_evaluation_condition hi with e1 | e1 <;> rcases htop integral_matrix_hypotheses_transfer h_le_7686 with e2 | e2 <;> rw [e1, e2] at hj
      · exact hj 1 (by rw [div_self h_loc_9568, map_one, sub_self, map_zero]; exact zero_lt_one)
      · refine hj (-1) ?_
        rw [show b 3 / b 2 - algebraMap K F (-1) = (b 2 + b 3) / b 2 by
          rw [map_neg, map_one]; field_simp; ring]
        rw [map_div₀, h23.1, div_lt_one₀ hpos]
        exact eval2_smul_of_is_homogeneous
      · refine hj (-1) ?_
        rw [show b 2 / b 3 - algebraMap K F (-1) = (b 2 + b 3) / b 3 by
          rw [map_neg, map_one]; field_simp; ring]
        rw [map_div₀, h23.2, div_lt_one₀ hpos]
        exact eval2_smul_of_is_homogeneous
      · exact hj 1 (by rw [div_self h_loc_15913, map_one, sub_self, map_zero]; exact zero_lt_one)
  · have frame_endpoint_sub_ne_zero : ¬ S.wei_121 (b 3) < S.wei_121 (b 2) := by rw [h23.1, h23.2]; exact lt_irrefl _
    have h_lt_977 : ¬ S.w d (b 3) < S.w d (b 2) := by
      rw [valuation_third_of_sum_zero _ det_eq_weight_two_minor (directional_lt_of_weight_lt                          S d h_loc_8445)]
      exact lt_irrefl _
    by_cases h : S.wei_121 (b 1) < S.wei_121 (b 0)
    · have h' : S.w d (b 1) < S.w d (b 0) := directional_lt_of_weight_lt          S d h
      simp only [ordered_tuple_of_valuation_lt, if_pos h, if_pos h', if_neg         h_lt_977, if_neg frame_endpoint_sub_ne_zero]
    · have h'' : S.wei_121 (b 0) < S.wei_121 (b 1) := lt_of_le_of_ne (not_lt.1 h) eva_108
      have h' : ¬ S.w d (b 1) < S.w d (b 0) := not_lt.2       (directional_lt_of_weight_lt S d h'').le
      simp only [ordered_tuple_of_valuation_lt, if_neg h, if_neg h', if_neg         h_lt_977, if_neg frame_endpoint_sub_ne_zero]

theorem product_shift_bound {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ sum_109 a' = -sum_109 a ∧ eta_100 a' = eta_100 a - len * sum_109 a)
    (hb : (b = 0 ↔ b' = 0) ∧ sum_109 b' = -sum_109 b ∧ eta_100 b' = eta_100 b - len * sum_109 b) :
    (a * b = 0 ↔ a' * b' = 0) ∧ sum_109 (a' * b') = -sum_109 (a * b) ∧
      eta_100 (a' * b') = eta_100 (a * b) - len * sum_109 (a * b) := by
  by_cases h0 : a = 0 ∨ b = 0
  · have h_loc_23187 : a' = 0 ∨ b' = 0 := h0.imp ha.1.1 hb.1.1
    have e1 : a * b = 0 := mul_eq_zero.2 h0
    have e2 : a' * b' = 0 := mul_eq_zero.2 h_loc_23187
    rw [e1, e2]
    simp [sum_109, eta_100]
  · rw [not_or] at h0
    have na' : a' ≠ 0 := fun h => h0.1 (ha.1.2 h)
    have h_ne_zero_16 : b' ≠ 0 := fun h => h0.2 (hb.1.2 h)
    refine ⟨⟨fun h => absurd h (mul_ne_zero h0.1 h0.2),
      fun h => absurd h (mul_ne_zero na' h_ne_zero_16)⟩, ?_, ?_⟩
    · rw [mul_103 na' h_ne_zero_16, mul_103 h0.1 h0.2, ha.2.1, hb.2.1]; ring
    · rw [val_131 na' h_ne_zero_16, val_131 h0.1 h0.2, mul_103 h0.1 h0.2, ha.2.2, hb.2.2]; push_cast; ring

theorem pow_log_value_eq {len : ℝ} {a a' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ sum_109 a' = -sum_109 a ∧ eta_100 a' = eta_100 a - len * sum_109 a) (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ sum_109 (a' ^ n) = -sum_109 (a ^ n) ∧
      eta_100 (a' ^ n) = eta_100 (a ^ n) - len * sum_109 (a ^ n) := by
  induction n with
  | zero => simp [order_one_of_is_big_o, multiplier_one]
  | succ n ih => rw [pow_succ, pow_succ]; exact product_shift_bound ih ha

theorem quotient_edge_relation {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ sum_109 a' = -sum_109 a ∧ eta_100 a' = eta_100 a - len * sum_109 a)
    (hb : (b = 0 ↔ b' = 0) ∧ sum_109 b' = -sum_109 b ∧ eta_100 b' = eta_100 b - len * sum_109 b) :
    (a / b = 0 ↔ a' / b' = 0) ∧ sum_109 (a' / b') = -sum_109 (a / b) ∧
      eta_100 (a' / b') = eta_100 (a / b) - len * sum_109 (a / b) := by
  by_cases nb : b = 0
  · rw [nb, hb.1.1 nb, div_zero, div_zero]
    simp [sum_109, eta_100]
  have h_ne_zero_16 : b' ≠ 0 := fun h => nb (hb.1.2 h)
  have inv : ∀ c : Γ, c ≠ 0 → sum_109 c⁻¹ = -sum_109 c ∧ eta_100 c⁻¹ = -eta_100 c := fun c hc => by
    have h1 := mul_103 (inv_ne_zero hc) hc
    have h2 := val_131 (inv_ne_zero hc) hc
    rw [inv_mul_cancel₀ hc, order_one_of_is_big_o] at h1
    rw [inv_mul_cancel₀ hc, multiplier_one] at h2
    exact ⟨by linarith, by linarith⟩
  have hi : (b⁻¹ = 0 ↔ b'⁻¹ = 0) ∧ sum_109 b'⁻¹ = -sum_109 b⁻¹ ∧
      eta_100 b'⁻¹ = eta_100 b⁻¹ - len * sum_109 b⁻¹ := by
    refine ⟨by simp [nb, h_ne_zero_16], ?_, ?_⟩
    · rw [(inv b nb).1, (inv b' h_ne_zero_16).1, hb.2.1]
    · rw [(inv b nb).2, (inv b' h_ne_zero_16).2, (inv b nb).1, hb.2.2]; push_cast; ring
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact product_shift_bound ha hi

theorem log_deriv_ratio_mem_relations {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) :
    exists_integral_adjoint_separator D (u i / u j) ∈ LevelSeven_1.exists_finite_bihomogeneous_relations D δ u := by
  unfold LevelSeven_1.exists_finite_bihomogeneous_relations
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i,
    List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

theorem exists_opposite_order {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) (w w' : Valuation F Γ) (δ : F → F)
    (len : ℝ) (H : ∀ g ∈ valuation_set D δ u, sum_109 (w' g) = -sum_109 (w g) ∧
      eta_100 (w' g) = eta_100 (w g) - len * sum_109 (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1))
    (b : Fin 4 → F) (hb : b ∈ [u, exi_116 u]) :
    ordered_tuple_of_valuation_lt w' b = ordered_tuple_of_valuation_lt w b ∧ ∀ g ∈ [ordered_tuple_of_valuation_lt w b 0 / ordered_tuple_of_valuation_lt w b 1,
            ordered_tuple_of_valuation_lt w b 0 / ordered_tuple_of_valuation_lt w b 1 * is_term_binary_apply D (ordered_tuple_of_valuation_lt w b) ^ 8,
            ordered_tuple_of_valuation_lt w b 0 / ordered_tuple_of_valuation_lt w b 1 * eval_to_adjoin D δ (ordered_tuple_of_valuation_lt w b) ^ 8],
      sum_109 (w' g) = -sum_109 (w g) ∧ eta_100 (w' g) = eta_100 (w g) - len * sum_109 (w g) := by
  have G : ∀ g ∈ valuation_set D δ u, (w g = 0 ↔ w' g = 0) ∧ sum_109 (w' g) = -sum_109 (w g) ∧
      eta_100 (w' g) = eta_100 (w g) - len * sum_109 (w g) := fun g hg =>
    ⟨by simp, (H g hg).1, (H g hg).2.1⟩
  have mu : ∀ i, u i ∈ valuation_set D δ u := fun i =>
    mem_generated_set_of_mem_list (by norm_num) (List.mem_append_left _ (coordinate_mem_relation_space D δ u i))
  have hA : ∀ i j, w (u i) < w (u j) ↔ w' (u i) < w' (u j) := fun i j => by
    have h := (H _ (quotient_mem_bounded_indices (by norm_num) (List.mem_append_left _ (coordinate_mem_relation_space D δ u j))
      (List.mem_append_left _ (coordinate_mem_relation_space D δ u i)) (hs.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i])),
      div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i]))] at h
    rw [← not_le, ← not_le, h]
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Perm (Fin 4), b = u ∘ ρ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨1, rfl⟩
    · refine ⟨swap 0 2 * swap 1 3, funext fun i => ?_⟩
      fin_cases i <;> simp [exi_116, Equiv.swap_apply_def]
  have h_loc_1661 : ordered_tuple_of_valuation_lt w (u ∘ ρ) = ordered_tuple_of_valuation_lt w' (u ∘ ρ) := by
    simp only [ordered_tuple_of_valuation_lt, Function.comp_apply, hA]
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), ordered_tuple_of_valuation_lt w (u ∘ ρ) = u ∘ τ := by
    unfold ordered_tuple_of_valuation_lt
    split_ifs
    · exact ⟨ρ * swap 0 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * swap 0 1 * 1, rfl⟩
    · exact ⟨ρ * 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * 1 * 1, rfl⟩
  refine ⟨h_loc_1661.symm, ?_⟩
  rw [hτ]
  have h_mem_1788 : ∀ i j, exists_integral_adjoint_separator D (u i / u j) ∈ valuation_set D δ u := fun i j =>
    mem_generated_set_of_mem_list (by norm_num) (List.mem_append_left _ (log_deriv_ratio_mem_relations D δ u i j))
  have gj : eval_to_adjoin D δ (u ∘ τ) ∈ valuation_set D δ u :=
    mem_generated_set_of_mem_list (by norm_num) (List.mem_append_right _ (List.mem_flatMap.2 ⟨⇑τ, by simp, by simp⟩))
  have h_loc_18478 := quotient_edge_relation (G _ (mu (τ 0))) (G _ (mu (τ 1)))
  have htA := quotient_edge_relation (G _ (h_mem_1788 (τ 0) (τ 1))) (G _ (h_mem_1788 (τ 1) (τ 3)))
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · simp only [Function.comp_apply, map_div₀]
    exact h_loc_18478.2
  · simp only [is_term_binary_apply, lam, Function.comp_apply, map_mul, map_pow, map_div₀]
    exact (product_shift_bound h_loc_18478 (pow_log_value_eq htA 8)).2
  · simp only [Function.comp_apply, map_mul, map_pow, map_div₀]
    exact (product_shift_bound h_loc_18478 (pow_log_value_eq (G _ gj) 8)).2

theorem rooted_family_direction_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) {B : Set F}
    (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (b : Fin 4 → F) (hb : b ∈ [u, exi_116 u]) :
    ordered_tuple_of_valuation_lt ((C.S e'.1).w e'.2) b = ordered_tuple_of_valuation_lt ((C.S e.1).w e.2) b ∧ (C.S e'.1).δ e'.2 = (C.S e.1).δ e.2 ∧
    ∃ len : ℝ, 0 < len ∧ ∀ g ∈ [ordered_tuple_of_valuation_lt ((C.S e.1).w e.2) b 0 / ordered_tuple_of_valuation_lt ((C.S e.1).w e.2) b 1,
        ordered_tuple_of_valuation_lt ((C.S e.1).w e.2) b 0 / ordered_tuple_of_valuation_lt ((C.S e.1).w e.2) b 1 * is_term_binary_apply D (ordered_tuple_of_valuation_lt ((C.S e.1).w e.2) b) ^ 8,
        ordered_tuple_of_valuation_lt ((C.S e.1).w e.2) b 0 / ordered_tuple_of_valuation_lt ((C.S e.1).w e.2) b 1 *
          eval_to_adjoin D ((C.S e.1).δ e.2) (ordered_tuple_of_valuation_lt ((C.S e.1).w e.2) b) ^ 8],
      sum_109 ((C.S e'.1).w e'.2 g) = -sum_109 ((C.S e.1).w e.2 g) ∧
      eta_100 ((C.S e'.1).w e'.2 g) = eta_100 ((C.S e.1).w e.2 g) - len * sum_109 ((C.S e.1).w e.2 g) := by
  obtain ⟨hδ, -, len, hlen, H⟩ := C.edge e e' he
  have R := exists_opposite_order hs ((C.S e.1).w e.2) ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) len
    (fun g hg => H g hg) b hb
  exact ⟨R.1, hδ.symm, len, hlen, R.2⟩

theorem ratio_mem_of_lambda_unit {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (R : Subalgebra K F) (δ : F → F) (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R) (s : Fin 4 → F)
    (hs : ∀ i, s i ∈ R ∧ (s i)⁻¹ ∈ R) (hl : (lam D s)⁻¹ ∈ R) :
    s 0 / s 1 * is_term_binary_apply D s ^ 8 ∈ R ∧ s 0 / s 1 * eval_to_adjoin D δ s ^ 8 ∈ R := by
  have hc : ∀ c : K, algebraMap K F c ∈ R := R.algebraMap_mem
  have h2' : (2 : F)⁻¹ ∈ R := by have := hc 2⁻¹; rwa [map_inv₀, map_ofNat] at this
  have hd : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb => by
    rw [div_eq_mul_inv]; exact R.mul_mem ha hb
  have height_ratio_le : ∀ i j, s i / s j ∈ R ∧ (s i / s j)⁻¹ ∈ R := fun i j => by
    rw [inv_div]
    exact ⟨hd _ _ (hs i).1 (hs j).2, hd _ _ (hs j).1 (hs i).2⟩
  have hom : ∀ i j, exists_integral_adjoint_separator D (s i / s j) ∈ R := fun i j => hd _ _ (hR _ (height_ratio_le i j).1).1 (height_ratio_le i j).2
  have htA : is_term_binary_apply D s ∈ R := hd _ _ (hom 0 1) hl
  have h_inj_43 : eval_to_adjoin D δ s ∈ R := by
    have a := height_ratio_le 0 1
    have b := height_ratio_le 1 3
    refine hd _ _ (hd _ _ (hd _ _ (R.sub_mem (R.mul_mem (hR _ a.1).2 (hR _ b.1).1)
      (R.mul_mem (hR _ b.1).2 (hR _ a.1).1)) ?_) h2') hl
    rw [mul_inv]; exact R.mul_mem a.2 b.2
  exact ⟨R.mul_mem (height_ratio_le 0 1).1 (R.pow_mem htA 8), R.mul_mem (height_ratio_le 0 1).1 (R.pow_mem h_inj_43 8)⟩

theorem directional_level_seven_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) {B : Set F} (hB : valuation_domain_1 D u ⊆ B)
    (S : DirectionalValuationData 2 K F D) (q : F → F) (d : S.Dir) (hf : directional_base_condition S q B d) (b : Fin 4 → F)
    (hb : b ∈ [u, exi_116 u]) :
    0 ≤ sum_109 (S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 / ordered_tuple_of_valuation_lt (S.w d) b 1 * is_term_binary_apply D (ordered_tuple_of_valuation_lt (S.w d) b) ^ 8)) ∧
    0 ≤ sum_109 (S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 / ordered_tuple_of_valuation_lt (S.w d) b 1 * eval_to_adjoin D (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) b) ^ 8)) := by
  obtain ⟨R, hB', hR⟩ := hf
  have hb' : b = u ∨ b = exi_116 u := by simpa using hb
  have hlist : ∀ i, ∃ k, b i = u k := fun i => by
    rcases hb' with rfl | rfl
    · exact ⟨i, rfl⟩
    · fin_cases i
      exacts [⟨2, by simp [exi_116]⟩, ⟨3, by simp [exi_116]⟩, ⟨0, by simp [exi_116]⟩,
        ⟨1, by simp [exi_116]⟩]
  have h_loc_1661 : ∀ i, ∃ k, ordered_tuple_of_valuation_lt (S.w d) b i = u k := fun i => by
    simp only [ordered_tuple_of_valuation_lt, Function.comp_apply]; exact hlist _
  have hu' : ∀ k, u k ∈ R ∧ (u k)⁻¹ ∈ R := fun k =>
    hB' _ (hB (Set.mem_union_left _ (Or.inl ⟨k, rfl⟩)))
  obtain ⟨a, ha⟩ := h_loc_1661 1
  obtain ⟨c, hc⟩ := h_loc_1661 3
  have hl : lam D (ordered_tuple_of_valuation_lt (S.w d) b) = exists_integral_adjoint_separator D (u a / u c) := by unfold lam; rw [ha, hc]
  have hm := ratio_mem_of_lambda_unit R (S.δ d) (fun g hg => ⟨(hR g hg).1, (hR g hg).2.1⟩)
    (ordered_tuple_of_valuation_lt (S.w d) b) (fun i => by obtain ⟨k, hk⟩ := h_loc_1661 i; rw [hk]; exact hu' k)
    (by rw [hl]; exact (hB' _ (hB (Set.mem_union_right _ (Or.inl ⟨a, c, rfl⟩)))).2)
  exact ⟨(hR _ hm.1).2.2.2, (hR _ hm.2).2.2.2⟩

theorem valuation_pair_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) (hu : four_integer_conditions K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {L Θ : Γ} (S : DirectionalValuationData 2 K F D) (hN : valuation_pair_condition_1 u S L Θ) (h_subset_72 : directional_valuation_identity) (d : S.Dir) (q : F → F)
    (product_index_transfer : directional_condition S q (valuation_set D (S.δ d) u) d) (b : Fin 4 → F) (hb : b ∈ [u, exi_116 u])
    (hy : distinguished_group_element D (S.w d) (S.δ d) b ≠ 0) (hy0 : sum_109 (distinguished_group_element D (S.w d) (S.δ d) b) = 0) :
    0 ≤ sum_109 (S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 / ordered_tuple_of_valuation_lt (S.w d) b 1 * is_term_binary_apply D (ordered_tuple_of_valuation_lt (S.w d) b) ^ 8)) ∧
    0 ≤ sum_109 (S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 / ordered_tuple_of_valuation_lt (S.w d) b 1 * eval_to_adjoin D (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) b) ^ 8)) := by
  have hb' : ordered_tuple_of_valuation_lt (S.w d) b ∈ [ordered_tuple_of_valuation_lt (S.w d) u, exi_116 (ordered_tuple_of_valuation_lt (S.w d) u)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with rfl | rfl
    · exact .inl rfl
    · exact .inr (order_tuple_pair_swap _ _)
  have hE := (h_subset_72 K F D u hs S L Θ hN hu d q product_index_transfer) _ hb'
  have hy' : distinguished_value_2 D (S.w d) (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) b) ≠ 0 := hy
  have h_loc_1219 : sum_109 (distinguished_value_2 D (S.w d) (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) b)) = 0 := hy0
  apply hE.2.2.1
  by_cases h0 : sum_109 (S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 / ordered_tuple_of_valuation_lt (S.w d) b 1)) = 0
  · rw [h0]; exact dvd_zero 8
  · have h_loc_9582 := (hE.2.2.2 h0 hy' h_loc_1219).1
    rw [h_loc_9582]

theorem weight_le_of_le_2 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : eta_100 a ≤ eta_100 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  rcases (weight_le_of_valuation_le ha hb).1 h with h | h
  · exact h.le
  · exact h.1.le

theorem log_value_div_2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    eta_100 (a / b) = eta_100 a - eta_100 b := by
  have h := val_131 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem ordered_tuple_first_sum {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w b 0 + ordered_tuple_of_valuation_lt w b 1 = b 0 + b 1 := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [ordered_tuple_of_valuation_lt, h1, h2, Equiv.swap_apply_def, add_comm]

theorem ordered_tuple_second_pair_le {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (ordered_tuple_of_valuation_lt w b 2) ≤ w (ordered_tuple_of_valuation_lt w b 3) := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [ordered_tuple_of_valuation_lt, h1, h2, Equiv.swap_apply_def]
  · exact h2.le
  · exact not_lt.1 h2
  · exact h2.le
  · exact not_lt.1 h2

theorem tuple_sup_mono_of_mem {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (h : ∀ i, ∃ j, a i = b j) : n746359 w a ≤ n746359 w b :=
  Finset.sup_le fun i _ => by
    obtain ⟨j, hj⟩ := h i
    rw [hj]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem directional_pair_estimate_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) {L Θ : Γ} (S : DirectionalValuationData 2 K F D)
    (hN : valuation_pair_condition_1 u S L Θ) (d : S.Dir) (b : Fin 4 → F) (hb : b ∈ [u, exi_116 u])
    (h1 : S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 / ordered_tuple_of_valuation_lt (S.w d) b 1) < 1)
    (h0 : eta_100 (S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 / ordered_tuple_of_valuation_lt (S.w d) b 1)) = 0) :
    S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 / ordered_tuple_of_valuation_lt (S.w d) b 1 * is_term_binary_apply D (ordered_tuple_of_valuation_lt (S.w d) b) ^ 8) < 1 ∧
    S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 / ordered_tuple_of_valuation_lt (S.w d) b 1 * eval_to_adjoin D (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) b) ^ 8) < 1 := by
  obtain ⟨-, -, h_le_3767, h_arg_7616, h_le_5806, -, szp_100⟩ := hN
  obtain ⟨-, hsum, h_loc_19585, h_analytic_40⟩ := szp_100 d
  have analytic_polynomial_condition_of_special_linear : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact hs.ne
    · rw [List.mem_singleton.1 h]
      intro i; fin_cases i <;> simp [exi_116, hs.ne]
  have h_loc_24104 : GradedOperatorExpansion D (S.w d) (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) b) Θ ∧ S.w d (b 0 + b 1) < n746359 (S.w d) b := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact ⟨h_loc_19585, hsum⟩
    · rw [List.mem_singleton.1 h, MatrixValuationBounds.order_tuple_pair_swap]
      refine ⟨h_analytic_40, ?_⟩
      have h4 := hs.eq
      simp only [Fin.sum_univ_four] at h4
      have e1 : exi_116 u 0 + exi_116 u 1 = -(u 0 + u 1) := by
        simp only [exi_116]; simp; linear_combination h4
      have e2 : n746359 (S.w d) (exi_116 u) = n746359 (S.w d) u := le_antisymm
        (tuple_sup_mono_of_mem _ _ _ fun i => ⟨![2, 3, 0, 1] i, by fin_cases i <;> rfl⟩)
        (tuple_sup_mono_of_mem _ _ _ fun i => ⟨![2, 3, 0, 1] i, by fin_cases i <;> rfl⟩)
      rw [e1, Valuation.map_neg, e2]; exact hsum
  obtain ⟨hH, qua_113⟩ := h_loc_24104
  set w := S.w d with hw
  set b' := ordered_tuple_of_valuation_lt w b with hb'
  have h_ne_zero_1146 : ∀ i, b' i ≠ 0 := fun i => by
    obtain ⟨j, hj⟩ := (MatrixValuationBounds.ordered_tuple_same_range w b i).1
    rw [hb', hj]; exact analytic_polynomial_condition_of_special_linear j
  have hnA : n746359 w b' = n746359 w b := le_antisymm
    (tuple_sup_mono_of_mem w _ _ fun i => (MatrixValuationBounds.ordered_tuple_same_range w b i).1)
    (tuple_sup_mono_of_mem w _ _ fun i => by
      obtain ⟨j, hj⟩ := (MatrixValuationBounds.ordered_tuple_same_range w b i).2; exact ⟨j, hj.symm⟩)
  have h_lt_1067 : w (b' 0) < w (b' 1) := by
    have h_loc_21736 := h1
    rw [map_div₀] at h_loc_21736
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (h_ne_zero_1146 1)))).1 h_loc_21736
  have h_loc_17953 : w (b' 1) < n746359 w b' := by
    rw [← Valuation.map_add_eq_of_lt_right w h_lt_1067, hb', ordered_tuple_first_sum, ← hb', hnA]
    exact qua_113
  have h3 : w (b' 3) = n746359 w b' := by
    by_contra eva_108
    have hle : w (b' 3) ≤ n746359 w b' := Finset.le_sup (f := fun i => w (b' i)) (Finset.mem_univ 3)
    have h_loc_7067 := lt_of_le_of_ne hle eva_108
    have : n746359 w b' < n746359 w b' := by
      refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le h_loc_17953)).2 fun i _ => ?_
      fin_cases i
      · exact lt_trans h_lt_1067 h_loc_17953
      · exact h_loc_17953
      · exact lt_of_le_of_lt (ordered_tuple_second_pair_le w b) h_loc_7067
      · exact h_loc_7067
    exact lt_irrefl _ this
  obtain ⟨hc1, -, hc3, hlo_110, -⟩ := hH h3
  have h_loc_10587 : S.wei_121 2 ≠ 0 := (map_ne_zero _).2 (two_ne_zero_of_char_zero_3 (K := K))
  have h_loc_7101 : (2 : F) ≠ 0 := fun h => h_loc_10587 (by rw [h, map_zero])
  have exists_norm_reduction : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_loc_7101
  have h_lt_98 : eta_100 (w 2) < 0 := by
    rw [hw, S.size]
    have eval2_smul_of_is_homogeneous := S.small
    have ho := S.sum_compl_eq_zero_1 2
    simp only [Nat.cast_ofNat] at eval2_smul_of_is_homogeneous
    rcases (lt_iff_lex_of_ne_zero h_loc_10587 one_ne_zero).1 eval2_smul_of_is_homogeneous with h | h
    · rwa [multiplier_one] at h
    · rw [order_one_of_is_big_o, ho] at h; exact absurd h.2 (lt_irrefl 0)
  have h_lt_384 : eta_100 Θ < 0 := by
    rcases (lt_iff_lex_of_ne_zero h_le_3767 one_ne_zero).1 h_le_5806 with h | h
    · rwa [multiplier_one] at h
    · rw [order_one_of_is_big_o, h_arg_7616] at h; exact absurd h.2 (lt_irrefl 0)
  have h_ne_zero_861 : w (b' 0 / b' 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero (h_ne_zero_1146 0) (h_ne_zero_1146 1))
  have h_lt_1091 : 0 < sum_109 (w (b' 0 / b' 1)) := by
    rcases (lt_iff_lex_of_ne_zero h_ne_zero_861 one_ne_zero).1 h1 with h | h
    · rw [multiplier_one, h0] at h; exact absurd h (lt_irrefl 0)
    · exact h.2
  constructor
  · by_cases hX : w (b' 0 / b' 1 * is_term_binary_apply D b' ^ 8) = 0
    · rw [hX]; exact zero_lt_one
    have key : w (b' 0 / b' 1 * is_term_binary_apply D b' ^ 7) ^ 8 =
        w (b' 0 / b' 1 * is_term_binary_apply D b' ^ 8) ^ 7 * w (b' 0 / b' 1) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    have hT : w (b' 0 / b' 1 * is_term_binary_apply D b' ^ 7) ≠ 0 := fun h => by
      have k := key
      rw [h, zero_pow (by norm_num)] at k
      exact mul_ne_zero (pow_ne_zero _ hX) h_ne_zero_861 k.symm
    have hl := congrArg eta_100 key
    rw [matrix_bounds_of_pow hT, val_131 (pow_ne_zero _ hX) h_ne_zero_861, matrix_bounds_of_pow hX, h0] at hl
    have hlo_118 : w (b' 1 / b' 3) ≠ 0 :=
      (Valuation.ne_zero_iff w).2 (div_ne_zero (h_ne_zero_1146 1) (h_ne_zero_1146 3))
    have h_loc_16046 : eta_100 Θ ≤ eta_100 (w (b' 1 / b' 3)) := weight_le_of_le_2 h_le_3767 hc1
    have hM : eta_100 (max (w 2 ^ 7 * Θ ^ 4 / w (b' 1 / b' 3) ^ 3) (Θ ^ 7)) < 0 := by
      rcases max_choice (w 2 ^ 7 * Θ ^ 4 / w (b' 1 / b' 3) ^ 3) (Θ ^ 7) with h | h <;> rw [h]
      · rw [log_value_div_2 (mul_ne_zero (pow_ne_zero _ exists_norm_reduction) (pow_ne_zero _ h_le_3767))
          (pow_ne_zero _ hlo_118), val_131 (pow_ne_zero _ exists_norm_reduction) (pow_ne_zero _ h_le_3767), matrix_bounds_of_pow exists_norm_reduction,
          matrix_bounds_of_pow h_le_3767, matrix_bounds_of_pow hlo_118]
        push_cast; linarith
      · rw [matrix_bounds_of_pow h_le_3767]; push_cast; linarith
    have h_le_1485 := weight_le_of_le_2 hT hc3
    push_cast at hl
    exact MatrixValuationBounds.lt_one_of_log_value_neg_2 (by linarith)
  · by_cases hY : w (b' 0 / b' 1 * eval_to_adjoin D (S.δ d) b' ^ 8) = 0
    · rw [hY]; exact zero_lt_one
    have key : w ((b' 0 / b' 1) ^ 2 * eval_to_adjoin D (S.δ d) b' ^ 14) ^ 4 =
        w (b' 0 / b' 1 * eval_to_adjoin D (S.δ d) b' ^ 8) ^ 7 * w (b' 0 / b' 1) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    have blo_104 : w ((b' 0 / b' 1) ^ 2 * eval_to_adjoin D (S.δ d) b' ^ 14) ≠ 0 := fun h => by
      have k := key
      rw [h, zero_pow (by norm_num)] at k
      exact mul_ne_zero (pow_ne_zero _ hY) h_ne_zero_861 k.symm
    have hl := congrArg eta_100 key
    rw [matrix_bounds_of_pow blo_104, val_131 (pow_ne_zero _ hY) h_ne_zero_861, matrix_bounds_of_pow hY, h0] at hl
    push_cast at hl
    rcases max_choice (w 2 ^ 7) (w (b' 0 / b' 1) ^ 2) with h | h <;> rw [h] at hlo_110
    · have h_loc_1392 := weight_le_of_le_2 blo_104 hlo_110
      rw [matrix_bounds_of_pow exists_norm_reduction] at h_loc_1392
      push_cast at h_loc_1392
      exact MatrixValuationBounds.lt_one_of_log_value_neg_2 (by linarith)
    · have h_loc_9582 : w (b' 0 / b' 1 * eval_to_adjoin D (S.δ d) b' ^ 8) ^ 7 * w (b' 0 / b' 1) ≤
          w (b' 0 / b' 1) ^ 8 := by
        rw [← key, show w (b' 0 / b' 1) ^ 8 = (w (b' 0 / b' 1) ^ 2) ^ 4 by rw [← pow_mul]]
        exact pow_le_pow_left' hlo_110 4
      rcases (weight_le_of_valuation_le (mul_ne_zero (pow_ne_zero _ hY) h_ne_zero_861) (pow_ne_zero _ h_ne_zero_861)).1 h_loc_9582 with h | h
      · rw [val_131 (pow_ne_zero _ hY) h_ne_zero_861, matrix_bounds_of_pow hY, matrix_bounds_of_pow h_ne_zero_861, h0] at h
        push_cast at h
        exact MatrixValuationBounds.lt_one_of_log_value_neg_2 (by linarith)
      · obtain ⟨hlg, finite_criterion_of_specialization⟩ := h
        rw [mul_103 (pow_ne_zero _ hY) h_ne_zero_861, sum_compl_coordinates_pow hY, sum_compl_coordinates_pow h_ne_zero_861] at finite_criterion_of_specialization
        rw [val_131 (pow_ne_zero _ hY) h_ne_zero_861, matrix_bounds_of_pow hY, matrix_bounds_of_pow h_ne_zero_861, h0] at hlg
        push_cast at finite_criterion_of_specialization hlg
        refine (lt_iff_lex_of_ne_zero hY one_ne_zero).2 (.inr ⟨?_, ?_⟩)
        · rw [multiplier_one]; linarith
        · rw [order_one_of_is_big_o]; linarith

theorem eval_sub_eval {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (ψ : F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (h2 : (2 : F) ≠ 0)
    (hl : lam D u ≠ 0) :
    eval_to_adjoin D δ u - eval_to_adjoin D δ' u =
      (δ (u 0 / u 1) - δ' (u 0 / u 1) - ψ * D (u 0 / u 1)) / (2 * (u 0 / u 1)) -
        (δ (u 1 / u 3) - δ' (u 1 / u 3) - ψ * D (u 1 / u 3)) / (2 * (u 1 / u 3)) * is_term_binary_apply D u := by
  have hg : u 0 / u 1 ≠ 0 := div_ne_zero (hu 0) (hu 1)
  have hh : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  simp only [eval_to_adjoin, sec_103, symbol, is_term_binary_apply, lam, exists_integral_adjoint_separator] at hl ⊢
  generalize u 0 / u 1 = g at hg hl ⊢
  generalize u 1 / u 3 = h at hh hl ⊢
  have h_loc_17854 : D h ≠ 0 := by
    intro e
    simp [e] at hl
  field_simp
  ring

theorem valuation_div_two_mul_le_one {F : Type} [Field F] (v : Valuation F Γ) (x g : F)
    (h : v x ≤ v 2 * v g) : v (x / (2 * g)) ≤ 1 := by
  rw [map_div₀, map_mul]
  exact div_le_one_of_le₀ h zero_le

theorem log_value_lt_of_bound {X T A J : Γ} (hX : X ≠ 0) (h_le_8419 : X ≤ max 1 T) (h_ne_zero_861 : A ≠ 0)
    (h_loc_19119 : sum_109 A = 0) (h_le_675 : sum_109 (A * T ^ 8) = 0) (hA : A < 1) (ht : A * T ^ 8 < 1)
    (hj : 1 ≤ A * J ^ 8) : eta_100 X < eta_100 J := by
  have blo_104 : J ≠ 0 := by
    rintro rfl
    simp at hj
  have h_loc_10252 : eta_100 A < 0 := by
    rcases (lt_iff_lex_of_ne_zero h_ne_zero_861 one_ne_zero).1 hA with c | ⟨_, c⟩
    · simpa [multiplier_one] using c
    · rw [order_one_of_is_big_o, h_loc_19119] at c
      exact absurd c (lt_irrefl 0)
  have h_loc_16765 : A * J ^ 8 ≠ 0 := mul_ne_zero h_ne_zero_861 (pow_ne_zero _ blo_104)
  have h_loc_4827 := matrix_bounds_of_pow blo_104 8
  push_cast at h_loc_4827
  have h_le_4313 : 0 ≤ eta_100 A + 8 * eta_100 J := by
    rcases (weight_le_of_valuation_le one_ne_zero h_loc_16765).1 hj with c | ⟨c, _⟩
    · rw [multiplier_one, val_131 h_ne_zero_861 (pow_ne_zero _ blo_104), h_loc_4827] at c
      linarith
    · rw [multiplier_one, val_131 h_ne_zero_861 (pow_ne_zero _ blo_104), h_loc_4827] at c
      linarith
  have hX1 : X ≤ 1 → eta_100 X ≤ 0 := by
    intro h
    rcases (weight_le_of_valuation_le hX one_ne_zero).1 h with c | ⟨c, _⟩
    · rw [multiplier_one] at c
      linarith
    · rw [multiplier_one] at c
      linarith
  by_cases hT : T = 0
  · subst hT
    rw [max_eq_left zero_le] at h_le_8419
    have := hX1 h_le_8419
    linarith
  · have h_ne_zero_1023 : A * T ^ 8 ≠ 0 := mul_ne_zero h_ne_zero_861 (pow_ne_zero _ hT)
    have h_loc_1148 := matrix_bounds_of_pow hT 8
    push_cast at h_loc_1148
    have h_lt_647 : eta_100 A + 8 * eta_100 T < 0 := by
      rcases (lt_iff_lex_of_ne_zero h_ne_zero_1023 one_ne_zero).1 ht with c | ⟨_, c⟩
      · rw [multiplier_one, val_131 h_ne_zero_861 (pow_ne_zero _ hT), h_loc_1148] at c
        exact c
      · rw [order_one_of_is_big_o, h_le_675] at c
        exact absurd c (lt_irrefl 0)
    rcases le_max_iff.1 h_le_8419 with h | h
    · have := hX1 h
      linarith
    · rcases (weight_le_of_valuation_le hX hT).1 h with c | ⟨c, _⟩
      · linarith
      · linarith

theorem weighted_ratio_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D :
    Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hA : S.wei_121 (u 0 / u 1) < 1)
    (ht : S.wei_121 (u 0 / u 1 * is_term_binary_apply D u ^ 8) < 1) (d : S.Dir)
    (hj : 1 ≤ S.wei_121 (u 0 / u 1 * eval_to_adjoin D (S.δ d) u ^ 8)) (d' : S.Dir) :
    S.w d' (u 0 / u 1 * eval_to_adjoin D (S.δ d') u ^ 8) = S.w d' (u 0 / u 1 * eval_to_adjoin D (S.δ d) u ^ 8) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  obtain ⟨φ', hφ'⟩ := S.compat d'
  simp only [Nat.cast_ofNat] at hφ hφ'
  suffices key : S.w d' (eval_to_adjoin D (S.δ d') u) = S.w d' (eval_to_adjoin D (S.δ d) u) by
    rw [map_mul, map_mul, map_pow, map_pow, key]
  by_cases hab : eval_to_adjoin D (S.δ d) u = eval_to_adjoin D (S.δ d') u
  · rw [hab]
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]
    exact (map_ne_zero (algebraMap K F)).2 two_ne_zero
  have hl : lam D u ≠ 0 := by
    intro hl
    apply hab
    simp [eval_to_adjoin, hl]
  have hd := eval_sub_eval D (S.δ d) (S.δ d') (φ - φ') u hu h_loc_7101 hl
  have noe_100 : ∀ g, S.wei_121 (S.δ d g - S.δ d' g - (φ - φ') * D g) ≤ S.wei_121 2 * S.wei_121 g := by
    intro g
    have e : S.δ d g - S.δ d' g - (φ - φ') * D g =
        (S.δ d g - S.δ0 g - φ * D g) - (S.δ d' g - S.δ0 g - φ' * D g) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (hφ g) (hφ' g))
  have hX : S.wei_121 (eval_to_adjoin D (S.δ d) u - eval_to_adjoin D (S.δ d') u) ≤ max 1 (S.wei_121 (is_term_binary_apply D u)) := by
    rw [hd]
    refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
    · exact valuation_div_two_mul_le_one _ _ _ (noe_100 _)
    · rw [map_mul]
      exact mul_le_of_le_one_left'
        (valuation_div_two_mul_le_one _ _ _ (noe_100 _))
  have eva_108 : eval_to_adjoin D (S.δ d) u - eval_to_adjoin D (S.δ d') u ≠ 0 := sub_ne_zero.2 hab
  have h_ne_zero_861 : S.wei_121 (u 0 / u 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero (hu 0) (hu 1))
  have h_le_675 := S.sum_compl_eq_zero_1 (u 0 / u 1 * is_term_binary_apply D u ^ 8)
  rw [map_mul, map_pow] at h_le_675 ht hj
  have hlt := log_value_lt_of_bound ((Valuation.ne_zero_iff _).2 eva_108) hX h_ne_zero_861 (S.sum_compl_eq_zero_1 _) h_le_675 hA ht hj
  have ha0 : eval_to_adjoin D (S.δ d) u ≠ 0 := by
    intro e
    rw [e, map_zero] at hj
    simp at hj
  have hw : S.w d' (eval_to_adjoin D (S.δ d) u - eval_to_adjoin D (S.δ d') u) < S.w d' (eval_to_adjoin D (S.δ d) u) := by
    refine (lt_iff_lex_of_ne_zero ((Valuation.ne_zero_iff _).2 eva_108) ((Valuation.ne_zero_iff _).2 ha0)).2 (.inl ?_)
    rw [S.size, S.size]
    exact hlt
  have e : eval_to_adjoin D (S.δ d') u = eval_to_adjoin D (S.δ d) u - (eval_to_adjoin D (S.δ d) u - eval_to_adjoin D (S.δ d') u) := by ring
  rw [e]
  exact Valuation.map_sub_eq_of_lt_left _ hw

theorem balanced_directional_order {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B :
    Set F}
    {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T) (P : Set C.V) (val : (Σ x, (C.S x).Dir) → Γ)
    (h1 : ∀ x ∈ P, ∀ d, val ⟨x, d⟩ ≠ 0 → 0 ≤ eta_100 (val ⟨x, d⟩) →
      (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ eta_100 (val ⟨x, d'⟩) = eta_100 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ sum_109 (val ⟨x, d'⟩)) → ∀ d', sum_109 (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → e.1 ∈ P → val e ≠ 0 → val e' ≠ 0 ∧ sum_109 (val e') = -sum_109 (val e) ∧
      ∃ l : ℝ, 0 < l ∧ eta_100 (val e') = eta_100 (val e) - l * sum_109 (val e))
    (h3 : ∀ x ∈ P, ∀ d, (¬ ∃ e', C.Edge ⟨x, d⟩ e') → 0 ≤ sum_109 (val ⟨x, d⟩))
    (h4 : ∀ e e', C.Edge e e' → e.1 ∈ P → e'.1 ∉ P → val e' < 1)
    (hout : ∃ x, x ∉ P) (e : Σ x, (C.S x).Dir) (he : e.1 ∈ P) (eva_108 : val e ≠ 0) : eta_100 (val e) < 0 :=
        by
  by_contra hc
  rw [not_lt] at hc
  have := C.finite
  let A : Set C.V := {x | x ∈ P ∧ ∃ d, val ⟨x, d⟩ ≠ 0 ∧ 0 ≤ eta_100 (val ⟨x, d⟩)}
  let m : C.V → ℝ := fun x => if h : x ∈ A then eta_100 (val ⟨x, h.2.choose⟩) else 0
  have hm : ∀ x ∈ P, ∀ d, val ⟨x, d⟩ ≠ 0 → 0 ≤ eta_100 (val ⟨x, d⟩) → m x = eta_100 (val ⟨x, d⟩) :=
    fun x hx d n c => by
      have h : x ∈ A := ⟨hx, d, n, c⟩
      simp only [m, dif_pos h]
      exact ((h1 x hx d n c).1 _).2
  obtain ⟨x0, ⟨hx0, d0, n1, evr_100⟩, hx⟩ :=
    Set.exists_max_image A m (Set.toFinite _) ⟨e.1, he, e.2, eva_108, hc⟩
  rw [hm x0 hx0 d0 n1 evr_100] at hx
  set M := eta_100 (val ⟨x0, d0⟩)
  have top : ∀ x ∈ P, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ eta_100 (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ eta_100 (val ⟨x, d⟩) = M ∧ sum_109 (val ⟨x, d⟩) = 0 := by
    rintro x hxP ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x hxP d n (by rw [c]; exact evr_100)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    by_cases hE : ∃ e', C.Edge ⟨x, d'⟩ e'
    · obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := hE
      obtain ⟨n', -, l, hl, el⟩ := h2 _ _ lie_bracket_eq_zero_of_ne hxP (p d').1
      by_contra hn
      have : (sum_109 (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < eta_100 (val e') := by rw [el, (p d').2, c]; nlinarith
      by_cases hP' : e'.1 ∈ P
      · have map_polynomial_family_comp : 0 ≤ eta_100 (val ⟨e'.1, e'.2⟩) := evr_100.trans lt.le
        exact absurd (hm e'.1 hP' e'.2 n' map_polynomial_family_comp ▸ hx e'.1 ⟨hP', e'.2, n', map_polynomial_family_comp⟩) (not_le.2 lt)
      · have h_lt_321 : 1 < val e' := (lt_iff_lex_of_ne_zero one_ne_zero n').2 (.inl (by rw [multiplier_one]; linarith))
        exact absurd (h4 _ _ lie_bracket_eq_zero_of_ne hxP hP') (not_lt.2 h_lt_321.le)
    · exact h3 x hxP d' hE
  have all := vertex_induction C (fun x => x ∈ P ∧ ∃ d, val ⟨x, d⟩ ≠ 0 ∧ eta_100 (val ⟨x, d⟩) = M)
    (fun e e' lie_bracket_eq_zero_of_ne h => by
      obtain ⟨n, c, o⟩ := top _ h.1 h.2 e.2
      obtain ⟨n', o', l, -, el⟩ := h2 _ _ lie_bracket_eq_zero_of_ne h.1 n
      have exists_uniform_length_of_degree_growth : eta_100 (val e') = M := by
        rw [el, show sum_109 (val e) = 0 from o, show eta_100 (val e) = M from c]; simp
      have hP' : e'.1 ∈ P := by
        by_contra hP'
        have zero_dependent_over_transport : sum_109 (val e') = 0 := by rw [o', show sum_109 (val e) = 0 from o]; simp
        exact absurd (h4 _ _ lie_bracket_eq_zero_of_ne h.1 hP')
          (not_lt.2 (one_le_of_order_zero n' (by rw [exists_uniform_length_of_degree_growth]; exact evr_100) zero_dependent_over_transport))
      exact ⟨hP', e'.2, n', exists_uniform_length_of_degree_growth⟩) ⟨hx0, d0, n1, rfl⟩
  obtain ⟨y, hy⟩ := hout
  exact hy (all y).1

theorem two_ne_zero_of_algebra_1 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  intro h
  apply two_ne_zero (α := K)
  apply (algebraMap K F).injective
  rw [map_ofNat, h, map_zero]

theorem normalized_value_order_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (g : F) (a : Fin 4 → F) :
    sum_109 (S.wei_121 g / n746359 S.wei_121 a ^ 2) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => S.wei_121 (a i)
  unfold n746359
  rw [hi, ← map_pow, ← map_div₀]
  exact S.sum_compl_eq_zero_1 _

theorem jet_order_eq_zero_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (u : Fin 4 → F) : sum_109 (analytic_jet_coordinates D S.wei_121 S.δ0 u) = 0 := by
  unfold analytic_jet_coordinates
  rcases max_choice (distinguished_group_element D S.wei_121 S.δ0 u) (distinguished_group_element D S.wei_121 S.δ0 (exi_116 u)) with h | h <;> rw [h] <;>
    · unfold distinguished_group_element distinguished_value_2; exact normalized_value_order_eq_zero S _ _

theorem rooted_value_two_eq {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u)
    (y z : C.V) : (C.S y).wei_121 2 = (C.S z).wei_121 2 := by
  have h2 := two_ne_zero_of_algebra_1 (K := K) (F := F)
  have hc : ∀ x d, sum_109 ((C.S x).w d 2) = 0 := fun x d => by
    have := (C.S x).const d 2
    rwa [map_ofNat] at this
  refine vertex_induction C (fun x => (C.S x).wei_121 2 = (C.S z).wei_121 2) (fun e e' he h => ?_) rfl y
  have hm : (2 : F) ∈ valuation_set D ((C.S e.1).δ e.2) u := by
    unfold valuation_set
    exact mem_generated_set_of_mem_list (by norm_num) (List.mem_append_left _ (by unfold LevelSeven_1.exists_finite_bihomogeneous_relations; simp))
  have n : (C.S e.1).w e.2 2 ≠ 0 := by simpa using h2
  obtain ⟨-, l, -, hl⟩ := log_value_edge_change C he hm n
  rw [← h]
  refine eq_of_coordinates_eq (by simpa using h2) (by simpa using h2) ?_ (by rw [(C.S _).sum_compl_eq_zero_1, (C.S _).sum_compl_eq_zero_1])
  rw [← (C.S e'.1).size e'.2, hl, hc, (C.S e.1).size]
  simp

theorem distinguished_mem_range {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    ∃ g, distinguished_group_element D w δ b = w g := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w (ordered_tuple_of_valuation_lt w b i)
  unfold distinguished_group_element distinguished_value_2
  refine ⟨ordered_tuple_of_valuation_lt w b 0 * ordered_tuple_of_valuation_lt w b 1 * derivation_expansion_with_integral_remainder D δ (ordered_tuple_of_valuation_lt w b)
    (if w (ordered_tuple_of_valuation_lt w b 0) < w (ordered_tuple_of_valuation_lt w b 1) then 1 / 7 else 0) ^ 4 / ordered_tuple_of_valuation_lt w b j ^ 2, ?_⟩
  rw [map_div₀, map_pow]
  unfold n746359
  rw [hj]

theorem distinguished_nonzero_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w w' : Valuation F Γ} (δ : F → F) {b : Fin 4 → F}
    (hb : ∀ i, b i ≠ 0) (hc : ∀ i j, w (b i) < w (b j) ↔ w' (b i) < w' (b j))
    (h : distinguished_group_element D w δ b ≠ 0) : distinguished_group_element D w' δ b ≠ 0 := by
  have hs : ordered_tuple_of_valuation_lt w b = ordered_tuple_of_valuation_lt w' b := by unfold ordered_tuple_of_valuation_lt; simp only [hc 1 0, hc 3 2]
  obtain ⟨com_109, e0⟩ : ∃ k, ordered_tuple_of_valuation_lt w' b 0 = b k := ⟨_, rfl⟩
  obtain ⟨shifted_commutator_sandwich_eq_zero, e1⟩ : ∃ k, ordered_tuple_of_valuation_lt w' b 1 = b k := ⟨_, rfl⟩
  unfold distinguished_group_element distinguished_value_2 at h ⊢
  rw [hs, e0, e1] at h
  simp only [hc com_109 shifted_commutator_sandwich_eq_zero] at h
  rw [e0, e1]
  refine div_ne_zero (fun h0 => h ?_) (pow_ne_zero _ ?_)
  · rw [map_eq_zero] at h0
    rw [h0, map_zero, zero_div]
  · unfold n746359
    refine (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w' (ordered_tuple_of_valuation_lt w' b i)) (Finset.mem_univ 0))).ne'
    simpa [e0, zero_lt_iff] using hb com_109

theorem rooted_direction_comparison_1 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) {B : Set F}
    (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (b : Fin 4 → F) (dedekind_bound_of_eliminant : b ∈ [u, exi_116 u]) {M : Γ} (first_period_eq : M ≠ 0) (hMod : sum_109 M = 0)
    (h : distinguished_group_element D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) b = M) :
    distinguished_group_element D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b = M := by
  obtain ⟨len, -, hBe⟩ := rooted_direction_comparison hs C e e' he
  obtain ⟨h_loc_7076, h_le_2981⟩ := hBe b dedekind_bound_of_eliminant
  rw [h, hMod] at h_loc_7076 h_le_2981
  simp only [neg_zero, Int.cast_zero, mul_zero, sub_zero] at h_loc_7076 h_le_2981
  obtain ⟨hδ, -, l, -, hg⟩ := C.edge e e' he
  have prime_measure_eq_3 : (C.S e.1).δ e.2 = (C.S e'.1).δ e'.2 := hδ
  have hbu : ∀ i, ∃ k, b i = u k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at dedekind_bound_of_eliminant
    rcases dedekind_bound_of_eliminant with rfl | rfl
    · exact fun i => ⟨i, rfl⟩
    · intro i; fin_cases i
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have hne_101 : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hbu i
    rw [hk]
    exact hs.ne k
  have hmem : ∀ i j, b j / b i ∈ valuation_set D ((C.S e.1).δ e.2) u := fun i j => by
    obtain ⟨k, hk⟩ := hbu i
    obtain ⟨k', hk'⟩ := hbu j
    rw [hk, hk']
    exact quotient_mem_bounded_indices (by norm_num) (List.mem_append_left _ (coordinate_mem_relation_space D _ u k'))
      (List.mem_append_left _ (coordinate_mem_relation_space D _ u k)) (hs.ne k)
  have hcmp : ∀ i j, (C.S e.1).w e.2 (b i) < (C.S e.1).w e.2 (b j) ↔
      (C.S e'.1).w e'.2 (b i) < (C.S e'.1).w e'.2 (b j) := fun i j => by
    have := (hg _ (hmem i j)).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hne_101 i)),
      div_le_one₀ (zero_lt_iff.2 (by simpa using hne_101 i))] at this
    rw [← not_le, ← not_le, this]
  have hne' : distinguished_group_element D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b ≠ 0 := by
    rw [← prime_measure_eq_3]
    exact distinguished_nonzero_transfer D _ hne_101 hcmp (by rw [h]; exact first_period_eq)
  exact eq_of_coordinates_eq hne' first_period_eq h_le_2981 (h_loc_7076.trans hMod.symm)

theorem level_seven_valuation_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u)
    (hu : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F} (hB : valuation_domain_1 D u ⊆ B)
    (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u) {L Θ : Γ} (hN : ∀ x, valuation_pair_condition_1 u (C.S x) L Θ)
    (int_109 : ∀ x, value_group_condition_1 u (C.S x) Θ) (h_le_2627 : invariant_family_valued_field_condition) (h_loc_23447 : directional_group_element_eq_analytic_jet) (h_subset_72 : directional_valuation_identity) (x : C.V)
    (hx : ∀ y, analytic_jet_coordinates D (C.S y).wei_121 (C.S y).δ0 u ≤ analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u) (b : Fin 4 → F)
    (hb : b ∈ [u, exi_116 u]) (z : C.V) (d0 : (C.S z).Dir)
    (h0 : distinguished_group_element D ((C.S z).w d0) ((C.S z).δ d0) b = analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u)
    (hQ : eta_100 ((C.S z).wei_121 (b 0)) ≠ eta_100 ((C.S z).wei_121 (b 1))) :
    ∀ d, distinguished_group_element D ((C.S z).w d) ((C.S z).δ d) b = analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u := by
  set M := analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u with hM
  have hT := four_term_exceptional_set hs hu hB C hN int_109 h_le_2627 h_subset_72 x hx
  have h2 := two_ne_zero_of_algebra_1 (K := K) (F := F)
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have h_le_2507 : (C.S x).wei_121 2 ^ 4 * Θ ^ 2 ≤ M := hT.1
  have first_period_eq : M ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 4 (by simpa using h2))
    (pow_ne_zero 2 hΘ) (le_antisymm (h0 ▸ h_le_2507) zero_le')
  have hMod : sum_109 M = 0 := jet_order_eq_zero_1 _ u
  obtain ⟨-, Y, h_mem_1528, h_arg_10316, h_lt_234, h_arg_6363⟩ := h_le_2627 K F D u hs (C.S z) L Θ (hN z) (int_109 z)
  have h_le_1457 : Y < M := lt_of_lt_of_le h_lt_234
    (max_le (hx z) (by rw [rooted_value_two_eq C z x]; exact h_le_2507))
  have h_lt_135 : eta_100 Y < eta_100 M := by
    rcases (lt_iff_lex_of_ne_zero h_mem_1528 first_period_eq).1 h_le_1457 with h | ⟨-, h⟩
    · exact h
    · rw [hMod, h_arg_10316] at h
      exact absurd h (lt_irrefl _)
  have hy := h_arg_6363 d0 b hb
  rw [h0, max_eq_left h_le_1457.le] at hy
  have hy0 : Y < distinguished_group_element D (C.S z).wei_121 (C.S z).δ0 b := by
    rcases lt_or_ge Y (distinguished_group_element D (C.S z).wei_121 (C.S z).δ0 b) with h | hle
    · exact h
    rw [max_eq_right hle] at hy
    linarith
  rw [max_eq_left hy0.le] at hy
  have representation_eq_blocks : sum_109 (distinguished_group_element D (C.S z).wei_121 (C.S z).δ0 b) = 0 := by
    obtain ⟨g, hg⟩ := distinguished_mem_range D (C.S z).wei_121 (C.S z).δ0 b
    rw [hg]
    exact (C.S z).sum_compl_eq_zero_1 g
  have heq : distinguished_group_element D (C.S z).wei_121 (C.S z).δ0 b = M :=
    eq_of_coordinates_eq (zero_le'.trans_lt hy0).ne' first_period_eq hy.symm (by rw [representation_eq_blocks, hMod])
  have hyz : analytic_jet_coordinates D (C.S z).wei_121 (C.S z).δ0 u = M := by
    refine le_antisymm (hx z) ?_
    rw [← heq]
    have hb' := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with h | h <;> rw [h] <;> unfold analytic_jet_coordinates
    exacts [le_max_left _ _, le_max_right _ _]
  have hxz : ∀ y', analytic_jet_coordinates D (C.S y').wei_121 (C.S y').δ0 u ≤ analytic_jet_coordinates D (C.S z).wei_121 (C.S z).δ0 u :=
    fun y' => (hx y').trans hyz.ge
  have h_loc_6865 := four_term_exceptional_set hs hu hB C hN int_109 h_le_2627 h_subset_72 z hxz
  have hnm := (not_translated_frame_and_ordered_tuple_eq hs (C.S z) (hN z) b hb hQ).1
  intro d
  rw [← hyz]
  exact h_loc_23447 K F D u hs (C.S z) L Θ (hN z) (int_109 z) h_loc_6865 hnm b hb (heq.trans hyz.symm) d

theorem level_seven_family_control {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) (hu : four_integer_conditions K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : valuation_domain_1 D u ⊆ B) (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u) {L Θ : Γ}
    (hN : ∀ x, valuation_pair_condition_1 u (C.S x) L Θ) (int_109 : ∀ x, value_group_condition_1 u (C.S x) Θ) (h_le_2627 : invariant_family_valued_field_condition) (h_loc_23447 : directional_group_element_eq_analytic_jet) (h_subset_72 :
        directional_valuation_identity)
    (x : C.V) (hx : ∀ y, analytic_jet_coordinates D (C.S y).wei_121 (C.S y).δ0 u ≤ analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u) (b : Fin 4 →
        F)
    (hb : b ∈ [u, exi_116 u]) (y : C.V) (d' : (C.S y).Dir)
    (hya : distinguished_group_element D ((C.S y).w d') ((C.S y).δ d') b = analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u)
    (hQ : eta_100 ((C.S y).wei_121 (b 0)) ≠ eta_100 ((C.S y).wei_121 (b 1))) :
    analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u ≠ 0 ∧ sum_109 (analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u) = 0 ∧
    ∀ z, Relation.ReflTransGen (fun z z' : C.V => eta_100 ((C.S z).wei_121 (b 0)) ≠ eta_100 ((C.S z).wei_121 (b 1)) ∧
      eta_100 ((C.S z').wei_121 (b 0)) ≠ eta_100 ((C.S z').wei_121 (b 1)) ∧ ∃ d d'', C.Edge ⟨z, d⟩ ⟨z', d''⟩) y z →
    ∀ d, distinguished_group_element D ((C.S z).w d) ((C.S z).δ d) b = analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u := by
  have hT := four_term_exceptional_set hs hu hB C hN int_109 h_le_2627 h_subset_72 x hx
  have h2 := two_ne_zero_of_algebra_1 (K := K) (F := F)
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have first_period_eq : analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u ≠ 0 := fun h0 =>
    mul_ne_zero (pow_ne_zero 4 (by simpa using h2)) (pow_ne_zero 2 hΘ)
      (le_antisymm (h0 ▸ hT.1) zero_le')
  have hMod := jet_order_eq_zero_1 (C.S x) u
  refine ⟨first_period_eq, hMod, fun z hz => ?_⟩
  induction hz with
  | refl => exact level_seven_valuation_estimate hs hu hB C hN int_109 h_le_2627 h_loc_23447 h_subset_72 x hx b hb y d' hya hQ
  | tail _ hr ih =>
    obtain ⟨-, hQ', d, d'', he⟩ := hr
    exact level_seven_valuation_estimate hs hu hB C hN int_109 h_le_2627 h_loc_23447 h_subset_72 x hx b hb _ d''
      (rooted_direction_comparison_1 hs C _ _ he b hb first_period_eq hMod (ih d)) hQ'

end MatrixValuationBounds


theorem level_seven_family_inequality {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) (hu : four_integer_conditions K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : valuation_domain_1 D u ⊆ B) (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u) {L Θ : Γ}
    (hN : ∀ x, valuation_pair_condition_1 u (C.S x) L Θ) (int_109 : ∀ x, value_group_condition_1 u (C.S x) Θ) (h_le_2627 : invariant_family_valued_field_condition) (h_loc_23447 : directional_group_element_eq_analytic_jet) (h_subset_72 :
        directional_valuation_identity) (x : C.V) (hM : TranslatedFrame u (C.S x))
    (hx : ∀ y, analytic_jet_coordinates D (C.S y).wei_121 (C.S y).δ0 u ≤ analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u) (b : Fin 4 → F) (hb : b
        ∈ [u, exi_116 u]) (y : C.V) (d' : (C.S y).Dir)
    (product_index_transfer : directional_condition (C.S y) (C.q y d') (valuation_set D ((C.S y).δ d') u) d')
    (hya : distinguished_group_element D ((C.S y).w d') ((C.S y).δ d') b = analytic_jet_coordinates D (C.S x).wei_121 (C.S x).δ0 u)
    (finite_criterion_of_specialization : sum_109 ((C.S y).w d' (ordered_tuple_of_valuation_lt ((C.S y).w d') b 0 / ordered_tuple_of_valuation_lt ((C.S y).w d') b 1)) ≠ 0) :
    (C.S y).w d' (ordered_tuple_of_valuation_lt ((C.S y).w d') b 0 / ordered_tuple_of_valuation_lt ((C.S y).w d') b 1 * eval_to_adjoin D ((C.S y).δ d') (ordered_tuple_of_valuation_lt ((C.S
        y).w d') b) ^ 8) < 1 := by
  have analytic_polynomial_condition_of_special_linear : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact hs.ne
    · rw [List.mem_singleton.1 h]
      intro i; fin_cases i <;> simp [exi_116, hs.ne]
  have qua_113 : ∀ (w : Valuation F Γ) i, ordered_tuple_of_valuation_lt w b i ≠ 0 := fun w i => by
    obtain ⟨j, hj⟩ := (MatrixValuationBounds.ordered_tuple_same_range w b i).1
    rw [hj]; exact analytic_polynomial_condition_of_special_linear j
  have constraint_indicator_product : ∀ z (d : (C.S z).Dir), eta_100 ((C.S z).w d (ordered_tuple_of_valuation_lt ((C.S z).w d) b 0 / ordered_tuple_of_valuation_lt ((C.S z).w d) b 1))
      =
      -|eta_100 ((C.S z).wei_121 (b 0)) - eta_100 ((C.S z).wei_121 (b 1))| := fun z d => by
    rw [(MatrixValuationBounds.ordered_weight_gap _ b (analytic_polynomial_condition_of_special_linear 0) (analytic_polynomial_condition_of_special_linear 1)).2, (C.S z).size, (C.S z).size]
  have h_lt_299 : ∀ z (d : (C.S z).Dir), sum_109 ((C.S z).w d (ordered_tuple_of_valuation_lt ((C.S z).w d) b 0 / ordered_tuple_of_valuation_lt ((C.S z).w d) b
      1)) ≠ 0 →
      (C.S z).w d (ordered_tuple_of_valuation_lt ((C.S z).w d) b 0 / ordered_tuple_of_valuation_lt ((C.S z).w d) b 1) < 1 := fun z d h =>
    lt_of_le_of_ne (MatrixValuationBounds.ordered_weight_gap _ b (analytic_polynomial_condition_of_special_linear 0) (analytic_polynomial_condition_of_special_linear 1)).1 fun e => h (by rw [e,
        order_one_of_is_big_o])
  by_cases h_ne_zero_775 : eta_100 ((C.S y).wei_121 (b 0)) = eta_100 ((C.S y).wei_121 (b 1))
  · refine (MatrixValuationBounds.directional_pair_estimate_3 hs (C.S y) (hN y) d' b hb (h_lt_299 y d' finite_criterion_of_specialization) ?_).2
    rw [constraint_indicator_product, h_ne_zero_775, sub_self, abs_zero, neg_zero]
  obtain ⟨h_mem_1528, h_arg_10316, h_loc_16687⟩ := MatrixValuationBounds.level_seven_family_control hs hu hB C hN int_109 h_le_2627 h_loc_23447 h_subset_72 x
      hx b hb y d' hya h_ne_zero_775
  set R : C.V → C.V → Prop := fun z z' => eta_100 ((C.S z).wei_121 (b 0)) ≠ eta_100 ((C.S z).wei_121 (b 1)) ∧
    eta_100 ((C.S z').wei_121 (b 0)) ≠ eta_100 ((C.S z').wei_121 (b 1)) ∧ ∃ d d'', C.Edge ⟨z, d⟩ ⟨z', d''⟩ with hR
  set P : Set C.V := {z | Relation.ReflTransGen R y z} with hP
  have hPQ : ∀ z ∈ P, eta_100 ((C.S z).wei_121 (b 0)) ≠ eta_100 ((C.S z).wei_121 (b 1)) := fun z hz => by
    induction hz with
    | refl => exact h_ne_zero_775
    | tail _ h _ => exact h.2.1
  have hxP : x ∉ P := fun h => (MatrixValuationBounds.not_translated_frame_and_ordered_tuple_eq hs (C.S x) (hN x) b hb (hPQ x
      h)).1 hM
  let is_term_of_hypersurface : (Σ z, (C.S z).Dir) → Γ := fun e => (C.S e.1).w e.2
    (ordered_tuple_of_valuation_lt ((C.S e.1).w e.2) b 0 / ordered_tuple_of_valuation_lt ((C.S e.1).w e.2) b 1 * is_term_binary_apply D (ordered_tuple_of_valuation_lt ((C.S e.1).w e.2) b) ^ 8)
  let h_loc_22322 : (Σ z, (C.S z).Dir) → Γ := fun e => (C.S e.1).w e.2
    (ordered_tuple_of_valuation_lt ((C.S e.1).w e.2) b 0 / ordered_tuple_of_valuation_lt ((C.S e.1).w e.2) b 1 *
      eval_to_adjoin D ((C.S e.1).δ e.2) (ordered_tuple_of_valuation_lt ((C.S e.1).w e.2) b) ^ 8)
  have h_loc_20011 : ∀ e e', C.Edge e e' → e.1 ∈ P → is_term_of_hypersurface e ≠ 0 → is_term_of_hypersurface e' ≠ 0 ∧ sum_109 (is_term_of_hypersurface e') = -sum_109 (is_term_of_hypersurface e)
      ∧
      ∃ l : ℝ, 0 < l ∧ eta_100 (is_term_of_hypersurface e') = eta_100 (is_term_of_hypersurface e) - l * sum_109 (is_term_of_hypersurface e) := fun e e' he _ eva_108 => by
    obtain ⟨h_loc_1661, -, l, hl, hg⟩ := MatrixValuationBounds.rooted_family_direction_comparison hs C e e' he b hb
    have := hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [is_term_of_hypersurface] at eva_108 ⊢
    rw [h_loc_1661]
    exact ⟨by simpa using eva_108, this.1, l, hl, this.2⟩
  have h_le_5821 : ∀ e e', C.Edge e e' → e.1 ∈ P → h_loc_22322 e ≠ 0 → h_loc_22322 e' ≠ 0 ∧ sum_109 (h_loc_22322 e') = -sum_109 (h_loc_22322 e)
      ∧
      ∃ l : ℝ, 0 < l ∧ eta_100 (h_loc_22322 e') = eta_100 (h_loc_22322 e) - l * sum_109 (h_loc_22322 e) := fun e e' he _ eva_108 => by
    obtain ⟨h_loc_1661, hδ, l, hl, hg⟩ := MatrixValuationBounds.rooted_family_direction_comparison hs C e e' he b hb
    have := hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [h_loc_22322] at eva_108 ⊢
    rw [h_loc_1661, hδ]
    exact ⟨by simpa using eva_108, this.1, l, hl, this.2⟩
  have h3 : ∀ z ∈ P, ∀ d, (¬ ∃ e', C.Edge ⟨z, d⟩ e') → 0 ≤ sum_109 (is_term_of_hypersurface ⟨z, d⟩) ∧ 0 ≤ sum_109 (h_loc_22322 ⟨z, d⟩)
      :=
      fun z hz d hno => by
    rcases C.kinds z d with h | h | h
    · exact absurd h hno
    · exact MatrixValuationBounds.directional_level_seven_bound hs hB (C.S z) (C.q z d) d h b hb
    · exact MatrixValuationBounds.valuation_pair_comparison hs hu (C.S z) (hN z) h_subset_72 d (C.q z d) h b hb
        (by rw [h_loc_16687 z hz d]; exact h_mem_1528) (by rw [h_loc_16687 z hz d]; exact h_arg_10316)
  have h4 : ∀ e e', C.Edge e e' → e.1 ∈ P → e'.1 ∉ P → is_term_of_hypersurface e' < 1 ∧ h_loc_22322 e' < 1 := fun e e' he hP1
      hP2 => by
    have hQ' : eta_100 ((C.S e'.1).wei_121 (b 0)) = eta_100 ((C.S e'.1).wei_121 (b 1)) := by
      by_contra eva_108
      exact hP2 (Relation.ReflTransGen.tail hP1 ⟨hPQ _ hP1, eva_108, e.2, e'.2, he⟩)
    obtain ⟨h_loc_1661, -, l, hl, hg⟩ := MatrixValuationBounds.rooted_family_direction_comparison hs C e e' he b hb
    obtain ⟨ho, hlg⟩ := hg _ (List.mem_cons_self ..)
    have h0 : eta_100 ((C.S e'.1).w e'.2 (ordered_tuple_of_valuation_lt ((C.S e'.1).w e'.2) b 0 / ordered_tuple_of_valuation_lt ((C.S e'.1).w e'.2) b 1)) = 0
        := by
      rw [constraint_indicator_product, hQ', sub_self, abs_zero, neg_zero]
    have hneg : eta_100 ((C.S e.1).w e.2 (ordered_tuple_of_valuation_lt ((C.S e.1).w e.2) b 0 / ordered_tuple_of_valuation_lt ((C.S e.1).w e.2) b 1)) < 0 :=
        by
      rw [constraint_indicator_product]; exact neg_neg_iff_pos.2 (abs_pos.2 (sub_ne_zero.2 (hPQ _ hP1)))
    have h_loc_7076 : sum_109 ((C.S e'.1).w e'.2 (ordered_tuple_of_valuation_lt ((C.S e'.1).w e'.2) b 0 / ordered_tuple_of_valuation_lt ((C.S e'.1).w e'.2) b 1)) ≠
        0 := by
      rw [h_loc_1661, ho]
      intro h
      rw [neg_eq_zero] at h
      have h_loc_23187 := h0
      rw [h_loc_1661, hlg, h] at h_loc_23187
      simp only [Int.cast_zero, mul_zero, sub_zero] at h_loc_23187
      linarith
    exact MatrixValuationBounds.directional_pair_estimate_3 hs (C.S e'.1) (hN e'.1) e'.2 b hb (h_lt_299 _ _ h_loc_7076) h0
  have hT : ∀ e : Σ z, (C.S z).Dir, e.1 ∈ P → is_term_of_hypersurface e ≠ 0 → eta_100 (is_term_of_hypersurface e) < 0 := by
    refine MatrixValuationBounds.balanced_directional_order C P is_term_of_hypersurface (fun z hz d eva_108 _ => ?_) h_loc_20011 (fun z hz d hno
        => (h3 z hz d hno).1)
      (fun e e' he h1 h2 => (h4 e e' he h1 h2).1) ⟨x, hxP⟩
    have hc := (MatrixValuationBounds.not_translated_frame_and_ordered_tuple_eq hs (C.S z) (hN z) b hb (hPQ z hz)).2
    have wed_100 : ∀ d', is_term_of_hypersurface ⟨z, d'⟩ = (C.S z).w d' (ordered_tuple_of_valuation_lt (C.S z).wei_121 b 0 / ordered_tuple_of_valuation_lt (C.S z).wei_121 b 1 *
        is_term_binary_apply D (ordered_tuple_of_valuation_lt (C.S z).wei_121 b) ^ 8) := fun d' => by simp only [is_term_of_hypersurface]; rw [hc d']
    simp only [wed_100] at eva_108 ⊢
    exact ⟨fun d' => ⟨by simpa using eva_108, by rw [(C.S z).size, (C.S z).size]⟩,
      fun h => MatrixValuationBounds.directional_order_eq_zero (C.S z) _ h⟩
  have blo_104 : ∀ e : Σ z, (C.S z).Dir, e.1 ∈ P → h_loc_22322 e ≠ 0 → eta_100 (h_loc_22322 e) < 0 := by
    refine MatrixValuationBounds.balanced_directional_order C P h_loc_22322 (fun z hz d eva_108 hlg => ?_) h_le_5821 (fun z hz d
        hno => (h3 z hz d hno).2)
      (fun e e' he h1 h2 => (h4 e e' he h1 h2).2) ⟨x, hxP⟩
    have hc := (MatrixValuationBounds.not_translated_frame_and_ordered_tuple_eq hs (C.S z) (hN z) b hb (hPQ z hz)).2
    set b' := ordered_tuple_of_valuation_lt (C.S z).wei_121 b with hb'
    have wed_100 : ∀ d', h_loc_22322 ⟨z, d'⟩ = (C.S z).w d' (b' 0 / b' 1 * eval_to_adjoin D ((C.S z).δ d') b' ^ 8) := fun d'
        => by
      simp only [h_loc_22322]; rw [hc d']
    have hA : (C.S z).wei_121 (b' 0 / b' 1) < 1 := by
      refine MatrixValuationBounds.lt_one_of_log_value_neg_2 ?_
      rw [(MatrixValuationBounds.ordered_weight_gap _ b (analytic_polynomial_condition_of_special_linear 0) (analytic_polynomial_condition_of_special_linear 1)).2]
      exact neg_neg_iff_pos.2 (abs_pos.2 (sub_ne_zero.2 (hPQ _ hz)))
    have ht : (C.S z).wei_121 (b' 0 / b' 1 * is_term_binary_apply D b' ^ 8) < 1 := by
      by_cases h0 : b' 0 / b' 1 * is_term_binary_apply D b' ^ 8 = 0
      · rw [h0, map_zero]; exact zero_lt_one
      have h_loc_17048 : is_term_of_hypersurface ⟨z, d⟩ = (C.S z).w d (b' 0 / b' 1 * is_term_binary_apply D b' ^ 8) := by simp only [is_term_of_hypersurface]; rw
          [hc d]
      have := hT ⟨z, d⟩ hz (by rw [h_loc_17048]; simpa using h0)
      rw [h_loc_17048, (C.S z).size] at this
      exact MatrixValuationBounds.lt_one_of_log_value_neg_2 this
    rw [wed_100] at eva_108 hlg
    have hj : 1 ≤ (C.S z).wei_121 (b' 0 / b' 1 * eval_to_adjoin D ((C.S z).δ d) b' ^ 8) :=
      MatrixValuationBounds.one_le_of_order_zero (by simpa using eva_108) (by rw [← (C.S z).size d]; exact
          hlg) ((C.S z).sum_compl_eq_zero_1 _)
    have hu' : ∀ i, b' i ≠ 0 := qua_113 _
    have key := MatrixValuationBounds.weighted_ratio_bound (C.S z) b' hu' hA ht d hj
    simp only [wed_100, key]
    exact ⟨fun d' => ⟨by simpa using eva_108, by rw [(C.S z).size, (C.S z).size]⟩,
      fun h => MatrixValuationBounds.directional_order_eq_zero (C.S z) _ h⟩
  have h_loc_22316 : y ∈ P := Relation.ReflTransGen.refl
  show h_loc_22322 ⟨y, d'⟩ < 1
  by_cases h0 : h_loc_22322 ⟨y, d'⟩ = 0
  · rw [h0]; exact zero_lt_one
  · exact MatrixValuationBounds.lt_one_of_log_value_neg_2 (blo_104 ⟨y, d'⟩ h_loc_22316 h0)

theorem real_part_quotient {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a / b) = eta_100 a - eta_100 b := by
  have := val_131 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at this
  linarith

theorem order_div_of_ne_zero_1 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a / b) = sum_109 a - sum_109 b := by
  have := mul_103 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at this
  omega

theorem quartic_product_estimate {a0 a1 a3 T J t Θ Y Z : Γ} (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h3 : a3 ≠ 0)
    (hT : T ≠ 0) (blo_104 : J ≠ 0) (ht : t ≠ 0) (hΘ : Θ ≠ 0) (h_lt_859 : sum_109 t = 0) (h_arg_8822 : sum_109 Θ = 0)
    (hY : Y = a0 * a1 * (T * J / t ^ 2) ^ 4 / a3 ^ 2)
    (int_109 : Z = a0 * a1 * (T ^ 2 / t ^ 3) ^ 4 / a3 ^ 2)
    (hq : a1 / a3 = Θ) (hj : a0 / a1 * J ^ 8 < 1) (h_le_6929 : Z ≤ (t ^ 3) ^ 4 * Θ ^ 2)
    (h_loc_3150 : t ^ 4 * Θ ^ 2 ≤ Y) (h_arg_1763 : sum_109 Y = 0) : False := by
  have nz : ∀ {x : Γ}, x ≠ 0 → ∀ n : ℕ, x ^ n ≠ 0 := fun h n => pow_ne_zero n h
  have h_loc_2689 : eta_100 Y = eta_100 a0 + eta_100 a1 + 4 * (eta_100 T + eta_100 J - 2 * eta_100 t) - 2 * eta_100 a3 := by
    rw [hY]
    simp (disch := simp [h0, h1, h3, hT, blo_104, ht]) only [real_part_quotient, val_131, matrix_bounds_of_pow]
    push_cast; ring
  have h_loc_23669 : sum_109 Y = sum_109 a0 + sum_109 a1 + 4 * (sum_109 T + sum_109 J - 2 * sum_109 t) - 2 * sum_109 a3 := by
    rw [hY]
    simp (disch := simp [h0, h1, h3, hT, blo_104, ht]) only [order_div_of_ne_zero_1, mul_103, sum_compl_coordinates_pow]
    push_cast; ring
  have h_loc_17006 : eta_100 Z = eta_100 a0 + eta_100 a1 + 4 * (2 * eta_100 T - 3 * eta_100 t) - 2 * eta_100 a3 := by
    rw [int_109]
    simp (disch := simp [h0, h1, h3, hT, blo_104, ht]) only [real_part_quotient, val_131, matrix_bounds_of_pow]
    push_cast; ring
  have h_loc_14404 : sum_109 Z = sum_109 a0 + sum_109 a1 + 4 * (2 * sum_109 T - 3 * sum_109 t) - 2 * sum_109 a3 := by
    rw [int_109]
    simp (disch := simp [h0, h1, h3, hT, blo_104, ht]) only [order_div_of_ne_zero_1, mul_103, sum_compl_coordinates_pow]
    push_cast; ring
  have hlq : eta_100 Θ = eta_100 a1 - eta_100 a3 := by rw [← hq, real_part_quotient h1 h3]
  have h_le_234 : sum_109 Θ = sum_109 a1 - sum_109 a3 := by rw [← hq, order_div_of_ne_zero_1 h1 h3]
  have h_ne_zero_861 : a0 / a1 * J ^ 8 ≠ 0 := mul_ne_zero (div_ne_zero h0 h1) (nz blo_104 _)
  have h_loc_10252 : eta_100 (a0 / a1 * J ^ 8) = eta_100 a0 - eta_100 a1 + 8 * eta_100 J := by
    simp (disch := simp [h0, h1, h3, hT, blo_104, ht]) only [real_part_quotient, val_131, matrix_bounds_of_pow]
    push_cast; ring
  have h_loc_3083 : sum_109 (a0 / a1 * J ^ 8) = sum_109 a0 - sum_109 a1 + 8 * sum_109 J := by
    simp (disch := simp [h0, h1, h3, hT, blo_104, ht]) only [order_div_of_ne_zero_1, mul_103, sum_compl_coordinates_pow]
    push_cast; ring
  have analytic_geometry : (t ^ 3) ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (nz (nz ht _) _) (nz hΘ _)
  have hB0 : t ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (nz ht _) (nz hΘ _)
  have h_mem_1528 : Y ≠ 0 := by
    rw [hY]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h1)
      (nz (div_ne_zero (mul_ne_zero hT blo_104) (nz ht _)) _)) (nz h3 _)
  have h_diff : Z ≠ 0 := by
    rw [int_109]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h1)
      (nz (div_ne_zero (nz hT _) (nz ht _)) _)) (nz h3 _)
  have h_loc_11375 : eta_100 ((t ^ 3) ^ 4 * Θ ^ 2) = 12 * eta_100 t + 2 * eta_100 Θ := by
    simp (disch := simp [ht, hΘ]) only [val_131, matrix_bounds_of_pow]
    push_cast; ring
  have h_loc_4813 : sum_109 ((t ^ 3) ^ 4 * Θ ^ 2) = 12 * sum_109 t + 2 * sum_109 Θ := by
    simp (disch := simp [ht, hΘ]) only [mul_103, sum_compl_coordinates_pow]
    push_cast; ring
  have hle_127 : eta_100 (t ^ 4 * Θ ^ 2) = 4 * eta_100 t + 2 * eta_100 Θ := by
    simp (disch := simp [ht, hΘ]) only [val_131, matrix_bounds_of_pow]
    push_cast; ring
  have e1 := (weight_le_of_valuation_le h_diff analytic_geometry).1 h_le_6929
  have e2 := (weight_le_of_valuation_le hB0 h_mem_1528).1 h_loc_3150
  have spe_100 := (lt_iff_lex_of_ne_zero h_ne_zero_861 one_ne_zero).1 hj
  rw [multiplier_one, order_one_of_is_big_o] at spe_100
  rcases e1 with e1 | ⟨e1, f1⟩ <;> rcases e2 with e2 | ⟨e2, -⟩ <;> rcases spe_100 with spe_100 | ⟨spe_100, map_ring_bifiltration_exp_mul_exp⟩ <;>
    linarith

theorem swap_blocks_ordered_tuple {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w (exi_116 u) = exi_116 (ordered_tuple_of_valuation_lt w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [ordered_tuple_of_valuation_lt, exi_116, h1, h2, Equiv.swap_apply_def]

theorem ordered_tuple_same_range_1 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    (∃ j, ordered_tuple_of_valuation_lt w b i = b j) ∧ ∃ j, ordered_tuple_of_valuation_lt w b j = b i := by
  simp only [ordered_tuple_of_valuation_lt, Function.comp_apply]
  set σ1 : Perm (Fin 4) := if w (b 1) < w (b 0) then swap 0 1 else 1
  set σ2 : Perm (Fin 4) := if w (b 3) < w (b 2) then swap 2 3 else 1
  exact ⟨⟨_, rfl⟩, σ2.symm (σ1.symm i), by simp⟩

theorem ordered_tuple_bounds_and_sum {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (ordered_tuple_of_valuation_lt w b 0) ≤ w (ordered_tuple_of_valuation_lt w b 1) ∧ w (ordered_tuple_of_valuation_lt w b 2) ≤ w (ordered_tuple_of_valuation_lt w b 3) ∧
      ordered_tuple_of_valuation_lt w b 0 + ordered_tuple_of_valuation_lt w b 1 = b 0 + b 1 := by
  simp only [ordered_tuple_of_valuation_lt, Function.comp_apply]
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [h1, h2, Equiv.swap_apply_def, le_of_lt, not_lt.1, add_comm]

theorem directional_pair_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven_1.Com_101 D u) (hu : four_integer_conditions K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {L Θ : Γ} (S : DirectionalValuationData 2 K F D) (hN : valuation_pair_condition_1 u S L Θ) (h_subset_72 : directional_valuation_identity)
    (b : Fin 4 → F) (hb : b ∈ [u, exi_116 u]) (d : S.Dir) (q : F → F) (product_index_transfer : directional_condition S q (valuation_set D (S.δ
        d) u) d)
    (h_loc_11651 : direction_threshold_condition u S Θ d)
    (h_loc_3150 : S.w d 2 ^ 4 * Θ ^ 2 ≤ distinguished_group_element D (S.w d) (S.δ d) b) (representation_eq_blocks : sum_109 (distinguished_group_element D (S.w d) (S.δ d) b) = 0)
    (finite_criterion_of_specialization : sum_109 (S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 / ordered_tuple_of_valuation_lt (S.w d) b 1)) ≠ 0)
    (hj : S.w d (ordered_tuple_of_valuation_lt (S.w d) b 0 / ordered_tuple_of_valuation_lt (S.w d) b 1 * eval_to_adjoin D (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) b) ^ 8) < 1) : False
        := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN' := hN
  obtain ⟨-, -, h_le_3767, h_arg_7616, -, -, h_ne_79⟩ := hN'
  obtain ⟨-, h_lt_1067, hH, h_le_7456⟩ := h_ne_79 d
  have hE := (h_subset_72 K F D u hs S L Θ hN hu d q product_index_transfer)
  have h_loc_20698 : S.wei_121 8 = S.w d 8 := by
    have h_ne_zero_678 : (8 : F) ≠ 0 := by norm_num
    refine eq_of_coordinates_eq (by simp [h_ne_zero_678]) (by simp [h_ne_zero_678]) (S.size d 8).symm ?_
    have := S.const d 8
    rw [map_ofNat] at this
    rw [S.sum_compl_eq_zero_1, this]
  have h_loc_19494 : sum_109 (S.w d 2) = 0 := by
    have := S.const d 2
    rwa [map_ofNat] at this
  set w := S.w d with hw
  set δ := S.δ d with hδ
  set c := ordered_tuple_of_valuation_lt w b with hc
  have hmem : c ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)] := by
    rcases List.mem_pair.1 hb with h | h
    · rw [hc, h]; exact List.mem_cons_self
    · rw [hc, h, swap_blocks_ordered_tuple]; simp
  have h_loc_4524 : GradedOperatorExpansion D w δ c Θ := by
    rcases List.mem_pair.1 hmem with h | h <;> rw [h] <;> assumption
  have h_exists_195 : ∀ i, ∃ k, c i = u k := fun i => by
    obtain ⟨j, hj⟩ := (ordered_tuple_same_range_1 w b i).1
    rw [show c i = b j from hj]
    rcases List.mem_pair.1 hb with h | h <;> rw [h]
    · exact ⟨j, rfl⟩
    · fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have h_exists_201 : ∀ k, ∃ i, c i = u k := fun k => by
    rcases List.mem_pair.1 hb with h | h
    · obtain ⟨i, hi⟩ := (ordered_tuple_same_range_1 w b k).2
      exact ⟨i, (show c i = _ from hi).trans (by rw [h])⟩
    · obtain ⟨i, hi⟩ := (ordered_tuple_same_range_1 w b (![2, 3, 0, 1] k)).2
      exact ⟨i, (show c i = _ from hi).trans (by rw [h]; fin_cases k <;> rfl)⟩
  have eva_108 : ∀ i, w (c i) ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := h_exists_195 i
    rw [hk, Valuation.ne_zero_iff]
    exact hs.ne k
  obtain ⟨hei_103, h23, hsum⟩ := ordered_tuple_bounds_and_sum w b
  have hlt : w (c 0) < w (c 1) := by
    refine lt_of_le_of_ne hei_103 fun h => finite_criterion_of_specialization ?_
    rw [map_div₀, h, div_self (eva_108 1), order_one_of_is_big_o]
  have log_height_add_le_of_finrank_le : w (c 0 + c 1) = w (c 1) := Valuation.map_add_eq_of_lt_right _ hlt
  have hsum' : w (c 0 + c 1) = w (u 0 + u 1) := by
    rw [hc, hsum]
    rcases List.mem_pair.1 hb with h | h <;> rw [h]
    · have e := hs.eq
      rw [Fin.sum_univ_four] at e
      have e' : exi_116 u 0 + exi_116 u 1 = -(u 0 + u 1) := by
        simp only [exi_116, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination e
      rw [e', Valuation.map_neg]
  have h13 : w (c 1) ≤ w (c 3) := by
    by_contra h
    rw [not_le] at h
    have hmax : n746359 w u ≤ w (c 1) := Finset.sup_le fun k _ => by
      obtain ⟨i, hi⟩ := h_exists_201 k
      rw [← hi]
      fin_cases i
      exacts [hei_103, le_rfl, h23.trans h.le, h.le]
    rw [← hsum', log_height_add_le_of_finrank_le] at h_lt_1067
    exact absurd (h_lt_1067.trans_le hmax) (lt_irrefl _)
  have h3 : w (c 3) = n746359 w c :=
    le_antisymm (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3))
      (Finset.sup_le fun i _ => by fin_cases i; exacts [hei_103.trans h13, h13, h23, le_rfl])
  have hq : w (c 1 / c 3) = Θ := by
    have := (h_loc_4524 h3).2.2.2.2
    rwa [if_neg (by rw [log_height_add_le_of_finrank_le]; exact lt_irrefl _)] at this
  have h2 : w 2 ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact two_ne_zero
  have h_mem_1528 : distinguished_value_2 D w δ c ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h_le_3767))) h_loc_3150).ne'
  obtain ⟨-, -, -, h_loc_9582⟩ := hE c hmem
  obtain ⟨h_arg_2806, h_loc_2679⟩ := h_loc_9582 finite_criterion_of_specialization h_mem_1528 representation_eq_blocks
  have h_diff_52 := h_loc_11651 c hmem h_arg_2806
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_loc_7433 : w 8 = w 2 ^ 3 := by rw [← map_pow]; norm_num
  have hT : w (is_term_binary_apply D c) ≠ 0 := fun h => h_mem_1528 (by rw [h_loc_2679]; simp [h])
  have blo_104 : w (eval_to_adjoin D δ c) ≠ 0 := fun h => h_mem_1528 (by rw [h_loc_2679]; simp [h])
  refine quartic_product_estimate (Y := distinguished_value_2 D w δ c) (Z := w (c 0 * c 1 * (is_term_binary_apply D c ^ 2 / 8) ^ 4 / c 3 ^ 2))
      (eva_108 0) (eva_108 1) (eva_108 3) hT blo_104 h2 h_le_3767
    h_loc_19494 h_arg_7616 ?_ ?_
    (by rw [← map_div₀]; exact hq) ?_ ?_ h_loc_3150 representation_eq_blocks
  · rw [h_loc_2679]; simp only [map_mul, map_div₀, map_pow, h4]
  · simp only [map_mul, map_div₀, map_pow, h_loc_7433]
  · simpa only [map_mul, map_div₀, map_pow] using hj
  · rwa [h_loc_20698, h_loc_7433] at h_diff_52


end ValuationDeterminants

theorem field_valuation_criterion_1 : field_valuation_condition_20 := by
  intro h_le_2627 h_loc_23447 h_loc_6219 h_subset_72 K F _ _ _ _ _ D u hs hu B hB C L Θ szp_100
  have hN : ∀ x, valuation_pair_condition_1 u (C.S x) L Θ := fun x => (szp_100 x).1
  have int_109 : ∀ x, value_group_condition_1 u (C.S x) Θ := fun x => (szp_100 x).2.1
  obtain ⟨x, hM, hx⟩ := ValuationDeterminants.level_seven_family_comparison hs hu hB C hN int_109 h_le_2627 h_loc_23447 h_subset_72
  have hT := ValuationDeterminants.four_term_exceptional_set hs hu hB C hN int_109 h_le_2627 h_subset_72 x hx
  obtain ⟨b, hb, d, hlt, hya⟩ := h_loc_6219 K F D u hs (C.S x) L Θ (hN x) (int_109 x) hT hM
  obtain ⟨y, d', product_index_transfer, h_loc_10796, h_loc_6756, h_loc_3150, representation_eq_blocks, finite_criterion_of_specialization⟩ :=
    ValuationDeterminants.level_seven_family_bound hs hu hB C hN int_109 h_le_2627 h_loc_23447 h_subset_72 x hM hx b hb d hlt hya
  exact ValuationDeterminants.directional_pair_bound hs hu (C.S y) (hN y) h_subset_72 b hb d' (C.q y d') product_index_transfer
    (((szp_100 y).2.2 d').resolve_left h_loc_10796) h_loc_3150 representation_eq_blocks finite_criterion_of_specialization
    (ValuationDeterminants.level_seven_family_inequality hs hu hB C hN int_109 h_le_2627 h_loc_23447 h_subset_72 x hM hx b hb y d' product_index_transfer h_loc_6756 finite_criterion_of_specialization)

end w_arith.distance_configuration_condition
