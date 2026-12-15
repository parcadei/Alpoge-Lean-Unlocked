import P.RePredExistsOfComputable_M60241

namespace ind_102

open Complex ComplexConjugate

def BoundedCoefficientFamily {A : Type} [Primcodable A] (f : A → ℂ) : Prop :=
  ∃ q : A × ℕ → (ℤ × ℤ) × ℕ, Computable q ∧
    ∀ a n, ‖f a - ((q (a, n)).1.1 + (q (a, n)).1.2 * I) / ((q (a, n)).2 + 1)‖ ≤ 1 / 2 ^ n

variable {A B : Type} [Primcodable A] [Primcodable B] {f g : A → ℂ}

noncomputable def lattice_series_term_1 (t : (ℤ × ℤ) × ℕ) : ℂ := (t.1.1 + t.1.2 * I) / (t.2 + 1)

def lattice_index_add (s t : (ℤ × ℤ) × ℕ) : (ℤ × ℤ) × ℕ :=
  ((s.1.1 * (t.2 + 1) + t.1.1 * (s.2 + 1), s.1.2 * (t.2 + 1) + t.1.2 * (s.2 + 1)),
    s.2 * t.2 + s.2 + t.2)

def lattice_index_mul (s t : (ℤ × ℤ) × ℕ) : (ℤ × ℤ) × ℕ :=
  ((s.1.1 * t.1.1 - s.1.2 * t.1.2, s.1.1 * t.1.2 + s.1.2 * t.1.1), s.2 * t.2 + s.2 + t.2)

def integer_pair_index_weight (t : (ℤ × ℤ) × ℕ) : ℕ := t.1.1.natAbs + t.1.2.natAbs

@[fun_prop] theorem computable_complex_pair_operation {s t : A → (ℤ × ℤ) × ℕ} (hs : Computable s) (ht : Computable t) :
    Computable fun a => lattice_index_add (s a) (t a) := by
  unfold lattice_index_add
  fun_prop

@[fun_prop] theorem computable_complex_index_operation {s t : A → (ℤ × ℤ) × ℕ} (hs : Computable s) (ht : Computable t) :
    Computable fun a => lattice_index_mul (s a) (t a) := by
  unfold lattice_index_mul
  fun_prop

@[fun_prop] theorem computable_complex_encoding {s : A → (ℤ × ℤ) × ℕ} (hs : Computable s) :
    Computable fun a => integer_pair_index_weight (s a) := by
  unfold integer_pair_index_weight
  fun_prop

theorem cast_denominator_product (s t : ℕ) : ((s * t + s + t : ℕ) : ℂ) + 1 = (s + 1) * (t + 1) := by
  push_cast
  ring

theorem lattice_series_term_add (s t : (ℤ × ℤ) × ℕ) : lattice_series_term_1 (lattice_index_add s t) = lattice_series_term_1 s + lattice_series_term_1 t := by
  have := Nat.cast_add_one_ne_zero (R := ℂ) s.2
  have := Nat.cast_add_one_ne_zero (R := ℂ) t.2
  simp only [lattice_series_term_1, lattice_index_add, cast_denominator_product]
  push_cast
  field_simp
  ring

theorem lattice_series_term_mul (s t : (ℤ × ℤ) × ℕ) : lattice_series_term_1 (lattice_index_mul s t) = lattice_series_term_1 s * lattice_series_term_1 t := by
  simp only [lattice_series_term_1, lattice_index_mul, cast_denominator_product]
  rw [div_mul_div_comm]
  congr 1
  push_cast
  linear_combination (-(s.1.2 * t.1.2 : ℂ)) * I_mul_I

theorem lattice_series_re (t : (ℤ × ℤ) × ℕ) : (lattice_series_term_1 t).re = t.1.1 / (t.2 + 1) := by
  rw [lattice_series_term_1, show (t.2 + 1 : ℂ) = ((t.2 + 1 : ℝ) : ℂ) by simp, div_ofReal_re]
  simp

theorem lattice_series_term_im (t : (ℤ × ℤ) × ℕ) : (lattice_series_term_1 t).im = t.1.2 / (t.2 + 1) := by
  rw [lattice_series_term_1, show (t.2 + 1 : ℂ) = ((t.2 + 1 : ℝ) : ℂ) by simp, div_ofReal_im]
  simp

theorem norm_lattice_series_term_le (t : (ℤ × ℤ) × ℕ) : ‖lattice_series_term_1 t‖ ≤ integer_pair_index_weight t := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have : (1 : ℝ) ≤ |(t.2 : ℝ) + 1| := by
    rw [abs_of_pos (by positivity)]
    simp
  simp only [lattice_series_re, lattice_series_term_im, abs_div, integer_pair_index_weight, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  exact add_le_add (div_le_self (abs_nonneg _) this) (div_le_self (abs_nonneg _) this)

theorem exists_lattice_term_near (z : ℂ) {ε : ℝ} (h : 0 < ε) : ∃ t, ‖z - lattice_series_term_1 t‖ < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos h)
  have u : ∀ x : ℝ, |x - (⌊x * (k + 1)⌋ : ℝ) / (k + 1)| ≤ 1 / (k + 1) := fun x => by
    have com_109 : (0 : ℝ) < k + 1 := by positivity
    rw [show x - (⌊x * (k + 1)⌋ : ℝ) / (k + 1) = Int.fract (x * (k + 1)) / (k + 1) by
      rw [Int.fract]; field_simp, abs_of_nonneg (div_nonneg (Int.fract_nonneg _) com_109.le)]
    exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le com_109.le
  refine ⟨((⌊z.re * (k + 1)⌋, ⌊z.im * (k + 1)⌋), k), (norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  simp only [sub_re, sub_im, lattice_series_re, lattice_series_term_im]
  linarith [u z.re, u z.im]

theorem exists_geometric_lattice_approximation : BoundedCoefficientFamily f ↔ ∃ q : A × ℕ → (ℤ × ℤ) × ℕ, Computable q ∧
    ∀ a n, ‖f a - lattice_series_term_1 (q (a, n))‖ ≤ 1 / 2 ^ n := Iff.rfl

theorem bounded_coefficients_of_geometric_approximation {q : A × ℕ → (ℤ × ℤ) × ℕ} {c : A → ℕ} (hq : Computable q) (hc : Computable c)
    (h : ∀ a n, ‖f a - lattice_series_term_1 (q (a, n))‖ ≤ c a / 2 ^ n) : BoundedCoefficientFamily f := by
  refine exists_geometric_lattice_approximation.2 ⟨fun x => q (x.1, x.2 + c x.1), by fun_prop, fun a n => (h a _).trans ?_⟩
  have : (c a : ℝ) ≤ 2 ^ c a := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem bounded_lattice_series {t : A → (ℤ × ℤ) × ℕ} (h : Computable t) : BoundedCoefficientFamily fun a => lattice_series_term_1 (t a) :=
  exists_geometric_lattice_approximation.2 ⟨fun x => t x.1, by fun_prop, fun a n => by simp⟩

theorem re_pred_pos_real_part (h : BoundedCoefficientFamily f) : REPred fun a => 0 < (f a).re := by
  obtain ⟨q, a, b⟩ := exists_geometric_lattice_approximation.1 h
  refine (FieldCoordinates.re_exists_of_computable (q := fun x => (q x).2 + 1 < (q x).1.1.toNat * 2 ^ x.2)
    (val_166.prod_lt_prod_iff (by fun_prop) (by fun_prop))).of_eq fun x => ?_
  have e : ∀ n, (q (x, n)).2 + 1 < (q (x, n)).1.1.toNat * 2 ^ n ↔
      1 / 2 ^ n < (lattice_series_term_1 (q (x, n))).re := fun n => by
    rw [lattice_series_re, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    generalize (q (x, n)).1.1 = z
    generalize (q (x, n)).2 = k
    rcases le_total 0 z with c | c
    · lift z to ℕ using c
      rw [Int.toNat_natCast, Int.cast_natCast]
      norm_cast
    · refine iff_of_false (by simp [Int.toNat_eq_zero.2 c]) (not_lt.2 ?_)
      have : (z : ℝ) ≤ 0 := by exact_mod_cast c
      exact (mul_nonpos_of_nonpos_of_nonneg this (by positivity)).trans (by positivity)
  have u : ∀ n, |(f x).re - (lattice_series_term_1 (q (x, n))).re| ≤ 1 / 2 ^ n := fun n =>
    (abs_re_le_norm (f x - _)).trans (b x n)
  simp only [e]
  refine ⟨fun ⟨n, hn⟩ => by linarith [(abs_le.1 (u n)).1], fun c => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos c) (one_half_lt_one (α := ℝ))
  rw [one_div, inv_pow, ← one_div] at hn
  exact ⟨n, by linarith [(abs_le.1 (u n)).2]⟩

theorem norm_le_of_dyadic_error {x y : ℂ} {c : ℝ} {n : ℕ} (h : ‖x‖ ≤ c) (k : ‖x - y‖ ≤ 1 / 2 ^ n) :
    ‖y‖ ≤ c + 1 := by
  have : (1 : ℝ) / 2 ^ n ≤ 1 := div_le_self zero_le_one (one_le_pow₀ one_le_two)
  linarith [norm_le_insert x y]

theorem norm_mul_sub_mul_bound {x y x' y' : ℂ} {a b c d : ℝ} (h : ‖x - x'‖ ≤ a) (k : ‖y - y'‖ ≤ b)
    (h' : ‖y‖ ≤ c) (k' : ‖x'‖ ≤ d) : ‖x * y - x' * y'‖ ≤ a * c + d * b := by
  rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by ring]
  exact norm_add_le_of_le (norm_mul_le_of_le h h') (norm_mul_le_of_le k' k)

theorem BoundedCoefficientFamily.ideal_morphism_transport (h : BoundedCoefficientFamily f) (k : ∀ a, f a = g a) : BoundedCoefficientFamily g := by
  obtain rfl : f = g := funext k
  exact h

theorem BoundedCoefficientFamily.comp (h : BoundedCoefficientFamily f) {s : B → A} (hs : Computable s) : BoundedCoefficientFamily fun b => f (s b) := by
  obtain ⟨q, a, b⟩ := h
  exact ⟨fun x => q (s x.1, x.2), by fun_prop, fun x n => b _ _⟩

theorem BoundedCoefficientFamily.int {n : A → ℤ} (h : Computable n) : BoundedCoefficientFamily fun a => (n a : ℂ) := by
  exact (bounded_lattice_series (t := fun a => ((n a, 0), 0)) (by fun_prop)).ideal_morphism_transport fun a => by simp [lattice_series_term_1]

theorem BoundedCoefficientFamily.linear_differential_operator_identity {n : A → ℕ} (h : Computable n) : BoundedCoefficientFamily fun a => (n a : ℂ) := by
  exact (BoundedCoefficientFamily.int (val_166.natCast h)).ideal_morphism_transport fun a => by simp

theorem BoundedCoefficientFamily.i : BoundedCoefficientFamily fun _ : A => I := by
  exact (bounded_lattice_series (t := fun _ => ((0, 1), 0)) (by fun_prop)).ideal_morphism_transport fun a => by simp [lattice_series_term_1]

theorem BoundedCoefficientFamily.bound (h : BoundedCoefficientFamily f) : ∃ b : A → ℕ, Computable b ∧ ∀ a, ‖f a‖ ≤ b a := by
  obtain ⟨q, a, b⟩ := exists_geometric_lattice_approximation.1 h
  refine ⟨fun x => integer_pair_index_weight (q (x, 0)) + 1, by fun_prop, fun x => ?_⟩
  have := b x 0
  have := norm_lattice_series_term_le (q (x, 0))
  have := norm_le_insert' (f x) (lattice_series_term_1 (q (x, 0)))
  push_cast
  norm_num at *
  linarith

theorem BoundedCoefficientFamily.add (h : BoundedCoefficientFamily f) (k : BoundedCoefficientFamily g) : BoundedCoefficientFamily fun a => f a + g a := by
  obtain ⟨q, a, b⟩ := exists_geometric_lattice_approximation.1 h
  obtain ⟨q', a', b'⟩ := exists_geometric_lattice_approximation.1 k
  refine bounded_coefficients_of_geometric_approximation (q := fun x => lattice_index_add (q x) (q' x)) (c := fun _ => 2) (by fun_prop) (by fun_prop)
    fun x n => ?_
  rw [lattice_series_term_add, add_sub_add_comm]
  refine (norm_add_le_of_le (b x n) (b' x n)).trans_eq ?_
  push_cast
  ring

theorem BoundedCoefficientFamily.exi_106 (h : BoundedCoefficientFamily f) : BoundedCoefficientFamily fun a => -f a := by
  obtain ⟨q, a, b⟩ := exists_geometric_lattice_approximation.1 h
  refine exists_geometric_lattice_approximation.2 ⟨fun x => ((-(q x).1.1, -(q x).1.2), (q x).2), by fun_prop, fun x n => ?_⟩
  refine Eq.trans_le ?_ (b x n)
  rw [← norm_neg]
  congr 1
  simp only [lattice_series_term_1]
  push_cast
  ring

theorem BoundedCoefficientFamily.fg_adjoin_and_is_transcendence_basis (h : BoundedCoefficientFamily f) (k : BoundedCoefficientFamily g) : BoundedCoefficientFamily fun a => f a - g a := by
  exact (h.add k.exi_106).ideal_morphism_transport fun a => (sub_eq_add_neg _ _).symm

theorem BoundedCoefficientFamily.mul (h : BoundedCoefficientFamily f) (k : BoundedCoefficientFamily g) : BoundedCoefficientFamily fun a => f a * g a := by
  obtain ⟨c, c₁, c₂⟩ := h.bound
  obtain ⟨d, d₁, d₂⟩ := k.bound
  obtain ⟨q, a, b⟩ := exists_geometric_lattice_approximation.1 h
  obtain ⟨q', a', b'⟩ := exists_geometric_lattice_approximation.1 k
  refine bounded_coefficients_of_geometric_approximation (q := fun x => lattice_index_mul (q x) (q' x)) (c := fun x => c x + d x + 1) (by fun_prop)
    (by fun_prop) fun x n => ?_
  have := norm_mul_sub_mul_bound (b x n) (b' x n) (d₂ x) ((norm_le_of_dyadic_error (c₂ x) (b x n)))
  rw [lattice_series_term_mul]
  refine this.trans_eq ?_
  push_cast
  ring

theorem BoundedCoefficientFamily.conj (h : BoundedCoefficientFamily f) : BoundedCoefficientFamily fun a => conj (f a) := by
  obtain ⟨q, a, b⟩ := exists_geometric_lattice_approximation.1 h
  refine exists_geometric_lattice_approximation.2 ⟨fun x => (((q x).1.1, -(q x).1.2), (q x).2), by fun_prop, fun x n => ?_⟩
  refine Eq.trans_le ?_ (b x n)
  rw [← Complex.norm_conj (f x - _)]
  congr 1
  simp [lattice_series_term_1]

theorem BoundedCoefficientFamily.computable_ite {p : A → Prop} [DecidablePred p] (hp : ComputablePred p) (h : BoundedCoefficientFamily f) (k : BoundedCoefficientFamily g) :
    BoundedCoefficientFamily fun a => if p a then f a else g a := by
  obtain ⟨q, a, b⟩ := exists_geometric_lattice_approximation.1 h
  obtain ⟨q', a', b'⟩ := exists_geometric_lattice_approximation.1 k
  refine exists_geometric_lattice_approximation.2 ⟨fun x => if p x.1 then q x else q' x,
    val_166.computable_ite (val_166.comp_pow_eq_pow_comp hp Computable.fst) a a', fun x n => ?_⟩
  by_cases c : p x
  · simpa only [if_pos c] using b x n
  · simpa only [if_neg c] using b' x n

theorem BoundedCoefficientFamily.weight_lt_of_boundary_bound (h : BoundedCoefficientFamily f) (k : BoundedCoefficientFamily g) : REPred fun a => ‖f a‖ < ‖g a‖ := by
  refine (re_pred_pos_real_part ((k.mul k.conj).fg_adjoin_and_is_transcendence_basis (h.mul h.conj))).of_eq fun a => ?_
  rw [mul_conj', mul_conj', ← ofReal_pow, ← ofReal_pow, ← ofReal_sub, ofReal_re, sub_pos]
  exact pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero

theorem BoundedCoefficientFamily.eval_ne_zero_iff_eventually (h : BoundedCoefficientFamily f) (k : BoundedCoefficientFamily g) : REPred fun a => f a ≠ g a := by
  exact ((BoundedCoefficientFamily.linear_differential_operator_identity (Computable.const 0)).weight_lt_of_boundary_bound (h.fg_adjoin_and_is_transcendence_basis k)).of_eq fun a => by simp [sub_eq_zero]

theorem BoundedCoefficientFamily.exi_104 (h : BoundedCoefficientFamily f) (k : ∀ a, f a ≠ 0) : BoundedCoefficientFamily fun a => (f a)⁻¹ := by
  obtain ⟨c, c₁, c₂⟩ := FieldCoordinates.exists_partrec_selector ((BoundedCoefficientFamily.linear_differential_operator_identity (Computable.const 1)).weight_lt_of_boundary_bound
    ((h.comp Computable.fst).mul (BoundedCoefficientFamily.linear_differential_operator_identity (A := A × ℕ) Computable.snd))) fun a => by
      obtain ⟨m, hm⟩ := exists_nat_gt ‖f a‖⁻¹
      refine ⟨m, ?_⟩
      rw [inv_lt_iff_one_lt_mul₀' (norm_pos_iff.2 (k a))] at hm
      simpa using hm
  obtain ⟨q, q₁, q₂⟩ := FieldCoordinates.exists_partrec_selector (A := A × ℕ) (B := (ℤ × ℤ) × ℕ)
    (((((h.comp (s := fun x : (A × ℕ) × (ℤ × ℤ) × ℕ => x.1.1) (by fun_prop)).mul
      (bounded_lattice_series Computable.snd)).fg_adjoin_and_is_transcendence_basis (BoundedCoefficientFamily.linear_differential_operator_identity (Computable.const 1))).mul
      (BoundedCoefficientFamily.linear_differential_operator_identity (n := fun x => 2 ^ x.1.2) (by fun_prop))).weight_lt_of_boundary_bound (BoundedCoefficientFamily.linear_differential_operator_identity (Computable.const 1)))
    fun a => by
      have pair_eq_code_of_equality := norm_pos_iff.2 (k a.1)
      obtain ⟨t, ht⟩ := exists_lattice_term_near (f a.1)⁻¹ (ε := (‖f a.1‖ * 2 ^ a.2)⁻¹) (by positivity)
      refine ⟨t, ?_⟩
      have e : f a.1 * lattice_series_term_1 t - 1 = -(f a.1 * ((f a.1)⁻¹ - lattice_series_term_1 t)) := by
        rw [mul_sub, mul_inv_cancel₀ (k _), neg_sub]
      rw [← one_div (_ * _), lt_div_iff₀ (by positivity)] at ht
      simp only [Nat.cast_one, e, norm_mul, norm_neg, norm_one, Nat.cast_pow, norm_pow,
        Nat.cast_ofNat, Complex.norm_ofNat]
      linarith
  refine bounded_coefficients_of_geometric_approximation q₁ c₁ fun a n => ?_
  have u := c₂ a
  have v := q₂ (a, n)
  have e : f a * lattice_series_term_1 (q (a, n)) - 1 = -(f a * ((f a)⁻¹ - lattice_series_term_1 (q (a, n)))) := by
    rw [mul_sub, mul_inv_cancel₀ (k _), neg_sub]
  simp only [Nat.cast_one, e, norm_mul, norm_neg, norm_one, Nat.cast_pow, norm_pow,
    Nat.cast_ofNat, Complex.norm_ofNat, Complex.norm_natCast] at u v
  rw [le_div_iff₀ (by positivity)]
  have : 0 ≤ ‖(f a)⁻¹ - lattice_series_term_1 (q (a, n))‖ * 2 ^ n := by positivity
  have : (0 : ℝ) ≤ c a := by positivity
  nlinarith

theorem BoundedCoefficientFamily.uniform_bound_of_projective_generators {s : A × ℕ → ℂ} (h : BoundedCoefficientFamily s) (k : ∀ a n, ‖f a - s (a, n)‖ ≤ 1 / 2 ^ n) : BoundedCoefficientFamily f := by
  obtain ⟨q, a, b⟩ := exists_geometric_lattice_approximation.1 h
  refine bounded_coefficients_of_geometric_approximation (q := fun x => q (x, x.2)) (c := fun _ => 2) (by fun_prop) (by fun_prop)
    fun x n => ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (s (x, n)) _).trans
    ((add_le_add (k x n) (b (x, n) n)).trans_eq ?_)
  push_cast
  ring

theorem BoundedCoefficientFamily.is_term_list_sum {s : A × B → ℂ} (h : BoundedCoefficientFamily s) {l : A → List B} (hl : Computable l) :
    BoundedCoefficientFamily fun a => ((l a).map fun b => s (a, b)).sum := by
  obtain ⟨q, a, b⟩ := exists_geometric_lattice_approximation.1 h
  refine bounded_coefficients_of_geometric_approximation (q := fun x => (l x.1).foldr (fun y t => lattice_index_add (q ((x.1, y), x.2)) t) ((0, 0), 0))
    (c := fun x => (l x).length) (by fun_prop) (by fun_prop) fun x n => ?_
  dsimp only
  induction l x with
  | nil => simp [lattice_series_term_1]
  | cons y L ih =>
    rw [List.map_cons, List.sum_cons, List.foldr_cons, lattice_series_term_add, add_sub_add_comm]
    refine (norm_add_le_of_le (b _ n) ih).trans_eq ?_
    rw [List.length_cons]
    push_cast
    ring

theorem BoundedCoefficientFamily.is_term_list_prod {s : A × B → ℂ} (h : BoundedCoefficientFamily s) {l : A → List B} (hl : Computable l) :
    BoundedCoefficientFamily fun a => ((l a).map fun b => s (a, b)).prod := by
  obtain ⟨c, c₁, c₂⟩ := h.bound
  obtain ⟨q, a, b⟩ := exists_geometric_lattice_approximation.1 h
  refine bounded_coefficients_of_geometric_approximation (q := fun x => (l x.1).foldr (fun y t => lattice_index_mul (q ((x.1, y), x.2)) t) ((1, 0), 0))
    (c := fun x => (l x).length * (((l x).map fun y => c (x, y)).sum + 1) ^ (l x).length)
    (by fun_prop) (by fun_prop) fun x n => ?_
  have hM : ∀ y ∈ l x, c (x, y) ≤ ((l x).map fun y => c (x, y)).sum := fun y hy =>
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hy)
  dsimp only
  generalize ((l x).map fun y => c (x, y)).sum = M at hM
  have FreeGradedGenerators : (0 : ℝ) ≤ M := by positivity
  suffices ‖((l x).map fun b => s (x, b)).prod‖ ≤ (M + 1) ^ (l x).length ∧ _ from this.2
  generalize l x = L at hM ⊢
  induction L with
  | nil => simp [lattice_series_term_1]
  | cons y L ih =>
    obtain ⟨i₁, i₂⟩ := ih fun z hz => hM z (List.mem_cons_of_mem _ hz)
    have u : ‖s (x, y)‖ ≤ M := (c₂ _).trans (Nat.cast_le.2 (hM y List.mem_cons_self))
    rw [List.map_cons, List.prod_cons, List.foldr_cons, lattice_series_term_mul, List.length_cons, norm_mul]
    have : (0 : ℝ) ≤ (M + 1) ^ L.length := by positivity
    refine ⟨?_, (norm_mul_sub_mul_bound (b _ n) i₂ i₁ (norm_le_of_dyadic_error u (b _ n))).trans ?_⟩
    · rw [pow_succ']
      exact mul_le_mul (by linarith) i₁ (norm_nonneg _) (by positivity)
    · rw [← sub_nonneg]
      push_cast
      ring_nf
      positivity

theorem BoundedCoefficientFamily.compatible_transform_sum_range {s : A × ℕ → ℂ} (h : BoundedCoefficientFamily s) {n : A → ℕ} (hn : Computable n) :
    BoundedCoefficientFamily fun a => ∑ k ∈ Finset.range (n a), s (a, k) := by
  exact (h.is_term_list_sum (val_166.exists_preimage_of_polynomial_relation hn)).ideal_morphism_transport fun a => by
    induction n a with
    | zero => simp
    | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem BoundedCoefficientFamily.pow (h : BoundedCoefficientFamily f) {n : A → ℕ} (hn : Computable n) : BoundedCoefficientFamily fun a => f a ^ n a := by
  exact ((h.comp (B := A × ℕ) Computable.fst).is_term_list_prod (val_166.exists_preimage_of_polynomial_relation hn)).ideal_morphism_transport fun a => by simp

end ind_102
