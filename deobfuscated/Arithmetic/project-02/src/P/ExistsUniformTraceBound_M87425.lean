import Mathlib

noncomputable section

namespace w_arith.EffectiveForm_1

class Pol_100 (α : Type) where
  sz : α → ℕ

export Pol_100 (sz)

instance : Pol_100 ℕ := ⟨id⟩
instance : Pol_100 ℤ := ⟨Int.natAbs⟩
instance : Pol_100 ℝ := ⟨fun x => ⌈|x|⌉₊⟩
instance : Pol_100 Unit := ⟨fun _ => 0⟩
instance {α β : Type} [Pol_100 α] [Pol_100 β] : Pol_100 (α × β) := ⟨fun p => sz p.1 + sz p.2⟩
instance {α : Type} [Pol_100 α] {J : α → Type} : Pol_100 (Σ a, J a) := ⟨fun p => sz p.1⟩
instance {α : Type} [Pol_100 α] {p : α → Prop} : Pol_100 (Subtype p) := ⟨fun a => sz a.1⟩

variable {α β γ : Type} [Pol_100 α] [Pol_100 β] [Pol_100 γ]

@[fun_prop]
def SublatticeShiftAndTailConditions (f : α → β) : Prop := ∃ B : ℕ → ℕ, Computable B ∧ Monotone B ∧ ∀ a, sz (f a) ≤ B (sz a)

def subgroup_growth_condition (J : α → Type) : Prop := (∀ a, Finite (J a)) ∧ SublatticeShiftAndTailConditions fun a => Nat.card (J a)

def primrec_homogeneous_vanishing_bound {σ : Type} (p : MvPolynomial σ ℤ) : ℕ := p.totalDegree + ∑ m ∈ p.support, (p.coeff m).natAbs

@[simp] theorem expression_bound_nat_cast (n : ℕ) : sz n = n := rfl
theorem expression_bound_int_cast (n : ℤ) : sz n = n.natAbs := rfl
theorem size_eq_ceil_abs (x : ℝ) : sz x = ⌈|x|⌉₊ := rfl
@[simp] theorem size_prod_eq_add (p : α × β) : sz p = sz p.1 + sz p.2 := rfl
@[simp] theorem size_sigma_eq_fst {J : α → Type} (p : Σ a, J a) : sz p = sz p.1 := rfl
theorem abs_le_size (x : ℝ) : |x| ≤ (sz x : ℕ) := Nat.le_ceil _
theorem size_le_iff_abs_le {x : ℝ} {n : ℕ} : sz x ≤ n ↔ |x| ≤ n := Nat.ceil_le

theorem computable_partial_sum_1 {B : ℕ → ℕ} (h : Computable B) : Computable fun n => ∑ i ∈ Finset.range (n + 1), B i := by
  have : Computable fun n : ℕ => (Nat.rec (B 0) (fun i s => s + B (i + 1)) n : ℕ) :=
    Computable.nat_rec Computable.id (Computable.const (B 0))
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (h.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine this.of_eq fun n => ?_
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

namespace SublatticeShiftAndTailConditions

theorem bounded_size_of_computable_majorant {f : α → β} {B : ℕ → ℕ} (h : Computable B) (le : ∀ a, sz (f a) ≤ B (sz a)) : SublatticeShiftAndTailConditions f :=
  ⟨_, computable_partial_sum_1 h, fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h)), fun a =>
    (le a).trans (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ _))⟩

theorem bounded_sum_of_computable {B : ℕ → ℕ} (h : Computable B) : SublatticeShiftAndTailConditions B := bounded_size_of_computable_majorant h fun _ => le_rfl

theorem bounded_sum_of_size_le_1 {f : α → β} {g : α → γ} (h : SublatticeShiftAndTailConditions g) (le : ∀ a, sz (f a) ≤ sz (g a)) : SublatticeShiftAndTailConditions f :=
  let ⟨B, c, m, b⟩ := h; ⟨B, c, m, fun a => (le a).trans (b a)⟩

theorem hei_100 {f g : α → ℕ} (h : SublatticeShiftAndTailConditions g) (le : ∀ a, f a ≤ g a) : SublatticeShiftAndTailConditions f := h.bounded_sum_of_size_le_1 le

theorem bounded_absolute_sum_of_le {f g : α → ℝ} (h : SublatticeShiftAndTailConditions g) (le : ∀ a, |f a| ≤ g a) : SublatticeShiftAndTailConditions f :=
  h.bounded_sum_of_size_le_1 fun a => Nat.ceil_mono ((le a).trans (le_abs_self _))

@[fun_prop] theorem id' : SublatticeShiftAndTailConditions fun a : α => a := ⟨id, Computable.id, monotone_id, fun _ => le_rfl⟩

@[fun_prop] theorem const (b : β) : SublatticeShiftAndTailConditions fun _ : α => b :=
  ⟨fun _ => sz b, Computable.const _, monotone_const, fun _ => le_rfl⟩

@[fun_prop] theorem comp {f : β → γ} {g : α → β} (hf : SublatticeShiftAndTailConditions f) (hg : SublatticeShiftAndTailConditions g) : SublatticeShiftAndTailConditions fun a => f (g a) :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B (B' n), c.comp c', m.comp m', fun a => (b _).trans (m (b' a))⟩

@[fun_prop] theorem size {f : α → β} (h : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => sz (f a) := h

@[fun_prop] theorem exists_level_three_translate {f : α → β × γ} (h : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => (f a).1 := h.bounded_sum_of_size_le_1 fun _ => Nat.le_add_right _ _

@[fun_prop] theorem snd {f : α → β × γ} (h : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => (f a).2 := h.bounded_sum_of_size_le_1 fun _ => Nat.le_add_left _ _

@[fun_prop] theorem add {f g : α → ℕ} (hf : SublatticeShiftAndTailConditions f) (hg : SublatticeShiftAndTailConditions g) : SublatticeShiftAndTailConditions fun a => f a + g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B n + B' n, Primrec.nat_add.to_comp.comp c c', m.add m', fun a => Nat.add_le_add (b a) (b' a)⟩

@[fun_prop] theorem exi_114 {f : α → β} {g : α → γ} (hf : SublatticeShiftAndTailConditions f) (hg : SublatticeShiftAndTailConditions g) : SublatticeShiftAndTailConditions fun a => (f a, g a) :=
  hf.size.add hg.size

@[fun_prop] theorem finsum_sigma_of_finite_support {J : β → Type} {f : α → Σ b, J b} (h : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => (f a).1 := h

theorem bounded_sum_sigma_lift {J : β → Type} {f : α → β} (h : SublatticeShiftAndTailConditions f) (j : ∀ a, J (f a)) :
    SublatticeShiftAndTailConditions fun a => (⟨f a, j a⟩ : Σ b, J b) := h

@[fun_prop] theorem val {p : β → Prop} {f : α → Subtype p} (h : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => (f a).1 := h

@[fun_prop] theorem mul {f g : α → ℕ} (hf : SublatticeShiftAndTailConditions f) (hg : SublatticeShiftAndTailConditions g) : SublatticeShiftAndTailConditions fun a => f a * g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B n * B' n, Primrec.nat_mul.to_comp.comp c c', m.mul' m', fun a => Nat.mul_le_mul (b a) (b' a)⟩

@[fun_prop] theorem pow {f g : α → ℕ} (hf : SublatticeShiftAndTailConditions f) (hg : SublatticeShiftAndTailConditions g) : SublatticeShiftAndTailConditions fun a => f a ^ g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  have le {x y x' y' : ℕ} (h : x ≤ x' + 1) (h' : y ≤ y') : x ^ y ≤ (x' + 1) ^ y' :=
    (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) h')
  ⟨fun n => (B n + 1) ^ B' n, (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Computable.succ.comp c) c',
    fun _ _ h => le (Nat.succ_le_succ (m h)) (m' h), fun a => le ((b a).trans (Nat.le_succ _)) (b' a)⟩

@[fun_prop] theorem fg_adjoin_and_is_transcendence_basis {f g : α → ℕ} (hf : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => f a - g a := hf.hei_100 fun _ => Nat.sub_le _ _

@[fun_prop] theorem hol_100 {f g : α → ℕ} (hf : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => f a / g a := hf.hei_100 fun _ => Nat.div_le_self _ _

@[fun_prop] theorem max {f g : α → ℕ} (hf : SublatticeShiftAndTailConditions f) (hg : SublatticeShiftAndTailConditions g) : SublatticeShiftAndTailConditions fun a => max (f a) (g a) :=
  (hf.add hg).hei_100 fun _ => by omega

@[fun_prop] theorem counting_profile_condition_factorial {f : α → ℕ} (hf : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => (f a).factorial :=
  (hf.pow hf).hei_100 fun _ => Nat.factorial_le_pow _

@[fun_prop] theorem derivation_valuation_bound_mono {f : α → ℕ} (hf : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => (f a : ℝ) :=
  hf.bounded_sum_of_size_le_1 fun _ => size_le_iff_abs_le.2 (by simp)

@[fun_prop] theorem bounded_sum_int_cast {f : α → ℕ} (hf : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => (f a : ℤ) := hf

@[fun_prop] theorem bounded_sum_absolute_value_neg {f : α → ℤ} (hf : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => -f a :=
  hf.bounded_sum_of_size_le_1 fun _ => (Int.natAbs_neg _).le

@[fun_prop] theorem primrec_nat_abs {f : α → ℤ} (hf : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => (f a).natAbs := hf

@[fun_prop] theorem bounded_sum_nat_ceil {f : α → ℝ} (hf : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => ⌈f a⌉₊ :=
  hf.bounded_sum_of_size_le_1 fun a => Nat.ceil_mono (le_abs_self (f a))

@[fun_prop] theorem valuation_lifting_of_independent_triple {f : α → ℝ} (hf : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => |f a| := hf.bounded_sum_of_size_le_1 fun _ => by simp [size_eq_ceil_abs]

@[fun_prop] theorem exi_106 {f : α → ℝ} (hf : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => -f a := hf.bounded_sum_of_size_le_1 fun _ => by simp [size_eq_ceil_abs]

@[fun_prop] theorem bounded_sum_absolute_value_add {f g : α → ℝ} (hf : SublatticeShiftAndTailConditions f) (hg : SublatticeShiftAndTailConditions g) : SublatticeShiftAndTailConditions fun a => f a + g a :=
  (hf.size.add hg.size).bounded_sum_of_size_le_1 fun _ => size_le_iff_abs_le.2 ((abs_add_le _ _).trans (by
    simpa using add_le_add (abs_le_size _) (abs_le_size _)))

@[fun_prop] theorem bounded_sum_absolute_value_sub {f g : α → ℝ} (hf : SublatticeShiftAndTailConditions f) (hg : SublatticeShiftAndTailConditions g) : SublatticeShiftAndTailConditions fun a => f a - g a := by
  simpa [sub_eq_add_neg] using hf.bounded_sum_absolute_value_add hg.exi_106

@[fun_prop] theorem bounded_sum_absolute_value_mul {f g : α → ℝ} (hf : SublatticeShiftAndTailConditions f) (hg : SublatticeShiftAndTailConditions g) : SublatticeShiftAndTailConditions fun a => f a * g a :=
  (hf.size.mul hg.size).bounded_sum_of_size_le_1 fun _ => size_le_iff_abs_le.2 (by
    simpa [abs_mul] using mul_le_mul (abs_le_size _) (abs_le_size _) (abs_nonneg _) (Nat.cast_nonneg _))

@[fun_prop] theorem bounded_sum_absolute_value_pow {f : α → ℝ} {g : α → ℕ} (hf : SublatticeShiftAndTailConditions f) (hg : SublatticeShiftAndTailConditions g) : SublatticeShiftAndTailConditions fun a => f a ^ g a :=
  (hf.size.pow hg).bounded_sum_of_size_le_1 fun _ => size_le_iff_abs_le.2 (by
    simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_le_size _) _)

@[fun_prop] theorem bounded_sum_absolute_value_max {f g : α → ℝ} (hf : SublatticeShiftAndTailConditions f) (hg : SublatticeShiftAndTailConditions g) : SublatticeShiftAndTailConditions fun a => Max.max (f a) (g a) :=
  (hf.valuation_lifting_of_independent_triple.bounded_sum_absolute_value_add hg.valuation_lifting_of_independent_triple).bounded_absolute_sum_of_le fun _ => (abs_max_le_max_abs_abs).trans
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

@[fun_prop] theorem exp {f : α → ℝ} (hf : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => Real.exp (f a) :=
  ((const (Real.exp 1)).bounded_sum_absolute_value_pow hf.size).bounded_absolute_sum_of_le fun a => by
    rw [Real.abs_exp, ← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (abs_le_size _))

@[fun_prop] theorem bounded_sum_absolute_value_div_const {f : α → ℝ} (hf : SublatticeShiftAndTailConditions f) (c : ℝ) : SublatticeShiftAndTailConditions fun a => f a / c := hf.bounded_sum_absolute_value_mul (const c⁻¹)

theorem bounded_sum_log {f : α → ℕ} (hf : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => Real.log (f a) :=
  hf.derivation_valuation_bound_mono.bounded_absolute_sum_of_le fun a => by
    rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)

theorem log_abs_eq_neg_weight_mul_ord {f : α → ℝ} (hf : SublatticeShiftAndTailConditions f) (hi : SublatticeShiftAndTailConditions fun a => (f a)⁻¹) : SublatticeShiftAndTailConditions fun a => Real.log (f a) :=
  (hf.valuation_lifting_of_independent_triple.bounded_sum_absolute_value_add hi.valuation_lifting_of_independent_triple).bounded_absolute_sum_of_le fun a => by
    have h1 := Real.log_le_self (abs_nonneg (f a))
    have h2 := Real.log_le_self (abs_nonneg (f a)⁻¹)
    rw [Real.log_abs] at h1 h2
    rw [Real.log_inv] at h2
    have := abs_nonneg (f a)
    have := abs_nonneg (f a)⁻¹
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem exists_uniform_eventual_bound {J : α → Type} {f : (Σ a, J a) → β} (h : SublatticeShiftAndTailConditions f) :
    ∃ c : α → ℕ, SublatticeShiftAndTailConditions c ∧ ∀ a j, sz (f ⟨a, j⟩) ≤ c a :=
  let ⟨B, c, m, b⟩ := h; ⟨fun a => B (sz a), ⟨B, c, m, fun _ => le_rfl⟩, fun a j => b ⟨a, j⟩⟩

theorem bound {f : α → ℝ} (h : SublatticeShiftAndTailConditions f) : ∃ B : ℕ → ℕ, SublatticeShiftAndTailConditions B ∧ Monotone B ∧ ∀ a, |f a| ≤ B (sz a) :=
  let ⟨B, c, m, b⟩ := h; ⟨B, bounded_sum_of_computable c, m, fun a => size_le_iff_abs_le.1 (b a)⟩

theorem iterate {G : ℕ → ℕ} (h : SublatticeShiftAndTailConditions G) : ∃ H : ℕ → ℕ, SublatticeShiftAndTailConditions H ∧ Monotone H ∧ ∀ (x : ℕ → ℕ) (n b : ℕ), n ≤ b → x 0 ≤ b →
    (∀ i < n, ∃ c ≤ x i + b, x (i + 1) ≤ G c) → x n ≤ H b := by
  obtain ⟨B, c, m, le⟩ := h
  let F : ℕ → ℕ → ℕ := fun b n => Nat.rec b (fun _ s => s + B (s + b)) n
  have cF : Computable fun b => F b b := Computable.nat_rec Computable.id Computable.id
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) (c.comp
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) Computable.fst))).to₂
  obtain ⟨H, cH, mem_iff_mul_vec_eq, pairing_degree_bound_1⟩ := bounded_sum_of_computable cF
  refine ⟨H, bounded_sum_of_computable cH, mem_iff_mul_vec_eq, fun x n b hn h0 hs => le_trans ?_ (pairing_degree_bound_1 b)⟩
  have mono : Monotone (F b) := monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _
  refine le_trans ?_ (mono hn)
  clear hn
  induction n with
  | zero => exact h0
  | succ n ih =>
    obtain ⟨c, h1, h2⟩ := hs n (Nat.lt_succ_self n)
    have := ih fun i hi => hs i (Nat.lt_succ_of_lt hi)
    exact h2.trans ((le c).trans ((m (h1.trans (Nat.add_le_add_right this b))).trans (Nat.le_add_left _ _)))

end SublatticeShiftAndTailConditions

namespace subgroup_growth_condition
variable {J J' : α → Type}

theorem fin {n : α → ℕ} (h : SublatticeShiftAndTailConditions n) : subgroup_growth_condition fun a => Fin (n a) := ⟨fun _ => inferInstance, by simpa using h⟩

theorem const (ι : Type) [Finite ι] : subgroup_growth_condition fun _ : α => ι := ⟨fun _ => inferInstance, .const _⟩

theorem comp (h : subgroup_growth_condition J) {f : β → α} (hf : SublatticeShiftAndTailConditions f) : subgroup_growth_condition fun b => J (f b) := ⟨fun _ => h.1 _, h.2.comp hf⟩

theorem adjoin_root_of_injective (h : subgroup_growth_condition J) (e : ∀ a, J' a → J a) (he : ∀ a, Function.Injective (e a)) : subgroup_growth_condition J' :=
  have := h.1; ⟨fun a => .of_injective _ (he a), h.2.hei_100 fun a => Nat.card_le_card_of_injective _ (he a)⟩

theorem subgroup_growth_condition_subtype (h : subgroup_growth_condition J) (p : ∀ a, J a → Prop) : subgroup_growth_condition fun a => {j // p a j} :=
  h.adjoin_root_of_injective (fun _ j => j.1) fun _ => Subtype.val_injective

theorem witt_filtration_finset_prod (h : subgroup_growth_condition J) (h' : subgroup_growth_condition J') : subgroup_growth_condition fun a => J a × J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa using h.2.mul h'.2⟩

theorem pol_100 (h : subgroup_growth_condition J) (h' : subgroup_growth_condition J') : subgroup_growth_condition fun a => J a ⊕ J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa using h.2.add h'.2⟩

theorem option (h : subgroup_growth_condition J) : subgroup_growth_condition fun a => Option (J a) :=
  have := h.1; ⟨fun _ => inferInstance, by simpa using h.2.add (.const 1)⟩

theorem subgroup_growth_imp (h : subgroup_growth_condition J) (h' : subgroup_growth_condition J') : subgroup_growth_condition fun a => J a → J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa [Nat.card_fun] using h'.2.pow h.2⟩

theorem adjoin_descent (h : subgroup_growth_condition J) : subgroup_growth_condition fun a => Finset (J a) :=
  (h.subgroup_growth_imp (const Prop)).adjoin_root_of_injective (fun _ s j => j ∈ s) fun _ _ _ e => Finset.ext fun j => iff_of_eq (congrFun e j)

theorem finsum_sigma_of_finite_support (h : subgroup_growth_condition J) {I : ∀ a, J a → Type} (h' : subgroup_growth_condition fun p : Σ a, J a => I p.1 p.2) : subgroup_growth_condition fun a => Σ j, I a j := by
  have := h.1
  have f : ∀ a j, Finite (I a j) := fun a j => h'.1 ⟨a, j⟩
  obtain ⟨c, scaled_matrix_product_expansion, hc⟩ := h'.2.exists_uniform_eventual_bound
  refine ⟨fun _ => inferInstance, (h.2.mul scaled_matrix_product_expansion).hei_100 fun a => ?_⟩
  have := Fintype.ofFinite (J a)
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  exact (Finset.sum_le_card_nsmul _ _ _ fun j _ => hc a j).trans (by simp)

end subgroup_growth_condition

example (f : ℕ × ℝ → ℝ) (hf : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun p : ℕ × ℕ × ℝ => f (p.1 ^ 2 + p.2.1, p.2.2 * (p.1 + 1)) + 3 * p.1 := by
  fun_prop

end w_arith.EffectiveForm_1
