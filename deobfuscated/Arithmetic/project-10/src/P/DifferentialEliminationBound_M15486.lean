module

public import Mathlib

@[expose] public section

open Finset
namespace Ari_102.arithmetic_coordinate_condition

variable {L : Type*} [Lattice L] [OrderBot L]

def differential_elimination_bound (S S' : ℕ → L) (i : ℕ) : L := (range (i + 1)).sup fun j => S j ⊓ S' (i - j)

section Out
variable {S S' : ℕ → L} {i : ℕ} {t : L}

theorem val_eval_section_le {j j' : ℕ} (h : j + j' = i) : S j ⊓ S' j' ≤ differential_elimination_bound S S' i := by
  obtain rfl : j' = i - j := by omega
  exact le_sup (f := fun j => S j ⊓ S' (i - j)) (mem_range.2 (by omega))

theorem convolution_le (h : ∀ j j', j + j' = i → S j ⊓ S' j' ≤ t) : differential_elimination_bound S S' i ≤ t :=
  Finset.sup_le fun j hj => h j _ (by have := mem_range.1 hj; omega)

theorem differential_elimination_bound_zero : differential_elimination_bound S S' 0 = S 0 ⊓ S' 0 := by simp [differential_elimination_bound]

theorem elimination_bound_le_sup (hS : Antitone S) (hS' : Antitone S') {j j' : ℕ} (h : j + j' = i + 1) :
    differential_elimination_bound S S' i ≤ S j ⊔ S' j' :=
  convolution_le fun k k' hk => by
    rcases le_or_gt j k with hj | hj
    · exact le_sup_of_le_left (inf_le_of_left_le (hS hj))
    · exact le_sup_of_le_right (inf_le_of_right_le (hS' (by omega)))

theorem elimination_bound_le_left_zero (hS : Antitone S) : differential_elimination_bound S S' i ≤ S 0 :=
  convolution_le fun j _ _ => inf_le_of_left_le (hS j.zero_le)

theorem elimination_bound_le_right_zero (hS' : Antitone S') : differential_elimination_bound S S' i ≤ S' 0 :=
  convolution_le fun _ j' _ => inf_le_of_right_le (hS' j'.zero_le)

theorem le_elimination_bound [IsModularLattice L] (hS : Antitone S) (hS' : Antitone S') (h₀ : t ≤ S 0) (h₀' : t ≤ S' 0)
    (h : ∀ j j', j + j' + 1 = i → t ≤ S (j + 1) ⊔ S' (j' + 1)) : t ≤ differential_elimination_bound S S' i := by
  induction i generalizing S t with
  | zero => exact differential_elimination_bound_zero (S := S) (S' := S') ▸ le_inf h₀ h₀'
  | succ i ih =>
    set c := S 0 ⊓ S' (i + 1) with hc
    have h_mem_588 : (t ⊔ c) ⊓ S 1 ≤ differential_elimination_bound (fun j => S (j + 1)) S' i := by
      refine ih (fun a b hab => hS (Nat.succ_le_succ hab)) inf_le_right
        (inf_le_of_left_le (sup_le h₀' (inf_le_of_right_le (hS' (Nat.zero_le _))))) fun j j' hj => ?_
      exact inf_le_of_left_le (sup_le (h (j + 1) j' (by omega))
        (le_sup_of_le_right (inf_le_of_right_le (hS' (by omega)))))
    have ht : t ≤ S 1 ⊔ c := by
      rw [hc, inf_comm, ← sup_inf_assoc_of_le _ (hS (Nat.zero_le 1))]
      exact le_inf (h 0 i (by omega)) h₀
    calc t ≤ (c ⊔ S 1) ⊓ (t ⊔ c) := le_inf (sup_comm (S 1) c ▸ ht) le_sup_left
      _ = c ⊔ S 1 ⊓ (t ⊔ c) := sup_inf_assoc_of_le _ le_sup_right
      _ ≤ differential_elimination_bound S S' (i + 1) := sup_le (val_eval_section_le (by omega)) <| (inf_comm _ _).le.trans <| h_mem_588.trans <|
          convolution_le fun j j' hj => val_eval_section_le (S := S) (by omega)

theorem elimination_bound_eq_bot_of_large {m : ℕ} (hb : ∀ j, m < j → S j = ⊥ ∧ S' j = ⊥) (hi : 2 * m < i) : differential_elimination_bound S S' i = ⊥ :=
  le_bot_iff.1 <| convolution_le fun j j' hj => by
    rcases lt_or_ge m j with h | h
    · exact inf_le_of_left_le (hb j h).1.le
    · exact inf_le_of_right_le (hb j' (by omega)).2.le

theorem property_differential_elimination_bound {P : L → Prop} (hbot : P ⊥) (hP : ∀ j, P (S j) ∧ P (S' j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b)) (i : ℕ) : P (differential_elimination_bound S S' i) :=
  sup_induction hbot (fun a ha b hb => hsup a b ha hb) fun j _ => hinf _ _ (hP j).1 (hP _).2
end Out

def sequence_term (S : ℕ → L) (j : ℕ) : L := S (2 * j - 1)
def sequence_term_1 (S : ℕ → L) (j : ℕ) : L := S (2 * j)

section NumberFieldPrimeSets
variable {S S' : ℕ → L} (hS : Antitone S) (hS' : Antitone S')
include hS

omit [OrderBot L] in
theorem sequence_term_antitone_1 : Antitone (sequence_term S) := fun _ _ h => hS (by omega)
omit [OrderBot L] in
theorem sequence_term_antitone : Antitone (sequence_term_1 S) := fun _ _ h => hS (by omega)

include hS'

omit hS hS' in
theorem elimination_bound_sequence_one : differential_elimination_bound (sequence_term S) (sequence_term S') 1 = differential_elimination_bound S S' 1 := by
  simp [differential_elimination_bound, sequence_term, range_add_one]

theorem elimination_bound_step_eq_even (i : ℕ) :
    differential_elimination_bound (sequence_term S) (sequence_term S') (i + 1) ⊔ differential_elimination_bound (sequence_term_1 S) (sequence_term_1 S') i = differential_elimination_bound S S' (2 * i) := by
  refine le_antisymm (sup_le (convolution_le fun j j' h => ?_)
    (convolution_le fun j j' h => val_eval_section_le (j := 2 * j) (j' := 2 * j') (by omega))) (convolution_le fun k k' h => ?_)
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine le_trans ?_ (val_eval_section_le (j := 0) (j' := 2 * i) (by omega))
      exact inf_le_inf le_rfl (hS' (by omega))
    rcases Nat.eq_zero_or_pos j' with rfl | hj'
    · refine le_trans ?_ (val_eval_section_le (j := 2 * i) (j' := 0) (by omega))
      exact inf_le_inf (hS (by omega)) le_rfl
    exact val_eval_section_le (j := 2 * j - 1) (j' := 2 * j' - 1) (by omega)
  · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · obtain rfl : k' = 2 * (i - j) := by omega
      exact le_sup_of_le_right (val_eval_section_le (S := sequence_term_1 S) (S' := sequence_term_1 S') (by omega))
    · refine le_sup_of_le_left (le_trans ?_ (val_eval_section_le (j := j + 1) (j' := i - j) (by omega)))
      exact inf_le_inf (hS (by omega)) (hS' (by omega))

theorem elimination_bound_odd_index [IsModularLattice L] (i : ℕ) :
    differential_elimination_bound (sequence_term S) (sequence_term S') (i + 1) ⊓ differential_elimination_bound (sequence_term_1 S) (sequence_term_1 S') i = differential_elimination_bound S S' (2 * i + 1) := by
  refine le_antisymm (le_elimination_bound hS hS' ?_ ?_ fun k k' h => ?_) (convolution_le fun k k' h => le_inf ?_ ?_)
  · exact inf_le_of_right_le (elimination_bound_le_left_zero (sequence_term_antitone hS))
  · exact inf_le_of_right_le (elimination_bound_le_right_zero (sequence_term_antitone hS'))
  · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · refine inf_le_of_left_le ((elimination_bound_le_sup (sequence_term_antitone_1 hS) (sequence_term_antitone_1 hS') (j := j + 1) (j' := i + 1 - j)
        (by omega)).trans (sup_le_sup (hS (by omega)) (hS' (by omega))))
    · refine inf_le_of_right_le ((elimination_bound_le_sup (sequence_term_antitone hS) (sequence_term_antitone hS') (j := j + 1) (j' := i - j)
        (by omega)).trans (sup_le_sup (hS (by omega)) (hS' (by omega))))
  · refine le_trans ?_ (val_eval_section_le (j := (k + 1) / 2) (j' := (k' + 1) / 2) (by omega))
    exact inf_le_inf (hS (by omega)) (hS' (by omega))
  · refine le_trans ?_ (val_eval_section_le (j := k / 2) (j' := k' / 2) (by omega))
    exact inf_le_inf (hS (by omega)) (hS' (by omega))
end NumberFieldPrimeSets

theorem sum_range_even_odd (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (2 * m), f j = ∑ j ∈ range m, f (2 * j) + ∑ j ∈ range m, f (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]; ring

theorem elimination_bound_characteristic_sum [IsModularLattice L] {S S' : ℕ → L} (hS : Antitone S) (hS' : Antitone S')
    (m : ℕ) (hb : differential_elimination_bound (sequence_term S) (sequence_term S') (m + 2) = ⊥) (χ : L → ℝ) (e : ℝ)
    (hχ : ∀ i, χ (differential_elimination_bound (sequence_term S) (sequence_term S') (i + 1)) + χ (differential_elimination_bound (sequence_term_1 S) (sequence_term_1 S') i) - e ≤
      χ (differential_elimination_bound (sequence_term S) (sequence_term S') (i + 1) ⊔ differential_elimination_bound (sequence_term_1 S) (sequence_term_1 S') i) +
        χ (differential_elimination_bound (sequence_term S) (sequence_term S') (i + 1) ⊓ differential_elimination_bound (sequence_term_1 S) (sequence_term_1 S') i)) :
    ∑ i ∈ range (m + 1), χ (differential_elimination_bound (sequence_term S) (sequence_term S') (i + 1)) +
        ∑ i ∈ range (m + 1), χ (differential_elimination_bound (sequence_term_1 S) (sequence_term_1 S') (i + 1)) - m * e ≤
      ∑ i ∈ range (2 * (m + 1)), χ (differential_elimination_bound S S' (i + 1)) := by
  have hlast : differential_elimination_bound (sequence_term_1 S) (sequence_term_1 S') (m + 1) = differential_elimination_bound S S' (2 * m + 1 + 1) := by
    rw [← bot_sup_eq (differential_elimination_bound (sequence_term_1 S) _ _), ← hb, elimination_bound_step_eq_even hS hS']; rfl
  have hmid : ∑ i ∈ range m, (χ (differential_elimination_bound (sequence_term S) (sequence_term S') (i + 1 + 1)) + χ (differential_elimination_bound (sequence_term_1 S) (sequence_term_1 S') (i + 1)) - e) ≤
      ∑ i ∈ range m, (χ (differential_elimination_bound S S' (2 * i + 1 + 1)) + χ (differential_elimination_bound S S' (2 * (i + 1) + 1))) :=
    sum_le_sum fun i _ => by
      have := hχ (i + 1)
      rwa [elimination_bound_step_eq_even hS hS', elimination_bound_odd_index hS hS'] at this
  rw [sum_range_even_odd, sum_range_succ' (fun i => χ (differential_elimination_bound (sequence_term S) (sequence_term S') (i + 1))),
    sum_range_succ' (fun i => χ (differential_elimination_bound S S' (2 * i + 1))), sum_range_succ, sum_range_succ, hlast, zero_add,
    elimination_bound_sequence_one]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hmid
  simp only [mul_zero, zero_add]
  linarith

theorem elimination_bound_sup_induction [IsModularLattice L] (q : ℕ) (S S' : ℕ → L) (hS : Antitone S) (hS' : Antitone S')
    (h0 : S 0 = S' 0) (hb : ∀ j, 2 ^ q < j → S j = ⊥ ∧ S' j = ⊥)
    (P : L → Prop) (hP : ∀ j, P (S j) ∧ P (S' j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (χ : L → ℝ) (e : ℝ) (hχ : ∀ a b, P a → P b → χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b)) :
    ∑ j ∈ range (2 ^ q), (χ (S (j + 1)) + χ (S' (j + 1))) - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ range (2 ^ (q + 1)), χ (differential_elimination_bound S S' (i + 1)) := by
  have hbot : P ⊥ := (hb (2 ^ q + 1) (Nat.lt_succ_self _)).1 ▸ (hP _).1
  have he : 0 ≤ e := by
    have := hχ ⊥ ⊥ hbot hbot
    rw [sup_idem, inf_idem] at this
    linarith
  induction q generalizing S S' with
  | zero =>
    have h₁ : differential_elimination_bound S S' 1 = S 1 ⊔ S' 1 := by
      refine le_antisymm (elimination_bound_le_sup hS hS' rfl) (sup_le ?_ ?_)
      · exact (le_inf le_rfl ((hS zero_le_one).trans h0.le)).trans (val_eval_section_le (j := 1) (j' := 0) rfl)
      · exact (le_inf ((hS' zero_le_one).trans h0.ge) le_rfl).trans (val_eval_section_le (j := 0) (j' := 1) rfl)
    have h₂ : differential_elimination_bound S S' 2 = S 1 ⊓ S' 1 := by
      simp [differential_elimination_bound, range_add_one, (hb 2 (by norm_num)).1, (hb 2 (by norm_num)).2]
    simpa [sum_range_succ, h₁, h₂] using hχ _ _ (hP 1).1 (hP 1).2
  | succ q ih =>
    have hbo : ∀ j, 2 ^ q < j → sequence_term S j = ⊥ ∧ sequence_term S' j = ⊥ := fun j hj => hb _ (by rw [pow_succ]; omega)
    have hbe : ∀ j, 2 ^ q < j → sequence_term_1 S j = ⊥ ∧ sequence_term_1 S' j = ⊥ := fun j hj => hb _ (by rw [pow_succ]; omega)
    have h_loc_10913 : ∀ j, P (sequence_term S j) ∧ P (sequence_term S' j) := fun j => hP _
    have hPe : ∀ j, P (sequence_term_1 S j) ∧ P (sequence_term_1 S' j) := fun j => hP _
    have ho := ih (sequence_term S) (sequence_term S') (sequence_term_antitone_1 hS) (sequence_term_antitone_1 hS') h0 hbo h_loc_10913
    have exi_115 := ih (sequence_term_1 S) (sequence_term_1 S') (sequence_term_antitone hS) (sequence_term_antitone hS') h0 hbe hPe
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (q + 1) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
    have h_loc_11389 := elimination_bound_characteristic_sum hS hS' m (elimination_bound_eq_bot_of_large hbo (by rw [pow_succ] at hm; omega)) χ e fun i =>
      hχ _ _ (property_differential_elimination_bound hbot h_loc_10913 hsup hinf _) (property_differential_elimination_bound hbot hPe hsup hinf _)
    have hm' : (m : ℝ) + 1 = 2 * 2 ^ q := by rw [← pow_succ']; exact_mod_cast hm.symm
    rw [← hm, ← pow_succ'] at h_loc_11389
    have combine_arithmetic_bounds : ∑ j ∈ range (2 ^ (q + 1)), (χ (S (j + 1)) + χ (S' (j + 1))) =
        ∑ j ∈ range (2 ^ q), (χ (sequence_term S (j + 1)) + χ (sequence_term S' (j + 1))) +
          ∑ j ∈ range (2 ^ q), (χ (sequence_term_1 S (j + 1)) + χ (sequence_term_1 S' (j + 1))) := by
      rw [pow_succ', sum_range_even_odd]; rfl
    rw [combine_arithmetic_bounds]
    push_cast
    have : (2 : ℝ) ^ (q + 1) * (q + 1 + 1) * e = 2 * (2 ^ q * (q + 1) * e) + m * e + e := by
      rw [pow_succ']; linear_combination (-e) * hm'
    linarith

def conv (r : ℕ) (Y Z : ℤ → L) (i : ℤ) : L := (Icc (-(r : ℤ)) r).sup fun j => Y j ⊓ Z (i - j)

structure BoundedDescendingFiltration (r : ℕ) (Y : ℤ → L) : Prop where
  anti : Antitone Y
  top : ∀ j, Y j ≤ Y (-r)
  bot : ∀ j, (r : ℤ) < j → Y j = ⊥

section Int
variable {r : ℕ} {Y Z : ℤ → L} (hY : BoundedDescendingFiltration r Y) (int_109 : BoundedDescendingFiltration r Z)

include hY in
theorem inf_le_convolution (int_109 : Antitone Z) (i j : ℤ) : Y j ⊓ Z (i - j) ≤ conv r Y Z i := by
  rcases lt_or_ge (r : ℤ) j with h | h
  · exact inf_le_of_left_le ((hY.bot j h).le.trans bot_le)
  rcases le_total (-(r : ℤ)) j with h' | h'
  · exact le_sup (f := fun j => Y j ⊓ Z (i - j)) (mem_Icc.2 ⟨h', h⟩)
  · exact le_trans (inf_le_inf (hY.top j) (int_109 (by omega)))
      (le_sup (f := fun j => Y j ⊓ Z (i - j)) (mem_Icc.2 ⟨le_rfl, by omega⟩))

include int_109 in
theorem conv_eq_bot_of_two_mul_lt {i : ℤ} (hi : 2 * (r : ℤ) < i) : conv r Y Z i = ⊥ :=
  le_bot_iff.1 <| Finset.sup_le fun j hj =>
    inf_le_of_right_le (int_109.bot _ (by have := (mem_Icc.1 hj).2; omega)).le

include hY int_109 in
theorem elimination_bound_shift_eq_convolution (i : ℕ) : differential_elimination_bound (fun j => Y (j - r)) (fun j => Z (j - r)) i = conv r Y Z (i - 2 * r) := by
  refine le_antisymm (convolution_le fun j j' h => ?_) (Finset.sup_le fun j hj => ?_)
  · exact le_trans (inf_le_inf le_rfl (int_109.anti (by omega))) (inf_le_convolution hY int_109.anti _ (j - r))
  · have hj := mem_Icc.1 hj
    rcases le_total (j + r) i with h | h
    · refine le_trans ?_ (val_eval_section_le (j := (j + r).toNat) (j' := (i - (j + r)).toNat) (by omega))
      exact inf_le_inf (hY.anti (by omega)) (int_109.anti (by omega))
    · refine le_trans ?_ (val_eval_section_le (j := i) (j' := 0) rfl)
      exact inf_le_inf (hY.anti (by omega)) (by simpa using int_109.top _)

theorem sum_shift_eq_sum_ioc (f : ℤ → ℝ) {r n : ℕ} (hn : 2 * r ≤ n) (hf : ∀ j, (r : ℤ) < j → f j = 0) :
    ∑ j ∈ range n, f ((j + 1 : ℕ) - r) = ∑ i ∈ Ioc (-(r : ℤ)) r, f i := by
  rw [← sum_subset (range_mono hn) fun j _ hj => hf _ (by rw [mem_range] at hj; omega)]
  refine sum_bij (fun j _ => ((j + 1 : ℕ) : ℤ) - r) (fun j hj => ?_) (fun j _ k _ h => by omega) (fun i hi => ?_)
    fun _ _ => rfl
  · rw [mem_range] at hj
    rw [mem_Ioc]
    omega
  · rw [mem_Ioc] at hi
    exact ⟨(i + r - 1).toNat, mem_range.2 (by omega), by omega⟩

include hY int_109 in
theorem sublattice_induction_estimate [IsModularLattice L] {q : ℕ} (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r))
    (P : L → Prop) (hP : ∀ j, P (Y j) ∧ P (Z j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (e : ℝ) (hχ : ∀ a b, P a → P b → χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b)) :
    ∑ i ∈ Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Ioc (-(2 * r : ℤ)) (2 * r), χ (conv r Y Z i) := by
  have h := elimination_bound_sup_induction q (fun j => Y (j - r)) (fun j => Z (j - r)) (fun a b h => hY.anti (by omega))
    (fun a b h => int_109.anti (by omega)) (by simpa using h0)
    (fun j hj => ⟨hY.bot _ (by omega), int_109.bot _ (by omega)⟩) P (fun j => hP _) hsup hinf χ e hχ
  simp only [elimination_bound_shift_eq_convolution hY int_109] at h
  rw [sum_shift_eq_sum_ioc (fun i => χ (Y i) + χ (Z i)) hq fun j hj => by simp [hY.bot j hj, int_109.bot j hj, h₀]] at h
  have h' := sum_shift_eq_sum_ioc (fun i => χ (conv r Y Z i)) (r := 2 * r) (n := 2 ^ (q + 1))
    (by rw [pow_succ]; omega) fun j hj => by rw [conv_eq_bot_of_two_mul_lt int_109 (by omega), h₀]
  push_cast at h h'
  rwa [h'] at h
end Int

end Ari_102.arithmetic_coordinate_condition
