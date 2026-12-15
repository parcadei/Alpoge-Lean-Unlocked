module

public import P.DependsOnSinglePrimeIndex_M11481

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ResidueSums
open FiniteMeasureModels (observable_relation_comp_1 observable_relation_prime_power_zero_one random_variable_relation_refl independent_expectation_mul uniformizations_equivalent sum_fiber_measure_eq
  siegel_uniformization_fst_of_prod_1 uniformization_right)

variable {Δ : Type} {q r m k : ℕ} [NeZero q] [NeZero r] [NeZero m] [NeZero k]

theorem measure_lift_add_error_le {X : characteristic_locus → ZMod q} {V : characteristic_locus → ℤ} (hX : siegel_uniformization_1 X) (hi : Indep X V) {b : ℝ}
    (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    thi_100 (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  classical
  refine (uniform_probability_le_of_card hX hi (fun (v : ℤ) (x : ZMod q) => ((x + v).val : ℤ) ≠ x.val + v)
    fun ω => ?_).trans_eq (by rw [ZMod.card])
  convert (card_carry_pairs_le q (V ω)).trans (hb ω)

theorem expect_shift_eq_interval_average {X : characteristic_locus → ZMod q} {Z : characteristic_locus → Δ} (hX : siegel_uniformization_1 X) (hi : Indep X Z) (c : ℤ)
    (P : Δ → ℤ → Prop) : thi_100 (fun ω => P (Z ω) ((X ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + q), thi_100 fun ω => P (Z ω) a :=
  (expectation_eq_average_constant hX hi fun z (x : ZMod q) => P z (x.val + c)).trans
    (zmod_expectation_eq_interval q c fun a => thi_100 fun ω => P (Z ω) a)

theorem residue_probability_eq_average {E : characteristic_locus → ZMod m} {K : characteristic_locus → ZMod k} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 (exi_114 E K))
    (hi : Indep (exi_114 E K) Z) (c : ℤ) (P : Δ → ℤ → Prop) :
    thi_100 (fun ω => P (Z ω) ((E ω).val + m * (K ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + m * k), thi_100 fun ω => P (Z ω) a :=
  (expectation_eq_average_constant hE hi fun z (x : ZMod m × ZMod k) => P z (x.1.val + m * x.2.val + c)).trans
    (expectation_residue_product m k c fun a => thi_100 fun ω => P (Z ω) a)

theorem exists_indep_uniform_split (hk : q / m = k) {X : characteristic_locus → ZMod q} {Z : characteristic_locus → Δ} (hX : siegel_uniformization_1 X)
    (hi : Indep X Z) : ∃ (E : characteristic_locus → ZMod m) (K : characteristic_locus → ZMod k), siegel_uniformization_1 (exi_114 E K) ∧
      Indep (exi_114 E K) Z ∧ thi_100 (fun ω => ((X ω).val : ℤ) ≠ (E ω).val + m * (K ω).val) ≤ m / q := by
  classical
  have hN : m * k ≤ q := hk ▸ Nat.mul_div_le q m
  have hm := NeZero.pos m
  have := NeZero.ne (q : ℝ); have := NeZero.ne (m : ℝ); have := NeZero.ne (k : ℝ)
  let d : ℕ → ZMod m × ZMod k := fun n => (n, (n / m : ℕ))
  have hd : ∀ n < m * k, (d n).1.val + m * (d n).2.val = n := fun n hn => by
    simp [d, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hn), Nat.mod_add_div]
  have hc : ∀ c : ZMod m × ZMod k, c.1.val + m * c.2.val < m * k ∧ d (c.1.val + m * c.2.val) = c :=
    fun c => ⟨by nlinarith [ZMod.val_lt c.1, ZMod.val_lt c.2], by
      simp [d, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt c.1)]⟩
  obtain ⟨U, hU, h_loc_24473⟩ := exists_independent_subset_rank_bound (ZMod m × ZMod k) (hX.1.exi_114 hi.2.1)
  let W : characteristic_locus → ZMod m × ZMod k := fun ω => if (X ω).val < m * k then d (X ω).val else U ω
  have hS : Loc fun ω => (X ω).val < m * k := hX.1.comp fun x => x.val < m * k
  have hW : Loc W := (hX.1.exi_114 hU.1).comp fun p => if p.1.val < m * k then d p.1.val else p.2
  have hcard : (Fintype.card (ZMod m × ZMod k) : ℝ) = m * k := by simp
  have h₁ : ∀ (B : Δ → Prop) c, thi_100 (fun ω => W ω = c ∧ B (Z ω) ∧ (X ω).val < m * k) =
      thi_100 (fun ω => B (Z ω)) / q := fun B c => by
    rw [frame_matrix_congr (B := fun ω => X ω = ((c.1.val + m * c.2.val : ℕ) : ZMod q) ∧ B (Z ω)) fun ω => ?_,
      independent_expectation_mul hi (· = _) B, hX.2, ZMod.card, one_div_mul_eq_div]
    have e := ZMod.val_natCast_of_lt (n := q) ((hc c).1.trans_le hN)
    constructor
    · rintro ⟨rfl, hB, h⟩
      simp only [W, h, ite_true, hd _ h, ZMod.natCast_zmod_val, hB, and_self]
    · rintro ⟨e', hB⟩
      simp only [W, e', e, (hc c).1, ite_true, (hc c).2, hB, and_self]
  have h₂ : ∀ (B : Δ → Prop) c, thi_100 (fun ω => W ω = c ∧ B (Z ω) ∧ ¬(X ω).val < m * k) =
      thi_100 (fun ω => B (Z ω) ∧ ¬(X ω).val < m * k) / (m * k) := fun B c => by
    rw [frame_matrix_congr (B := fun ω => U ω = c ∧ B (exi_114 X Z ω).2 ∧ ¬(exi_114 X Z ω).1.val < m * k)
      fun ω => by by_cases h : (X ω).val < m * k <;> simp [W, h],
      independent_expectation_mul h_loc_24473 (· = c) fun p => B p.2 ∧ ¬p.1.val < m * k, hU.2, hcard, one_div_mul_eq_div]
  have h₃ : ∀ B : Δ → Prop, thi_100 (fun ω => B (Z ω) ∧ (X ω).val < m * k) =
      m * k * (thi_100 (fun ω => B (Z ω)) / q) := fun B => by
    rw [← sum_fiber_measure_eq (A := fun ω => B (Z ω) ∧ (X ω).val < m * k) hW
      ((hi.2.1.exi_114 hX.1).comp fun p => B p.1 ∧ p.2.val < m * k) (s := .univ)
      fun _ _ => Finset.mem_univ _]
    simp only [h₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have key : ∀ (B : Δ → Prop) c, thi_100 (fun ω => W ω = c ∧ B (Z ω)) =
      thi_100 (fun ω => B (Z ω)) / (m * k) := fun B c => by
    have e := frame_mass_partition (fun ω => B (Z ω)) hS
    rw [frame_mass_partition _ hS]
    simp only [and_assoc, h₁, h₂]
    rw [show thi_100 (fun ω => B (Z ω) ∧ ¬(X ω).val < m * k) =
      thi_100 (fun ω => B (Z ω)) - m * k * (thi_100 (fun ω => B (Z ω)) / q) by linarith [h₃ B]]
    field_simp
    ring
  have hu : ∀ c, thi_100 (fun ω => W ω = c) = 1 / (m * k) := fun c => by
    simpa [uniform_probability_true] using key (fun _ => True) c
  refine ⟨fun ω => (W ω).1, fun ω => (W ω).2, ⟨hW, fun c => (hu c).trans (by rw [hcard])⟩,
    ⟨hW, hi.2.1, fun c z => (key (· = z) c).trans (by rw [hu c]; ring)⟩, ?_⟩
  have e := frame_mass_partition (fun _ => True) hS
  have h₄ := h₃ fun _ => True
  simp only [true_and, uniform_probability_true] at e h₄
  have hq' : (q : ℝ) ≤ m * k + m := by
    exact_mod_cast (hk ▸ Nat.lt_mul_div_succ q hm).le.trans_eq (by ring)
  refine (event_functional_mono (B := fun ω => ¬(X ω).val < m * k) fun ω hb h => hb (by
    simp only [W, h, ite_true]; exact_mod_cast (hd _ h).symm)).trans ?_
  calc _ = (1 : ℝ) - m * k * (1 / q) := by linarith
    _ = ((q : ℝ) - m * k) / q := by field_simp
    _ ≤ m / q := by gcongr; linarith

theorem exists_subquotient_order_hom (hm : m ≤ q) {X : characteristic_locus → ZMod q} {Z : characteristic_locus → Δ} (hX : siegel_uniformization_1 X) (hi : Indep X Z) :
    ∃ E : characteristic_locus → ZMod m, siegel_uniformization_1 E ∧ Indep E Z ∧ thi_100 (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hu, hi', h⟩ := exists_indep_uniform_split (k := q / m) rfl hX hi
  refine ⟨E, siegel_uniformization_fst_of_prod_1 hu, hi'.mono (observable_relation_prime_power_zero_one E K) (random_variable_relation_refl Z),
    h.trans' (event_functional_mono fun ω hE e => hE ?_)⟩
  simpa using (congrArg (Int.cast : ℤ → ZMod m) e).symm

theorem exists_siegel_uniformization_1 {Q : ℕ} [NeZero Q] (hk : q / Q = k) {X : characteristic_locus → ZMod q} {Y : characteristic_locus → ZMod r}
    (h : siegel_uniformization_1 (exi_114 X Y)) : ∃ (E : characteristic_locus → ZMod Q) (Y' : characteristic_locus → ZMod r) (K : characteristic_locus → ZMod k),
      siegel_uniformization_1 (exi_114 E Y') ∧ siegel_uniformization_1 K ∧ Indep K (exi_114 E Y') ∧
      thi_100 (fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val) ≤
        Q / q + k / r ∧
      thi_100 (fun ω => ((Y' ω).val : ℤ) ≠ (Y ω).val + (K ω).val) ≤ k / r := by
  obtain ⟨-, hY, hXY⟩ := uniform_pair_iff.1 h
  obtain ⟨E, K, hu, hi, h₁⟩ := exists_indep_uniform_split hk (siegel_uniformization_fst_of_prod_1 h) hXY
  obtain ⟨hE, hK, h_loc_3842⟩ := uniform_pair_iff.1 hu
  obtain ⟨hY', hi'⟩ := hi.symm.finite_polynomial_system_estimate hY fun p => Equiv.addRight (((p.2.val : ℤ)) : ZMod r)
  have ope_100 : ∀ {Γ Θ : Type} (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Θ), observable_relation (exi_114 Z Z') (exi_114 Z' Z) :=
    fun _ _ _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have h₂ := measure_lift_add_error_le hY (hi.symm.mono (random_variable_relation_refl Y) (observable_relation_comp_1 _ fun p => (p.2.val : ℤ)))
    (b := k) fun ω => by rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast (ZMod.val_lt _).le
  refine ⟨E, _, K, uniform_pair_iff.2 ⟨hE, hY', (hi'.mono (random_variable_relation_refl _) (observable_relation_prime_power_zero_one E K)).symm⟩, hK,
    ((hi'.mono (random_variable_relation_refl _) (ope_100 _ _)).indep_pair_reassoc h_loc_3842.symm).2.mono (random_variable_relation_refl K) (ope_100 _ _),
    (measure_le_add_of_cover fun ω hB hC e => e (by
      rw [not_not] at hB hC; simp only [Equiv.coe_addRight] at hC ⊢
      linear_combination hB - (Q : ℤ) * hC)).trans (add_le_add h₁ h₂), h₂⟩

section parameter_pair_condition
variable {A B Q : ℕ} [NeZero Q] {X : characteristic_locus → ZMod (2 * A + 1)} {Y : characteristic_locus → ZMod (2 * B + 1)}

open Classical in
theorem interval_probability_error_bound (hk : (2 * A + 1) / Q = k) (h : siegel_uniformization_1 (exi_114 X Y)) {M : ℕ} (h₁ : Q * B ≤ M)
    (h₂ : M ≤ Q * B + Q) (S : Set ℤ) :
    |thi_100 (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, if a ∈ S then (1 : ℝ) else 0| ≤
      Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ) + (2 * A + 3 * Q + 1) / (M + 1) := by
  obtain ⟨E, Y', K, hu, -, -, h₃, -⟩ := exists_siegel_uniformization_1 hk h
  have e := residue_probability_eq_average hu (indep_const_of_loc hu.1) (-(A + Q * B) : ℤ) fun _ a => a ∈ S
  have hb := expectation_interval_difference (A := A) (f := fun a => if a ∈ S then (1 : ℝ) else 0)
    (NeZero.pos Q) h₁ h₂ (fun a => by split_ifs <;> norm_num) fun a => by split_ifs <;> norm_num
  rw [← Finset.expect_congr rfl fun a _ => show thi_100 (fun _ => a ∈ S) = _ from by
    split_ifs with ha <;> simp [ha, uniform_probability_true, measure_eq_zero_of_forall_not_1], ← e] at hb
  have := abs_prob_sub_le_prob_ne (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ))
    (fun ω => (E ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ)) (· ∈ S)
  rw [frame_matrix_congr (B := fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val)
    fun ω => not_congr ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩] at this
  exact (abs_sub_le _ _ _).trans (add_le_add (this.trans h₃) hb)

theorem exists_residue_coupling (hk : (2 * A + 1) / Q = k) (hm : m ≤ k) (h : siegel_uniformization_1 (exi_114 X Y)) :
    ∃ E : characteristic_locus → ZMod m, siegel_uniformization_1 E ∧ Indep E (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ)) ∧
      thi_100 (fun ω => E ω ≠ (((Y ω).val - B : ℤ) : ZMod m)) ≤
        m / k + k / (2 * B + 1 : ℕ) + 2 * (Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ)) := by
  obtain ⟨E₀, Y', K, -, hK, hi, h₁, h₂⟩ := exists_siegel_uniformization_1 hk h
  obtain ⟨E₁, h_loc_9427, hi₁, h₃⟩ := exists_subquotient_order_hom hm hK hi
  obtain ⟨hE, h_lt_860⟩ := hi₁.finite_polynomial_system_estimate h_loc_9427 fun p => Equiv.subLeft (((p.2.val : ℤ) - B : ℤ) : ZMod m)
  obtain ⟨E, hle_121, h_arg_3173, h₄⟩ := exists_independent_coupling
    (L := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ))
    (L' := fun ω => (E₀ ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ))
    (V := fun ω => (((Y ω).val - B : ℤ) : ZMod m))
    (h.1.comp fun p : ZMod (2 * A + 1) × ZMod (2 * B + 1) =>
      ((p.1.val : ℤ) - A + Q * ((p.2.val : ℤ) - B)))
    ((uniformization_right h).1.comp fun y : ZMod (2 * B + 1) =>
      (((y.val : ℤ) - B : ℤ) : ZMod m)) hE
    (h_lt_860.mono (random_variable_relation_refl _) (observable_relation_comp_1 _
      fun p : ZMod Q × ZMod (2 * B + 1) => (p.1.val + Q * p.2.val + (-(A + Q * B)) : ℤ)))
  have h₅ := (measure_le_add_of_cover (A := fun ω => Equiv.subLeft
    ((((exi_114 E₀ Y' ω).2.val : ℤ) - B : ℤ) : ZMod m) (E₁ ω) ≠ (((Y ω).val - B : ℤ) : ZMod m))
    fun ω hB hC e => e (by
      rw [not_not] at hB hC; simp only [Equiv.subLeft_apply, hB, hC]
      push_cast; ring)).trans (add_le_add h₃ h₂)
  have hL := (frame_matrix_congr (A := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ≠
      (E₀ ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ))
    (B := fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E₀ ω).val + Q * (Y' ω).val) fun ω =>
    not_congr ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩).trans_le h₁
  exact ⟨E, hle_121, h_arg_3173, by linarith⟩

theorem shear_probability_error_le (h : siegel_uniformization_1 (exi_114 X Y)) (v : ℤ) : ∃ g : residue_coordinate_space,
    thi_100 (fun ω => prime_power_lift_condition_reindex g (fun ω => (((X ω).val - A : ℤ), ((Y ω).val - B : ℤ))) ω ≠
      (((X ω).val - A + v * ((Y ω).val - B) : ℤ), ((Y ω).val - B : ℤ))) ≤
        |(v : ℝ)| * B / (2 * A + 1 : ℕ) := by
  obtain ⟨hX, hY, hi⟩ := uniform_pair_iff.1 h
  obtain ⟨hX', hi'⟩ := hi.finite_polynomial_system_estimate hX fun y => Equiv.addRight (((v * ((y.val : ℤ) - B)) : ℤ) : ZMod _)
  have hu := uniform_pair_iff.2 ⟨hX', hY, hi'⟩
  obtain ⟨g, hg⟩ := conj' h.1 hu.1 (uniformizations_equivalent h hu)
  refine ⟨g, (measure_lift_add_error_le hX (V := fun ω => v * ((Y ω).val - B))
    (hi.mono (random_variable_relation_refl X) (observable_relation_comp_1 Y fun y => v * ((y.val : ℤ) - B))) fun ω => ?_).trans'
    (event_functional_mono fun ω hω e => hω ?_)⟩
  · have hy : ((Y ω).val : ℝ) ≤ 2 * B := by exact_mod_cast Nat.lt_succ_iff.1 (ZMod.val_lt (Y ω))
    push_cast; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [(Y ω).val.cast_nonneg (α := ℝ)],
      by linarith⟩) (abs_nonneg _)
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj (congrFun hg _)
    simp only [prime_power_lift_condition_reindex, Function.comp_apply] at e₁ e₂ ⊢; rw [e₁, e₂, Equiv.coe_addRight]
    exact Prod.ext (by linear_combination e) rfl

end parameter_pair_condition

end Ari_102.PrimeLocalAnalysis.ResidueSums
