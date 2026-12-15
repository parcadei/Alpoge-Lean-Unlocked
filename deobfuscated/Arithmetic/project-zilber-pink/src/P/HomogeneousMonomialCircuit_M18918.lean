module

public import P.Cone_M80103

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeResidueMeasures
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone

section WeightedSequenceRelations

variable {ι : Type} {n : ℕ}

def chart_comparison_of_graded_generators (A : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : ℝ≥0 :=
  ∑ j : Fin n, if m ≤ (j : ℕ) then A (l, j) else 0

theorem count_fiber_intersection_bound (A B : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) :
    chart_comparison_of_graded_generators (A + B) l m = chart_comparison_of_graded_generators A l m + chart_comparison_of_graded_generators B l m := by
  simp only [chart_comparison_of_graded_generators, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem entry_le_tail_bound (A : ι × Fin n → ℝ≥0) (l : ι) {m : ℕ} {j : Fin n} (h : m ≤ j) :
    A (l, j) ≤ chart_comparison_of_graded_generators A l m := by
  simpa [h, chart_comparison_of_graded_generators] using Finset.single_le_sum (f := fun j : Fin n => if m ≤ (j : ℕ) then A (l, j)
    else 0) (fun _ _ => zero_le) (Finset.mem_univ j)

theorem tail_eq_zero_of_vanishing {A : ι × Fin n → ℝ≥0} {l : ι} {m : ℕ}
    (h : ∀ j : Fin n, m ≤ j → A (l, j) = 0) : chart_comparison_of_graded_generators A l m = 0 :=
  Finset.sum_eq_zero fun j _ => by split_ifs with hj; exacts [h j hj, rfl]

variable [DecidableEq ι]

theorem tail_bound_single (l₀ : ι) (j₀ : Fin n) (t : ℝ≥0) (l : ι) (m : ℕ) :
    chart_comparison_of_graded_generators (Pi.single (l₀, j₀) t) l m = if l = l₀ ∧ m ≤ j₀ then t else 0 := by
  rw [chart_comparison_of_graded_generators, Finset.sum_eq_single j₀ (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  by_cases hl : l = l₀ <;> by_cases hm : m ≤ (j₀ : ℕ) <;> simp [Pi.single_apply, hl, hm]

variable [Fintype ι]

private def size (A : ι × Fin n → ℝ≥0) : ℕ := (Finset.univ.filter fun q => A q ≠ 0).card

private theorem split (C : ι × Fin n → ℝ≥0) (q : ι × Fin n) {t : ℝ≥0} (ht : t ≤ C q) :
    C = Pi.single q t + (C - Pi.single q t) ∧ size (C - Pi.single q t) ≤ size C ∧
      (t = C q → C q ≠ 0 → size (C - Pi.single q t) < size C) := by
  have sub : (Finset.univ.filter fun r => (C - Pi.single q t : ι × Fin n → ℝ≥0) r ≠ 0) ⊆
      Finset.univ.filter fun r => C r ≠ 0 := fun r => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h h0 => h (by simp [h0])
  refine ⟨funext fun r => ?_, Finset.card_le_card sub, fun e h0 =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).2 ⟨q, by simpa using h0, by simp [e]⟩)⟩
  by_cases hr : r = q
  · subst hr; simp [add_tsub_cancel_of_le ht]
  · simp [Pi.single_apply, hr]

theorem coordinate_pair_induction (i : ℕ) {P : (ι × Fin n → ℝ≥0) → (ι × Fin n → ℝ≥0) → Prop}
    (add : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B')) (zero : ∀ B, P 0 B)
    (low : ∀ l (j : Fin n) t, (j : ℕ) < i → P (Pi.single (l, j) t) 0)
    (pair : ∀ l (j j' : Fin n) t, (j : ℕ) ≤ j' + i → P (Pi.single (l, j) t) (Pi.single (l, j') t))
    {A B : ι × Fin n → ℝ≥0} (h : ∀ l m, chart_comparison_of_graded_generators A l (m + i) ≤ chart_comparison_of_graded_generators B l m) : P A B := by
  induction hs : size A + size B using Nat.strong_induction_on generalizing A B with
  | _ s ih =>
  by_cases hA : A = 0
  · exact hA ▸ zero B
  obtain ⟨⟨l, j⟩, hq⟩ : ∃ q, A q ≠ 0 := by by_contra! c; exact hA (funext c)
  obtain ⟨k, hk, top⟩ := Finset.exists_max_image (Finset.univ.filter fun k : Fin n => A (l, k) ≠ 0)
    (fun k => (k : ℕ)) ⟨j, by simpa using hq⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk top
  have top' : ∀ k' : Fin n, (k : ℕ) < k' → A (l, k') = 0 := fun k' hk' => by_contra fun c => by
    have := top k' c; omega
  rcases lt_or_ge (k : ℕ) i with hki | hki
  · obtain ⟨e, -, lt⟩ := split A (l, k) le_rfl
    have key := add _ _ _ _ (low l k (A (l, k)) hki) (ih _ (hs ▸ Nat.add_lt_add_right (lt rfl hk) _)
      (B := B) (fun l' m => le_add_self.trans ((count_fiber_intersection_bound _ _ _ _).symm.trans_le (e ▸ h l' m))) rfl)
    rwa [← e, zero_add] at key
  obtain ⟨k', hk', hB⟩ : ∃ k' : Fin n, (k : ℕ) - i ≤ k' ∧ B (l, k') ≠ 0 := by
    by_contra! c
    have := (entry_le_tail_bound A l (le_refl (k : ℕ))).trans (Nat.sub_add_cancel hki ▸ h l ((k : ℕ) - i))
    exact hk (le_antisymm (tail_eq_zero_of_vanishing (fun j hj => c j hj) ▸ this) zero_le)
  obtain ⟨eA, coordinate_row_pairing, h_arg_5551⟩ := split A (l, k) (min_le_left (A (l, k)) (B (l, k')))
  obtain ⟨eB, bilinear_mem_shifted_stage, h_arg_12919⟩ := split B (l, k') (min_le_right (A (l, k)) (B (l, k')))
  set t := min (A (l, k)) (B (l, k'))
  have key := add _ _ _ _ (pair l k k' t (by omega)) (ih _ ?_ (A := A - Pi.single (l, k) t)
    (B := B - Pi.single (l, k') t) (fun l' m => ?_) rfl)
  · rwa [← eA, ← eB] at key
  · rcases min_choice (A (l, k)) (B (l, k')) with e | e
    · exact hs ▸ Nat.add_lt_add_of_lt_of_le (h_arg_5551 e hk) bilinear_mem_shifted_stage
    · exact hs ▸ Nat.add_lt_add_of_le_of_lt coordinate_row_pairing (h_arg_12919 e hB)
  have hm := h l' m
  rw [eA, eB, count_fiber_intersection_bound, count_fiber_intersection_bound, tail_bound_single, tail_bound_single] at hm
  by_cases c1 : l' = l ∧ m + i ≤ k <;> by_cases c2 : l' = l ∧ m ≤ k'
  · rw [if_pos c1, if_pos c2] at hm; exact (add_le_add_iff_left t).1 hm
  · exact absurd ⟨c1.1, by omega⟩ c2
  · have : ¬m + i ≤ k := fun hh => c1 ⟨c2.1, hh⟩
    obtain rfl := c2.1
    rw [tail_eq_zero_of_vanishing fun j' hj' => by simp [top' j' (by omega)]]; exact zero_le
  · rwa [if_neg c1, if_neg c2, zero_add, zero_add] at hm

end WeightedSequenceRelations

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def HomogeneousMonomialCircuit (κ : ZMod (p ^ n)) (x y : ReductionCompatible W n) : Prop :=
  ∀ E E', siegel_uniformization_1 (exi_114 E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem siegel_uniformization_unit_shear {E E' : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E E')) (β : (ZMod (p ^ n))ˣ)
    (κ : ZMod (p ^ n)) : siegel_uniformization_1 (exi_114 (fun ω => β * E ω + κ * E' ω) E') :=
  hE.finite_polynomial_system_estimate fun c => (Units.mulLeft β).trans (Equiv.addRight (κ * c))

theorem uniformization_shear_1 {E E' : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E E')) (κ : ZMod (p ^ n)) :
    siegel_uniformization_1 (exi_114 (fun ω => E ω + κ * E' ω) E') :=
  hE.siegel_uniformization_add_right_function fun c => κ * c

theorem HomogeneousMonomialCircuit.smul {κ : ZMod (p ^ n)} {x y : ReductionCompatible W n} (h : HomogeneousMonomialCircuit κ x y) (t : ℝ≥0) :
    HomogeneousMonomialCircuit κ (fun E => t • x E) fun E => t • y E :=
  fun E E' hE => by rw [← smul_metric_cone_box, ← smul_metric_cone_box, h E E' hE]

theorem HomogeneousMonomialCircuit.mul {κ : ZMod (p ^ n)} {x y : ReductionCompatible W n} (h : HomogeneousMonomialCircuit κ x y) (χ : ZMod (p ^ n)) :
    HomogeneousMonomialCircuit (κ * χ) x y := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have key : ∀ m : ℕ, HomogeneousMonomialCircuit (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => intro E E' _; simp
    | succ m ih =>
      intro E E' hE
      have e : (fun ω => E ω + κ * ((m + 1 : ℕ) : ZMod (p ^ n)) * E' ω) =
          fun ω => E ω + κ * m * E' ω + κ * E' ω := by funext ω; push_cast; ring
      rw [e, h _ _ (uniformization_shear_1 hE (κ * m)), ih E E' hE]
  simpa using key χ.val

theorem HomogeneousMonomialCircuit.congr {κ : ZMod (p ^ n)} {x y x' y' : ReductionCompatible W n} (h : HomogeneousMonomialCircuit κ x y)
    (hx : ∀ E, siegel_uniformization_1 E → x' E = x E) (hy : ∀ E, siegel_uniformization_1 E → y' E = y E) :
    HomogeneousMonomialCircuit κ x' y' := fun E E' hE => by
  rw [hx _ (uniformization_shear_1 hE κ).exists_level_three_translate, hx _ hE.exists_level_three_translate, hy _ hE.snd]; exact h E E' hE

theorem monomial_circuit_one_iff_le {x y : ReductionCompatible W n} : HomogeneousMonomialCircuit 1 x y ↔ Le x y := by simp only [HomogeneousMonomialCircuit, Le, one_mul]

theorem prime_power_character_compatibility {l : ℝ} (T : SubobjectIntervalQuotient D n η l) (i : Fin 2) (χ : ZMod (p ^ n)) {j j' : ℕ}
    (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (T.G j) (T.G j') := by
  have := i.2
  rcases le_or_gt j j' with h_loc_15441 | h_loc_15441
  · rw [← one_mul ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)]
    exact (monomial_circuit_one_iff_le.2 (T.g_mono_of_inseparable_residue_comparison j j' h_loc_15441 hj')).mul _
  · obtain rfl : j = j' + 1 := by omega
    rw [show (i : ℕ) = 1 by omega, pow_one]
    exact HomogeneousMonomialCircuit.mul (fun L L' hL => T.uniformization_compatibility j' (by omega) L L' hL) χ

variable [W.IsDense] (T : ∀ l : Λ, SubobjectIntervalQuotient D n η l) (h : SeparatedPrimeScales p η Λ)

include h

omit T in
theorem cone_sum_compatibility {T : ∀ l : Λ, SubobjectIntervalQuotient D n η l} {E E' : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E E'))
    {x x' y y' : W.M.F} (hx : x ∈ con_100 T E) (hx' : x' ∈ con_100 T E) (hy : y ∈ con_100 T E')
    (hy' : y' ∈ con_100 T E') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  have c := fun {E₀ : characteristic_locus → ZMod (p ^ n)} (h₀ : siegel_uniformization_1 E₀) {z} (hz : z ∈ con_100 T E₀) => polar_and_bounded_of_mem_cone h₀ h hz
  exact (polar_cone_of_indep hE.alg_100 (c hE.exists_level_three_translate hx).1 (c hE.exists_level_three_translate hx').1
    (c hE.exists_level_three_translate ((additive_pairing_cone T hE.exists_level_three_translate h).box _ hx _ hx')).1
    (c hE.exists_level_three_translate hx).2 (c hE.exists_level_three_translate hx').2 (c hE.snd hy).2 (c hE.snd hy').2).2.2.symm

open Classical in
theorem shifted_tail_comparison (i : Fin 2) (χ : ZMod (p ^ n)) {A B : Λ × Fin n → ℝ≥0}
    (hAB : ∀ l m, chart_comparison_of_graded_generators A l (m + i) ≤ chart_comparison_of_graded_generators B l m) :
    HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (reduction_of_interval_quotients T A) (reduction_of_interval_quotients T B) := by
  refine coordinate_pair_induction (i : ℕ)
    (P := fun A B => HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (reduction_of_interval_quotients T A) (reduction_of_interval_quotients T B)) ?_ ?_ ?_ ?_ hAB
  · intro A B A' B' hA hA' E E' hE
    have h1 := uniformization_shear_1 hE ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
    rw [weierstrass_operator_add T h1.exists_level_three_translate h, weierstrass_operator_add T hE.snd h, weierstrass_operator_add T hE.exists_level_three_translate h,
      cone_sum_compatibility h h1 (convex_combination_mem_unit_interval T _ A) (convex_combination_mem_unit_interval T _ A') (convex_combination_mem_unit_interval T _ B) (convex_combination_mem_unit_interval T _ B'),
      hA E E' hE, hA' E E' hE,
      ← cone_sum_compatibility h hE (convex_combination_mem_unit_interval T _ A) (convex_combination_mem_unit_interval T _ A') (convex_combination_mem_unit_interval T _ B) (convex_combination_mem_unit_interval T _ B')]
  · intro B E E' _; rw [valuation_witness_zero, valuation_witness_zero]
  · intro l j t hj E E' _
    rw [interval_reduction_congr T _ (E' := E) fun l' j' eva_108 ω => ?_]
    obtain ⟨-, rfl⟩ : l' = l ∧ j' = j :=
      Prod.mk.inj (by by_contra c; exact eva_108 (by simp [Pi.single_apply, c]))
    rw [show E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω - E ω =
      (p : ZMod (p ^ n)) ^ (i : ℕ) * (χ * E' ω) by ring]
    exact (pow_dvd_pow _ (by omega)).mul_right _
  · intro l j j' t hj
    have := j.2; have := j'.2
    refine ((prime_power_character_compatibility (T l) i χ (j := j + 1) (j' := j' + 1) (by omega) (by omega) (by omega)).smul
      t).congr (fun E hE => ?_) fun E hE => ?_
    · rw [eval_single_eq_coordinate T hE h (l, j) fun q hq => by simp [Pi.single_apply, hq]]; simp
    · rw [eval_single_eq_coordinate T hE h (l, j') fun q hq => by simp [Pi.single_apply, hq]]; simp

theorem interval_quotient_le_refl (a : Λ × Fin n → ℝ≥0) : Le (reduction_of_interval_quotients T a) (reduction_of_interval_quotients T a) :=
  monomial_circuit_one_iff_le.1 (by simpa using shifted_tail_comparison T h 0 1 (A := a) (B := a) fun _ _ => le_rfl)

private def frequency_weight (Λ : Finset ℝ) (n : ℕ) (ϱ : ℝ≥0) : Λ × Fin n → ℝ≥0 :=
  fun q => if (q.2 : ℕ) + 1 = n then ϱ else 0

theorem interval_reduction_le_smul_valuation (a : Λ × Fin n → ℝ≥0) {ϱ : ℝ≥0} (ha : ∀ l, ∑ j, a (l, j) ≤ ϱ) :
    Le (reduction_of_interval_quotients T a) fun E => ϱ • witt_lift_matrix_condition W E := by
  rcases n with _ | k
  · intro E E' _; simp only [show a = 0 from funext fun q => q.2.elim0, valuation_witness_zero]
  have hL : Le (reduction_of_interval_quotients T a) (reduction_of_interval_quotients T (frequency_weight Λ (k + 1) ϱ)) := monomial_circuit_one_iff_le.1 (by
    simpa using shifted_tail_comparison T h 0 1 (A := a) (B := frequency_weight Λ (k + 1) ϱ) fun l m => by
      by_cases hm : m ≤ k
      · refine (Finset.sum_le_sum fun j _ => ?_).trans ((ha l).trans ?_)
        · split_ifs <;> simp
        · simpa [frequency_weight] using entry_le_tail_bound (frequency_weight Λ (k + 1) ϱ) l (j := Fin.last k) hm
      · rw [tail_eq_zero_of_vanishing fun j hj => absurd j.2 (by omega)]; exact zero_le)
  intro E E' hE
  have number_field_polynomial_4 : siegel_uniformization_1 (exi_114 (fun ω => E ω + E' ω) E') := hE.siegel_uniformization_add_right_function fun c => c
  have K := additive_pairing_cone T hE.snd h
  have hc : reduction_of_interval_quotients T (frequency_weight Λ (k + 1) ϱ) E' = prime_power_fiber_scaling_finset_sum Finset.univ fun l => ϱ • (T l).G (k + 1) E' := by
    show prime_power_fiber_scaling_finset_sum Finset.univ
      (fun q : Λ × Fin (k + 1) => frequency_weight Λ (k + 1) ϱ q • (T q.1).G (q.2 + 1) E') = _
    refine (K.sum_character_equiv ⟨fun l => (l, Fin.last k), by intro _ _ e; exact (Prod.mk.inj e).1⟩
      (fun q => K.smul _ _ (scaled_lift_mem_polar_and_bounded T _ _ (by have := q.2.2; omega))) fun q hq => ?_).trans
      (finset_sum_character_congr_1 fun l _ => ?_)
    · have : (q.2 : ℕ) ≠ k := fun e => hq ⟨q.1, Prod.ext rfl (Fin.ext e.symm)⟩
      simp [frequency_weight, this]
    · show (if ((Fin.last k : Fin (k + 1)) : ℕ) + 1 = k + 1 then ϱ else 0) • _ = _
      rw [if_pos (by simp)]; rfl
  have hF : ϱ • witt_lift_matrix_condition W E' = reduction_of_interval_quotients T (frequency_weight Λ (k + 1) ϱ) E' ⊞₂ ϱ • cutoff_reduction D (k + 1) η Λ E' := by
    rw [hc, ← sum_components_add_cutoff T hE.snd h, smul_metric_cone_box, smul_finset_sum_character]
  have hr : ϱ • cutoff_reduction D (k + 1) η Λ E' ∈ con_100 T E' := K.smul _ _ ⟨_, .gen .com_108⟩
  have evr_100 := cone_sum_compatibility h number_field_polynomial_4 (convex_combination_mem_unit_interval T _ a) (additive_pairing_cone T number_field_polynomial_4.exists_level_three_translate h).zero
    (convex_combination_mem_unit_interval T E' (frequency_weight Λ (k + 1) ϱ)) hr
  have blm_100 := cone_sum_compatibility h hE (convex_combination_mem_unit_interval T _ a) (additive_pairing_cone T hE.exists_level_three_translate h).zero
    (convex_combination_mem_unit_interval T E' (frequency_weight Λ (k + 1) ϱ)) hr
  simp only [box_zero_eq_top, zero_box_add_1] at evr_100 blm_100
  beta_reduce; rw [hF, evr_100, hL E E' hE, ← blm_100]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeResidueMeasures
