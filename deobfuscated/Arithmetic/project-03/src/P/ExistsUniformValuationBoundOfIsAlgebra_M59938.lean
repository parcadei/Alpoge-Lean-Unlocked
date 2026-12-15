module

public import P.MonotoneTensorFunctionalComparison_M20778
public import P.EnergyGapLePerturbedNormSq_M16933
import P.SquareCornerBoundsOfSectionBound_M98293
import P.GenericPointDegreeComparison_M77172

@[expose] public section

open Finset Filter Topology

namespace Ari_102

open finite_index_family_2

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {X Y : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def MonotoneTensorFunctional.tensor_functional_bound {P : Type} (F : MonotoneTensorFunctional P) (x : (∀ v, X v) → ℚ) (y : Λ → P) (s H c : ℝ) : Prop :=
  ∃ᶠ l : ℕ in atTop, ∀ θ : ℝ, ∃ (D : (∀ v, Fin l → X v) → ℚ) (Z : (∀ v, Fin l → X v) → ℤ),
    (∀ z, |θ * exists_uniform_valuation_bound_of_is_algebraic l x z - D z - Z z| ≤ Real.exp (-c * l)) ∧ (∀ z, |(D z : ℝ)| ≤ Real.exp (H * l)) ∧
      F.val (is_term_eval_section D y) ≤ s * l

private theorem marked_label_weight_power (Q : Type) [DecidableEq Q] (l : ℕ) : exists_uniform_valuation_bound_of_is_algebraic l (marked_label_weight_1 Q) = marked_label_weight_1 (Fin l → Q) := by
  funext z
  simp only [exists_uniform_valuation_bound_of_is_algebraic, marked_label_weight_1, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff]
  exact if_congr forall_comm rfl rfl

private theorem marked_label_double_block_bounds (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.integral_growth_condition_1 → ∀ s : ℝ,
      F.SquareCornerBounds (marked_label_weight_1 Q) double_block_index (1 / 2) (1 / (Fintype.card Q : ℝ) ^ 6) ((Fintype.card Q : ℝ) ^ K) s →
      8 * ((4 - ε) * Real.log (Fintype.card Q)) ≤ s := by
  obtain ⟨q₀, hq₀⟩ := exists_marked_weight_approximation K ε hε
  refine ⟨q₀, fun Q _ _ hQ F hF s ⟨D, Z, h1, h2, h3⟩ => ?_⟩
  obtain ⟨G, hG, orbit_height⟩ := F.exists_dominated_flat (fun p => !₂[0, -3] + (8 : ℝ) • p) (c := 8) (by norm_num) fun p q => by
    rw [dist_add_left, dist_smul₀]
    norm_num
  have hpos : (fun p : double_block_equiv => !₂[0, -3] + (8 : ℝ) • p) ∘ marked_block_equiv = double_block_index := funext fun l => by
    ext i
    by_cases hi : i = l.1 <;> cases hl : l.2 <;> simp [marked_block_equiv, double_block_index, hi, hl]
  have com_102 := hG (is_term_eval_section D marked_block_equiv)
  rw [MonotoneTensorFunctional.pullback_val_eval, hpos] at com_102
  have := hq₀ Q hQ G (orbit_height _ hF) D Z (fun z => by simpa only [one_div_mul_eq_div] using h1 z) h2
  linarith

private theorem integral_tensor_product_estimate (F : Flat) (pos : Λ → double_block_equiv) (e : MarkedLabel → Λ) {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ} (hb : Integral b) {B s H c η acc : ℝ} {l J : ℕ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hη : 0 ≤ η) (blo_104 : (J : ℝ) ≤ Real.exp (η * l))
    (h : finite_assignment_approximation (1 / 2) acc J (exists_uniform_valuation_bound_of_is_algebraic l (push e (marked_label_weight_1 Q))) (exists_uniform_valuation_bound_of_is_algebraic l (exists_bounded_integer_kernel_generators x b)))
    (ha : ∀ θ, F.SquareCornerBounds (exists_uniform_valuation_bound_of_is_algebraic l x) pos θ (Real.exp (-c * l)) (Real.exp (H * l)) (s * l)) :
    F.SquareCornerBounds (marked_label_weight_1 (Fin l → Q)) (pos ∘ e) (1 / 2) (acc + Real.exp ((η + 3 * B - c) * l))
      (Real.exp ((η + 3 * B + H) * l)) ((s + F.val (is_term_eval_section b pos) + F.g pos * η) * l) := by
  have hcard := FiniteIntegralSums.card_function_pairs_le_exp hX hY l
  have exh_100 : Real.log J ≤ η * l := by
    rcases J.eq_zero_or_pos with rfl | h_loc_16021
    · simpa using mul_nonneg hη l.cast_nonneg
    · exact (Real.log_le_iff_le_exp (Nat.cast_pos.2 h_loc_16021)).2 blo_104
  have h_le_7551 : ∀ a : ℝ, J * (Fintype.card (∀ v, Fin l → X v × Y v) * (Real.exp (a * l) * Real.exp B ^ l)) ≤
      Real.exp ((η + 3 * B + a) * l) := fun a => by
    calc _ ≤ Real.exp (η * l) * (Real.exp (2 * B * l) * (Real.exp (a * l) * Real.exp B ^ l)) := by gcongr
      _ = _ := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf
  have h1 := MonotoneTensorFunctional.SquareCornerBounds.square_corner_bounds_sum_1 h fun θ => (ha θ).configuration_weight_shift hb hb'
  have h2 := h1.fg_adjoin_and_is_transcendence_basis (S := push e (marked_label_weight_1 (Fin l → Q))) (fun _ w i change_box_modulus => w change_box_modulus i) fun z => by
    rw [← marked_label_weight_power]
    rfl
  refine (h2.square_corner_bounds_of_push e fun _ _ => Classical.arbitrary Q).mono ?_ (h_le_7551 H) ?_
  · simpa only [sub_eq_add_neg] using add_le_add_right (h_le_7551 (-c)) acc
  · linarith [mul_le_mul_of_nonneg_left exh_100 (F.g_nonneg_1 pos)]

theorem Flat.subst (F : Flat) (hF : F.integral_growth_condition_1) (pos : Λ → double_block_equiv) (e : MarkedLabel → Λ) (he : ∀ l, pos (e l) = double_block_index l)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nontrivial Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ}
    (hb : Integral b) (h : tensor_growth_comparison GrowthScale.finite_bound_of_height_and_encoding (push e (marked_label_weight_1 Q)) (exists_bounded_integer_kernel_generators x b)) {B s H c : ℝ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hQ : Real.log (Fintype.card Q) ≤ B) (hc : 10 * B ≤ c)
    (ha : F.tensor_functional_bound x pos s H c) : 32 * Real.log (Fintype.card Q) ≤ s + F.val (is_term_eval_section b pos) := by
  have h_le_3344 : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.one_lt_card
  have h_loc_5194 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : Real.log 2 ≤ Real.log (Fintype.card Q) := Real.log_le_log two_pos h_le_3344
  have hg := F.g_nonneg_1 pos
  have key : ∀ η, 0 < η → η ≤ Real.log 2 / 2 →
      8 * ((4 - η) * Real.log (Fintype.card Q)) ≤ s + F.val (is_term_eval_section b pos) + F.g pos * η := fun η hη complex_coordinates => by
    obtain ⟨q₀, hq₀⟩ := marked_label_double_block_bounds (|η + 3 * B + H| / Real.log 2) η hη
    obtain ⟨n₀, -, hn₀⟩ := h η hη
    obtain ⟨l, hl, exc_100, hlq, hln⟩ := (ha.and_eventually ((eventually_ge_atTop 2).and ((eventually_ge_atTop q₀).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (n₀ (7 * B + 1)))))).exists
    obtain ⟨J, blo_104, hrel⟩ := hn₀ (7 * B + 1) (by linarith) l hln (1 / 2)
    have h_loc_11107 : (2 : ℝ) ≤ l := by exact_mod_cast exc_100
    have hcard : (Fintype.card (Fin l → Q) : ℝ) = Real.exp (Real.log (Fintype.card Q) * l) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
      simp
    have h_loc_19040 := integral_tensor_product_estimate F pos e hb hX hY hb' hη.le blo_104 hrel hl
    rw [show pos ∘ e = double_block_index from funext he] at h_loc_19040
    have h_loc_3471 := hq₀ (Fin l → Q) ?_ F hF _ (h_loc_19040.mono ?_ ?_ le_rfl)
    · rw [hcard, Real.log_exp] at h_loc_3471
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < l)
      linarith
    · rw [Fintype.card_fun, Fintype.card_fin]
      exact hlq.trans (Nat.lt_pow_self Fintype.one_lt_card).le
    ·
      have h_loc_2946 : ∀ a : ℝ, a ≤ η - 7 * B → Real.exp (a * l) ≤ 1 / (Fintype.card (Fin l → Q) : ℝ) ^ 6 / 2 := by
        intro a ha
        rw [hcard, ← Real.exp_nat_mul, one_div, ← Real.exp_neg, ← Real.exp_log two_pos, ← Real.exp_sub,
          Real.exp_le_exp]
        push_cast
        have h1 : (a + 6 * Real.log (Fintype.card Q)) * l ≤ -(Real.log 2 / 2) * l := by gcongr; linarith
        nlinarith
      linarith [h_loc_2946 (-(7 * B + 1)) (by linarith), h_loc_2946 (η + 3 * B - c) (by linarith)]
    · rw [hcard, ← Real.exp_mul, Real.exp_le_exp, mul_right_comm]
      gcongr
      refine (le_abs_self _).trans ?_
      rw [← mul_div_assoc, le_div_iff₀ h_loc_5194, mul_comm]
      gcongr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hA : 0 < 8 * Real.log (Fintype.card Q) + F.g pos := by linarith
  have h1 := key (min (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos))) (by positivity) (min_le_left ..)
  have h2 := (le_div_iff₀ hA).1 (min_le_right (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos)))
  linarith

private theorem eventually_le_mul_of_tendsto_at_top (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, A ≤ ε * m :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop A

theorem Flat.flat_support_bound.tensor_functional_bound_of_prime_set {F : Flat} {x : IsCompatibleSplitIndex double_block_equiv} {S : Finset ℕ} {s H c : ℝ}
    (h : F.flat_support_bound x S s H c) (hx : Integral x.T) (hS : ∀ p ∈ S, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    F.tensor_functional_bound x.T x.y (max s 0 + ε) (H + ε) c := by
  refine (Frequently.and_eventually h ((eventually_le_mul_of_tendsto_at_top (Real.log #S) hε).and
    (eventually_le_mul_of_tendsto_at_top (F.g x.y * Real.log #S) hε))).mono ?_
  rintro m ⟨⟨b, w, hw, height_bound_prod⟩, hS1, hS2⟩ θ
  have hs0 : 0 ≤ max s 0 * m := mul_nonneg (le_max_right ..) m.cast_nonneg
  have key := MonotoneTensorFunctional.SquareCornerBounds.simultaneous_integral_congruences (F := F.toMonotoneTensorFunctional) (y := x.y) (δ := Real.exp (-c * m)) S (q := fun p => p ^ b p)
    (fun p hp => pow_pos (hS p hp).pos _)
    (fun p hp p' hp' eva_108 => Nat.coprime_pow_primes _ _ (hS p hp) (hS p' hp') eva_108) (hx.exists_uniform_valuation_bound_of_is_algebraic m)
    (fun p hp z => by simpa only [Nat.cast_pow] using (hw p hp).2.2.1 z) (fun p hp => (hw p hp).2.1) hs0
    (fun p hp => ?_) (fun z => ?_) θ
  · refine key.mono le_rfl ?_ (by linarith)
    rw [add_mul, Real.exp_add, mul_comm]
    gcongr
    exact (Real.le_exp_log _).trans (Real.exp_le_exp.2 hS1)
  · by_cases h0 : w p = 0
    · rwa [h0, F.zero]
    · exact ((hw p hp).2.2.2 h0).trans (mul_le_mul_of_nonneg_right (le_max_left ..) m.cast_nonneg)
  · rw [neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
    simpa only [Nat.cast_pow] using height_bound_prod z

theorem MonotoneTensorFunctional.tensor_functional_bound.exists_algebraically_closed_lift {P : Type} {F : MonotoneTensorFunctional P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c : ℝ}
    (h : F.tensor_functional_bound x y s H c) (A : ∀ v, Finset (X v)) :
    F.tensor_functional_bound (fun z : ∀ v, A v => x fun v => z v) y s H c :=
  Frequently.mono h fun _ hl θ => MonotoneTensorFunctional.SquareCornerBounds.fg_adjoin_and_is_transcendence_basis (hl θ) (fun _ w i => w i) fun _ => rfl

theorem MonotoneTensorFunctional.tensor_functional_bound.move {P : Type} {F : MonotoneTensorFunctional P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c N r : ℝ}
    (h : F.tensor_functional_bound x y s H c) (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (y' : Λ → P) (hr : 0 ≤ r)
    (hy : ∀ v, F.d (y v) (y' v) ≤ r) : F.tensor_functional_bound x y' (s + r * N) H c :=
  Frequently.mono h fun l hl θ =>
    (MonotoneTensorFunctional.SquareCornerBounds.move (hl θ) (FiniteIntegralSums.sum_log_card_function_le hN l) y' hr hy).mono le_rfl le_rfl (le_of_eq (by ring))

theorem MonotoneTensorFunctional.tensor_functional_bound.push {P Λ' : Type} [Fintype Λ'] [DecidableEq Λ'] {F : MonotoneTensorFunctional P} {x : (∀ v, X v) → ℚ}
    (f : Λ → Λ') {y : Λ' → P} {s H c : ℝ} (h : F.tensor_functional_bound x (y ∘ f) s H c) :
    F.tensor_functional_bound (Ari_102.push f x) y s H c :=
  Frequently.mono h fun _ hl θ => MonotoneTensorFunctional.SquareCornerBounds.square_corner_bounds_reindex f (hl θ) (fun v w i => w i v) fun _ => rfl

theorem MonotoneTensorFunctional.tensor_functional_bound.exists_uniform_valuation_bound_of_is_algebraic {P : Type} {F : MonotoneTensorFunctional P} {x : (∀ v, X v) → ℚ} (hx : Integral x) {y : Λ → P} {s H c : ℝ}
    (h : F.tensor_functional_bound x y s H c) {ϱ : ℕ} (h_loc_1054 : 0 < ϱ) {ε : ℝ} (hε : 0 < ε) :
    F.tensor_functional_bound (Ari_102.exists_uniform_valuation_bound_of_is_algebraic ϱ x) y (ϱ * s + ε) (ϱ * H + ε) (ϱ * c - ε) := by
  obtain ⟨A, hA, hxA⟩ := FiniteIntegralSums.exists_uniform_exp_bound x
  set K := ϱ * (|s| + |H| + |c| + A + F.val (is_term_eval_section x y)) with hK
  obtain ⟨L₀, h_lt_952⟩ := eventually_atTop.1 (eventually_le_mul_of_tendsto_at_top K hε)
  refine frequently_atTop.2 fun L => ?_
  obtain ⟨m, hm, h_loc_19040⟩ := frequently_atTop.1 h (max L L₀ * ϱ)
  obtain ⟨l, r, hr, h_loc_16964⟩ : ∃ l r, r ≤ ϱ ∧ m + r = l * ϱ :=
    ⟨m / ϱ + 1, ϱ - m % ϱ, Nat.sub_le .., by
      have := Nat.mod_lt m h_loc_1054
      have := Nat.div_add_mod' m ϱ
      rw [add_mul]
      omega⟩
  have hl : max L L₀ ≤ l := Nat.le_of_mul_le_mul_right (hm.trans (Nat.le.intro h_loc_16964)) h_loc_1054
  have h_le_477 := h_lt_952 l (le_of_max_le_right hl)
  have hm' : (m : ℝ) = l * ϱ - r := eq_sub_of_add_eq (by exact_mod_cast h_loc_16964)
  have hF := F.nonneg_of_invariant_approximation (is_term_eval_section x y)
  have h_le_8202 : r * (|s| + |H| + |c| + A + F.val (is_term_eval_section x y)) ≤ K := by
    rw [hK]
    gcongr
  have h_loc_8010 : ∀ a : ℝ, a ≤ |s| + |H| + |c| + A + F.val (is_term_eval_section x y) → r * a ≤ ε * l := fun a ha =>
    (mul_le_mul_of_nonneg_left ha r.cast_nonneg).trans (h_le_8202.trans h_le_477)
  have hs := abs_nonneg s
  have hH := abs_nonneg H
  have hc := abs_nonneg c
  refine ⟨l, le_of_max_le_left hl, fun θ => (MonotoneTensorFunctional.SquareCornerBounds.generic_point_degree_comparison (h_loc_19040 θ) hx hxA h_loc_16964).mono ?_ ?_ ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [h_loc_8010 (c + A) (by linarith [le_abs_self c])]
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [h_loc_8010 (-H + A) (by linarith [neg_le_abs H])]
  · rw [hm']
    linarith [h_loc_8010 (-s + F.val (is_term_eval_section x y)) (by linarith [neg_le_abs s])]

end Ari_102
