module

public import P.MonotoneTensorFunctionalComparison_M20778
public import P.EnergyGapLePerturbedNormSq_M16933
import P.SquareCornerBoundsOfSectionBound_M98293
import P.GenericPointDegreeComparison_M77172

@[expose] public section

open Finset Filter Topology

namespace Ari_102

open finite_index_family_2

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {X Y : Λ → Type} [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

def MonotoneTensorFunctional.tensor_functional_bound {P : Type} (F : MonotoneTensorFunctional P) (x : (∀ v, X v) → ℚ) (y : Λ → P) (s H c : ℝ) : Prop :=
  ∃ᶠ l : ℕ in atTop, ∀ θ : ℝ, ∃ (D : (∀ v, Fin l → X v) → ℚ) (Z : (∀ v, Fin l → X v) → ℤ),
    (∀ z, |θ * exists_uniform_valuation_bound_of_is_algebraic l x z - D z - Z z| ≤ Real.exp (-c * l)) ∧ (∀ z, |(D z : ℝ)| ≤ Real.exp (H * l)) ∧
      F.val (is_term_eval_section D y) ≤ s * l

private theorem marked_label_weight_power (Q : Type) [DecidableEq Q] (l : ℕ) :
    exists_uniform_valuation_bound_of_is_algebraic l (marked_label_weight_1 Q) = marked_label_weight_1 (Fin l → Q) := by
  funext z
  simp only [exists_uniform_valuation_bound_of_is_algebraic, marked_label_weight_1, funext_iff]
  rw [Finset.prod_ite_zero]
  simp [forall_comm]

private theorem marked_label_double_block_bounds (K ε : ℝ) (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q], q₀ ≤ Fintype.card Q → ∀ F : Flat, F.integral_growth_condition_1 →
    ∀ s : ℝ,
      F.SquareCornerBounds (marked_label_weight_1 Q) double_block_index (1 / 2) (1 / (Fintype.card Q : ℝ) ^ 6) ((Fintype.card Q : ℝ) ^ K) s →
      8 * ((4 - ε) * Real.log (Fintype.card Q)) ≤ s := by
  obtain ⟨q₀, hq⟩ := exists_marked_weight_approximation K ε hε
  refine ⟨q₀, fun Q _ _ hQ F hF s hN => ?_⟩
  obtain ⟨D, Z, analytic_continuity_21, hD, hs⟩ := hN
  obtain ⟨G, hG, h_measurable_43⟩ := F.exists_dominated_flat (fun p => !₂[0, -3] + (8 : ℝ) • p) (c := 8) (by norm_num)
    fun p q => by simp [dist_smul₀]
  have h1 := hq Q hQ G (h_measurable_43 _ hF) D Z (fun z => by simpa [div_eq_inv_mul] using analytic_continuity_21 z) hD
  have h2 : (fun p => !₂[0, -3] + (8 : ℝ) • p) ∘ marked_block_equiv = double_block_index := by
    funext l; ext i; simp [double_block_index, marked_block_equiv, EuclideanSpace.single_apply]
  have h3 := hG (is_term_eval_section D marked_block_equiv)
  rw [MonotoneTensorFunctional.pullback_val_eval, h2] at h3
  linarith

private theorem integral_tensor_product_estimate (F : Flat) (pos : Λ → double_block_equiv) (e : MarkedLabel → Λ) {Q : Type} [Fintype Q]
    [DecidableEq Q] [Nonempty Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ} (hb : Integral b)
    {B s H c η acc : ℝ} {l J : ℕ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hη : 0 ≤ η) (blo_104 : (J : ℝ) ≤ Real.exp (η * l))
    (h : finite_assignment_approximation (1 / 2) acc J (exists_uniform_valuation_bound_of_is_algebraic l (push e (marked_label_weight_1 Q))) (exists_uniform_valuation_bound_of_is_algebraic l (exists_bounded_integer_kernel_generators x b)))
    (ha : ∀ θ, F.SquareCornerBounds (exists_uniform_valuation_bound_of_is_algebraic l x) pos θ (Real.exp (-c * l)) (Real.exp (H * l)) (s * l)) :
    F.SquareCornerBounds (marked_label_weight_1 (Fin l → Q)) (pos ∘ e) (1 / 2) (acc + Real.exp ((η + 3 * B - c) * l))
      (Real.exp ((η + 3 * B + H) * l)) ((s + F.val (is_term_eval_section b pos) + F.g pos * η) * l) := by
  have hJ' : Real.log J ≤ η * l := by
    rcases J.eq_zero_or_pos with rfl | h_loc_16021
    · simp; positivity
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast h_loc_16021)).2 blo_104
  have key : ∀ a : ℝ, (J : ℝ) * (Fintype.card (∀ v, Fin l → X v × Y v) *
      (Real.exp (a * l) * Real.exp B ^ l)) ≤ Real.exp ((η + 3 * B + a) * l) := fun a => by
    calc _ ≤ Real.exp (η * l) * (Real.exp (2 * B * l) * (Real.exp (a * l) * Real.exp B ^ l)) := by
          gcongr; exact FiniteIntegralSums.card_function_pairs_le_exp hX hY l
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have H1 := MonotoneTensorFunctional.SquareCornerBounds.square_corner_bounds_sum_1 h fun θ => (ha θ).configuration_weight_shift hb hb'
  have H2 := (H1.fg_adjoin_and_is_transcendence_basis (S := push e (marked_label_weight_1 (Fin l → Q))) (fun _ w i k => w k i)
    fun z => (congrFun (marked_label_weight_power Q l) _).symm).square_corner_bounds_of_push e (fun _ _ => Classical.arbitrary Q)
  refine H2.mono (add_le_add le_rfl ((key (-c)).trans_eq (by rw [← sub_eq_add_neg]))) (key H) ?_
  nlinarith [mul_le_mul_of_nonneg_left hJ' (F.g_nonneg_1 pos)]

theorem Flat.subst (F : Flat) (hF : F.integral_growth_condition_1) (pos : Λ → double_block_equiv) (e : MarkedLabel → Λ)
    (he : ∀ l, pos (e l) = double_block_index l)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nontrivial Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ}
    (hb : Integral b) (h : tensor_growth_comparison GrowthScale.finite_bound_of_height_and_encoding (push e (marked_label_weight_1 Q)) (exists_bounded_integer_kernel_generators x b)) {B s H c : ℝ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hQ : Real.log (Fintype.card Q) ≤ B) (hc : 10 * B ≤ c)
    (ha : F.tensor_functional_bound x pos s H c) : 32 * Real.log (Fintype.card Q) ≤ s + F.val (is_term_eval_section b pos) := by
  have hu := Real.log_le_log (by norm_num)
    (by exact_mod_cast Fintype.one_lt_card : (2 : ℝ) ≤ Fintype.card Q)
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ex : ∀ a b, a ≤ b - Real.log 2 → Real.exp a ≤ Real.exp b / 2 := fun a b h =>
    (Real.exp_le_exp.2 h).trans_eq (by rw [Real.exp_sub, Real.exp_log two_pos])
  generalize hud : Real.log (Fintype.card Q) = u at hu hQ ⊢
  have key : ∀ η : ℝ, 0 < η → η ≤ Real.log 2 / 2 →
      8 * ((4 - η) * u) ≤ s + F.val (is_term_eval_section b pos) + F.g pos * η := by
    intro η hη h_loc_13417
    obtain ⟨q₀, hq₀⟩ := marked_label_double_block_bounds ((η + 3 * B + H) / u) η hη
    obtain ⟨n₀, -, hn₀⟩ := h η hη
    obtain ⟨l, hl, h_loc_11107, hlq, hln⟩ := (ha.and_eventually ((eventually_ge_atTop 2).and
      ((eventually_ge_atTop q₀).and
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop (n₀ (7 * B + 1)))))).exists
    obtain ⟨J, blo_104, hA⟩ := hn₀ (7 * B + 1) (by linarith) l hln (1 / 2)
    have H1 := integral_tensor_product_estimate F pos e hb hX hY hb' hη.le blo_104 hA hl
    rw [show pos ∘ e = double_block_index from funext he] at H1
    have hlo_200 : (2 : ℝ) ≤ l := by exact_mod_cast h_loc_11107
    have hc : (Fintype.card (Fin l → Q) : ℝ) = Real.exp (u * l) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
        ← Real.exp_log (by positivity : (0 : ℝ) < Fintype.card Q), hud,
        ← Real.exp_nat_mul, mul_comm]
    have hq : q₀ ≤ Fintype.card (Fin l → Q) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact hlq.trans (Nat.lt_pow_self Fintype.one_lt_card).le
    have h3 := hq₀ (Fin l → Q) hq F hF _ (H1.mono ?_ ?_ le_rfl)
    · rw [hc, Real.log_exp] at h3
      exact le_of_mul_le_mul_right (by linarith) (by linarith : (0 : ℝ) < l)
    · rw [hc, one_div, ← Real.exp_nat_mul, ← Real.exp_neg]
      push_cast
      linarith [ex (-(7 * B + 1) * l) (-(6 * (u * l))) (by nlinarith),
        ex ((η + 3 * B - c) * l) (-(6 * (u * l))) (by nlinarith)]
    · rw [hc, ← Real.exp_mul]
      exact le_of_eq (by field_simp [(show 0 < u by linarith).ne'])
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 < 8 * u + F.g pos := by linarith [F.g_nonneg_1 pos]
  have h1 := key _ (lt_min (by positivity) (div_pos hε hd)) (min_le_left _ _)
  have h2 := (le_div_iff₀ hd).1 (min_le_right (Real.log 2 / 2) (ε / _))
  nlinarith

private theorem eventually_le_mul_of_tendsto_at_top (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, A ≤ ε * m := by
  exact (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop A

theorem Flat.flat_support_bound.tensor_functional_bound_of_prime_set {F : Flat} {x : IsCompatibleSplitIndex double_block_equiv} {S : Finset ℕ} {s H c : ℝ}
    (h : F.flat_support_bound x S s H c) (hx : Integral x.T) (hS : ∀ p ∈ S, p.Prime) {ε : ℝ}
    (hε : 0 < ε) :
    F.tensor_functional_bound x.T x.y (max s 0 + ε) (H + ε) c := by
  refine (h.and_eventually ((eventually_le_mul_of_tendsto_at_top (Real.log #S) hε).and
    (eventually_le_mul_of_tendsto_at_top (F.g x.y * Real.log #S) hε))).mono fun m ⟨⟨b, y, hy, hc⟩, h1, h2⟩ θ => ?_
  have hs' : ∀ p ∈ S, F.val (is_term_eval_section (y p) x.y) ≤ max s 0 * m := fun p hp => by
    by_cases h0 : y p = 0
    · rw [h0, F.zero]; positivity
    · exact ((hy p hp).2.2.2 h0).trans (by gcongr; exact le_max_left _ _)
  refine (MonotoneTensorFunctional.SquareCornerBounds.simultaneous_integral_congruences S (q := fun p => p ^ b p) (fun p hp => pow_pos (hS p hp).pos _)
    (fun p hp p' hp' eva_108 => Nat.coprime_pow_primes _ _ (hS p hp) (hS p' hp') eva_108) (hx.exists_uniform_valuation_bound_of_is_algebraic m)
    (fun p hp z => by obtain ⟨n, hn⟩ := (hy p hp).2.2.1 z; exact ⟨n, by exact_mod_cast hn⟩)
    (fun p hp => (hy p hp).2.1) (by positivity) hs' (fun z => by
      rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
      push_cast; exact hc z) θ).mono le_rfl ?_ (by linarith)
  rw [add_mul, Real.exp_add]
  nlinarith [Real.exp_pos (H * m), (Real.le_exp_log (#S : ℝ)).trans (Real.exp_le_exp.2 h1)]

theorem MonotoneTensorFunctional.tensor_functional_bound.exists_algebraically_closed_lift {P : Type} {F : MonotoneTensorFunctional P} {x : (∀ v, X v) → ℚ} {y : Λ → P}
    {s H c : ℝ}
    (h : F.tensor_functional_bound x y s H c) (A : ∀ v, Finset (X v)) :
    F.tensor_functional_bound (fun z : ∀ v, A v => x fun v => z v) y s H c := by
  exact h.mono fun l hl θ => MonotoneTensorFunctional.SquareCornerBounds.fg_adjoin_and_is_transcendence_basis (hl θ) (S := exists_uniform_valuation_bound_of_is_algebraic l fun z : ∀ v, A v => x fun v => z v)
    (fun v w i => (w i : X v)) fun _ => rfl

theorem MonotoneTensorFunctional.tensor_functional_bound.move {P : Type} {F : MonotoneTensorFunctional P} {x : (∀ v, X v) → ℚ} {y : Λ → P}
    {s H c N r : ℝ} (h : F.tensor_functional_bound x y s H c) (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N)
    (y' : Λ → P) (hr : 0 ≤ r)
    (hy : ∀ v, F.d (y v) (y' v) ≤ r) : F.tensor_functional_bound x y' (s + r * N) H c := by
  exact h.mono fun l hl θ => (MonotoneTensorFunctional.SquareCornerBounds.move (hl θ) (FiniteIntegralSums.sum_log_card_function_le hN l) y' hr hy).mono le_rfl
    le_rfl (le_of_eq (by ring))

theorem MonotoneTensorFunctional.tensor_functional_bound.push {P Λ' : Type} [Fintype Λ'] [DecidableEq Λ'] {F : MonotoneTensorFunctional P}
    {x : (∀ v, X v) → ℚ}
    (f : Λ → Λ') {y : Λ' → P} {s H c : ℝ} (h : F.tensor_functional_bound x (y ∘ f) s H c) :
    F.tensor_functional_bound (Ari_102.push f x) y s H c := by
  exact h.mono fun l hl θ => MonotoneTensorFunctional.SquareCornerBounds.square_corner_bounds_reindex f (hl θ) (fun v w i => w i v) fun _ => rfl

theorem MonotoneTensorFunctional.tensor_functional_bound.exists_uniform_valuation_bound_of_is_algebraic {P : Type} {F : MonotoneTensorFunctional P} {x : (∀ v, X v) → ℚ} (hx : Integral x)
    {y : Λ → P} {s H c : ℝ}
    (h : F.tensor_functional_bound x y s H c) {ϱ : ℕ} (h_loc_1054 : 0 < ϱ) {ε : ℝ} (hε : 0 < ε) :
    F.tensor_functional_bound (Ari_102.exists_uniform_valuation_bound_of_is_algebraic ϱ x) y (ϱ * s + ε) (ϱ * H + ε) (ϱ * c - ε) := by
  obtain ⟨A, -, hA⟩ := FiniteIntegralSums.exists_uniform_exp_bound x
  obtain ⟨T, h_loc_10579⟩ : ∃ T, T = max 0 (max (c + A) (max (A - H) (F.val (is_term_eval_section x y) - s))) := ⟨_, rfl⟩
  obtain ⟨hT, t1, t2, matrix_submodule_bound_combined⟩ : 0 ≤ T ∧ c + A ≤ T ∧ A - H ≤ T ∧ F.val (is_term_eval_section x y) - s ≤ T := by simp [h_loc_10579]
  obtain ⟨L₀, h_lt_952⟩ := eventually_atTop.1 (eventually_le_mul_of_tendsto_at_top (ϱ * T) hε)
  rw [MonotoneTensorFunctional.tensor_functional_bound, frequently_atTop] at h ⊢
  intro L
  obtain ⟨m, hm, hP⟩ := h (max L L₀ * ϱ)
  have h_loc_4295 : max L L₀ ≤ m / ϱ := (Nat.le_div_iff_mul_le h_loc_1054).2 hm
  refine ⟨m / ϱ + 1, by omega, fun θ => ?_⟩
  have hr : ((ϱ - m % ϱ : ℕ) : ℝ) ≤ ϱ := by exact_mod_cast Nat.sub_le _ _
  have hml : m + (ϱ - m % ϱ) = (m / ϱ + 1) * ϱ := by
    have := Nat.div_add_mod m ϱ; have := Nat.mod_lt m h_loc_1054; rw [add_mul, one_mul, mul_comm]; omega
  have hK := h_lt_952 (m / ϱ + 1) (by omega)
  have H1 := MonotoneTensorFunctional.SquareCornerBounds.generic_point_degree_comparison (hP θ) hx hA hml
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add] at H1
  generalize m / ϱ + 1 = l at H1 hK hml ⊢
  generalize ϱ - m % ϱ = r at H1 hr hml
  have hm' : (m : ℝ) = l * ϱ - r := by rw [eq_sub_iff_add_eq]; exact_mod_cast hml
  have h_mem_771 : ∀ a ≤ T, (r : ℝ) * a ≤ ϱ * T := fun a ha => by
    nlinarith [mul_le_mul_of_nonneg_left ha r.cast_nonneg]
  rw [hm'] at H1
  refine H1.mono ?_ ?_ ?_
  · rw [Real.exp_le_exp]; nlinarith [h_mem_771 _ t1]
  · rw [Real.exp_le_exp]; nlinarith [h_mem_771 _ t2]
  · nlinarith [h_mem_771 _ matrix_submodule_bound_combined]

end Ari_102
