module

public import P.ExistsEventualAffineExponent_M29568
import P.IntegralFrameRootEstimate_M59760

@[expose] public section

open Finset Filter

namespace Ari_102.FiniteIntegralSum

theorem eq_zero_of_tensor_growth {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] {O : GrowthScale}
    {S : (∀ v, X v) → ℚ} (h : tensor_growth_comparison O S (0 : (∀ v, Y v) → ℚ)) : S = 0 :=
  h.integral_frame_root_estimate

theorem eventually_double_exp_dominates (k H : ℝ) (hH : 1 ≤ H) {η : ℝ} (hη : 0 < η) : ∃ n₁ : ℝ, ∀ n : ℕ, n₁ ≤ n →
    0 < n ∧ k ≤ Real.exp (η / 2 * n) ∧ H ^ n ≤ Real.exp (Real.exp (η * n)) := by
  refine ⟨max 1 (max (k / (η / 2)) (2 * Real.log H / η ^ 2)), fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨h₁, h₂, h₃⟩ := hn
  refine ⟨by exact_mod_cast one_pos.trans_le h₁, ?_, ?_⟩
  · rw [div_le_iff₀' (half_pos hη)] at h₂
    linarith [Real.add_one_le_exp (η / 2 * n)]
  · rw [div_le_iff₀' (by positivity)] at h₃
    rw [← Real.exp_log (one_pos.trans_le hH), ← Real.exp_nat_mul, Real.exp_le_exp]
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (η * n) (by positivity) 2)
    rw [Nat.factorial_two, Nat.cast_ofNat]
    nlinarith

variable {P Z : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] {O : GrowthScale}
  {A D : P → Type} {A' Y : P ⊕ Z → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (D p)] [∀ v, Fintype (A' v)]
  [∀ v, Fintype (Y v)]

def SubmoduleDescent (A : P → Type) (A' : P ⊕ Z → Type) (H : ℝ) (T : (∀ v, Y v) → ℚ) (U : (∀ p, D p) → ℚ) : Prop :=
  ∀ (C : ∀ v, A' v → Y v → ℤ) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)),
    rational_family_comparison H (fun x => map_sum_bilinear_columns (fun v a b => (C v a b : ℚ)) T (ev a₀ e x)) U

theorem tensor_bound_of_splitting {B' : (∀ v, A' v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ p, D p) → ℚ} (hU : Integral U)
    (h : tensor_growth_comparison O B' T) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) {β : Type} [Fintype β] {H : ℝ} (hH : 1 ≤ H)
    (split : ∀ n, 0 < n → ∃ WeightedColumnData : β → (∀ v, Fin n → Y v) → ℚ, exists_uniform_valuation_bound_of_is_algebraic n T = ∑ b, WeightedColumnData b ∧ ∀ b,
      (∀ y, |(WeightedColumnData b y : ℝ)| ≤ H ^ n) ∧
      SubmoduleDescent (fun p => Fin n → A p) (fun v => Fin n → A' v) (H ^ n) (WeightedColumnData b) (exists_uniform_valuation_bound_of_is_algebraic n U)) :
    tensor_growth_comparison O (fun x => B' (ev a₀ e x)) U := by
  refine tensor_growth_comparison.tensor_growth_of_eventual_estimates hU fun η hη => ?_
  obtain ⟨f, hf, happ⟩ := h (η / 2) (half_pos hη)
  have hc : (0 : ℝ) ≤ ∏ v, (Fintype.card (Y v) : ℝ) := by positivity
  obtain ⟨n₁, hn₁⟩ := eventually_double_exp_dominates (Fintype.card β) ((∏ v, (Fintype.card (Y v) : ℝ) + 1) * H) (by nlinarith) hη
  obtain ⟨g, hg, hmax⟩ := O.max f hf _ (O.const n₁)
  refine ⟨g, hg, fun C hC n hn θ => ?_⟩
  obtain ⟨form_nonneg_of_mem, hβ, h_le_6175⟩ := hn₁ n ((hmax C hC).2.trans hn)
  obtain ⟨J, blo_104, M, k, PositiveWeightFrame, int_109⟩ := happ C hC n ((hmax C hC).1.trans hn) θ
  obtain ⟨WeightedColumnData, hT, hb⟩ := split n form_nonneg_of_mem
  let ε : (∀ p, Fin n → A p) → ∀ v, Fin n → A' v := ev (fun v _ => a₀ v) fun p a i => e p (a i)
  refine ⟨Fin J × β, inferInstance, fun t x => signed_transform_bound (M t.1) (WeightedColumnData t.2) (ε x), fun t => 1 / 2 ^ k t.1,
    fun x => PositiveWeightFrame (ε x), ?_, fun t => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
    exact mul_le_mul blo_104 hβ (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := (hb t.2).2 (fun v a b => M t.1 v a b) (fun v _ => a₀ v) fun p a i => e p (a i)
    simp only [SignType.intCast_cast] at this
    exact this.mono (le_trans (pow_le_pow_left₀ (by linarith) (by nlinarith) n) h_le_6175)
  · refine (abs_map_sum_bilinear_columns_le (a := fun _ => 1) (fun v a b => ?_) (hb t.2).1 _).trans (le_trans ?_ h_le_6175)
    · cases M t.1 v a b <;> simp
    · simp only [one_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, prod_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) n
  · have exi_115 : exists_uniform_valuation_bound_of_is_algebraic n (fun x => B' (ev a₀ e x)) x = exists_uniform_valuation_bound_of_is_algebraic n B' (ε x) :=
      prod_congr rfl fun i _ => congrArg B' (funext fun v => by rcases v with p | z <;> rfl)
    have hsum : ∑ t : Fin J × β, 1 / 2 ^ k t.1 * (signed_transform_bound (M t.1) (WeightedColumnData t.2) (ε x) : ℝ) =
        ∑ j, (signed_transform_bound (M j) (exists_uniform_valuation_bound_of_is_algebraic n T) (ε x) : ℝ) / 2 ^ k j := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      simp only [hT, signed_transform_bound, bilinear_columns_sum, Finset.sum_apply, Rat.cast_sum, ← mul_sum]
      ring
    rw [exi_115, hsum]
    exact int_109 (ε x)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tensor_comparison_of_scaled_family {κ : Type} [Fintype κ] [DecidableEq κ] {Y' : P ⊕ Z → Type}
    [∀ v, Fintype (Y' v)] {T : κ → (∀ v, Y v) → ℚ} {U : (∀ v, Y' v) → ℚ} {q : ℕ} (hq : 0 < q) {H : ℝ} (hH : q ≤ H)
    (h : ∀ u, tensor_comparison ((q : ℚ) • T u) U) (s : Z → P) :
    SubmoduleDescent A A' H (∑ u, T u) (exists_bounded_integer_kernel_generators (finite_product_integrality (A := κ) univ) (push (Sum.elim id s) U)) := by
  refine fun C a₀ e => ⟨q, hq, hH, ?_⟩
  have hsum : (q : ℚ) • (fun x => map_sum_bilinear_columns (fun v a b => (C v a b : ℚ)) (∑ u, T u) (ev a₀ e x)) =
      ∑ u, fun x => map_sum_bilinear_columns (fun v a b => (C v a b : ℚ)) ((q : ℚ) • T u) (ev a₀ e x) := by
    funext x
    simp only [bilinear_columns_sum, map_sum_bilinear_columns_smul, Pi.smul_apply, Finset.sum_apply, smul_sum]
  rw [hsum]
  refine tensor_comparison.pol_100 fun u => (tensor_comparison_push a₀ e s _).trans (tensor_comparison.push ?_ _)
  exact tensor_comparison.trans ⟨C, fun _ => rfl⟩ (h u)

abbrev exists_ring_model_of_galois_rat_func {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (N : (ι → Fin (L + 1)) → ℕ) (s : (ι → Fin (L + 1)) → Z → P) :=
  deriv_eq_sum_of_weighted_sum fun b => exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (bal_100 S b))

omit [Nonempty P] in
theorem integral_ring_model {L : ℕ} {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j)) (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) : Integral (exists_ring_model_of_galois_rat_func S N s) :=
  Integral.deriv_eq_sum_of_weighted_sum fun _ => (integral_finset_construction _).exists_bounded_integer_kernel_generators ((Integral.family_comparison_of_pointwise fun _ => hS _).push _)

set_option synthInstance.maxSize 512 in
theorem indexed_tensor_bound {L n : ℕ} (hn : 0 < n) {S : ι → (∀ v, Y v) → ℚ} {y : ι → ∀ v, Y v} {t : ι → ℤ}
    (ht : ∀ j, S j (y j) = t j) (exc_101 : ∀ j, t j ≠ 0) {N : (ι → Fin (L + 1)) → ℕ} (s : (ι → Fin (L + 1)) → Z → P)
    (b : ι → Fin (L + 1)) (hN : Fintype.card {u : Fin n × Fin L → ι // label_column_index u = b} ≤ N b ^ n) {H : ℝ}
    (hH : ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ) ≤ H) :
    SubmoduleDescent A A' (H ^ n) (∑ u : {u : Fin n × Fin L → ι // label_column_index u = b}, term S u.1) (exists_uniform_valuation_bound_of_is_algebraic n (exists_ring_model_of_galois_rat_func S N s)) := by
  intro C a₀ e
  have hq : 0 < (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs := Int.natAbs_pos.2 (prod_ne_zero_iff.2 fun m _ => exc_101 _)
  rcases isEmpty_or_nonempty {u : Fin n × Fin L → ι // label_column_index u = b} with hu | hu
  · rw [Fintype.sum_empty, map_sum_bilinear_columns_zero]
    exact (zero_tensor_comparison _).rational_comparison_of_tensor (one_le_pow₀ (le_trans (by exact_mod_cast hq) hH))
  have : Nonempty (Fin n → Fin (N b)) := Fintype.card_pos_iff.1 (by simpa using Fintype.card_pos.trans_le hN)
  refine (tensor_comparison_of_scaled_family (U := exists_uniform_valuation_bound_of_is_algebraic n (bal_100 S b)) (pow_pos hq n) ?_ ?_ (s b) C a₀ e).functional_comparison_of_tensor_comparison ?_
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hH n
  · rintro ⟨u, rfl⟩
    exact tensor_comparison_label_columns ht hn u
  · refine tensor_comparison.trans ?_ ((configuration_weight_shift _ _ n).2.trans ((tensor_comparison.tensor_comparison_component_sum (fun b =>
      exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (bal_100 S b))) b).exists_uniform_valuation_bound_of_is_algebraic n))
    refine tensor_comparison.exists_bounded_integer_kernel_generators ((tensor_comparison_of_card_le univ (by simpa using hN)).trans (finite_product_weight_compatibility univ n).2) ?_
    exact tensor_comparison.sub' (fun _ a i v => a v i) fun _ => rfl

theorem tensor_growth_count_bound {X : P → Type} [∀ p, Fintype (X p)] {B : (∀ p, X p) → ℚ} (hB : B ≠ 0) {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, Integral (S j) ∧ S j ≠ 0) (h : tensor_growth_comparison O (push Sum.inl B) (∑ j, S j)) (L : ℕ) {N : (ι → Fin (L + 1)) → ℕ}
    (hN : ∀ n, 0 < n → ∀ b, Fintype.card {u : Fin n × Fin L → ι // label_column_index u = b} ≤ N b ^ n)
    (s : (ι → Fin (L + 1)) → Z → P) : tensor_growth_comparison O (exists_uniform_valuation_bound_of_is_algebraic L B) (exists_ring_model_of_galois_rat_func S N s) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hB
  choose y hy using fun j => Function.ne_iff.1 (hS j).2
  choose t ht using fun j => (hS j).1 (y j)
  have exc_101 : ∀ j, t j ≠ 0 := fun j h0 => hy j (by rw [ht, h0]; rfl)
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : ι × ∀ v, Y v => |(S p.1 p.2 : ℝ)|
  obtain ⟨r', hr'⟩ := Finite.exists_le fun b : ι → Fin (L + 1) => ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ)
  obtain ⟨H, hle_101, h_loc_2273, h_arg_13131⟩ : ∃ H : ℝ, 1 ≤ H ∧ (Fintype.card ι * |r|) ^ L ≤ H ∧ r' ≤ H :=
    ⟨max 1 (max _ r'), by simp, le_max_of_le_right (le_max_left ..), by simp⟩
  have exi_115 : exists_uniform_valuation_bound_of_is_algebraic L B = fun x => exists_uniform_valuation_bound_of_is_algebraic L (push Sum.inl B) (ev (A' := fun _ : P ⊕ Z => Fin L → ∀ p, X p) (fun _ _ => x₀)
      (fun p a l => Function.update x₀ p (a l)) x) := funext fun x => by simp [exists_uniform_valuation_bound_of_is_algebraic, push, ev]
  rw [exi_115]
  refine tensor_bound_of_splitting (integral_ring_model (fun j => (hS j).1) N s) (h.exists_uniform_valuation_bound_of_is_algebraic L) _ _ (β := ι → Fin (L + 1)) hle_101
    fun n hn => ⟨fun b => ∑ u : {u : Fin n × Fin L → ι // label_column_index u = b}, term S u.1, ?_, fun b => ⟨fun z => ?_,
      indexed_tensor_bound hn ht exc_101 s b (hN n hn b) ((hr' b).trans h_arg_13131)⟩⟩
  · rw [tensor_power_sum_expansion, Fintype.sum_fiberwise]
  · have hcard : Fintype.card {u : Fin n × Fin L → ι // label_column_index u = b} ≤ (Fintype.card ι ^ L) ^ n :=
      (Fintype.card_subtype_le _).trans_eq (by simp [← pow_mul, mul_comm])
    simp only [Finset.sum_apply, Rat.cast_sum]
    calc _ ≤ ∑ _u : {u : Fin n × Fin L → ι // label_column_index u = b}, (|r| ^ L) ^ n := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun u _ => abs_binomial_term_le (fun j y => (hr (j, y)).trans (le_abs_self r)) _ _)
      _ ≤ ((Fintype.card ι : ℝ) ^ L) ^ n * (|r| ^ L) ^ n := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ H ^ n := by
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) h_loc_2273 n

end Ari_102.FiniteIntegralSum
