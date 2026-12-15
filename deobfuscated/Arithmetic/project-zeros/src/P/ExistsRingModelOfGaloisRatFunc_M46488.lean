module

public import P.ExistsEventualAffineExponent_M29568
import P.IntegralFrameRootEstimate_M59760

@[expose] public section

open Finset Filter

namespace Ari_102.FiniteIntegralSum

theorem eq_zero_of_tensor_growth {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (Y v)] {O : GrowthScale}
    {S : (∀ v, X v) → ℚ} (h : tensor_growth_comparison O S (0 : (∀ v, Y v) → ℚ)) : S = 0 :=
  h.integral_frame_root_estimate

theorem eventually_double_exp_dominates (k H : ℝ) (hH : 1 ≤ H) {η : ℝ} (hη : 0 < η) : ∃ n₁ : ℝ, ∀ n : ℕ, n₁ ≤ n →
    0 < n ∧ k ≤ Real.exp (η / 2 * n) ∧ H ^ n ≤ Real.exp (Real.exp (η * n)) := by
  refine ⟨max 1 (max (k / (η / 2)) (2 * Real.log H / η ^ 2)), fun n hn => ?_⟩
  obtain ⟨h1, hk, hl⟩ := by simpa only [max_le_iff] using hn
  refine ⟨by exact_mod_cast (by linarith : (0 : ℝ) < n), ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)] at hk
    exact (mul_comm (n : ℝ) _ ▸ hk).trans (LogarithmicSum.valuation_le_of_comap_le_pow _)
  · rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
    exact LogarithmicSum.linear_le_exp_of_threshold hη hl

variable {P Z : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z]
    {O : GrowthScale}
  {A D : P → Type} {A' Y : P ⊕ Z → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (D p)]
      [∀ v, Fintype (A' v)]
  [∀ v, Fintype (Y v)]

def SubmoduleDescent (A : P → Type) (A' : P ⊕ Z → Type) (H : ℝ) (T : (∀ v, Y v) → ℚ)
    (U : (∀ p, D p) → ℚ) : Prop :=
  ∀ (C : ∀ v, A' v → Y v → ℤ) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)),
    rational_family_comparison H (fun x => map_sum_bilinear_columns (fun v a b => (C v a b : ℚ)) T (ev a₀ e x)) U

theorem tensor_bound_of_splitting {B' : (∀ v, A' v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ p, D p) → ℚ}
    (hU : Integral U)
    (h : tensor_growth_comparison O B' T) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) {β : Type} [Fintype β] {H : ℝ}
        (hH : 1 ≤ H)
    (split : ∀ n, 0 < n → ∃ WeightedColumnData : β → (∀ v, Fin n → Y v) → ℚ, exists_uniform_valuation_bound_of_is_algebraic n T = ∑ b, WeightedColumnData b ∧ ∀ b,
        (∀ y, |(WeightedColumnData b y : ℝ)| ≤ H ^ n) ∧ SubmoduleDescent (fun p => Fin n → A p) (fun v => Fin n → A' v)
        (H ^ n) (WeightedColumnData b) (exists_uniform_valuation_bound_of_is_algebraic n U)) :
    tensor_growth_comparison O (fun x => B' (ev a₀ e x)) U := by
  refine tensor_growth_comparison.tensor_growth_of_eventual_estimates hU fun η hη => ?_
  have hP : 1 ≤ ∏ v, ((Fintype.card (Y v) : ℝ) + 1) :=
    Finset.one_le_prod₀ fun v _ => le_add_of_nonneg_left (by positivity)
  obtain ⟨n₁, hn₁⟩ := eventually_double_exp_dominates (Fintype.card β) _ (one_le_mul_of_one_le_of_one_le hP hH) hη
  refine GrowthScale.StableLiftFamily.mono (GrowthScale.StableLiftFamily.eve_100 (h (η / 2) (by positivity)) (O.eventual_lower_bound_stable n₁)) ?_
  rintro C - n ⟨hB, hn⟩ θ
  obtain ⟨form_nonneg_of_mem, hβ, h_ne_zero_173⟩ := hn₁ n hn
  obtain ⟨J, blo_104, M, hh, valuation_scalar, hM⟩ := hB θ
  obtain ⟨WeightedColumnData, hsum, hle_123⟩ := split n (by exact_mod_cast form_nonneg_of_mem)
  let ε := ev (fun v (_ : Fin n) => a₀ v) fun p (a : Fin n → A p) i => e p (a i)
  refine ⟨Fin J × β, inferInstance, fun i x => signed_transform_bound (M i.1) (WeightedColumnData i.2) (ε x),
      fun i => 1 / 2 ^ hh i.1, fun x => valuation_scalar (ε x), ?_, fun i => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc _ ≤ Real.exp (η / 2 * n) * Real.exp (η / 2 * n) :=
          mul_le_mul blo_104 hβ (by positivity) (by positivity)
      _ = Real.exp (η * n) := by rw [← Real.exp_add]; ring_nf
  · have := (hle_123 i.2).2 (fun v a y => ((M i.1 v a y : ℤ))) (fun v _ => a₀ v)
      (fun p a i => e p (a i))
    simp only [SignType.intCast_cast] at this
    exact this.mono
        ((pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hP) n).trans h_ne_zero_173)
  · refine (abs_map_sum_bilinear_columns_le (a := fun _ => 1) (fun v a y => ?_) (hle_123 i.2).1 (ε x)).trans ?_
    · rcases M i.1 v a y with _ | _ | _ <;> simp
    refine le_trans ?_ h_ne_zero_173
    simp only [one_mul, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_pow, mul_pow, ← Finset.prod_pow]
    gcongr with v
    linarith
  · have h1 : exists_uniform_valuation_bound_of_is_algebraic n (fun x => B' (ev a₀ e x)) x = exists_uniform_valuation_bound_of_is_algebraic n B' (ε x) :=
      Finset.prod_congr rfl fun i _ => congrArg B' (funext fun v => by cases v <;> rfl)
    have hS : ∑ i : Fin J × β, 1 / 2 ^ hh i.1 * (signed_transform_bound (M i.1) (WeightedColumnData i.2) (ε x) : ℝ) =
        ∑ j, (signed_transform_bound (M j) (exists_uniform_valuation_bound_of_is_algebraic n T) (ε x) : ℝ) / 2 ^ hh j := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [signed_transform_bound, hsum, bilinear_columns_sum, Finset.sum_apply]
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, hS]
    exact hM (ε x)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tensor_comparison_of_scaled_family {κ : Type} [Fintype κ] [DecidableEq κ] {Y' : P ⊕ Z → Type}
    [∀ v, Fintype (Y' v)] {T : κ → (∀ v, Y v) → ℚ} {U : (∀ v, Y' v) → ℚ} {q : ℕ} (hq : 0 < q)
        {H : ℝ} (hH : q ≤ H)
    (h : ∀ u, tensor_comparison ((q : ℚ) • T u) U) (s : Z → P) :
    SubmoduleDescent A A' H (∑ u, T u) (exists_bounded_integer_kernel_generators (finite_product_integrality (A := κ) univ) (push (Sum.elim id s) U)) := by
  intro C a₀ e
  refine ⟨q, hq, hH, ?_⟩
  have key : ((q : ℚ) • fun x => map_sum_bilinear_columns (fun v a b => (C v a b : ℚ)) (∑ u, T u) (ev a₀ e x)) =
      ∑ u, fun x => map_sum_bilinear_columns (fun v a b => (C v a b : ℚ)) ((q : ℚ) • T u) (ev a₀ e x) := by
    funext x
    simp [bilinear_columns_sum, map_sum_bilinear_columns_smul, Finset.sum_apply, Finset.mul_sum]
  rw [key]
  exact tensor_comparison.pol_100 fun u => (tensor_comparison_push a₀ e s _).trans ((tensor_comparison.trans ⟨C, fun _ => rfl⟩ (h u)).push _)

abbrev exists_ring_model_of_galois_rat_func {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) :=
  deriv_eq_sum_of_weighted_sum fun b => exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin (N b)) (univ : Finset P))
      (push (Sum.elim id (s b)) (bal_100 S b))

omit [Nonempty P] in
theorem integral_ring_model {L : ℕ} {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j))
    (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) : Integral (exists_ring_model_of_galois_rat_func S N s) :=
  Integral.deriv_eq_sum_of_weighted_sum fun _ => (integral_finset_construction _).exists_bounded_integer_kernel_generators ((Integral.family_comparison_of_pointwise fun _ => hS _).push _)

set_option synthInstance.maxSize 512 in
theorem indexed_tensor_bound {L n : ℕ} (hn : 0 < n) {S : ι → (∀ v, Y v) → ℚ} {y : ι → ∀ v, Y v} {t : ι → ℤ}
    (ht : ∀ j, S j (y j) = t j) (exc_101 : ∀ j, t j ≠ 0) {N : (ι → Fin (L + 1)) → ℕ}
        (s : (ι → Fin (L + 1)) → Z → P)
    (b : ι → Fin (L + 1)) (hN : Fintype.card {u : Fin n × Fin L → ι // label_column_index u = b} ≤ N b ^ n)
        {H : ℝ}
    (hH : ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ) ≤ H) :
    SubmoduleDescent A A' (H ^ n) (∑ u : {u : Fin n × Fin L → ι // label_column_index u = b}, term S u.1)
        (exists_uniform_valuation_bound_of_is_algebraic n (exists_ring_model_of_galois_rat_func S N s)) := by
  have tan_101 : 0 < (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs :=
    Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun m _ => exc_101 _)
  have hle_101 : (1 : ℝ) ≤ H ^ n := one_le_pow₀ (le_trans (by exact_mod_cast tan_101) hH)
  rcases isEmpty_or_nonempty {u : Fin n × Fin L → ι // label_column_index u = b} with hκ | hκ
  · intro C a₀ e
    refine ⟨1, one_pos, by simpa using hle_101, ?_⟩
    rw [Finset.sum_of_isEmpty, map_sum_bilinear_columns_zero]
    simp only [Pi.zero_apply, Nat.cast_one, one_smul]
    exact (funext fun _ => rfl : (fun _ => (0 : ℚ)) = 0) ▸ zero_tensor_comparison _
  have h_le_2509 : 0 < N b :=
    Nat.pos_of_ne_zero fun h0 => by simpa [h0, hn.ne'] using Fintype.card_pos.trans_le hN
  haveI : Nonempty (Fin (N b)) := ⟨⟨0, h_le_2509⟩⟩
  intro C a₀ e
  refine (tensor_comparison_of_scaled_family (U := exists_uniform_valuation_bound_of_is_algebraic n (bal_100 S b)) (q := (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs ^ n)
      (pow_pos tan_101 n) (by push_cast; exact pow_le_pow_left₀ (by positivity) hH n)
      (fun u => by obtain ⟨u, rfl⟩ := u; exact tensor_comparison_label_columns ht hn u) (s b) C a₀ e).functional_comparison_of_tensor_comparison
    ((((tensor_comparison_of_card_le univ (by simpa using hN)).trans (finite_product_weight_compatibility _ n).2).exists_bounded_integer_kernel_generators
        (tensor_comparison.sub' (fun _ (x : ∀ v, Fin n → _) i v => x v i) fun _ => rfl)).trans
        ((configuration_weight_shift _ _ n).2.trans
        ((tensor_comparison.tensor_comparison_component_sum
        (fun b => exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin (N b)) univ)
        (push (Sum.elim id (s b)) (bal_100 S b))) b).exists_uniform_valuation_bound_of_is_algebraic n)))

theorem tensor_growth_count_bound {X : P → Type} [∀ p, Fintype (X p)] {B : (∀ p, X p) → ℚ} (hB : B ≠ 0)
    {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, Integral (S j) ∧ S j ≠ 0) (h : tensor_growth_comparison O (push Sum.inl B) (∑ j, S j)) (L : ℕ)
        {N : (ι → Fin (L + 1)) → ℕ}
    (hN : ∀ n, 0 < n → ∀ b, Fintype.card {u : Fin n × Fin L → ι // label_column_index u = b} ≤ N b ^ n)
    (s : (ι → Fin (L + 1)) → Z → P) : tensor_growth_comparison O (exists_uniform_valuation_bound_of_is_algebraic L B) (exists_ring_model_of_galois_rat_func S N s) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hB
  choose y hy using fun j => Function.ne_iff.1 (hS j).2
  choose t ht using fun j => (hS j).1 (y j)
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : Σ j, ∀ v, Y v => |(S p.1 p.2 : ℝ)|
  obtain ⟨r', hr'⟩ := Finite.exists_le fun b : ι → Fin (L + 1) =>
      (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs
  set H : ℝ := max (((Fintype.card ι : ℝ) * max r 0) ^ L) (max (r' : ℝ) 1)
  have hle_101 : 1 ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have key := tensor_bound_of_splitting (integral_ring_model (fun j => (hS j).1) N s) (h.exists_uniform_valuation_bound_of_is_algebraic L) (fun _ _ => x₀)
    (fun p (a : Fin L → X p) i => Function.update x₀ p (a i)) (β := ι → Fin (L + 1)) hle_101 fun n hn =>
    ⟨fun b => ∑ u : {u : Fin n × Fin L → ι // label_column_index u = b}, term S u.1, ?_, fun b =>
        ⟨fun z => ?_, indexed_tensor_bound hn ht (fun j h0 => hy j (by simp [ht, h0])) s b (hN n hn b)
        ((Nat.cast_le.2 (hr' b)).trans ((le_max_left _ _).trans (le_max_right _ _)))⟩⟩
  · convert key using 1
    funext x
    simp [exists_uniform_valuation_bound_of_is_algebraic, push, ev]
  · rw [tensor_power_sum_expansion]
    exact (Fintype.sum_fiberwise label_column_index (term S)).symm
  · dsimp only
    rw [Finset.sum_apply, Rat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun u _ => abs_binomial_term_le
        (fun j y => (hr ⟨j, y⟩).trans (le_max_left r 0)) u.1 z).trans ?_)
    rw [nsmul_eq_mul, Finset.card_univ]
    refine (mul_le_mul_of_nonneg_right (?_ : _ ≤ ((Fintype.card ι : ℝ) ^ L) ^ n)
        (by positivity)).trans ?_
    · exact_mod_cast (Fintype.card_subtype_le _).trans (by simp [← pow_mul, mul_comm])
    rw [← mul_pow, ← mul_pow]
    gcongr
    exact le_max_left _ _

end Ari_102.FiniteIntegralSum
