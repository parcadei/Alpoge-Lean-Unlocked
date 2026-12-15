module

public import P.AuxiliaryPolynomialBoundsPow_M73519

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.IntegralPrimeSums
variable {V : Type} {satisfies_polynomial_system_1 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (satisfies_polynomial_system_1 v)]
  [∀ v, Fintype (Wo v)]
variable {T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ}

omit [∀ v, Fintype (Wo v)] in
theorem abs_le_exp_of_order_bound (hh : rational_family_order_bound T ord h) (x) : |(T x : ℝ)| ≤ Real.exp h := by
  obtain ⟨p, hp0, -, hp1, hT⟩ := hh
  refine (hT x).trans (mul_le_of_le_one_right (Real.exp_pos h).le
    (prod_le_one₀ (fun v _ => hp0 v x) fun v _ => ?_))
  have := single_le_sum (fun a _ => hp0 v (Function.update x v (a, (x v).2))) (mem_univ (x v).1)
  simpa using this.trans (hp1 v x)

theorem product_places_eq_exp_sum_logs {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) (b : ℕ → ℕ) :
    ∏ ℓ ∈ S, (ℓ : ℝ) ^ b ℓ = Real.exp (∑ ℓ ∈ S, b ℓ * Real.log ℓ) := by
  rw [Real.exp_sum]
  exact prod_congr rfl fun ℓ hℓ => by
    rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 (hS ℓ hℓ).pos)]

omit [∀ v, Fintype (Wo v)] in
theorem sum_prime_log_mul_le_height (hT : Integral T) (h0 : T ≠ 0) (hh : rational_family_order_bound T ord h) {S : Finset ℕ}
    (hS : ∀ ℓ ∈ S, ℓ.Prime) {b : ℕ → ℕ} (hb : ∀ ℓ ∈ S, ∀ x, ∃ n : ℤ, T x = ℓ ^ b ℓ * n) :
    ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨n, hn⟩ := hT x
  have form_nonneg_of_mem : n ≠ 0 := by rintro rfl; simp_all
  have hd : ∏ ℓ ∈ S, (ℓ : ℤ) ^ b ℓ ∣ |n| := (dvd_abs _ _).2 <| prod_dvd_of_coprime
    (fun ℓ hℓ galois_coordinate_eq h_le_4752 eva_108 => (Nat.isCoprime_iff_coprime.2
      ((Nat.coprime_primes (hS ℓ hℓ) (hS galois_coordinate_eq h_le_4752)).2 eva_108)).pow) fun ℓ hℓ => by
    obtain ⟨k, hk⟩ := hb ℓ hℓ x
    exact ⟨k, by exact_mod_cast hn.symm.trans hk⟩
  have hle : ∏ ℓ ∈ S, (ℓ : ℝ) ^ b ℓ ≤ |(T x : ℝ)| := by
    rw [hn]; exact_mod_cast Int.le_of_dvd (abs_pos.2 form_nonneg_of_mem) hd
  rw [product_places_eq_exp_sum_logs hS] at hle
  exact Real.exp_le_exp.1 (hle.trans (abs_le_exp_of_order_bound hh x))

def finite_fiber_weight (satisfies_polynomial_system_1 Wo : V → Type) [∀ v, Fintype (satisfies_polynomial_system_1 v)] [∀ v, Fintype (Wo v)] : ℝ :=
  ∑ v, Real.log (Fintype.card (satisfies_polynomial_system_1 v × Wo v)) + 1

omit [DecidableEq V] in
theorem one_le_log_card : 1 ≤ finite_fiber_weight satisfies_polynomial_system_1 Wo :=
  le_add_of_nonneg_left (by positivity)

variable {m R ν r : ℕ}

theorem eval_weighted_derivative_section (a : Fin r → polynomial_system_family satisfies_polynomial_system_1 Wo m ν) (hr : r ≤ ν) (p : IndependentTriple V m → double_block_equiv) :
    (is_term_eval_section (deriv_eq_sum_of_weighted_sum (X := fun _ s => Fin ν → satisfies_polynomial_system_1 s.1.2 × Wo s.1.2) a) p).has_real_bound
      (Fintype.card (IndependentTriple V m) * (ν * finite_fiber_weight satisfies_polynomial_system_1 Wo)) := by
  refine (IsCompatibleSplitIndex.polynomial_weight_bounded _).mono ?_
  unfold IsCompatibleSplitIndex.compatible_split_index_weight
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun s _ => ?_
  have key : ∀ a c : ℕ, Real.log ((a * c : ℕ) : ℝ) ≤ Real.log a + Real.log c := fun a c => by
    rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne c 0 with rfl | hc <;>
      simp [*, Real.log_mul, Real.log_natCast_nonneg]
  have hr : Real.log r ≤ ν := (Real.log_le_self r.cast_nonneg).trans (by exact_mod_cast hr)
  have hc := single_le_sum (f := fun v => Real.log (Fintype.card (satisfies_polynomial_system_1 v × Wo v)))
    (fun v _ => Real.log_natCast_nonneg _) (mem_univ s.1.2)
  have := key r (Fintype.card (satisfies_polynomial_system_1 s.1.2 × Wo s.1.2) ^ ν)
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, sum_const, card_univ,
    smul_eq_mul]
  push_cast at this ⊢
  rw [Real.log_pow] at this
  unfold finite_fiber_weight
  nlinarith [mul_le_mul_of_nonneg_left hc ν.cast_nonneg]

theorem exists_divisible_log_cutoff (A : ℝ) {ε : ℝ} (hε : 0 < ε) {finset_spec : ℕ} (h0 : 0 < finset_spec) (r : ℕ) :
    ∃ ν : ℕ, finset_spec ∣ ν ∧ 0 < ν ∧ r ≤ ν ∧ ∀ n ≥ ν, A * Real.log ((n : ℕ) + 1) ≤ ε * n := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 <| ((Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_left A).bound
      (half_pos hε)
  refine ⟨finset_spec * (n₀ + r + 1), dvd_mul_right _ _, by positivity, by nlinarith, fun n hn => ?_⟩
  have h1 := (Nat.le_mul_of_pos_left (n₀ + r + 1) h0).trans hn
  have h2 := hn₀ n (by omega)
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < n + 1)] at h2
  nlinarith [le_abs_self (A * Real.log (n + 1)), mul_le_mul_of_nonneg_left h3 hε.le]

theorem integer_weight_flat_prime_estimate [Nonempty V] {F : Flat} (hF : F.finsupp_integer_weight_compatibility) (hT : Integral T) (h0 : T ≠ 0)
    (y : V → double_block_equiv) (hh : rational_family_order_bound T ord h) (hR : 0 < R) {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
    {U : ℕ → (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} {b : ℕ → ℕ} {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → F.val (is_term_eval_section (U ℓ) y) ≤ F.val (is_term_eval_section T y) - η)) (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    {a : Fin r → polynomial_system_family satisfies_polynomial_system_1 Wo m ν} (ha : ∀ i, polynomial_solution_bound T m R ν (a i)) {ε t c : ℝ} (ht : 0 ≤ t)
    (hε : ∀ n ≥ ν, Flat.half_support_integral (triple_block_equiv y m) * Real.log ((n : ℕ) + 1) ≤ ε * n)
    (hc : ν * (m + 1) ^ Fintype.card V * (h + Real.log R) + c + ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤
      (1 - κ) * (ν * (m + 1) ^ Fintype.card V) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ) :
    ∃ H, F.flat_support_bound
      (is_term_eval_section (deriv_eq_sum_of_weighted_sum (X := fun _ s => Fin ν → satisfies_polynomial_system_1 s.1.2 × Wo s.1.2) a) fun s => t • triple_block_equiv y m s) S
      (t * (ν * (m + 1) ^ Fintype.card V * (F.val (is_term_eval_section T y) + Flat.half_support_integral y * Real.log 4 - κ * η + ε) +
        Flat.half_support_integral (triple_block_equiv y m) * Real.log (Fintype.card (Fin r)))) H c := by
  choose! transform_lift_condition_1 h_loc_6203 using fun ℓ (hℓ : ℓ ∈ S) => integral_congruence_estimate F y hT h0 (hU ℓ hℓ).1 (N := ℓ ^ b ℓ)
    (fun x => by exact_mod_cast (hU ℓ hℓ).2.1 x) hη hκ
    (hU ℓ hℓ).2.2 m R
  refine ⟨(∑ ℓ ∈ S, |transform_lift_condition_1 ℓ|) * ν, exists_square_corner_bounds hF (triple_block_equiv y m) a ht S
    (fun n ℓ => b ℓ * ⌊(1 - κ) * ((n * ν : ℕ) * ((m : ℝ) + 1) ^ Fintype.card V)⌋₊)
    (fun n hn ℓ hℓ w => ?_) fun n hn w z => ?_⟩
  · obtain ⟨B, h1, h2, h3, h4⟩ :=
      h_loc_6203 ℓ hℓ ν n ε (hε _ (Nat.le_mul_of_pos_left ν hn)) a ha w
    refine ⟨B, h1, fun z => (h2 z).trans (Real.exp_le_exp.2 ?_), fun z => ?_, h4⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (single_le_sum (f := (|transform_lift_condition_1 ·|)) (fun _ _ => abs_nonneg _) hℓ)) ν.cast_nonneg) n.cast_nonneg
    · obtain ⟨k, hk⟩ := h3 z
      exact ⟨k, by rw [hk, pow_mul]; norm_cast⟩
  have hk := Nat.lt_floor_add_one ((1 - κ) * ((n * ν : ℕ) * ((m : ℝ) + 1) ^ Fintype.card V))
  generalize ⌊(1 - κ) * ((n * ν : ℕ) * ((m : ℝ) + 1) ^ Fintype.card V)⌋₊ = k at hk ⊢
  rw [product_places_eq_exp_sum_logs hS]
  have hs : 0 ≤ ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ := by positivity
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have e1 := mul_le_mul_of_nonneg_left hc n.cast_nonneg
  have e2 := mul_le_mul_of_nonneg_right hk.le hs
  have spe_100 := mul_nonneg (sub_nonneg.2 hn1) hs
  refine (mul_le_mul_of_nonneg_right (word_evaluation_exp_bound ha hh hR w z) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  simp only [Nat.cast_mul, mul_comm (b _ : ℝ) (k : ℝ), mul_assoc, ← mul_sum]
  push_cast at e2 ⊢
  nlinarith

end Ari_102.FiniteConfigurations.IntegralPrimeSums
