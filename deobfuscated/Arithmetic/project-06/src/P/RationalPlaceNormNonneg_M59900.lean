module
public import P.ContractingGradedExpansion_M95733

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
namespace linear_form_abs_bound
open Matrix Height Real w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.is_surjective_mod_prime
open Fintype (card)

theorem rational_place_norm_mul (hP : AbsoluteValueExtensionLaws) (w : Option Nat.Primes) (r s : ℚ) :
    rational_place_norm w (r * s) = rational_place_norm w r * rational_place_norm w s := by
  simp only [← hP.1]
  exact map_mul _ _ _

theorem rational_place_norm_nonneg_1 (hP : AbsoluteValueExtensionLaws) (w : Option Nat.Primes) (r : ℚ) : 0 ≤ rational_place_norm w r := by
  rw [← hP.1]
  exact (exists_alg_closed_valuation_extension w).nonneg r

theorem rational_place_norm_pos_1 (hP : AbsoluteValueExtensionLaws) (w : Option Nat.Primes) {r : ℚ} (hr : r ≠ 0) : 0 < rational_place_norm w r := by
  rw [← hP.1]
  exact (exists_alg_closed_valuation_extension w).pos hr

theorem rational_place_norm_neg (hP : AbsoluteValueExtensionLaws) (w : Option Nat.Primes) (r : ℚ) : rational_place_norm w (-r) = rational_place_norm w r := by
  rw [← hP.1, ← hP.1, map_neg_eq_map]

theorem rational_place_norm_zero (hP : AbsoluteValueExtensionLaws) (w : Option Nat.Primes) : rational_place_norm w 0 = 0 := by
  rw [← hP.1]
  exact map_zero _

theorem place_norm_le_sup {ι : Type} [Fintype ι] (w : Option Nat.Primes) (x : ι → ℚ) (a : ι) :
    rational_place_norm w (x a) ≤ ⨆ b, rational_place_norm w (x b) :=
  le_ciSup (f := fun b => rational_place_norm w (x b)) (Set.finite_range fun b => rational_place_norm w (x b)).bddAbove a

theorem place_norm_sup_smul (hP : AbsoluteValueExtensionLaws) {ι : Type} [Fintype ι] (w : Option Nat.Primes) (c : ℚ) (x : ι → ℚ) :
    ⨆ a, rational_place_norm w (c * x a) = rational_place_norm w c * ⨆ a, rational_place_norm w (x a) := by
  simp_rw [rational_place_norm_mul hP]
  exact (Real.mul_iSup_of_nonneg (rational_place_norm_nonneg_1 hP w c) _).symm

theorem place_norm_sup_pos (hP : AbsoluteValueExtensionLaws) {ι : Type} [Fintype ι] (w : Option Nat.Primes) {x : ι → ℚ} (hx : x ≠ 0) :
    0 < ⨆ a, rational_place_norm w (x a) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  exact (rational_place_norm_pos_1 hP w ha).trans_le (place_norm_le_sup w x a)

theorem exists_primitive_integer_multiple {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → ℚ} (hx : x ≠ 0) :
    ∃ (c : ℚ) (y : ι → ℤ), c ≠ 0 ∧ c • x = ((↑) : ℤ → ℚ) ∘ y ∧ Finset.univ.gcd y = 1 := by
  classical
  set D : ℕ := ∏ a, (x a).den with h_arg_1973
  have hD : (D : ℚ) ≠ 0 := by
    rw [h_arg_1973]; push_cast
    exact Finset.prod_ne_zero_iff.mpr fun a _ => by exact_mod_cast (x a).den_nz
  have hint : ∀ a, ∃ n : ℤ, (D : ℚ) * x a = n := fun a => by
    obtain ⟨k, hk⟩ : (x a).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    refine ⟨(x a).num * k, ?_⟩
    calc (D : ℚ) * x a = (k : ℚ) * (x a * (x a).den) := by rw [hk]; push_cast; ring
      _ = (((x a).num * k : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num]; push_cast; ring
  choose y₀ hy₀ using hint
  obtain ⟨y, hy, hg⟩ := Finset.extract_gcd y₀ Finset.univ_nonempty
  have hg0 : Finset.univ.gcd y₀ ≠ 0 := by
    intro h
    apply hx
    funext a
    have h1 := Finset.gcd_eq_zero_iff.mp h a (Finset.mem_univ a)
    have h2 := hy₀ a
    rw [h1, Int.cast_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hD
  refine ⟨D / ((Finset.univ.gcd y₀ : ℤ) : ℚ), y, div_ne_zero hD (by exact_mod_cast hg0), ?_, hg⟩
  funext a
  have h_ne_zero_260 : ((Finset.univ.gcd y₀ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg0
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [div_mul_eq_mul_div, hy₀ a, hy a (Finset.mem_univ a)]
  push_cast
  field_simp

theorem primitive_prime_norm_sup_eq_one {ι : Type} [Fintype ι] [Nonempty ι] (q : Nat.Primes) {y : ι → ℤ}
    (hy : Finset.univ.gcd y = 1) : ⨆ a, rational_place_norm (some q) (y a : ℚ) = 1 := by
  have := Fact.mk q.2
  have hle : ∀ a, rational_place_norm (some q) (y a : ℚ) ≤ 1 := fun a => by
    show ((padicNorm q (y a : ℚ) : ℚ) : ℝ) ≤ 1
    exact_mod_cast padicNorm.of_int (y a)
  obtain ⟨a, ha⟩ : ∃ a, ¬ ((q : ℕ) : ℤ) ∣ y a := by
    by_contra! h
    have : ((q : ℕ) : ℤ) ∣ Finset.univ.gcd y := Finset.dvd_gcd fun a _ => h a
    rw [hy] at this
    exact q.2.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  refine le_antisymm (ciSup_le hle) ((le_of_eq ?_).trans (place_norm_le_sup (some q) (fun b => (y b : ℚ)) a))
  show (1 : ℝ) = ((padicNorm q (y a : ℚ) : ℚ) : ℝ)
  rw [(padicNorm.int_eq_one_iff (y a)).mpr ha]
  simp

theorem sum_log_norm_eq_log_sup_abs {ι : Type} [Fintype ι] [Nonempty ι] {y : ι → ℤ} (hy : Finset.univ.gcd y = 1) :
    ∑ᶠ w : Option Nat.Primes, log (⨆ a, rational_place_norm w (y a : ℚ)) = log ((⨆ a, |y a| : ℤ) : ℝ) := by
  rw [finsum_eq_single _ none fun w hw => ?_]
  · congr 1
    rw [Finite.map_iSup_of_monotone _ (Int.cast_mono (R := ℝ))]
    refine iSup_congr fun a => ?_
    show |((y a : ℚ) : ℝ)| = ((|y a| : ℤ) : ℝ)
    push_cast
    rfl
  · obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hw
    rw [primitive_prime_norm_sup_eq_one q hy, log_one]

theorem finite_support_log_place_sup (hP : AbsoluteValueExtensionLaws) {ι : Type} [Fintype ι] {x : ι → ℚ} (hx : x ≠ 0) :
    (Function.support fun w : Option Nat.Primes => log (⨆ a, rational_place_norm w (x a))).Finite := by
  classical
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, h_mem_2362, hy⟩ := exists_primitive_integer_multiple hx
  have hfin := (hP.2.2 c hc).1
  refine (hfin.union (Set.finite_singleton (none : Option Nat.Primes))).subset fun w hw => ?_
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, Set.mem_singleton_iff, not_or, not_not] at hnot
  apply hw
  obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hnot.2
  have h1 : ⨆ a, rational_place_norm (some q) (c * x a) = 1 := by
    rw [← primitive_prime_norm_sup_eq_one q hy]
    refine iSup_congr fun a => ?_
    rw [show c * x a = (c • x) a from rfl, h_mem_2362]
    rfl
  rw [place_norm_sup_smul hP] at h1
  have hpos := rational_place_norm_pos_1 hP (some q) hc
  have hc1 : rational_place_norm (some q) c = 1 := by
    have := hnot.1
    rcases lt_trichotomy (rational_place_norm (some q) c) 1 with h | h | h
    · exact absurd this (log_neg hpos h).ne
    · exact h
    · exact absurd this (log_pos h).ne'
  rw [hc1, one_mul] at h1
  show log (⨆ a, rational_place_norm (some q) (x a)) = 0
  rw [h1, log_one]

theorem sum_log_norm_eq_log_height (hP : AbsoluteValueExtensionLaws) {ι : Type} [Fintype ι] {x : ι → ℚ} (hx : x ≠ 0) :
    ∑ᶠ w : Option Nat.Primes, log (⨆ a, rational_place_norm w (x a)) = logHeight x := by
  classical
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, h_mem_2362, hy⟩ := exists_primitive_integer_multiple hx
  obtain ⟨hfin, hsum, -⟩ := hP.2.2 c hc
  have hy' : (fun a => (y a : ℚ)) = c • x := by rw [h_mem_2362]; rfl
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ w : Option Nat.Primes,
      log (⨆ a, rational_place_norm w (x a)) = log (⨆ a, rational_place_norm w (y a : ℚ)) - log (rational_place_norm w c) := by
    intro w
    have : ⨆ a, rational_place_norm w (y a : ℚ) = rational_place_norm w c * ⨆ a, rational_place_norm w (x a) := by
      rw [← place_norm_sup_smul hP]
      refine iSup_congr fun a => ?_
      rw [show (y a : ℚ) = (fun b => (y b : ℚ)) a from rfl, hy']
      rfl
    rw [this, log_mul (rational_place_norm_pos_1 hP w hc).ne' (place_norm_sup_pos hP w hx).ne']
    ring
  have h_loc_21860 : (fun a => (y a : ℚ)) ≠ 0 := by
    rw [hy']
    exact smul_ne_zero hc hx
  simp_rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
  rw [finsum_sub_distrib (finite_support_log_place_sup hP h_loc_21860) hfin, hsum, sub_zero, sum_log_norm_eq_log_sup_abs hy,
    ← logHeight_smul_eq_logHeight x hc, h_mem_2362, Rat.logHeight_eq_max_abs_of_gcd_eq_one hy]

theorem rational_matrix_weighted_bound {n : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue ℚ ℝ) {s : ℝ}
    (hs : ∀ (f : Equiv.Perm n → ℚ) (M : ℝ), 0 ≤ M → (∀ σ, v (f σ) ≤ M) → v (∑ σ, f σ) ≤ s * M)
    (A : Matrix n n ℚ) (m : n → ℝ) (hm : ∀ j, 0 ≤ m j) (hA : ∀ a j, v (A a j) ≤ m j) :
    v A.det ≤ s * ∏ j, m j := by
  rw [Matrix.det_apply]
  refine hs _ _ (Finset.prod_nonneg fun j _ => hm j) fun σ => ?_
  have : v (Equiv.Perm.sign σ • ∏ i, A (σ i) i) = ∏ i, v (A (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, map_prod]
  rw [this]
  exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => hA _ _

theorem abs_det_le_factorial_mul_prod {n : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue ℚ ℝ) (A : Matrix n n ℚ)
    (m : n → ℝ) (hm : ∀ j, 0 ≤ m j) (hA : ∀ a j, v (A a j) ≤ m j) :
    v A.det ≤ (card n).factorial * ∏ j, m j := by
  refine rational_matrix_weighted_bound v (fun f M _ hf => ?_) A m hm hA
  calc v (∑ σ, f σ) ≤ ∑ σ, v (f σ) := AbsoluteValue.sum_le v _ _
    _ ≤ ∑ _σ : Equiv.Perm n, M := Finset.sum_le_sum fun σ _ => hf σ
    _ = (card n).factorial * M := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem determinant_le_column_product {n : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue ℚ ℝ)
    (wed_100 : IsNonarchimedean v) (A : Matrix n n ℚ) (m : n → ℝ) (hm : ∀ j, 0 ≤ m j) (hA : ∀ a j, v (A a j) ≤ m j) :
    v A.det ≤ ∏ j, m j := by
  have := rational_matrix_weighted_bound v (s := 1) (fun f M hM hf => by
    rw [one_mul]
    exact Finset.sum_induction f (fun y => v y ≤ M) (fun a b ha hb => (wed_100 a b).trans (max_le ha hb))
      (by simpa using hM) fun σ _ => hf σ) A m hm hA
  rwa [one_mul] at this

theorem padic_norm_le_one (q : Nat.Primes) {r : ℚ} (h : 0 ≤ padicValRat q r) : padicNorm q r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero hr]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast q.2.one_lt.le) (by omega)

theorem padic_norm_le_prime_1 (q : Nat.Primes) {c : ℚ} (h : 0 ≤ padicValRat q (q * c)) :
    padicNorm q c ≤ q := by
  have := Fact.mk q.2
  have h1 := padic_norm_le_one q h
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime] at h1
  have hq : (0 : ℚ) < q := by exact_mod_cast q.2.pos
  rwa [inv_mul_le_iff₀ hq, mul_one] at h1

theorem log_prime_le_abs_log_norm (q : Nat.Primes) {r : ℚ} (hr : r ≠ 0) (h1 : rational_place_norm (some q) r ≠ 1) :
    log (q : ℕ) ≤ |log (rational_place_norm (some q) r)| := by
  have wed_100 : padicValRat q r ≠ 0 := by
    intro h0
    apply h1
    show ((padicNorm q r : ℚ) : ℝ) = 1
    rw [padicNorm.eq_zpow_of_nonzero hr, h0]
    simp
  have habs : rational_place_norm (some q) r = ((q : ℕ) : ℝ) ^ (-padicValRat q r) := by
    show ((padicNorm q r : ℚ) : ℝ) = _
    rw [padicNorm.eq_zpow_of_nonzero hr]
    push_cast
    rfl
  have hq : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
  have hlq : 0 ≤ log (q : ℕ) := log_nonneg (by exact_mod_cast q.2.one_lt.le)
  rw [habs, Real.log_zpow, abs_mul, abs_of_nonneg hlq]
  have : (1 : ℝ) ≤ |((-padicValRat q r : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (neg_ne_zero.mpr wed_100)
  nlinarith

theorem rational_place_norm_some (q : Nat.Primes) (r : ℚ) : rational_place_norm (some q) r = ((padicNorm q r : ℚ) : ℝ) := rfl

theorem padic_val_rat_eq_zero_of_norm_one (q : Nat.Primes) {r : ℚ} (hr : r ≠ 0) (h1 : rational_place_norm (some q) r = 1) :
    padicValRat q r = 0 := by
  by_contra wed_100
  have := log_prime_le_abs_log_norm q hr (fun h => ?_)
  · rw [h1, log_one, abs_zero] at this
    exact absurd this (not_le.mpr (log_pos (by exact_mod_cast q.2.one_lt)))
  · rw [rational_place_norm_some, padicNorm.eq_zpow_of_nonzero hr] at h
    have hq : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
    push_cast at h
    exact wed_100 (neg_eq_zero.mp ((zpow_eq_one_iff_right₀ (by positivity) hq.ne').mp h))

def local_log_height (κ : Type) [Fintype κ] {ι : Type} [Fintype ι] (x : ι → ℚ) (Λ : ℝ) (w : Option Nat.Primes) : ℝ :=
  w.elim (log (card κ).factorial + Λ) (fun _ => 0) + ∑ l, |log (rational_place_norm w (x l))|

theorem filtered_witt_matrix_bound (hP : AbsoluteValueExtensionLaws) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {x : ι → ℚ} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hx : ∀ l, x l ≠ 0) (I : κ → ι) (w : Option Nat.Primes) (R : Matrix κ ι ℚ)
    (hR : ∀ a, filtered_witt_bound w 1 x (R a)) (b : Option κ) (A : Matrix κ κ ℚ)
    (h_loc_3002 : ∀ a j, b ≠ some j → A a j = R a (I j) / x (I j))
    (h_loc_24452 : ∀ a j, b = some j → rational_place_norm w (A a j) ≤ w.elim (exp Λ) fun _ => 1) :
    rational_place_norm w A.det ≤ exp (local_log_height κ x Λ w) := by
  have h_lt_325 : 0 ≤ ∑ l, |log (rational_place_norm w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases w with _ | q
  · rw [← hP.1]
    have dif_105 := abs_det_le_factorial_mul_prod (exists_alg_closed_valuation_extension none) A (fun j => if b = some j then exp Λ else 1)
      (fun j => by split_ifs <;> positivity) fun a j => by
        rw [hP.1]
        split_ifs with h
        · exact h_loc_24452 a j h
        · rw [h_loc_3002 a j h]
          exact hR a (I j)
    have height_bound_prod : ∏ j, (if b = some j then exp Λ else 1) ≤ exp Λ := by
      rcases b with _ | eventually_eq_of_equal_invariants
      · simp [one_le_exp hΛ]
      · simp [Finset.prod_ite_eq]
    calc exists_alg_closed_valuation_extension none A.det ≤ _ := dif_105
      _ ≤ (card κ).factorial * exp Λ := mul_le_mul_of_nonneg_left height_bound_prod (by positivity)
      _ = exp (log (card κ).factorial + Λ) := by rw [exp_add, exp_log (by positivity)]
      _ ≤ exp (local_log_height κ x Λ none) := exp_le_exp.mpr (by simp only [local_log_height, Option.elim]; linarith)
  · have := Fact.mk q.2
    have hR' : ∀ a, w_arith.One.finite_place_vector_condition q x (R a) := hR
    choose c hc using hR'
    have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.2.one_lt.le
    by_cases hlo_168 : ∀ l, rational_place_norm (some q) (x l) = 1
    · have height_cons_one_le_sum : ∀ l, padicValRat q (x l) = 0 := fun l => padic_val_rat_eq_zero_of_norm_one q (hx l) (hlo_168 l)
      rw [← hP.1]
      have dif_105 := determinant_le_column_product (exists_alg_closed_valuation_extension (some q)) (hP.2.1 q) A (fun _ => 1) (fun _ => zero_le_one)
        fun a j => by
          rw [hP.1]
          by_cases h : b = some j
          · simpa using h_loc_24452 a j h
          · rw [h_loc_3002 a j h, rational_place_norm_some]
            have := padic_norm_le_one q ((hc a).2 (I j))
            rw [height_cons_one_le_sum, Int.cast_zero, mul_zero, sub_zero] at this
            exact_mod_cast this
      calc exists_alg_closed_valuation_extension (some q) A.det ≤ _ := dif_105
        _ = 1 := Finset.prod_const_one
        _ ≤ exp (local_log_height κ x Λ (some q)) := one_le_exp (by simp only [local_log_height, Option.elim]; linarith)
    · push Not at hlo_168
      obtain ⟨analytic_at_of_local_condition, hlo_200⟩ := hlo_168
      set n : κ → ℚ := fun j => if b = some j then 0 else (padicValRat q (x (I j)) : ℚ) with hn
      set Z : Matrix κ κ ℚ := Matrix.of fun a j => A a j - c a * n j with int_109
      have hA : A = Z - replicateCol Unit c * -(replicateRow Unit n) := by
        ext a j
        simp [int_109, Matrix.mul_apply]
      have dif_105 : A.det = (fromBlocks (1 : Matrix Unit Unit ℚ) (-(replicateRow Unit n)) (replicateCol Unit c) Z).det := by
        rw [det_fromBlocks_one₁₁, ← hA]
      have hn1 : ∀ j, rational_place_norm (some q) (n j) ≤ 1 := fun j => by
        by_cases h : b = some j
        · simp [hn, h, rational_place_norm_zero hP]
        · simp only [hn, h, ite_false]
          rw [rational_place_norm_some]
          exact_mod_cast padicNorm.of_int _
      have map_zeta_ratio : ∀ a j, rational_place_norm (some q) (Z a j) ≤ 1 := fun a j => by
        by_cases h : b = some j
        · have : Z a j = A a j := by simp [int_109, hn, h]
          rw [this]
          simpa using h_loc_24452 a j h
        · have : Z a j = R a (I j) / x (I j) - c a * padicValRat q (x (I j)) := by simp [int_109, hn, h, h_loc_3002 a j h]
          rw [this, rational_place_norm_some]
          exact_mod_cast padic_norm_le_one q ((hc a).2 (I j))
      have hc1 : ∀ a, rational_place_norm (some q) (c a) ≤ (q : ℕ) := fun a => by
        rw [rational_place_norm_some]
        exact_mod_cast padic_norm_le_prime_1 q (hc a).1
      rw [dif_105, ← hP.1]
      have hb := determinant_le_column_product (exists_alg_closed_valuation_extension (some q)) (hP.2.1 q)
        (fromBlocks (1 : Matrix Unit Unit ℚ) (-(replicateRow Unit n)) (replicateCol Unit c) Z) (Sum.elim (fun _ => ((q : ℕ) : ℝ)) fun _ => 1)
        (by rintro (_ | _) <;> simp) fun a j => by
          rw [hP.1]
          rcases a with ⟨⟩ | a <;> rcases j with ⟨⟩ | j
          · simpa [rational_place_norm_some] using tangent_size_one_of_height_axioms
          · simpa [rational_place_norm_neg hP] using hn1 j
          · simpa using hc1 a
          · simpa using map_zeta_ratio a j
      calc _ ≤ _ := hb
        _ = ((q : ℕ) : ℝ) := by simp [Fintype.prod_sum_type]
        _ = exp (log (q : ℕ)) := (exp_log (by linarith)).symm
        _ ≤ exp (local_log_height κ x Λ (some q)) := by
          refine exp_le_exp.mpr ((log_prime_le_abs_log_norm q (hx analytic_at_of_local_condition) hlo_200).trans ?_)
          simp only [local_log_height, Option.elim, zero_add]
          exact Finset.single_le_sum (f := fun l => |log (rational_place_norm (some q) (x l))|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ analytic_at_of_local_condition)

theorem local_log_height_le (hP : AbsoluteValueExtensionLaws) (κ : Type) [Fintype κ] {ι : Type} [Fintype ι] (x : ι → ℚ) (Λ : ℝ)
    (hx : ∀ l, x l ≠ 0) : (Function.support (local_log_height κ x Λ)).Finite ∧
      ∑ᶠ w, local_log_height κ x Λ w ≤ log (card κ).factorial + Λ + 2 * ∑ l, logHeight₁ (x l) := by
  set f : Option Nat.Primes → ℝ := fun w => w.elim (log (card κ).factorial + Λ) (fun _ => 0) with hf
  have pairing_sub_left : (Function.support f).Finite := (Set.finite_singleton none).subset fun w hw => by
    rcases w with _ | q
    · rfl
    · exact absurd rfl hw
  have hg : ∀ l, (Function.support fun w => |log (rational_place_norm w (x l))|).Finite := fun l =>
    (hP.2.2 _ (hx l)).1.subset fun w hw => by simpa using hw
  have hgs : (Function.support fun w => ∑ l, |log (rational_place_norm w (x l))|).Finite :=
    (Set.finite_iUnion hg).subset fun w hw => by
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hL : local_log_height κ x Λ = fun w => f w + ∑ l, |log (rational_place_norm w (x l))| := rfl
  refine ⟨hL ▸ (pairing_sub_left.union hgs).subset (Function.support_add _ _), ?_⟩
  rw [hL, finsum_add_distrib pairing_sub_left hgs, finsum_eq_single f none fun w hw => ?_, finsum_sum_comm _ _ fun l _ => hg l]
  · have : ∀ l, ∑ᶠ w, |log (rational_place_norm w (x l))| ≤ 2 * logHeight₁ (x l) := fun l => by
      simpa [AbcStatement_1.ht, Module.finrank_self] using (hP.2.2 _ (hx l)).2.2
    rw [Finset.mul_sum]
    simp only [hf, Option.elim]
    linarith [Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => this l]
  · rcases w with _ | q
    · exact absurd rfl hw
    · rfl

theorem log_factorial_four_pow_le (n : ℕ) : log (n.factorial : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc log (n.factorial : ℝ) ≤ log ((n : ℝ) ^ n) := log_le_log (by positivity) h1
    _ = n * log n := by rw [log_pow]
    _ ≤ n * n := mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = (n : ℝ) ^ 2 := by ring

theorem mordell_bound_of_le (hP : AbsoluteValueExtensionLaws) : absolute_value_independence_condition_2 := by
  intro ι κ _ _ _ x V θ G Λ hx hΛ hθ hG I hI
  set M := jacobian_minor x V I with hM
  set y := M⁻¹ *ᵥ θ with hy
  have h_loc_24416 : M *ᵥ y = θ := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hI), one_mulVec]
  have height_bihomogeneous_le : ∀ (C : Matrix κ κ ℚ) a, (C * V) a = C a ᵥ* V := fun C a => by
    ext l
    simp [Matrix.mul_apply, vecMul, dotProduct]
  have h_loc_15807 : ∀ C : Matrix κ κ ℚ, C * M = jacobian_minor x (C * V) I := fun C => by
    ext a j
    simp [hM, jacobian_minor, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
  have h_loc_23588 : ∀ (C : Matrix κ κ ℚ) j, C.det * M.det * y j = ((C * M).updateCol j (C *ᵥ θ)).det := by
    intro C j
    have : C *ᵥ θ = (C * M) *ᵥ y := by rw [← mulVec_mulVec, h_loc_24416]
    rw [this, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      Pi.smul_apply, smul_eq_mul, det_mul]
  have hloc : ∀ w (C : Matrix κ κ ℚ), (∀ a, filtered_witt_bound w 1 x ((C * V) a)) → ∀ b : Option κ,
      rational_place_norm w (C.det * M.det * b.elim 1 y) ≤ exp (local_log_height κ x Λ w) := by
    intro w C hC b
    rcases b with _ | j
    · rw [Option.elim, mul_one, ← det_mul]
      exact filtered_witt_matrix_bound hP hΛ hx I w (C * V) hC none (C * M) (fun a j _ => by rw [h_loc_15807]; rfl)
        fun a j h => absurd h (by simp)
    · rw [Option.elim, h_loc_23588]
      refine filtered_witt_matrix_bound hP hΛ hx I w (C * V) hC (some j) _ (fun a j' h => ?_) fun a j' h => ?_
      · rw [updateCol_ne fun e => h (by rw [e]), h_loc_15807]
        rfl
      · obtain rfl := Option.some.inj h
        rw [updateCol_self]
        exact hθ w (C a) (height_bihomogeneous_le C a ▸ hC a)
  obtain ⟨h_finite_129, h_loc_2737⟩ := local_log_height_le hP κ x Λ hx
  obtain ⟨h_arg_7132, h_loc_1273, -⟩ := hP.2.2 _ hI
  have hd := fun w => rational_place_norm_pos_1 hP w hI
  have key : ∃ o : Option Nat.Primes → ℝ, (Function.support o).Finite ∧
      ∑ᶠ w, o w = logHeight y - ∑ᶠ w, local_log_height κ x Λ w ∧ ∀ w (C' : Matrix κ Empty ℚ) (C : Matrix κ κ ℚ),
        (∀ a, filtered_witt_bound w 1 x ((C' * empty_row_matrix ι + C * V) a)) → rational_place_norm w C.det ≤ exp (-o w) := by
    by_cases hy0 : y = 0
    · refine ⟨fun w => log (rational_place_norm w M.det) - local_log_height κ x Λ w, (h_arg_7132.union h_finite_129).subset (Function.support_sub _ _),
        ?_, fun w C' C hC => ?_⟩
      · rw [finsum_sub_distrib h_arg_7132 h_finite_129, h_loc_1273, hy0, logHeight_zero]
      · simp only [empty_row_matrix, Matrix.mul_zero, zero_add] at hC
        have h := hloc w C hC none
        simp only [Option.elim, mul_one, rational_place_norm_mul hP] at h
        rw [neg_sub, exp_sub, exp_log (hd w), le_div_iff₀ (hd w)]
        exact h
    · have hs := fun w => place_norm_sup_pos hP w hy0
      have eva_108 : Nonempty κ := by
        obtain ⟨j, -⟩ := Function.ne_iff.mp hy0
        exact ⟨j⟩
      have hsfin := finite_support_log_place_sup hP hy0
      refine ⟨fun w => log (rational_place_norm w M.det) + log (⨆ j, rational_place_norm w (y j)) - local_log_height κ x Λ w,
        ((h_arg_7132.union hsfin).union h_finite_129).subset ((Function.support_sub _ _).trans
          (Set.union_subset_union_left _ (Function.support_add _ _))), ?_, fun w C' C hC => ?_⟩
      · rw [finsum_sub_distrib ((h_arg_7132.union hsfin).subset (Function.support_add _ _)) h_finite_129,
          finsum_add_distrib h_arg_7132 hsfin, h_loc_1273, zero_add, sum_log_norm_eq_log_height hP hy0]
      · simp only [empty_row_matrix, Matrix.mul_zero, zero_add] at hC
        have hpos := mul_pos (hd w) (hs w)
        rw [neg_sub, ← log_mul (hd w).ne' (hs w).ne', exp_sub, exp_log hpos, le_div_iff₀ hpos, ← mul_assoc,
          Real.mul_iSup_of_nonneg (mul_nonneg (rational_place_norm_nonneg_1 hP w _) (rational_place_norm_nonneg_1 hP w _))]
        refine ciSup_le fun j => ?_
        have := hloc w C hC (some j)
        simpa [Option.elim, rational_place_norm_mul hP] using this
  obtain ⟨o, h_finite_66, h_arg_13392, h_loc_25128⟩ := key
  have hlt : ∑ᶠ w, o w < G := lt_of_not_ge fun h => hG ⟨o, h_finite_66, h, h_loc_25128⟩
  have h_le_5527 := log_factorial_four_pow_le (card κ)
  linarith

end linear_form_abs_bound

theorem prime_absolute_value_criterion : linear_form_abs_bound := fun hP _ => linear_form_abs_bound.mordell_bound_of_le hP

end w_arith.V.number_field_polynomial_2
