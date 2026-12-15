import Mathlib
import P.BaseChangeCompatibility_M94514
set_option autoImplicit false

noncomputable section
namespace finite_scale_index.RankedValueSpace
open Polynomial
section
variable {p : ℕ} (e : Loc p)

theorem valuation_sub_le_max_1 (x y : ℂ) : e.v.ν (x - y) ≤ max (e.v.ν x) (e.v.ν y) := by
  have h := e.v.nonarchimedean_sum_le_one_mul x (-y)
  rwa [← sub_eq_add_neg, AbsoluteValue.map_neg] at h

theorem valuation_add_of_lt {x y : ℂ} (h : e.v.ν y < e.v.ν x) : e.v.ν (x + y) = e.v.ν x := by
  apply le_antisymm
  · exact (e.v.nonarchimedean_sum_le_one_mul x y).trans (max_le le_rfl h.le)
  · have h2 : e.v.ν x ≤ max (e.v.ν (x + y)) (e.v.ν y) := by
      have := valuation_sub_le_max_1 e (x + y) y
      rwa [add_sub_cancel_right] at this
    rcases le_max_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.2 h)

theorem valuation_add_eq_max_of_ne {x y : ℂ} (h : e.v.ν x ≠ e.v.ν y) :
    e.v.ν (x + y) = max (e.v.ν x) (e.v.ν y) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [add_comm, valuation_add_of_lt e h1, max_eq_right h1.le]
  · rw [valuation_add_of_lt e h1, max_eq_left h1.le]

theorem valuation_sum_le {ι : Type} [DecidableEq ι] (t : ι → ℂ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ s : Finset ι, (∀ i ∈ s, e.v.ν (t i) ≤ B) → e.v.ν (∑ i ∈ s, t i) ≤ B := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _; simpa using hB
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (e.v.nonarchimedean_sum_le_one_mul _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem complex_valuation_nat_cast_le_one (n : ℕ) : e.v.ν (n : ℂ) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (e.v.nonarchimedean_sum_le_one_mul _ _).trans (max_le ih (by simp))

theorem valuation_int_cast_le_one_8 (n : ℤ) : e.v.ν (n : ℂ) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact_mod_cast complex_valuation_nat_cast_le_one e m
  · push_cast; rw [AbsoluteValue.map_neg]; exact complex_valuation_nat_cast_le_one e m

theorem valuation_prime_eq_inv : e.v.ν (p : ℂ) = (p : ℝ)⁻¹ := e.v.hp.2

theorem valuation_prime_pos : 0 < e.v.ν (p : ℂ) := by
  rw [valuation_prime_eq_inv e]; exact inv_pos.2 (by exact_mod_cast e.v.hp.1.pos)

theorem valuation_prime_lt_one : e.v.ν (p : ℂ) < 1 := by
  rw [valuation_prime_eq_inv e]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt)

theorem valuation_nat_eq_one_of_coprime (n : ℕ) (h : n.Coprime p) : e.v.ν (n : ℂ) = 1 := by
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 h
  have h1 : ((u : ℂ) * n + (w : ℂ) * p) = 1 := by exact_mod_cast huw
  apply le_antisymm (complex_valuation_nat_cast_le_one e n)
  have h2 := e.v.nonarchimedean_sum_le_one_mul ((u : ℂ) * n) ((w : ℂ) * p)
  rw [h1, AbsoluteValue.map_one, AbsoluteValue.map_mul, AbsoluteValue.map_mul] at h2
  have h3 : e.v.ν (w : ℂ) * e.v.ν (p : ℂ) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (e.v.ν.nonneg _) (valuation_int_cast_le_one_8 e w)) (valuation_prime_lt_one e)
  rcases le_max_iff.1 h2 with h4 | h4
  · exact le_trans h4 (mul_le_of_le_one_left (e.v.ν.nonneg _) (valuation_int_cast_le_one_8 e u))
  · exact absurd h4 (not_le.2 h3)

theorem mem_valuation_ring_iff_val_le_one (a : e.K) : a ∈ e.W ↔ e.v.ν (a : ℂ) ≤ 1 := by
  unfold Loc.W; rw [ValuationSubring.mem_comap]; exact e.valuation_le_pow_of_mem_pow _

theorem valuation_base_unit_eq_one (b : e.W) (hb : IsUnit b) : e.v.ν ((b : e.K) : ℂ) = 1 := by
  obtain ⟨c, hc⟩ := hb.exists_right_inv
  have h0 : ((b : e.K) : ℂ) * ((c : e.K) : ℂ) = 1 := by
    have := congrArg (fun x : e.W => ((x : e.K) : ℂ)) hc
    simpa using this
  have h1 : e.v.ν ((b : e.K) : ℂ) * e.v.ν ((c : e.K) : ℂ) = 1 := by
    rw [← AbsoluteValue.map_mul, h0, AbsoluteValue.map_one]
  have hb1 := (mem_valuation_ring_iff_val_le_one e b).1 b.2
  have hc1 := (mem_valuation_ring_iff_val_le_one e c).1 c.2
  have analytic_polynomial_condition_of_special_linear := e.v.ν.nonneg ((b : e.K) : ℂ)
  have hc0 := e.v.ν.nonneg ((c : e.K) : ℂ)
  apply le_antisymm hb1
  nlinarith

theorem coe_prime_cast : ((p : e.W) : e.K) = (p : e.K) := by simp

theorem valuation_eq_prime_pow (hW : automorphic_norm_condition_1) (a : e.W) (ha : a ≠ 0) :
    ∃ n : ℕ, e.v.ν ((a : e.K) : ℂ) = e.v.ν (p : ℂ) ^ n := by
  classical
  obtain ⟨⟨_, hϖ, hmax⟩, ⟨_, hc⟩, -⟩ := hW.2 p e
  have h_lt_1059 : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext; rw [coe_prime_cast e]; exact e.hϖ
  rw [h_lt_1059] at hmax
  have hmem : ∀ n : ℕ, ∀ x : e.W, x ∈ ((Ideal.span {(p : e.W)}) ^ n • ⊤ : Submodule e.W e.W) ↔
      ∃ b : e.W, b * (p : e.W) ^ n = x := by
    intro n x
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  have hex : ∃ n : ℕ, ¬ ∃ b : e.W, b * (p : e.W) ^ n = a := by
    by_contra eva_108
    push Not at eva_108
    apply ha
    apply hc.toIsHausdorff.haus'
    intro n
    rw [SModEq.zero, hmem]
    exact eva_108 n
  have exists_square_parameter_configuration : ∃ m, (∃ b : e.W, b * (p : e.W) ^ m = a) ∧ ¬ ∃ b : e.W, b * (p : e.W) ^ (m + 1) = a := by
    by_contra eva_108
    push Not at eva_108
    obtain ⟨n, hn⟩ := hex
    have szp_100 : ∀ n : ℕ, ∃ b : e.W, b * (p : e.W) ^ n = a := by
      intro n
      induction n with
      | zero => exact ⟨a, by simp⟩
      | succ n ih => exact eva_108 n ih
    exact hn (szp_100 n)
  obtain ⟨m, ⟨b, hb⟩, hnot⟩ := exists_square_parameter_configuration
  have hbu : IsUnit b := by
    rw [← IsLocalRing.notMem_maximalIdeal, hmax, Ideal.mem_span_singleton']
    rintro ⟨c, hc'⟩
    apply hnot
    refine ⟨c, ?_⟩
    rw [← hb, ← hc', mul_assoc, ← pow_succ']
  subst hb
  refine ⟨m, ?_⟩
  have := valuation_base_unit_eq_one e b hbu
  push_cast
  rw [AbsoluteValue.map_mul, this, one_mul, AbsoluteValue.map_pow]

theorem valuation_eq_prime_zpow (hW : automorphic_norm_condition_1) (a : e.K) (ha : a ≠ 0) :
    ∃ k : ℤ, e.v.ν (a : ℂ) = e.v.ν (p : ℂ) ^ k := by
  rcases e.W.mem_or_inv_mem a with h | h
  · have h0 : (⟨a, h⟩ : e.W) ≠ 0 := fun h0 => ha (by simpa using congrArg Subtype.val h0)
    obtain ⟨n, hn⟩ := valuation_eq_prime_pow e hW ⟨a, h⟩ h0
    exact ⟨n, by rw [zpow_natCast]; exact hn⟩
  · have h0 : (⟨a⁻¹, h⟩ : e.W) ≠ 0 := fun h0 => inv_ne_zero ha (by simpa using congrArg Subtype.val h0)
    obtain ⟨n, hn⟩ := valuation_eq_prime_pow e hW ⟨a⁻¹, h⟩ h0
    refine ⟨-(n : ℤ), ?_⟩
    have h1 : e.v.ν ((a⁻¹ : e.K) : ℂ) = (e.v.ν (a : ℂ))⁻¹ := by
      rw [Subfield.coe_inv, map_inv₀]
    rw [zpow_neg, zpow_natCast, ← hn]
    change _ = (e.v.ν ((a⁻¹ : e.K) : ℂ))⁻¹
    rw [h1, inv_inv]

theorem valuation_mem_open_unit_interval (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ)) :
    0 < e.v.ν w ∧ e.v.ν w < 1 := by
  have hp1 := valuation_prime_lt_one e
  have hp0 := valuation_prime_pos e
  refine ⟨?_, ?_⟩
  · rcases (e.v.ν.nonneg w).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow hε.ne'] at hw; linarith
  · by_contra h
    push Not at h
    have : 1 ≤ e.v.ν w ^ ε := one_le_pow₀ h
    linarith

theorem equal_valuations_force_equal_exponents (hW : automorphic_norm_condition_1) (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ))
    (a b : ℂ) (ha : a ∈ e.K) (hb : b ∈ e.K) (ha0 : a ≠ 0) (analytic_polynomial_condition_of_special_linear : b ≠ 0) (i j : ℕ) (hi : i < ε)
    (hj : j < ε) (h : e.v.ν (a * w ^ i) = e.v.ν (b * w ^ j)) : i = j := by
  obtain ⟨k, hk⟩ := valuation_eq_prime_zpow e hW ⟨a, ha⟩ (fun h0 => ha0 (by simpa using congrArg Subtype.val h0))
  obtain ⟨l, hl⟩ := valuation_eq_prime_zpow e hW ⟨b, hb⟩ (fun h0 => analytic_polynomial_condition_of_special_linear (by simpa using congrArg Subtype.val h0))
  obtain ⟨h0, h1⟩ := valuation_mem_open_unit_interval e ε hε w hw
  change e.v.ν a = _ at hk
  change e.v.ν b = _ at hl
  rw [AbsoluteValue.map_mul, AbsoluteValue.map_mul, AbsoluteValue.map_pow, AbsoluteValue.map_pow,
    hk, hl, ← hw] at h
  have key : ∀ (m : ℤ) (n : ℕ), (e.v.ν w ^ ε) ^ m * e.v.ν w ^ n = e.v.ν w ^ ((ε : ℤ) * m + n) := by
    intro m n
    rw [zpow_add₀ h0.ne', zpow_mul, zpow_natCast, zpow_natCast]
  rw [key, key] at h
  have h2 := zpow_right_injective₀ h0 h1.ne h
  have hi' : (i : ℤ) < ε := by exact_mod_cast hi
  have hj' : (j : ℤ) < ε := by exact_mod_cast hj
  have mul_vec_mem_kernel : (0 : ℤ) ≤ i := by positivity
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have exists_compatible_local_transform : k = l := by
    rcases lt_trichotomy k l with hlt | heq | hgt
    · exfalso
      have : (ε : ℤ) * k ≤ ε * l - ε := by nlinarith
      linarith
    · exact heq
    · exfalso
      have : (ε : ℤ) * l ≤ ε * k - ε := by nlinarith
      linarith
  subst exists_compatible_local_transform
  have : (i : ℤ) = j := by linarith
  exact_mod_cast this

theorem valuation_sum_of_pairwise_distinct {ι : Type} [DecidableEq ι] (t : ι → ℂ) :
    ∀ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → t i ≠ 0 → t j ≠ 0 → e.v.ν (t i) ≠ e.v.ν (t j)) →
      (∀ j ∈ s, e.v.ν (t j) ≤ e.v.ν (∑ i ∈ s, t i)) ∧
        ((∑ i ∈ s, t i) = 0 ∨ ∃ j ∈ s, e.v.ν (∑ i ∈ s, t i) = e.v.ν (t j)) := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _; simp
  · intro a s ha ih hd
    have ih' := ih (fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert ha]
    by_cases global_bound_of_local_estimates : t a = 0
    · rw [global_bound_of_local_estimates, zero_add]
      refine ⟨?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [global_bound_of_local_estimates, AbsoluteValue.map_zero]; exact e.v.ν.nonneg _
        · exact ih'.1 j hj
      · rcases ih'.2 with h | ⟨j, hj, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, h⟩
    · by_cases hS : (∑ i ∈ s, t i) = 0
      · rw [hS, add_zero]
        refine ⟨?_, Or.inr ⟨a, Finset.mem_insert_self a s, rfl⟩⟩
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact le_rfl
        · have := ih'.1 j hj
          rw [hS, AbsoluteValue.map_zero] at this
          exact this.trans (e.v.ν.nonneg _)
      · obtain ⟨j, hj, h_mem_2158⟩ := ih'.2.resolve_left hS
        have hj0 : t j ≠ 0 := by
          intro h0
          apply hS
          have : e.v.ν (∑ i ∈ s, t i) = 0 := by rw [h_mem_2158, h0, AbsoluteValue.map_zero]
          exact e.v.ν.eq_zero.1 this
        have h_ne_28 : a ≠ j := fun h => ha (h ▸ hj)
        have eva_108 : e.v.ν (t a) ≠ e.v.ν (∑ i ∈ s, t i) := by
          rw [h_mem_2158]
          exact hd a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) h_ne_28 global_bound_of_local_estimates hj0
        have hmax := valuation_add_eq_max_of_ne e eva_108
        refine ⟨?_, Or.inr ?_⟩
        · intro i hi
          rw [hmax]
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact le_max_left _ _
          · exact (ih'.1 i hi).trans (le_max_right _ _)
        · rcases le_total (e.v.ν (t a)) (e.v.ν (∑ i ∈ s, t i)) with h | h
          · exact ⟨j, Finset.mem_insert_of_mem hj, by rw [hmax, max_eq_right h, h_mem_2158]⟩
          · exact ⟨a, Finset.mem_insert_self a s, by rw [hmax, max_eq_left h]⟩

theorem distinct_power_sum_valuation (hW : automorphic_norm_condition_1) (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ))
    {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (c : ι → ℂ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j) (hfl : ∀ i ∈ s, f i < ε) (hc : ∀ i ∈ s, c i ∈ e.K) :
    (∀ j ∈ s, e.v.ν (c j * w ^ f j) ≤ e.v.ν (∑ i ∈ s, c i * w ^ f i)) ∧
      ((∑ i ∈ s, c i * w ^ f i) = 0 ∨
        ∃ j ∈ s, e.v.ν (∑ i ∈ s, c i * w ^ f i) = e.v.ν (c j * w ^ f j)) := by
  apply valuation_sum_of_pairwise_distinct e (fun i => c i * w ^ f i) s
  intro i hi j hj hij hti integral_polynomial_relation_holds heq
  have hci : c i ≠ 0 := fun h0 => hti (by simp [h0])
  have hcj : c j ≠ 0 := fun h0 => integral_polynomial_relation_holds (by simp [h0])
  exact hij (hf i hi j hj (equal_valuations_force_equal_exponents e hW ε hε w hw (c i) (c j) (hc i hi) (hc j hj) hci hcj (f i) (f j)
    (hfl i hi) (hfl j hj) heq))

theorem minpoly_of_pow_eq_prime (hW : automorphic_norm_condition_1) (ε : ℕ) (hε : 0 < ε) (A : Type) [Field A] [Algebra A ℂ]
    (hA : ∀ a : A, algebraMap A ℂ a ∈ e.K) (w : ℂ) (hw : w ^ ε = p) :
    minpoly A w = X ^ ε - C (p : A) := by
  have h_loc_11341 : e.v.ν w ^ ε = e.v.ν (p : ℂ) := by rw [← AbsoluteValue.map_pow, hw]
  have exi_115 : aeval w (X ^ ε - C (p : A)) = 0 := by simp [hw]
  have hmo : (X ^ ε - C (p : A)).Monic := monic_X_pow_sub_C _ hε.ne'
  have hint : IsIntegral A w := ⟨_, hmo, by rw [← aeval_def]; exact exi_115⟩
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmo (minpoly.dvd A w exi_115) ?_).symm
  rw [natDegree_X_pow_sub_C]
  by_contra hlt
  push Not at hlt
  have h0 : aeval w (minpoly A w) = 0 := minpoly.aeval A w
  rw [aeval_eq_sum_range] at h0
  simp_rw [Algebra.smul_def] at h0
  have h3 := (distinct_power_sum_valuation e hW ε hε w h_loc_11341 (Finset.range ((minpoly A w).natDegree + 1)) id
    (fun i => algebraMap A ℂ ((minpoly A w).coeff i)) (fun i _ j _ h => h)
    (fun i hi => by rw [Finset.mem_range] at hi; show i < ε; omega) (fun i _ => hA _)).1
    (minpoly A w).natDegree (by simp)
  simp only [id_eq] at h3
  rw [h0] at h3
  have hc : (minpoly A w).coeff (minpoly A w).natDegree = 1 := minpoly.monic hint
  rw [hc, map_one, one_mul, AbsoluteValue.map_zero, AbsoluteValue.map_pow] at h3
  exact absurd h3 (not_le.2 (pow_pos (valuation_mem_open_unit_interval e ε hε w h_loc_11341).1 _))

theorem root_of_unity_mem_base (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) {ζ : ℂ} (hζ : ζ ^ ε = 1) : ζ ∈ e.K := by
  rw [e.hK.2]
  intro δ hδ
  refine ⟨ζ, Subfield.subset_closure ⟨ε, ?_, hζ⟩, by simpa using hδ⟩
  exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2 (Nat.not_dvd_of_pos_of_lt hε hεp))

end

theorem root_eq_primitive_pow_mul (ε : ℕ) (hε : 0 < ε) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ ε) {v0 c : ℂ}
    (height_cons_one_le_sum : v0 ^ ε = c) (hp0 : c ≠ 0) (y : ℂ) (hy : y ^ ε = c) : ∃ i < ε, y = ζ ^ i * v0 := by
  have wed_100 : v0 ≠ 0 := by rintro rfl; rw [zero_pow hε.ne'] at height_cons_one_le_sum; exact hp0 height_cons_one_le_sum.symm
  have : NeZero ε := ⟨hε.ne'⟩
  obtain ⟨i, hi, h⟩ := hζ.eq_pow_of_pow_eq_one (ξ := y / v0) (by rw [div_pow, hy, height_cons_one_le_sum, div_self hp0])
  exact ⟨i, hi, by rw [h, div_mul_cancel₀ _ wed_100]⟩


section
variable {p : ℕ} (e : Loc p)

theorem mem_field_of_fixed_by_ordered_aut (hG : number_field_prime_condition_16) (F' : IntermediateField e.K ℂ) [Algebra.IsAlgebraic e.K F'] (x : ℂ)
    (hx : IsAlgebraic F' x) (h : ∀ τ : ℂ ≃+* ℂ, e.OrderedFamilyIso τ → (∀ a ∈ F', τ a = a) → τ x = x) : x ∈ F' := by
  classical
  by_contra hn
  have hi : IsIntegral F' x := hx.isIntegral
  have hsep : (minpoly F' x).Separable := (minpoly.irreducible hi).separable
  have exists_weighted_homogeneous_monic_relation : (minpoly F' x).natDegree ≠ 1 := by
    intro h1
    obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.1 h1
    apply hn
    rw [← ha]
    exact a.2
  have hpos := minpoly.natDegree_pos hi
  have hcard : Fintype.card ((minpoly F' x).rootSet ℂ) = (minpoly F' x).natDegree :=
    card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hx' : x ∈ (minpoly F' x).rootSet ℂ := by
    rw [mem_rootSet]
    exact ⟨minpoly.ne_zero hi, minpoly.aeval F' x⟩
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (α := (minpoly F' x).rootSet ℂ) (by omega) ⟨x, hx'⟩
  have hy' := y.2
  rw [mem_rootSet] at hy'
  obtain ⟨τ, hτ, h_mem_715, h_le_367⟩ := hG p e F' x y.1 inferInstance hx hy'.2
  apply hy
  apply Subtype.ext
  show y.1 = x
  rw [← h_le_367]
  exact h τ hτ h_mem_715

theorem mem_base_of_fixed_by_automorphisms (hG : number_field_prime_condition_16) (x : ℂ) (hx : IsAlgebraic e.K x)
    (h : ∀ τ : ℂ ≃+* ℂ, e.OrderedFamilyIso τ → (∀ a : e.K, τ a = a) → τ x = x) : x ∈ e.K := by
  have := mem_field_of_fixed_by_ordered_aut e hG ⊥ x (hx.tower_top (L := (⊥ : IntermediateField e.K ℂ)))
    (fun τ hτ hF => h τ hτ (fun a => hF _ (IntermediateField.algebraMap_mem _ a)))
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 this
  rw [← ha]
  exact a.2

theorem algebra_map_bot_mem_base (a : (⊥ : IntermediateField e.K ℂ)) :
    algebraMap (⊥ : IntermediateField e.K ℂ) ℂ a ∈ e.K := by
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.1 a.2
  show (a : ℂ) ∈ e.K
  rw [← hb]
  exact b.2

theorem exists_ordered_aut_map_root (hW : automorphic_norm_condition_1) (hG : number_field_prime_condition_16) (ε : ℕ) (hε : 0 < ε) (x y : ℂ) (hx : x ^ ε = p)
    (hy : y ^ ε = p) : ∃ τ : ℂ ≃+* ℂ, e.OrderedFamilyIso τ ∧ (∀ a : e.K, τ a = a) ∧ τ x = y := by
  have hm := minpoly_of_pow_eq_prime e hW ε hε (⊥ : IntermediateField e.K ℂ) (algebra_map_bot_mem_base e) x hx
  have hxi : IsAlgebraic (⊥ : IntermediateField e.K ℂ) x := by
    refine ⟨X ^ ε - C (p : (⊥ : IntermediateField e.K ℂ)), (monic_X_pow_sub_C _ hε.ne').ne_zero, ?_⟩
    simp [hx]
  obtain ⟨τ, hτ, h_mem_715, h_le_367⟩ := hG p e ⊥ x y inferInstance hxi (by rw [hm]; simp [hy])
  exact ⟨τ, hτ, fun a => h_mem_715 _ (IntermediateField.algebraMap_mem _ a), h_le_367⟩

theorem is_integral_of_pow_eq_prime (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (height_cons_one_le_sum : v0 ^ ε = p) : IsIntegral e.K v0 := by
  refine ⟨X ^ ε - C (p : e.K), monic_X_pow_sub_C _ hε.ne', ?_⟩
  rw [← aeval_def]
  simp [height_cons_one_le_sum]

theorem adjoin_root_power_basis_dim (hW : automorphic_norm_condition_1) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (height_cons_one_le_sum : v0 ^ ε = p) :
    (IntermediateField.adjoin.powerBasis (is_integral_of_pow_eq_prime e ε hε v0 height_cons_one_le_sum)).dim = ε := by
  show (minpoly e.K v0).natDegree = ε
  rw [minpoly_of_pow_eq_prime e hW ε hε e.K (fun a => a.2) v0 height_cons_one_le_sum, natDegree_X_pow_sub_C]

theorem power_basis_embedding_expansion {v0 : ℂ} (hx : IsIntegral e.K v0) (y : IntermediateField.adjoin e.K {v0}) :
    (y : ℂ) = ∑ i : Fin (IntermediateField.adjoin.powerBasis hx).dim,
      (((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ) := by
  conv_lhs => rw [← (IntermediateField.adjoin.powerBasis hx).basis.sum_repr y]
  rw [IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IntermediateField.coe_smul, PowerBasis.coe_basis, IntermediateField.adjoin.powerBasis_gen,
    IntermediateField.coe_pow, IntermediateField.AdjoinSimple.coe_gen, Algebra.smul_def]
  rfl

theorem mem_adjoin_of_mem_base (v0 b : ℂ) (hb : b ∈ e.K) : b ∈ IntermediateField.adjoin e.K {v0} :=
  IntermediateField.algebraMap_mem _ (⟨b, hb⟩ : e.K)

theorem mem_adjoin_singleton_self (v0 : ℂ) : v0 ∈ IntermediateField.adjoin e.K {v0} :=
  IntermediateField.mem_adjoin_simple_self (F := e.K) (α := v0)

theorem power_basis_valuation_bound (hW : automorphic_norm_condition_1) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (h_lt_346 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : IntermediateField.adjoin e.K {v0}) :
    (∀ i, e.v.ν ((((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ))
        ≤ e.v.ν (y : ℂ)) ∧
      ((y : ℂ) = 0 ∨ ∃ i, e.v.ν (y : ℂ) =
        e.v.ν ((((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ))) := by
  classical
  have h := distinct_power_sum_valuation e hW ε hε v0 h_lt_346 Finset.univ
    (fun i : Fin (IntermediateField.adjoin.powerBasis hx).dim => (i : ℕ))
    (fun i => (((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ))
    (fun i _ j _ h => Fin.ext h) (fun i _ => by rw [← hdim]; exact i.2)
    (fun i _ => ((IntermediateField.adjoin.powerBasis hx).basis.repr y i).2)
  rw [power_basis_embedding_expansion e hx y]
  refine ⟨fun i => h.1 i (Finset.mem_univ i), ?_⟩
  rcases h.2 with h0 | ⟨j, -, hj⟩
  · exact Or.inl h0
  · exact Or.inr ⟨j, hj⟩

theorem valuation_of_mem_adjoin_root (hW : automorphic_norm_condition_1) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (h_lt_346 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) (hy0 : y ≠ 0) :
    ∃ k : ℤ, e.v.ν y = e.v.ν v0 ^ k := by
  obtain ⟨-, h2⟩ := power_basis_valuation_bound e hW ε hε v0 h_lt_346 hx hdim ⟨y, hy⟩
  rcases h2 with h0 | ⟨i, hi⟩
  · exact absurd h0 hy0
  · have hc0 : ((IntermediateField.adjoin.powerBasis hx).basis.repr ⟨y, hy⟩ i : e.K) ≠ 0 := by
      intro h0
      apply hy0
      have : e.v.ν y = 0 := by
        change e.v.ν ((⟨y, hy⟩ : IntermediateField.adjoin e.K {v0}) : ℂ) = 0
        rw [hi, h0]
        simp
      exact e.v.ν.eq_zero.1 this
    obtain ⟨k, hk⟩ := valuation_eq_prime_zpow e hW _ hc0
    refine ⟨(ε : ℤ) * k + ((i : ℕ) : ℤ), ?_⟩
    have h0 := (valuation_mem_open_unit_interval e ε hε v0 h_lt_346).1
    change e.v.ν ((⟨y, hy⟩ : IntermediateField.adjoin e.K {v0}) : ℂ) = _
    rw [hi, AbsoluteValue.map_mul, AbsoluteValue.map_pow, hk, ← h_lt_346, zpow_add₀ h0.ne', zpow_mul,
      zpow_natCast, zpow_natCast]

theorem adjoin_power_basis_expansion (hW : automorphic_norm_condition_1) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (h_lt_346 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) (h1 : e.v.ν y < 1) : e.v.ν y ≤ e.v.ν v0 := by
  by_cases hy0 : y = 0
  · rw [hy0, AbsoluteValue.map_zero]
    exact e.v.ν.nonneg _
  obtain ⟨k, hk⟩ := valuation_of_mem_adjoin_root e hW ε hε v0 h_lt_346 hx hdim y hy hy0
  obtain ⟨h0, h_loc_21736⟩ := valuation_mem_open_unit_interval e ε hε v0 h_lt_346
  rw [hk] at h1 ⊢
  have val_151 : 1 ≤ k := by
    by_contra hlt
    push Not at hlt
    have : (1 : ℝ) ≤ e.v.ν v0 ^ k := one_le_zpow_of_nonpos₀ h0 h_loc_21736.le (by omega)
    linarith
  calc e.v.ν v0 ^ k ≤ e.v.ν v0 ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ h0 h_loc_21736.le val_151
    _ = e.v.ν v0 := zpow_one _

theorem valuation_conjugate_sub_lt_one (hW : automorphic_norm_condition_1) (τ : ℂ ≃+* ℂ) (hτ : e.OrderedFamilyIso τ) (h_loc_21611 : ∀ a : e.K, τ a = a) (y : ℂ)
    (hy : e.v.ν y ≤ 1) : e.v.ν (τ y - y) < 1 := by
  obtain ⟨a, ha⟩ := (hW.2 p e).2.2.2.2.2.2.1 ⟨y, (e.valuation_le_pow_of_mem_pow y).2 hy⟩
  have h1 : e.v.ν (y - ((a : e.K) : ℂ)) < 1 := ha
  have h2 : τ y - y = τ (y - ((a : e.K) : ℂ)) - (y - ((a : e.K) : ℂ)) := by
    rw [map_sub, h_loc_21611]
    ring
  rw [h2]
  calc e.v.ν (τ (y - ((a : e.K) : ℂ)) - (y - ((a : e.K) : ℂ)))
      ≤ max (e.v.ν (τ (y - ((a : e.K) : ℂ)))) (e.v.ν (y - ((a : e.K) : ℂ))) := valuation_sub_le_max_1 e _ _
    _ < 1 := by rw [hτ]; simpa using h1

theorem map_mem_adjoin_of_generator (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ) (height_cons_one_le_sum : v0 ^ ε = p)
    (hx : IsIntegral e.K v0) (g : ℂ →+* ℂ) (hg : ∀ a : e.K, g a ∈ e.K) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) : g y ∈ IntermediateField.adjoin e.K {v0} := by
  have hζ := Complex.isPrimitiveRoot_exp ε hε.ne'
  have h_loc_6259 : (g v0) ^ ε = p := by rw [← map_pow, height_cons_one_le_sum, map_natCast]
  obtain ⟨i, -, hi⟩ := root_eq_primitive_pow_mul ε hε hζ height_cons_one_le_sum (by exact_mod_cast e.v.hp.1.ne_zero) (g v0) h_loc_6259
  have hlo_158 := root_of_unity_mem_base e ε hε hεp hζ.pow_eq_one
  have hy' := power_basis_embedding_expansion e hx ⟨y, hy⟩
  change y = _ at hy'
  rw [hy', map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_mul, map_pow, hi]
  exact mul_mem (mem_adjoin_of_mem_base e v0 _ (hg _))
    (pow_mem (mul_mem (pow_mem (mem_adjoin_of_mem_base e v0 _ hlo_158) _) (mem_adjoin_singleton_self e v0)) _)

theorem agree_on_adjoin_of_agree_on_generator {v0 : ℂ} (hx : IsIntegral e.K v0) (g1 g2 : ℂ →+* ℂ) (h1 : ∀ a : e.K, g1 a = a)
    (h2 : ∀ a : e.K, g2 a = a) (wed_100 : g1 v0 = g2 v0) (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) :
    g1 y = g2 y := by
  have hy' := power_basis_embedding_expansion e hx ⟨y, hy⟩
  change y = _ at hy'
  rw [hy', map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, h1, h2, wed_100]

theorem primitive_root_adjoin_automorphism (hW : automorphic_norm_condition_1) (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ)
    (h_lt_346 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ)) (hx : IsIntegral e.K v0)
    (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ ε)
    (τ : ℂ →+* ℂ) (h_loc_21611 : ∀ a : e.K, τ a = a) (h_loc_12933 : τ v0 = ζ * v0) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) (h_loc_18371 : τ y = y) : y ∈ e.K := by
  classical
  have hy' := power_basis_embedding_expansion e hx ⟨y, hy⟩
  change y = _ at hy'
  set pb := IntermediateField.adjoin.powerBasis hx with hpb
  set c : Fin pb.dim → e.K := fun i => pb.basis.repr ⟨y, hy⟩ i with hc
  have hlo_158 := root_of_unity_mem_base e ε hε hεp hζ.pow_eq_one
  have h_loc_22206 : τ y = ∑ i : Fin pb.dim, (c i : ℂ) * ζ ^ (i : ℕ) * v0 ^ (i : ℕ) := by
    conv_lhs => rw [hy']
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, h_loc_21611, h_loc_12933, mul_pow]
    ring
  have hdiff : ∑ i : Fin pb.dim, (c i : ℂ) * (ζ ^ (i : ℕ) - 1) * v0 ^ (i : ℕ) = 0 := by
    have e1 : ∑ i : Fin pb.dim, (c i : ℂ) * (ζ ^ (i : ℕ) - 1) * v0 ^ (i : ℕ) = τ y - y := by
      rw [h_loc_22206]
      conv_rhs => rw [hy']
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, h_loc_18371, sub_self]
  have height_cons_one_le_sum : v0 ≠ 0 := by
    intro h0
    have := (valuation_mem_open_unit_interval e ε hε v0 h_lt_346).1
    rw [h0, AbsoluteValue.map_zero] at this
    exact lt_irrefl _ this
  have h_loc_5629 : ∀ j : Fin pb.dim, (j : ℕ) ≠ 0 → (c j : ℂ) = 0 := by
    intro j hj
    have hm := (distinct_power_sum_valuation e hW ε hε v0 h_lt_346 Finset.univ (fun i : Fin pb.dim => (i : ℕ))
      (fun i => (c i : ℂ) * (ζ ^ (i : ℕ) - 1)) (fun i _ j _ h => Fin.ext h)
      (fun i _ => by rw [← hdim]; exact i.2)
      (fun i _ => mul_mem (c i).2 (sub_mem (pow_mem hlo_158 _) (one_mem _)))).1 j (Finset.mem_univ _)
    beta_reduce at hm
    rw [hdiff, AbsoluteValue.map_zero] at hm
    have h0 : (c j : ℂ) * (ζ ^ (j : ℕ) - 1) * v0 ^ (j : ℕ) = 0 :=
      e.v.ν.eq_zero.1 (le_antisymm hm (e.v.ν.nonneg _))
    have hz : ζ ^ (j : ℕ) - 1 ≠ 0 :=
      sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt hj (by rw [← hdim]; exact j.2))
    rcases mul_eq_zero.1 h0 with h | h
    · exact (mul_eq_zero.1 h).resolve_right hz
    · exact absurd h (pow_ne_zero _ height_cons_one_le_sum)
  have h0d : 0 < pb.dim := by rw [hdim]; exact hε
  rw [hy', Finset.sum_eq_single ⟨0, h0d⟩]
  · simp only [pow_zero, mul_one]
    exact (c _).2
  · intro j _ hj
    rw [h_loc_5629 j (fun h => hj (Fin.ext h)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end

section
variable {p : ℕ} (e : Loc p)

theorem valuation_pow_eq_prime (ε : ℕ) (v0 : ℂ) (height_cons_one_le_sum : v0 ^ ε = p) : e.v.ν v0 ^ ε = e.v.ν (p : ℂ) := by
  rw [← AbsoluteValue.map_pow, height_cons_one_le_sum]

include e in
theorem prime_root_ne_zero (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (height_cons_one_le_sum : v0 ^ ε = p) : v0 ≠ 0 := by
  rintro rfl
  rw [zero_pow hε.ne'] at height_cons_one_le_sum
  exact (by exact_mod_cast e.v.hp.1.ne_zero : (p : ℂ) ≠ 0) height_cons_one_le_sum.symm

theorem valuation_le_uniformizer_of_lt_one (hW : automorphic_norm_condition_1) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (height_cons_one_le_sum : v0 ^ ε = p) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) (h1 : e.v.ν y < 1) : e.v.ν y ≤ e.v.ν v0 :=
  adjoin_power_basis_expansion e hW ε hε v0 (valuation_pow_eq_prime e ε v0 height_cons_one_le_sum) (is_integral_of_pow_eq_prime e ε hε v0 height_cons_one_le_sum)
    (adjoin_root_power_basis_dim e hW ε hε v0 height_cons_one_le_sum) y hy h1

abbrev subfield_of_complex_point (v0 : ℂ) : Subfield ℂ := (IntermediateField.adjoin e.K {v0}).toSubfield

abbrev point_valuation_subring (v0 : ℂ) : ValuationSubring (subfield_of_complex_point e v0) := e.w.V.comap (subfield_of_complex_point e v0).subtype

theorem mem_point_valuation_subring_iff (v0 : ℂ) (x : subfield_of_complex_point e v0) : x ∈ point_valuation_subring e v0 ↔ e.v.ν (x : ℂ) ≤ 1 := by
  rw [ValuationSubring.mem_comap]
  exact e.valuation_le_pow_of_mem_pow _

theorem dvd_iff_valuation_le (v0 : ℂ) (x z : point_valuation_subring e v0) (hz : ((z : subfield_of_complex_point e v0) : ℂ) ≠ 0) :
    (∃ a : point_valuation_subring e v0, a * z = x) ↔
      e.v.ν ((x : subfield_of_complex_point e v0) : ℂ) ≤ e.v.ν ((z : subfield_of_complex_point e v0) : ℂ) := by
  constructor
  · rintro ⟨a, rfl⟩
    have ha := (mem_point_valuation_subring_iff e v0 a).1 a.2
    show e.v.ν (((a : subfield_of_complex_point e v0) : ℂ) * ((z : subfield_of_complex_point e v0) : ℂ)) ≤ _
    rw [AbsoluteValue.map_mul]
    exact mul_le_of_le_one_left (e.v.ν.nonneg _) ha
  · intro h
    have hz' : (z : subfield_of_complex_point e v0) ≠ 0 := fun h0 => hz (by rw [h0]; rfl)
    refine ⟨⟨(x : subfield_of_complex_point e v0) / z, ?_⟩, ?_⟩
    · rw [mem_point_valuation_subring_iff]
      show e.v.ν (((x : subfield_of_complex_point e v0) : ℂ) / ((z : subfield_of_complex_point e v0) : ℂ)) ≤ 1
      rw [map_div₀]
      exact div_le_one_of_le₀ h (e.v.ν.nonneg _)
    · apply Subtype.ext
      show (x : subfield_of_complex_point e v0) / z * z = x
      exact div_mul_cancel₀ _ hz'

theorem mem_maximal_ideal_iff_point_valuation_lt_one (v0 : ℂ) (x : point_valuation_subring e v0) :
    x ∈ IsLocalRing.maximalIdeal (point_valuation_subring e v0) ↔ e.v.ν ((x : subfield_of_complex_point e v0) : ℂ) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hx1 := (mem_point_valuation_subring_iff e v0 x).1 x.2
  constructor
  · intro h_loc_6260
    rcases hx1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply h_loc_6260
      have hx0 : (x : subfield_of_complex_point e v0) ≠ 0 := by
        intro h0
        rw [h0] at h
        simp at h
      have hinv : (x : subfield_of_complex_point e v0)⁻¹ ∈ point_valuation_subring e v0 := by
        rw [mem_point_valuation_subring_iff]
        show e.v.ν (((x : subfield_of_complex_point e v0) : ℂ))⁻¹ ≤ 1
        rw [map_inv₀, h, inv_one]
      exact IsUnit.of_mul_eq_one (a := x) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hx0))
  · intro h hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have h2 : ((x : subfield_of_complex_point e v0) : ℂ) * ((y : subfield_of_complex_point e v0) : ℂ) = 1 :=
      congrArg (fun t : point_valuation_subring e v0 => ((t : subfield_of_complex_point e v0) : ℂ)) hy
    have h3 := congrArg e.v.ν h2
    rw [AbsoluteValue.map_mul, AbsoluteValue.map_one] at h3
    have hy1 := (mem_point_valuation_subring_iff e v0 y).1 y.2
    have := mul_le_of_le_one_right (e.v.ν.nonneg ((x : subfield_of_complex_point e v0) : ℂ)) hy1
    linarith

theorem mem_maximal_ideal_iff_valuation_le (hW : automorphic_norm_condition_1) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (height_cons_one_le_sum : v0 ^ ε = p)
    (x : point_valuation_subring e v0) :
    x ∈ IsLocalRing.maximalIdeal (point_valuation_subring e v0) ↔ e.v.ν ((x : subfield_of_complex_point e v0) : ℂ) ≤ e.v.ν v0 := by
  rw [mem_maximal_ideal_iff_point_valuation_lt_one]
  constructor
  · intro h
    exact valuation_le_uniformizer_of_lt_one e hW ε hε v0 height_cons_one_le_sum _ (x : subfield_of_complex_point e v0).2 h
  · intro h
    exact lt_of_le_of_lt h (valuation_mem_open_unit_interval e ε hε v0 (valuation_pow_eq_prime e ε v0 height_cons_one_le_sum)).2

theorem maximal_ideal_eq_span_root (hW : automorphic_norm_condition_1) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (height_cons_one_le_sum : v0 ^ ε = p)
    (distinguished_relation_term_1 : point_valuation_subring e v0) (h_iff_47 : ((distinguished_relation_term_1 : subfield_of_complex_point e v0) : ℂ) = v0) :
    IsLocalRing.maximalIdeal (point_valuation_subring e v0) = Ideal.span {distinguished_relation_term_1} := by
  ext x
  rw [mem_maximal_ideal_iff_valuation_le e hW ε hε v0 height_cons_one_le_sum, Ideal.mem_span_singleton',
    dvd_iff_valuation_le e v0 x distinguished_relation_term_1 (by rw [h_iff_47]; exact prime_root_ne_zero e ε hε v0 height_cons_one_le_sum), h_iff_47]

theorem mem_uniformizer_power_smul (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (height_cons_one_le_sum : v0 ^ ε = p) (distinguished_relation_term_1 : point_valuation_subring e v0)
    (h_iff_47 : ((distinguished_relation_term_1 : subfield_of_complex_point e v0) : ℂ) = v0) (n : ℕ) (x : point_valuation_subring e v0) :
    x ∈ (Ideal.span {distinguished_relation_term_1} ^ n • ⊤ : Submodule (point_valuation_subring e v0) (point_valuation_subring e v0)) ↔
      e.v.ν ((x : subfield_of_complex_point e v0) : ℂ) ≤ e.v.ν v0 ^ n := by
  have hc : (((distinguished_relation_term_1 ^ n : point_valuation_subring e v0) : subfield_of_complex_point e v0) : ℂ) = v0 ^ n := by
    rw [show (((distinguished_relation_term_1 ^ n : point_valuation_subring e v0) : subfield_of_complex_point e v0) : ℂ) = (((distinguished_relation_term_1 : point_valuation_subring e v0) : subfield_of_complex_point e v0) : ℂ) ^ n from rfl, h_iff_47]
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton',
    dvd_iff_valuation_le e v0 x (distinguished_relation_term_1 ^ n) (by rw [hc]; exact pow_ne_zero _ (prime_root_ne_zero e ε hε v0 height_cons_one_le_sum)), hc,
    AbsoluteValue.map_pow]

theorem point_ring_is_principal (hW : automorphic_norm_condition_1) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (height_cons_one_le_sum : v0 ^ ε = p) :
    IsPrincipalIdealRing (point_valuation_subring e v0) := by
  classical
  have h_lt_346 := valuation_pow_eq_prime e ε v0 height_cons_one_le_sum
  obtain ⟨h0, h1⟩ := valuation_mem_open_unit_interval e ε hε v0 h_lt_346
  have com_102 : ∀ x : point_valuation_subring e v0, ((x : subfield_of_complex_point e v0) : ℂ) ≠ 0 →
      ∃ n : ℕ, e.v.ν ((x : subfield_of_complex_point e v0) : ℂ) = e.v.ν v0 ^ n := by
    intro x hx0
    obtain ⟨k, hk⟩ := valuation_of_mem_adjoin_root e hW ε hε v0 h_lt_346 (is_integral_of_pow_eq_prime e ε hε v0 height_cons_one_le_sum)
      (adjoin_root_power_basis_dim e hW ε hε v0 height_cons_one_le_sum) _ (x : subfield_of_complex_point e v0).2 hx0
    have matrix_comparison_of_local_data : 0 ≤ k := by
      by_contra hlt
      push Not at hlt
      have hx1 := (mem_point_valuation_subring_iff e v0 x).1 x.2
      rw [hk] at hx1
      have := one_lt_zpow_of_neg₀ h0 h1 hlt
      linarith
    exact ⟨k.toNat, by rw [hk, ← zpow_natCast, Int.toNat_of_nonneg matrix_comparison_of_local_data]⟩
  refine ⟨fun I => ?_⟩
  by_cases hI : ∃ x ∈ I, ((x : subfield_of_complex_point e v0) : ℂ) ≠ 0
  · have hex : ∃ n : ℕ, ∃ x ∈ I, ((x : subfield_of_complex_point e v0) : ℂ) ≠ 0 ∧
        e.v.ν ((x : subfield_of_complex_point e v0) : ℂ) = e.v.ν v0 ^ n := by
      obtain ⟨x, hxI, hx0⟩ := hI
      obtain ⟨n, hn⟩ := com_102 x hx0
      exact ⟨n, x, hxI, hx0, hn⟩
    obtain ⟨x, hxI, hx0, hxn⟩ := Nat.find_spec hex
    refine ⟨⟨x, ?_⟩⟩
    apply le_antisymm
    · intro y hyI
      show y ∈ Ideal.span {x}
      rw [Ideal.mem_span_singleton', dvd_iff_valuation_le e v0 y x hx0, hxn]
      by_cases hy0 : ((y : subfield_of_complex_point e v0) : ℂ) = 0
      · rw [hy0, AbsoluteValue.map_zero]
        exact pow_nonneg h0.le _
      · obtain ⟨m, hm⟩ := com_102 y hy0
        rw [hm]
        exact pow_le_pow_of_le_one h0.le h1.le (Nat.find_min' hex ⟨y, hyI, hy0, hm⟩)
    · show Ideal.span {x} ≤ I
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hxI
  · push Not at hI
    refine ⟨⟨0, ?_⟩⟩
    show I = Ideal.span {0}
    rw [Ideal.span_singleton_eq_bot.2 rfl, eq_bot_iff]
    intro y hy
    rw [Ideal.mem_bot]
    exact Subtype.ext (Subtype.ext (hI y hy))

theorem point_ring_is_noetherian (hW : automorphic_norm_condition_1) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (height_cons_one_le_sum : v0 ^ ε = p) :
    IsNoetherianRing (point_valuation_subring e v0) := by
  have := point_ring_is_principal e hW ε hε v0 height_cons_one_le_sum
  infer_instance

theorem adic_complete_valuation_ring (hW : automorphic_norm_condition_1) : IsAdicComplete (IsLocalRing.maximalIdeal e.W) e.W := by
  obtain ⟨⟨_, hϖ, hmax⟩, ⟨_, hc⟩, -⟩ := hW.2 p e
  have h_lt_1059 : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext
    rw [coe_prime_cast e]
    exact e.hϖ
  rw [hmax, h_lt_1059]
  exact hc

def point_subfield_inclusion (v0 : ℂ) : e.K →+* subfield_of_complex_point e v0 :=
  e.K.subtype.codRestrict (subfield_of_complex_point e v0) (fun a => mem_adjoin_of_mem_base e v0 _ a.2)

def point_valuation_ring_inclusion (v0 : ℂ) : e.W →+* point_valuation_subring e v0 :=
  ((point_subfield_inclusion e v0).comp e.W.subtype).codRestrict (point_valuation_subring e v0)
    (fun a => (mem_point_valuation_subring_iff e v0 _).2 ((mem_valuation_ring_iff_val_le_one e a).1 a.2))

theorem valuation_point_unit_eq_one (v0 : ℂ) (x : point_valuation_subring e v0) (hx : IsUnit x) :
    e.v.ν ((x : subfield_of_complex_point e v0) : ℂ) = 1 := by
  have h1 := (mem_point_valuation_subring_iff e v0 x).1 x.2
  have h2 : ¬ e.v.ν ((x : subfield_of_complex_point e v0) : ℂ) < 1 := by
    rw [← mem_maximal_ideal_iff_point_valuation_lt_one]
    exact IsLocalRing.notMem_maximalIdeal.2 hx
  linarith [not_lt.1 h2]

instance evaluation_is_local_hom (v0 : ℂ) : IsLocalHom (point_valuation_ring_inclusion e v0) := by
  refine ⟨fun a ha => ?_⟩
  have h1 : e.v.ν ((a : e.K) : ℂ) = 1 := valuation_point_unit_eq_one e v0 _ ha
  have ha0 : (a : e.K) ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
  have hinv : (a : e.K)⁻¹ ∈ e.W := by
    rw [mem_valuation_ring_iff_val_le_one]
    show e.v.ν (((a : e.K) : ℂ))⁻¹ ≤ 1
    rw [map_inv₀, h1, inv_one]
  exact IsUnit.of_mul_eq_one (a := a) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ha0))

theorem point_residue_field_is_alg_closed (hW : automorphic_norm_condition_1) (v0 : ℂ) : IsAlgClosed (IsLocalRing.ResidueField (point_valuation_subring e v0)) := by
  have := (hW.2 p e).2.2.2.2.2.1
  have hsurj : Function.Surjective (IsLocalRing.ResidueField.map (point_valuation_ring_inclusion e v0)) := by
    intro r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    have hx1 := (mem_point_valuation_subring_iff e v0 x).1 x.2
    obtain ⟨a, ha⟩ := (hW.2 p e).2.2.2.2.2.2.1 ⟨((x : subfield_of_complex_point e v0) : ℂ), (e.valuation_le_pow_of_mem_pow _).2 hx1⟩
    refine ⟨IsLocalRing.residue e.W a, ?_⟩
    rw [IsLocalRing.ResidueField.map_residue]
    apply Ideal.Quotient.eq.2
    rw [mem_maximal_ideal_iff_point_valuation_lt_one]
    have h : e.v.ν (((x : subfield_of_complex_point e v0) : ℂ) - ((a : e.K) : ℂ)) < 1 := ha
    have h' : e.v.ν ((((point_valuation_ring_inclusion e v0 a - x : point_valuation_subring e v0)) : subfield_of_complex_point e v0) : ℂ) =
        e.v.ν (((x : subfield_of_complex_point e v0) : ℂ) - ((a : e.K) : ℂ)) := by
      rw [← AbsoluteValue.map_neg]
      congr 1
      show -(((a : e.K) : ℂ) - ((x : subfield_of_complex_point e v0) : ℂ)) = ((x : subfield_of_complex_point e v0) : ℂ) - ((a : e.K) : ℂ)
      ring
    rw [h']
    exact h
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective _ ⟨RingHom.injective _, hsurj⟩)

end

section
variable {p : ℕ} (e : Loc p)

theorem valuation_le_of_mul_root_pow_le (hW : automorphic_norm_condition_1) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (h_lt_346 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (c : ℂ) (hc : c ∈ e.K) (i : ℕ) (hi : i < ε) (k : ℤ)
    (h : e.v.ν c * e.v.ν v0 ^ i ≤ e.v.ν (p : ℂ) ^ k) : e.v.ν c ≤ e.v.ν (p : ℂ) ^ k := by
  by_cases hc0 : c = 0
  · rw [hc0, AbsoluteValue.map_zero]
    exact (zpow_pos (valuation_prime_pos e) _).le
  obtain ⟨j, hj⟩ := valuation_eq_prime_zpow e hW ⟨c, hc⟩ (fun h0 => hc0 (by simpa using congrArg Subtype.val h0))
  change e.v.ν c = _ at hj
  obtain ⟨h0, h1⟩ := valuation_mem_open_unit_interval e ε hε v0 h_lt_346
  rw [hj] at h ⊢
  have key : ∀ m : ℤ, e.v.ν (p : ℂ) ^ m = e.v.ν v0 ^ ((ε : ℤ) * m) := by
    intro m
    rw [← h_lt_346, zpow_mul, zpow_natCast]
  rw [key j, key k, ← zpow_natCast (e.v.ν v0) i, ← zpow_add₀ h0.ne'] at h
  rw [key j, key k]
  have h2 := (zpow_le_zpow_iff_right_of_lt_one₀ h0 h1).1 h
  apply zpow_le_zpow_right_of_le_one₀ h0 h1.le
  have hi' : (i : ℤ) < ε := by exact_mod_cast hi
  have hkj : k ≤ j := by
    by_contra hlt
    push Not at hlt
    have : (ε : ℤ) * (j + 1) ≤ ε * k := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    linarith
  exact mul_le_mul_of_nonneg_left hkj (by positivity)

abbrev prime_root_extension (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (height_cons_one_le_sum : v0 ^ ε = p) :=
  IntermediateField.adjoin.powerBasis (is_integral_of_pow_eq_prime e ε hε v0 height_cons_one_le_sum)

theorem basis_coefficient_valuation_bound (hW : automorphic_norm_condition_1) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (height_cons_one_le_sum : v0 ^ ε = p)
    (y : IntermediateField.adjoin e.K {v0}) (k : ℤ) (hy : e.v.ν (y : ℂ) ≤ e.v.ν (p : ℂ) ^ k)
    (i : Fin (prime_root_extension e ε hε v0 height_cons_one_le_sum).dim) :
    e.v.ν (((prime_root_extension e ε hε v0 height_cons_one_le_sum).basis.repr y i : e.K) : ℂ) ≤ e.v.ν (p : ℂ) ^ k := by
  have h_lt_346 := valuation_pow_eq_prime e ε v0 height_cons_one_le_sum
  have hdim := adjoin_root_power_basis_dim e hW ε hε v0 height_cons_one_le_sum
  have h := (power_basis_valuation_bound e hW ε hε v0 h_lt_346 (is_integral_of_pow_eq_prime e ε hε v0 height_cons_one_le_sum) hdim y).1 i
  rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow] at h
  exact valuation_le_of_mul_root_pow_le e hW ε hε v0 h_lt_346 _ (Subtype.prop _) i (lt_of_lt_of_eq i.2 hdim) k (h.trans hy)

theorem mem_maximal_ideal_pow_iff_valuation_le (hW : automorphic_norm_condition_1) (n : ℕ) (a : e.W) :
    a ∈ (IsLocalRing.maximalIdeal e.W ^ n • ⊤ : Submodule e.W e.W) ↔
      e.v.ν ((a : e.K) : ℂ) ≤ e.v.ν (p : ℂ) ^ n := by
  obtain ⟨⟨_, hϖ, hmax⟩, -⟩ := hW.2 p e
  have h_lt_1059 : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext
    rw [coe_prime_cast e]
    exact e.hϖ
  rw [hmax, h_lt_1059, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  have h_loc_21698 : (p : e.K) ≠ 0 := by exact_mod_cast e.v.hp.1.ne_zero
  constructor
  · rintro ⟨b, rfl⟩
    have hb := (mem_valuation_ring_iff_val_le_one e b).1 b.2
    have hc : (((b * (p : e.W) ^ n : e.W) : e.K) : ℂ) = ((b : e.K) : ℂ) * (p : ℂ) ^ n := by
      push_cast
      rfl
    rw [hc, AbsoluteValue.map_mul, AbsoluteValue.map_pow]
    exact mul_le_of_le_one_left (pow_nonneg (e.v.ν.nonneg _) _) hb
  · intro h
    refine ⟨⟨(a : e.K) / (p : e.K) ^ n, ?_⟩, ?_⟩
    · rw [mem_valuation_ring_iff_val_le_one]
      have hc : (((a : e.K) / (p : e.K) ^ n : e.K) : ℂ) = ((a : e.K) : ℂ) / (p : ℂ) ^ n := by
        push_cast
        rfl
      rw [hc, map_div₀, AbsoluteValue.map_pow]
      exact div_le_one_of_le₀ h (pow_nonneg (e.v.ν.nonneg _) _)
    · apply Subtype.ext
      show (a : e.K) / (p : e.K) ^ n * (((p : e.W) ^ n : e.W) : e.K) = a
      rw [show (((p : e.W) ^ n : e.W) : e.K) = (p : e.K) ^ n by push_cast; rfl]
      exact div_mul_cancel₀ _ (pow_ne_zero _ h_loc_21698)

theorem point_ring_is_adic_complete (hW : automorphic_norm_condition_1) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (height_cons_one_le_sum : v0 ^ ε = p)
    (distinguished_relation_term_1 : point_valuation_subring e v0) (h_iff_47 : ((distinguished_relation_term_1 : subfield_of_complex_point e v0) : ℂ) = v0) :
    IsAdicComplete (IsLocalRing.maximalIdeal (point_valuation_subring e v0)) (point_valuation_subring e v0) := by
  classical
  have h_lt_346 := valuation_pow_eq_prime e ε v0 height_cons_one_le_sum
  obtain ⟨h0, h1⟩ := valuation_mem_open_unit_interval e ε hε v0 h_lt_346
  have hmem := mem_uniformizer_power_smul e ε hε v0 height_cons_one_le_sum distinguished_relation_term_1 h_iff_47
  rw [maximal_ideal_eq_span_root e hW ε hε v0 height_cons_one_le_sum distinguished_relation_term_1 h_iff_47]
  have hH : IsHausdorff (Ideal.span {distinguished_relation_term_1}) (point_valuation_subring e v0) := by
    refine ⟨fun x hx => ?_⟩
    have hx' : ∀ n : ℕ, e.v.ν ((x : subfield_of_complex_point e v0) : ℂ) ≤ e.v.ν v0 ^ n := fun n =>
      (hmem n x).1 (SModEq.zero.1 (hx n))
    by_contra hx0
    have hpos : 0 < e.v.ν ((x : subfield_of_complex_point e v0) : ℂ) := by
      rcases (e.v.ν.nonneg ((x : subfield_of_complex_point e v0) : ℂ)).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hx0
        exact Subtype.ext (Subtype.ext (e.v.ν.eq_zero.1 h.symm))
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos h1
    exact absurd (hx' n) (not_le.2 hn)
  have h_le_7967 : IsPrecomplete (Ideal.span {distinguished_relation_term_1}) (point_valuation_subring e v0) := by
    refine ⟨fun f hf => ?_⟩
    have hf' : ∀ m n : ℕ, m ≤ n →
        e.v.ν (((f m : subfield_of_complex_point e v0) : ℂ) - ((f n : subfield_of_complex_point e v0) : ℂ)) ≤ e.v.ν v0 ^ m :=
      fun m n hmn => (hmem m _).1 (SModEq.sub_mem.1 (hf hmn))
    have projection_intertwines_matrix : ∀ m : ℕ, e.v.ν v0 ^ (ε * m) = e.v.ν (p : ℂ) ^ (m : ℤ) := by
      intro m
      rw [pow_mul, h_lt_346, zpow_natCast]
    let pb := prime_root_extension e ε hε v0 height_cons_one_le_sum
    let y : point_valuation_subring e v0 → IntermediateField.adjoin e.K {v0} :=
      fun x => ⟨((x : subfield_of_complex_point e v0) : ℂ), (x : subfield_of_complex_point e v0).2⟩
    have polynomial_condition_6 : ∀ (x : point_valuation_subring e v0) (i : Fin pb.dim), (pb.basis.repr (y x) i : e.K) ∈ e.W := by
      intro x i
      rw [mem_valuation_ring_iff_val_le_one]
      have := basis_coefficient_valuation_bound e hW ε hε v0 height_cons_one_le_sum (y x) 0
        (by rw [zpow_zero]; exact (mem_point_valuation_subring_iff e v0 x).1 x.2) i
      rwa [zpow_zero] at this
    let g : Fin pb.dim → ℕ → e.W := fun i k => ⟨pb.basis.repr (y (f (ε * k))) i, polynomial_condition_6 _ i⟩
    have h_loc_17199 : ∀ (i : Fin pb.dim) {m n : ℕ}, m ≤ n →
        g i m ≡ g i n [SMOD (IsLocalRing.maximalIdeal e.W ^ m • ⊤ : Submodule e.W e.W)] := by
      intro i m n hmn
      rw [SModEq.sub_mem, mem_maximal_ideal_pow_iff_valuation_le e hW]
      have hsub : (((g i m - g i n : e.W) : e.K) : ℂ) =
          ((pb.basis.repr (y (f (ε * m)) - y (f (ε * n))) i : e.K) : ℂ) := by
        rw [map_sub, Finsupp.sub_apply]
        rfl
      rw [hsub]
      have hb := basis_coefficient_valuation_bound e hW ε hε v0 height_cons_one_le_sum (y (f (ε * m)) - y (f (ε * n))) m ?_ i
      · rwa [zpow_natCast] at hb
      · rw [← projection_intertwines_matrix]
        exact hf' _ _ (Nat.mul_le_mul_left ε hmn)
    choose L hL using fun i => (adic_complete_valuation_ring e hW).toIsPrecomplete.prec' (g i) (fun {m n} hmn => h_loc_17199 i hmn)
    have hL' : ∀ i n, e.v.ν (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) ≤ e.v.ν (p : ℂ) ^ n := by
      intro i n
      exact (mem_maximal_ideal_pow_iff_valuation_le e hW n _).1 (SModEq.sub_mem.1 (hL i n))
    set CompatibleTorsionAction : ℂ := ∑ i : Fin pb.dim, ((L i : e.K) : ℂ) * v0 ^ (i : ℕ) with hLc
    have h_mem_2229 : CompatibleTorsionAction ∈ IntermediateField.adjoin e.K {v0} :=
      sum_mem fun i _ => mul_mem (mem_adjoin_of_mem_base e v0 _ (L i : e.K).2) (pow_mem (mem_adjoin_singleton_self e v0) _)
    have h_le_4778 : e.v.ν CompatibleTorsionAction ≤ 1 := by
      apply valuation_sum_le e _ 1 zero_le_one
      intro i _
      rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow]
      exact mul_le_one₀ ((mem_valuation_ring_iff_val_le_one e _).1 (L i).2) (pow_nonneg (e.v.ν.nonneg _) _)
        (pow_le_one₀ (e.v.ν.nonneg _) h1.le)
    refine ⟨⟨⟨CompatibleTorsionAction, h_mem_2229⟩, (mem_point_valuation_subring_iff e v0 _).2 h_le_4778⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, hmem]
    show e.v.ν (((f n : subfield_of_complex_point e v0) : ℂ) - CompatibleTorsionAction) ≤ e.v.ν v0 ^ n
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((f (ε * n) : subfield_of_complex_point e v0) : ℂ) = ∑ i : Fin pb.dim, ((g i n : e.K) : ℂ) * v0 ^ (i : ℕ) :=
      power_basis_embedding_expansion e (is_integral_of_pow_eq_prime e ε hε v0 height_cons_one_le_sum) (y (f (ε * n)))
    have hsplit : ((f n : subfield_of_complex_point e v0) : ℂ) - CompatibleTorsionAction =
        (((f n : subfield_of_complex_point e v0) : ℂ) - ((f (ε * n) : subfield_of_complex_point e v0) : ℂ)) +
          ∑ i : Fin pb.dim, (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) * v0 ^ (i : ℕ) := by
      rw [hLc]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← parabolic_lie_automorphism_exp_of_nilpotent_ad]
      ring
    rw [hsplit]
    refine (e.v.nonarchimedean_sum_le_one_mul _ _).trans (max_le (hf' _ _ (Nat.le_mul_of_pos_left n hε)) ?_)
    apply valuation_sum_le e _ _ (pow_nonneg h0.le _)
    intro i _
    rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow]
    calc e.v.ν (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) * e.v.ν v0 ^ (i : ℕ)
        ≤ e.v.ν (p : ℂ) ^ n * 1 :=
          mul_le_mul (hL' i n) (pow_le_one₀ h0.le h1.le) (pow_nonneg h0.le _)
            (pow_nonneg (valuation_prime_pos e).le _)
      _ = e.v.ν v0 ^ (ε * n) := by rw [mul_one, pow_mul, h_lt_346]
      _ ≤ e.v.ν v0 ^ n := pow_le_pow_of_le_one h0.le h1.le (Nat.le_mul_of_pos_left n hε)
  exact IsAdicComplete.mk

theorem point_embedding_apply_generator (hW : automorphic_norm_condition_1) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (height_cons_one_le_sum : v0 ^ ε = p)
    (x : subfield_of_complex_point e v0) (h_loc_13692 : x ∈ point_valuation_subring e v0) :
    ∃ P : Polynomial e.W, P.eval₂ ((point_subfield_inclusion e v0).comp e.W.subtype)
      (⟨v0, mem_adjoin_singleton_self e v0⟩ : subfield_of_complex_point e v0) = x := by
  classical
  let pb := prime_root_extension e ε hε v0 height_cons_one_le_sum
  let y : IntermediateField.adjoin e.K {v0} := ⟨(x : ℂ), x.2⟩
  have polynomial_condition_6 : ∀ i : Fin pb.dim, (pb.basis.repr y i : e.K) ∈ e.W := by
    intro i
    rw [mem_valuation_ring_iff_val_le_one]
    have := basis_coefficient_valuation_bound e hW ε hε v0 height_cons_one_le_sum y 0
      (by rw [zpow_zero]; exact (mem_point_valuation_subring_iff e v0 x).1 h_loc_13692) i
    rwa [zpow_zero] at this
  refine ⟨∑ i : Fin pb.dim, C (⟨pb.basis.repr y i, polynomial_condition_6 i⟩ : e.W) * X ^ (i : ℕ), ?_⟩
  apply Subtype.ext
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := power_basis_embedding_expansion e (is_integral_of_pow_eq_prime e ε hε v0 height_cons_one_le_sum) y
  change _ = (y : ℂ)
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  push_cast
  rfl

end

section
variable {p : ℕ} (e : Loc p)

theorem valuation_finset_prod {ι : Type} [DecidableEq ι] (t : ι → ℂ) :
    ∀ s : Finset ι, e.v.ν (∏ i ∈ s, t i) = ∏ i ∈ s, e.v.ν (t i) := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, AbsoluteValue.map_mul, ih]

theorem valuation_sum_lt {ι : Type} [DecidableEq ι] (t : ι → ℂ) (B : ℝ) (hB : 0 < B) :
    ∀ s : Finset ι, (∀ i ∈ s, e.v.ν (t i) < B) → e.v.ν (∑ i ∈ s, t i) < B := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using hB
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (e.v.nonarchimedean_sum_le_one_mul _ _) (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

def alg_hom_of_fixes_base (τ : ℂ ≃+* ℂ) (hτ : ∀ a : e.K, τ a = a) : ℂ →ₐ[e.K] ℂ :=
  { τ.toRingHom with commutes' := fun a => hτ a }

theorem algebraic_aut_of_fixes_base (τ : ℂ ≃+* ℂ) (hτ : ∀ a : e.K, τ a = a) (z : ℂ) (hz : IsAlgebraic e.K z) :
    IsAlgebraic e.K (τ z) := by
  have h := (hz.isIntegral.map (alg_hom_of_fixes_base e τ hτ)).isAlgebraic
  exact h

theorem finite_quotient_fixed_element (hW : automorphic_norm_condition_1) (hG : number_field_prime_condition_16) (Γ : Subgroup (ℂ ≃+* ℂ))
    (hΓ : ∀ τ, τ ∈ Γ ↔ e.OrderedFamilyIso τ ∧ ∀ a ∈ e.K, τ a = a) (Q : Type) [Group Q] [Finite Q] (φ : Γ →* Q)
    (z : ℂ) (hz : IsAlgebraic e.K z) (hfix : ∀ κ : Γ, φ κ = 1 → κ.1 z = z) (h_loc_8439 : z ≠ 0) :
    ∃ k : ℤ, e.v.ν z ^ Nat.card φ.range = e.v.ν (p : ℂ) ^ k := by
  classical
  have : Fintype φ.range := Fintype.ofFinite _
  choose g hg using fun q : φ.range => MonoidHom.mem_range.1 q.2
  have h_loc_8429 : ∀ q, ∀ a : e.K, (g q).1 a = a := fun q a => ((hΓ _).1 (g q).2).2 a a.2
  have h_loc_6318 : ∀ q a, e.v.ν ((g q).1 a) = e.v.ν a := fun q => ((hΓ _).1 (g q).2).1
  set P := ∏ q : φ.range, (g q).1 z with hP
  have hPK : P ∈ e.K := by
    apply mem_base_of_fixed_by_automorphisms e hG
    · have hint : IsIntegral e.K P := by
        rw [hP]
        exact Finset.prod_induction _ (IsIntegral e.K) (fun a b ha hb => ha.mul hb) isIntegral_one
          (fun q _ => (algebraic_aut_of_fixes_base e _ (h_loc_8429 q) z hz).isIntegral)
      exact hint.isAlgebraic
    · intro τ hτ h_loc_21611
      let t : Γ := ⟨τ, (hΓ τ).2 ⟨hτ, fun a ha => h_loc_21611 ⟨a, ha⟩⟩⟩
      have ht : ∀ q : φ.range, τ ((g q).1 z) =
          (g (⟨φ t, MonoidHom.mem_range.2 ⟨t, rfl⟩⟩ * q)).1 z := by
        intro q
        set q' : φ.range := ⟨φ t, MonoidHom.mem_range.2 ⟨t, rfl⟩⟩ * q with hq'
        have hκ : φ ((g q')⁻¹ * (t * g q)) = 1 := by
          rw [map_mul, map_inv, map_mul, hg, hg]
          show (φ t * (q : Q))⁻¹ * (φ t * q) = 1
          exact inv_mul_cancel _
        have h1 := hfix _ hκ
        have h2 : t * g q = g q' * ((g q')⁻¹ * (t * g q)) := (mul_inv_cancel_left _ _).symm
        calc τ ((g q).1 z) = (t * g q).1 z := rfl
          _ = (g q' * ((g q')⁻¹ * (t * g q))).1 z := by rw [← h2]
          _ = (g q').1 (((g q')⁻¹ * (t * g q)).1 z) := rfl
          _ = (g q').1 z := by rw [h1]
      rw [hP, map_prod]
      simp_rw [ht]
      exact Fintype.prod_equiv (Equiv.mulLeft _) _ _ (fun q => rfl)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ h =>
    h_loc_8439 ((g q).1.injective (h.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ := valuation_eq_prime_zpow e hW ⟨P, hPK⟩ (fun h0 => hP0 (by simpa using congrArg Subtype.val h0))
  refine ⟨k, ?_⟩
  change e.v.ν P = _ at hk
  rw [← hk, hP, valuation_finset_prod]
  simp only [h_loc_6318]
  rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

theorem kernel_fixed_field_criterion (hW : automorphic_norm_condition_1) (hG : number_field_prime_condition_16) (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ)
    (height_cons_one_le_sum : v0 ^ ε = p) (d : ℕ) (hd : d ∣ ε) (Γ : Subgroup (ℂ ≃+* ℂ)) (Q : Type) [Group Q] (φ : Γ →* Q)
    (hΓ : ∀ τ, τ ∈ Γ ↔ e.OrderedFamilyIso τ ∧ ∀ a ∈ e.K, τ a = a) (hQ : Nat.card Q ∣ d) (x : ℂ)
    (hx : IsAlgebraic e.K x) (hxf : ∀ τ, φ τ = 1 → τ.1 x = x) :
    x ∈ IntermediateField.adjoin e.K {v0} ∧
      (x ≠ 0 → ∃ r : ℤ, e.v.ν x = e.v.ν v0 ^ ((ε / d : ℕ) * r)) := by
  classical
  have h_lt_346 := valuation_pow_eq_prime e ε v0 height_cons_one_le_sum
  obtain ⟨h0, h1⟩ := valuation_mem_open_unit_interval e ε hε v0 h_lt_346
  have has_matrix_derivative_at_ratio : 0 < d := Nat.pos_of_dvd_of_pos hd hε
  have h_ne_zero_368 : Nat.card Q ≠ 0 := by
    intro h
    rw [h] at hQ
    exact has_matrix_derivative_at_ratio.ne' (Nat.eq_zero_of_zero_dvd hQ)
  have : Finite Q := Nat.finite_of_card_ne_zero h_ne_zero_368
  have h_loc_16318 : Nat.card φ.range ∣ Nat.card Q := Subgroup.card_subgroup_dvd_card _
  have hcd : Nat.card φ.range ∣ d := h_loc_16318.trans hQ
  have h_loc_17041 : Nat.card φ.range ∣ ε := hcd.trans hd
  have hc0 : 0 < Nat.card φ.range := Nat.pos_of_dvd_of_pos h_loc_17041 hε
  have key : ∀ m : ℤ, e.v.ν (p : ℂ) ^ m = e.v.ν v0 ^ ((ε : ℤ) * m) := by
    intro m
    rw [← h_lt_346, zpow_mul, zpow_natCast]
  have h_loc_17555 : ∀ z, IsAlgebraic e.K z → (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → z ≠ 0 →
      ∃ m : ℤ, e.v.ν z = e.v.ν v0 ^ (m * (ε / Nat.card φ.range : ℕ)) := by
    intro z hz hzf h_loc_8439
    obtain ⟨k, hk⟩ := finite_quotient_fixed_element e hW hG Γ hΓ Q φ z hz hzf h_loc_8439
    refine ⟨k, ?_⟩
    apply (pow_left_inj₀ (e.v.ν.nonneg _) (zpow_pos h0 _).le hc0.ne').1
    rw [hk, key, ← zpow_natCast (e.v.ν v0 ^ (k * (ε / Nat.card φ.range : ℕ) : ℤ)), ← zpow_mul]
    congr 1
    have hε' : (ε : ℤ) = (Nat.card φ.range : ℤ) * ((ε / Nat.card φ.range : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' h_loc_17041).symm
    rw [hε']
    ring
  have hres : ∀ τ : ℂ ≃+* ℂ, e.OrderedFamilyIso τ → (∀ a ∈ IntermediateField.adjoin e.K {v0}, τ a = a) →
      ∀ z, IsAlgebraic e.K z → (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → z ≠ 0 → e.v.ν (τ z - z) < e.v.ν z := by
    intro τ hτ h_mem_715 z hz hzf h_loc_8439
    obtain ⟨m, hm⟩ := h_loc_17555 z hz hzf h_loc_8439
    have h_loc_12952 := prime_root_ne_zero e ε hε v0 height_cons_one_le_sum
    have eq_zero_of_rat_mul_integral : v0 ^ (m * (ε / Nat.card φ.range : ℕ)) ≠ 0 := zpow_ne_zero _ h_loc_12952
    have hνf : e.v.ν (v0 ^ (m * (ε / Nat.card φ.range : ℕ))) = e.v.ν z := by rw [map_zpow₀, hm]
    have h_loc_12027 : τ (v0 ^ (m * (ε / Nat.card φ.range : ℕ))) = v0 ^ (m * (ε / Nat.card φ.range : ℕ)) := by
      rw [map_zpow₀, h_mem_715 _ (mem_adjoin_singleton_self e v0)]
    have h_loc_21611 : ∀ a : e.K, τ a = a := fun a => h_mem_715 _ (mem_adjoin_of_mem_base e v0 _ a.2)
    have hzpos : 0 < e.v.ν z := e.v.ν.pos h_loc_8439
    have hu : e.v.ν (z / v0 ^ (m * (ε / Nat.card φ.range : ℕ))) ≤ 1 := by
      rw [map_div₀, hνf, div_self hzpos.ne']
    have hr := valuation_conjugate_sub_lt_one e hW τ hτ h_loc_21611 _ hu
    rw [map_div₀, h_loc_12027, ← sub_div, map_div₀, hνf] at hr
    exact (div_lt_one hzpos).1 hr
  have h_loc_6999 : ∀ t : Γ, ∀ z, (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → ∀ κ : Γ, φ κ = 1 → κ.1 (t.1 z) = t.1 z := by
    intro t z hz κ hκ
    have h2 : φ (t⁻¹ * κ * t) = 1 := by rw [map_mul, map_mul, hκ, mul_one, map_inv, inv_mul_cancel]
    have h3 := hz _ h2
    calc κ.1 (t.1 z) = (t * (t⁻¹ * κ * t)).1 z := by rw [show t * (t⁻¹ * κ * t) = κ * t by group]; rfl
      _ = t.1 ((t⁻¹ * κ * t).1 z) := rfl
      _ = t.1 z := by rw [h3]
  have h_loc_9290 : ∀ τ : ℂ ≃+* ℂ, e.OrderedFamilyIso τ → (∀ a ∈ IntermediateField.adjoin e.K {v0}, τ a = a) →
      τ x = x := by
    intro τ hτ h_mem_715
    have h_loc_21611 : ∀ a : e.K, τ a = a := fun a => h_mem_715 _ (mem_adjoin_of_mem_base e v0 _ a.2)
    let t : Γ := ⟨τ, (hΓ τ).2 ⟨hτ, fun a ha => h_loc_21611 ⟨a, ha⟩⟩⟩
    have h_loc_7783 : φ t ^ d = 1 := by
      obtain ⟨r, hr⟩ := hQ
      rw [hr, pow_mul, pow_card_eq_one', one_pow]
    have htd : (τ ^ d) x = x := hxf (t ^ d) (by rw [map_pow, h_loc_7783])
    by_contra eva_108
    have hy0 : τ x - x ≠ 0 := sub_ne_zero.2 eva_108
    have hyA : IsAlgebraic e.K (τ x - x) :=
      ((algebraic_aut_of_fixes_base e τ h_loc_21611 x hx).isIntegral.sub hx.isIntegral).isAlgebraic
    have hyf : ∀ κ : Γ, φ κ = 1 → κ.1 (τ x - x) = τ x - x := by
      intro κ hκ
      rw [map_sub, hxf κ hκ, h_loc_6999 t x hxf κ hκ]
    have hlt := hres τ hτ h_mem_715 (τ x - x) hyA hyf hy0
    have ten_101 : ∀ i : ℕ, e.v.ν ((τ ^ i) (τ x - x) - (τ x - x)) < e.v.ν (τ x - x) := by
      intro i
      induction i with
      | zero =>
        rw [pow_zero]
        show e.v.ν ((τ x - x) - (τ x - x)) < _
        rw [sub_self, AbsoluteValue.map_zero]
        exact e.v.ν.pos hy0
      | succ i ih =>
        have h3 : (τ ^ (i + 1)) (τ x - x) - (τ x - x) =
            τ ((τ ^ i) (τ x - x) - (τ x - x)) + (τ (τ x - x) - (τ x - x)) := by
          rw [pow_succ']
          show τ ((τ ^ i) (τ x - x)) - (τ x - x) = τ ((τ ^ i) (τ x - x) - (τ x - x)) + (τ (τ x - x) - (τ x - x))
          rw [map_sub τ ((τ ^ i) (τ x - x)) (τ x - x)]
          ring
        rw [h3]
        exact lt_of_le_of_lt (e.v.nonarchimedean_sum_le_one_mul _ _) (max_lt (by rw [hτ]; exact ih) hlt)
    have hsum : ∑ i ∈ Finset.range d, (τ ^ i) (τ x - x) = 0 := by
      have h3 : ∀ i, (τ ^ i) (τ x - x) = (τ ^ (i + 1)) x - (τ ^ i) x := by
        intro i
        rw [map_sub, pow_succ]
        rfl
      rw [Finset.sum_congr rfl (fun i _ => h3 i), Finset.sum_range_sub (fun i => (τ ^ i) x), htd,
        pow_zero]
      exact sub_self x
    have hsplit : ∑ i ∈ Finset.range d, (τ ^ i) (τ x - x) =
        (d : ℂ) * (τ x - x) + ∑ i ∈ Finset.range d, ((τ ^ i) (τ x - x) - (τ x - x)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have h_loc_17394 : e.v.ν ((d : ℂ) * (τ x - x)) = e.v.ν (τ x - x) := by
      rw [AbsoluteValue.map_mul, valuation_nat_eq_one_of_coprime e d ?_, one_mul]
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2
        (Nat.not_dvd_of_pos_of_lt has_matrix_derivative_at_ratio (lt_of_le_of_lt (Nat.le_of_dvd hε hd) hεp)))
    have h_loc_18716 : e.v.ν (∑ i ∈ Finset.range d, ((τ ^ i) (τ x - x) - (τ x - x))) <
        e.v.ν ((d : ℂ) * (τ x - x)) := by
      rw [h_loc_17394]
      exact valuation_sum_lt e _ _ (e.v.ν.pos hy0) _ (fun i _ => ten_101 i)
    have h4 := valuation_add_of_lt e h_loc_18716
    rw [← hsplit, hsum, AbsoluteValue.map_zero, h_loc_17394] at h4
    exact (e.v.ν.pos hy0).ne' h4.symm
  have h_loc_7920 := is_integral_of_pow_eq_prime e ε hε v0 height_cons_one_le_sum
  have : FiniteDimensional e.K (IntermediateField.adjoin e.K {v0}) :=
    IntermediateField.adjoin.finiteDimensional h_loc_7920
  have : Algebra.IsAlgebraic e.K (IntermediateField.adjoin e.K {v0}) := Algebra.IsAlgebraic.of_finite _ _
  refine ⟨mem_field_of_fixed_by_ordered_aut e hG _ x (hx.tower_top (L := IntermediateField.adjoin e.K {v0})) h_loc_9290, fun hx0 => ?_⟩
  obtain ⟨m, hm⟩ := h_loc_17555 x hx hxf hx0
  refine ⟨m * (d / Nat.card φ.range : ℕ), ?_⟩
  rw [hm]
  congr 1
  have h5 : ε / Nat.card φ.range = (ε / d) * (d / Nat.card φ.range) := by
    apply Nat.div_eq_of_eq_mul_left hc0
    rw [mul_assoc, Nat.div_mul_cancel hcd, Nat.div_mul_cancel hd]
  rw [h5]
  push_cast
  ring

end

def restrict_subfield_equiv (F : Subfield ℂ) (g : ℂ ≃+* ℂ) (h1 : ∀ x ∈ F, g x ∈ F) (h2 : ∀ x ∈ F, g.symm x ∈ F) :
    F ≃+* F where
  toFun x := ⟨g x, h1 x x.2⟩
  invFun x := ⟨g.symm x, h2 x x.2⟩
  left_inv x := Subtype.ext (g.symm_apply_apply (x : ℂ))
  right_inv x := Subtype.ext (g.apply_symm_apply (x : ℂ))
  map_mul' x y := Subtype.ext (map_mul g (x : ℂ) (y : ℂ))
  map_add' x y := Subtype.ext (map_add g (x : ℂ) (y : ℂ))

theorem restrict_hom_pow_apply (F : Subfield ℂ) (g : ℂ ≃+* ℂ) (h1 : ∀ x ∈ F, g x ∈ F)
    (h2 : ∀ x ∈ F, g.symm x ∈ F) :
    ∀ (n : ℕ) (x : F), (((restrict_subfield_equiv F g h1 h2 ^ n) x : F) : ℂ) = ((g : ℂ →+* ℂ) ^ n) x := by
  intro n
  induction n with
  | zero =>
    intro x
    rw [pow_zero, pow_zero]
    rfl
  | succ n ih =>
    intro x
    rw [pow_succ, pow_succ]
    exact ih _

theorem hom_pow_apply_eigenvector (τ : ℂ →+* ℂ) (ζ v : ℂ) (hK : τ ζ = ζ) (wed_100 : τ v = ζ * v) :
    ∀ n : ℕ, (τ ^ n) v = ζ ^ n * v := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    show τ ((τ ^ n) v) = _
    rw [ih, map_mul, map_pow, hK, wed_100]
    ring

theorem hom_pow_apply_fixed (τ : ℂ →+* ℂ) (a : ℂ) (h : τ a = a) : ∀ n : ℕ, (τ ^ n) a = a := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    show τ ((τ ^ n) a) = a
    rw [ih, h]

section
variable {p : ℕ} (e : Loc p)

theorem valuation_root_of_unity_sub_one_1 (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (η : ℂ) (hη : η ^ ε = 1) (h_le_3447 : η ≠ 1) :
    e.v.ν (η - 1) = 1 := by
  have h_loc_19673 : e.v.ν η = 1 := by
    have h := congrArg e.v.ν hη
    rw [AbsoluteValue.map_pow, AbsoluteValue.map_one] at h
    exact (pow_eq_one_iff_of_nonneg (e.v.ν.nonneg _) hε.ne').1 h
  have hle : e.v.ν (η - 1) ≤ 1 :=
    (valuation_sub_le_max_1 e η 1).trans (by rw [h_loc_19673, AbsoluteValue.map_one, max_self])
  apply le_antisymm hle
  by_contra hlt
  push Not at hlt
  have hk : ∀ k : ℕ, e.v.ν (η ^ k - 1) < 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h3 : η ^ (k + 1) - 1 = η * (η ^ k - 1) + (η - 1) := by ring
      rw [h3]
      refine lt_of_le_of_lt (e.v.nonarchimedean_sum_le_one_mul _ _) (max_lt ?_ hlt)
      rw [AbsoluteValue.map_mul, h_loc_19673, one_mul]
      exact ih
  have h_loc_24468 : ∑ k ∈ Finset.range ε, η ^ k = 0 := by
    rw [geom_sum_eq h_le_3447, hη, sub_self, zero_div]
  have hsplit : ∑ k ∈ Finset.range ε, η ^ k = (ε : ℂ) + ∑ k ∈ Finset.range ε, (η ^ k - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  have h_loc_2680 : e.v.ν (ε : ℂ) = 1 := valuation_nat_eq_one_of_coprime e ε (Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2 (Nat.not_dvd_of_pos_of_lt hε hεp)))
  have hs : e.v.ν (∑ k ∈ Finset.range ε, (η ^ k - 1)) < e.v.ν (ε : ℂ) := by
    rw [h_loc_2680]
    exact valuation_sum_lt e _ 1 one_pos _ (fun k _ => hk k)
  have h4 := valuation_add_of_lt e hs
  rw [← hsplit, h_loc_24468, AbsoluteValue.map_zero, h_loc_2680] at h4
  exact zero_ne_one h4

end

theorem valued_intermediate_field_criterion : intermediate_field_valuation_of_norm_and_prime := by
  unfold intermediate_field_valuation_of_norm_and_prime exists_base_change_compatible_term
  intro hW hG p e ε hε hεp
  obtain ⟨v0, height_cons_one_le_sum⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) hε
  obtain ⟨h_loc_1633, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ ε := ⟨_, Complex.isPrimitiveRoot_exp ε hε.ne'⟩
  have h_mem_989 : h_loc_1633 ∈ e.K := root_of_unity_mem_base e ε hε hεp hζ.pow_eq_one
  have h_loc_12952 := prime_root_ne_zero e ε hε v0 height_cons_one_le_sum
  have h_ne_zero_1182 : h_loc_1633 ≠ 0 := hζ.ne_zero hε.ne'
  have h_lt_346 := valuation_pow_eq_prime e ε v0 height_cons_one_le_sum
  have h_loc_7920 := is_integral_of_pow_eq_prime e ε hε v0 height_cons_one_le_sum
  have hdim := adjoin_root_power_basis_dim e hW ε hε v0 height_cons_one_le_sum
  obtain ⟨h_loc_5653, h_loc_14326⟩ := valuation_mem_open_unit_interval e ε hε v0 h_lt_346
  obtain ⟨h_lt_532, h_loc_13156, h_loc_21611, h_loc_12933⟩ := exists_ordered_aut_map_root e hW hG ε hε v0 (h_loc_1633 * v0) height_cons_one_le_sum
    (by rw [mul_pow, hζ.pow_eq_one, one_mul, height_cons_one_le_sum])
  have h_loc_8803 : (e.v.σ v0) ^ ε = p := by rw [← map_pow, height_cons_one_le_sum, map_natCast]
  obtain ⟨ρ, h_mem_2123, h_loc_9004, h_loc_1999⟩ := exists_ordered_aut_map_root e hW hG ε hε (e.v.σ v0) v0 h_loc_8803 height_cons_one_le_sum
  have h_loc_20373 : ∀ a : e.K, e.v.σ a = ((e.σ a : e.K) : ℂ) := fun a => (e.hK.1 a).symm
  have h_loc_288 : ∀ a : e.K, e.v.σ.symm a = ((e.σ.symm a : e.K) : ℂ) := fun a =>
    e.v.σ.injective (by rw [RingEquiv.apply_symm_apply, h_loc_20373, RingEquiv.apply_symm_apply])
  have h_loc_17292 : ∀ a : e.K, ρ.symm a = a := fun a => ρ.injective (by rw [RingEquiv.apply_symm_apply, h_loc_9004])
  have h_loc_14027 : ∀ a : e.K, h_lt_532.symm a = a := fun a => h_lt_532.injective (by rw [RingEquiv.apply_symm_apply, h_loc_21611])
  have h_loc_19397 : ∀ a : e.K, (e.v.σ.trans ρ) a ∈ e.K := fun a => by
    show ρ (e.v.σ a) ∈ e.K
    rw [h_loc_20373, h_loc_9004]
    exact (e.σ a).2
  have h_loc_19387 : ∀ a : e.K, (e.v.σ.trans ρ).symm a ∈ e.K := fun a => by
    show e.v.σ.symm (ρ.symm a) ∈ e.K
    rw [h_loc_17292, h_loc_288]
    exact (e.σ.symm a).2
  have h_loc_629 : e.OrderedFamilyIso (e.v.σ.trans ρ) := fun a => by
    show e.v.ν (ρ (e.v.σ a)) = _
    rw [h_mem_2123, (e.v.fr a).1]
  have hst : ∀ g : ℂ ≃+* ℂ, (∀ a : e.K, g a ∈ e.K) → ∀ x ∈ subfield_of_complex_point e v0, g x ∈ subfield_of_complex_point e v0 :=
    fun g hg x hx => map_mem_adjoin_of_generator e ε hε hεp v0 height_cons_one_le_sum h_loc_7920 (g : ℂ →+* ℂ) hg x hx
  have h_loc_12629 : v0 ∈ subfield_of_complex_point e v0 := mem_adjoin_singleton_self e v0
  have h_loc_2754 : h_loc_1633 ∈ subfield_of_complex_point e v0 := mem_adjoin_of_mem_base e v0 _ h_mem_989
  have h_iff_47 : (⟨v0, h_loc_12629⟩ : subfield_of_complex_point e v0) ∈ point_valuation_subring e v0 := (mem_point_valuation_subring_iff e v0 _).2 h_loc_14326.le
  let sF : subfield_of_complex_point e v0 ≃+* subfield_of_complex_point e v0 :=
    restrict_subfield_equiv _ (e.v.σ.trans ρ) (hst _ h_loc_19397) (hst _ h_loc_19387)
  let h_loc_19405 : subfield_of_complex_point e v0 ≃+* subfield_of_complex_point e v0 :=
    restrict_subfield_equiv _ h_lt_532 (hst h_lt_532 (fun a => by rw [h_loc_21611]; exact a.2)) (hst h_lt_532.symm (fun a => by rw [h_loc_14027]; exact a.2))
  let weighted_residue_average : (subfield_of_complex_point e v0)ˣ := Units.mk0 ⟨v0, h_loc_12629⟩ (fun h => h_loc_12952 (congrArg Subtype.val h))
  let h_loc_8722 : (subfield_of_complex_point e v0)ˣ := Units.mk0 ⟨h_loc_1633, h_loc_2754⟩ (fun h => h_ne_zero_1182 (congrArg Subtype.val h))
  have hres : ∀ (g : ℂ ≃+* ℂ), e.OrderedFamilyIso g → (∀ a : e.K, g a = a) → ∀ y : subfield_of_complex_point e v0,
      e.v.ν (y : ℂ) ≤ 1 → e.v.ν (g y - y) < 1 := fun g hg h_loc_8429 y hy => valuation_conjugate_sub_lt_one e hW g hg h_loc_8429 _ hy
  let T : IsTerm p ε e.K (subfield_of_complex_point e v0) :=
    { ι := point_subfield_inclusion e v0
      W := e.W
      O := point_valuation_subring e v0
      ϖ := e.ϖ
      v := weighted_residue_average
      ζ := h_loc_8722
      σ := e.σ
      s := sF
      τ := h_loc_19405
      int := fun a => by
        rw [mem_point_valuation_subring_iff, mem_valuation_ring_iff_val_le_one]
        rfl
      valuation_of_independent_coordinates := ⟨(hW.2 p e).1, ⟨point_ring_is_noetherian e hW ε hε v0 height_cons_one_le_sum, h_iff_47,
              maximal_ideal_eq_span_root e hW ε hε v0 height_cons_one_le_sum ⟨_, h_iff_47⟩ rfl⟩, e.hϖ,
              Subtype.ext (by show v0 ^ ε = ((p : subfield_of_complex_point e v0) : ℂ); rw [height_cons_one_le_sum]; exact (map_natCast (subfield_of_complex_point e v0).subtype p).symm), e.v.hp.1, hε⟩
      tendsto_of_completion_fixed := ⟨adic_complete_valuation_ring e hW, point_ring_is_adic_complete e hW ε hε v0 height_cons_one_le_sum ⟨_, h_iff_47⟩ rfl, (hW.2 p e).2.2.2.2.2.1,
              point_residue_field_is_alg_closed e hW v0⟩
      exists_independent_descent := by
        refine ⟨fun a => Subtype.ext ?_, Subtype.ext h_loc_1999, Subtype.ext h_loc_12933, Subtype.ext (h_loc_21611 ⟨h_loc_1633, h_mem_989⟩),
          ?_, ?_, ?_, ?_⟩
        · show ρ (e.v.σ a) = ((e.σ a : e.K) : ℂ)
          rw [h_loc_20373, h_loc_9004]
        · refine RingEquiv.ext fun x => Subtype.ext ?_
          rw [restrict_hom_pow_apply]
          show ((h_lt_532 : ℂ →+* ℂ) ^ ε) x = (x : ℂ)
          exact agree_on_adjoin_of_agree_on_generator e h_loc_7920 _ (RingHom.id ℂ)
            (fun a => hom_pow_apply_fixed _ _ (h_loc_21611 a) ε) (fun a => rfl)
            (by rw [hom_pow_apply_eigenvector _ h_loc_1633 v0 (h_loc_21611 ⟨h_loc_1633, h_mem_989⟩) h_loc_12933 ε, hζ.pow_eq_one, one_mul]; rfl) _ x.2
        · apply Units.ext
          apply Subtype.ext
          show h_loc_1633 ^ ε = 1
          exact hζ.pow_eq_one
        · intro x
          constructor
          · intro h
            exact ⟨⟨x, primitive_root_adjoin_automorphism e hW ε hε hεp v0 h_lt_346 h_loc_7920 hdim h_loc_1633 hζ h_lt_532 h_loc_21611 h_loc_12933 x x.2
              (congrArg Subtype.val h)⟩, Subtype.ext rfl⟩
          · rintro ⟨a, rfl⟩
            exact Subtype.ext (h_loc_21611 a)
        · intro i hi
          by_contra hnd
          have eva_108 : h_loc_1633 ^ i ≠ 1 := fun h => hnd (hζ.dvd_of_pow_eq_one i h)
          have hη : (h_loc_1633 ^ i) ^ ε = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
          have h1 := valuation_root_of_unity_sub_one_1 e ε hε hεp _ hη eva_108
          rw [mem_point_valuation_subring_iff] at hi
          have hi' : e.v.ν ((h_loc_1633 ^ i - 1) / v0) ≤ 1 := hi
          rw [map_div₀, h1] at hi'
          have := one_lt_one_div h_loc_5653 h_loc_14326
          linarith
      iso := by
        intro x
        refine ⟨?_, ?_, fun hx => ⟨?_, ?_, ?_⟩⟩
        · rw [mem_point_valuation_subring_iff, mem_point_valuation_subring_iff]
          exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (h_loc_629 x))
        · rw [mem_point_valuation_subring_iff, mem_point_valuation_subring_iff]
          exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (h_loc_13156 x))
        · have hx1 := (mem_point_valuation_subring_iff e v0 x).1 hx
          rw [mem_point_valuation_subring_iff]
          show e.v.ν ((ρ (e.v.σ x) - (x : ℂ) ^ p) / v0) ≤ 1
          have hlt : e.v.ν (ρ (e.v.σ x) - (x : ℂ) ^ p) < 1 := by
            have h2 : ρ (e.v.σ x) - (x : ℂ) ^ p = (ρ (e.v.σ x) - e.v.σ x) + (e.v.σ x - (x : ℂ) ^ p) := by ring
            rw [h2]
            refine lt_of_le_of_lt (e.v.nonarchimedean_sum_le_one_mul _ _) (max_lt ?_ ((e.v.fr x).2 hx1))
            exact valuation_conjugate_sub_lt_one e hW ρ h_mem_2123 h_loc_9004 _ (by rw [(e.v.fr x).1]; exact hx1)
          have hmem : ρ (e.v.σ x) - (x : ℂ) ^ p ∈ IntermediateField.adjoin e.K {v0} :=
            sub_mem (hst _ h_loc_19397 x x.2) (pow_mem x.2 _)
          have hle := valuation_le_uniformizer_of_lt_one e hW ε hε v0 height_cons_one_le_sum _ hmem hlt
          rw [map_div₀]
          exact div_le_one_of_le₀ hle (e.v.ν.nonneg _)
        · have hx1 := (mem_point_valuation_subring_iff e v0 x).1 hx
          rw [mem_point_valuation_subring_iff]
          show e.v.ν ((h_lt_532 x - (x : ℂ)) / v0) ≤ 1
          have hlt := valuation_conjugate_sub_lt_one e hW h_lt_532 h_loc_13156 h_loc_21611 _ hx1
          have hmem : h_lt_532 x - (x : ℂ) ∈ IntermediateField.adjoin e.K {v0} :=
            sub_mem (hst h_lt_532 (fun a => by rw [h_loc_21611]; exact a.2) x x.2) x.2
          have hle := valuation_le_uniformizer_of_lt_one e hW ε hε v0 height_cons_one_le_sum _ hmem hlt
          rw [map_div₀]
          exact div_le_one_of_le₀ hle (e.v.ν.nonneg _)
        · exact point_embedding_apply_generator e hW ε hε v0 height_cons_one_le_sum x hx }
  refine ⟨subfield_of_complex_point e v0, T, ⟨fun a => rfl, rfl, rfl, rfl, fun x => mem_point_valuation_subring_iff e v0 x⟩, ?_, ?_⟩
  · intro g hg
    rcases hg with h | h
    · rw [h]
      exact ⟨e.v.σ.trans ρ, h_loc_629, fun x => rfl⟩
    · rw [Set.mem_singleton_iff.1 h]
      exact ⟨h_lt_532, h_loc_13156, fun x => rfl⟩
  · intro d hd Γ Q _ φ hΓ hQ x hx hxf
    exact kernel_fixed_field_criterion e hW hG ε hε hεp v0 height_cons_one_le_sum d hd Γ Q φ hΓ hQ x hx hxf


end finite_scale_index.RankedValueSpace
