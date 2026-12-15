import P.MatrixMeasureMulLe_M51473

namespace ind_102.PolynomialValuation_2

open Polynomial

variable {K K' : Type} [Field K] [Field K'] {p : ℕ} [hp : Fact p.Prime] {O : ValuationSubring K}
  {O' : ValuationSubring K'} {a b : K} {a' b' : K'}

local notation "v" => ValuationSubring.valuation O
local notation "v'" => ValuationSubring.valuation O'

structure SamePowerClasses (a : K) (a' : K') : Prop where
  zero : a = 0 ↔ a' = 0
  cls : ∀ n : ℕ, n ≠ 0 → ∃ (c : ℕ) (y : K) (y' : K'), c ≠ 0 ∧ a = c * y ^ n ∧ a' = c * y' ^ n

theorem SamePowerClasses.symm (h : SamePowerClasses a a') : SamePowerClasses a' a :=
  ⟨h.1.symm, fun n hn => let ⟨c, y, y', h0, h1, h2⟩ := h.2 n hn; ⟨c, y', y, h0, h2, h1⟩⟩

theorem same_power_classes_zero : SamePowerClasses (0 : K) (0 : K') :=
  ⟨by simp, fun n hn => ⟨1, 0, 0, one_ne_zero, by simp [hn], by simp [hn]⟩⟩

theorem SamePowerClasses.mul (h : SamePowerClasses a a') (k : SamePowerClasses b b') : SamePowerClasses (a * b) (a' * b') :=
  ⟨by rw [mul_eq_zero, mul_eq_zero, h.1, k.1], fun n hn => by
    obtain ⟨c, y, y', h0, rfl, rfl⟩ := h.2 n hn
    obtain ⟨d, z, z', com_109, rfl, rfl⟩ := k.2 n hn
    exact ⟨c * d, y * z, y' * z', mul_ne_zero h0 com_109, by push_cast; ring, by push_cast; ring⟩⟩

theorem SamePowerClasses.pow (h : SamePowerClasses a a') (i : ℕ) : SamePowerClasses (a ^ i) (a' ^ i) := by
  induction i with
  | zero => exact ⟨by simp, fun n _ => ⟨1, 1, 1, one_ne_zero, by simp, by simp⟩⟩
  | succ i ih => rw [pow_succ, pow_succ]; exact ih.mul h

variable (h : PadicValuationRingConditions p O) (h' : PadicValuationRingConditions p O')
include h h'

omit hp in
theorem SamePowerClasses.exi_104 (s : SamePowerClasses a a') : SamePowerClasses a⁻¹ a'⁻¹ :=
  ⟨by rw [inv_eq_zero, inv_eq_zero, s.1], fun n hn => by
    obtain ⟨c, y, y', h0, rfl, rfl⟩ := s.2 n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have := zmod_cast_ne_of_lt_seven h h0
    have := zmod_cast_ne_of_lt_seven h' h0
    refine ⟨c ^ n, (c : K)⁻¹ * y⁻¹, (c : K')⁻¹ * y'⁻¹, pow_ne_zero _ h0, ?_, ?_⟩ <;>
      rw [mul_inv, mul_pow, ← mul_assoc, ← inv_pow] <;> congr 1 <;> push_cast <;>
      rw [pow_succ] <;> field_simp <;> simp [*]⟩

theorem SamePowerClasses.coordinate_derivative_of_simple_root (s : SamePowerClasses a a') {n : ℕ} (hn : n ≠ 0) (h1 : ∃ y, y ^ n = a) : ∃ y, y ^ n = a' := by
  obtain ⟨z, hz⟩ := h1
  rcases eq_or_ne a 0 with a0 | a0
  · exact ⟨0, by simp [hn, s.1.1 a0]⟩
  obtain ⟨c, y, y', -, e, rfl⟩ := s.2 n hn
  obtain ⟨w, hw⟩ := exists_pow_smul_integral h h' hn (c := c) ⟨z / y, by
    rw [div_pow, hz, div_eq_iff (right_ne_zero_of_mul (e ▸ a0)), e, Int.cast_natCast]⟩
  exact ⟨w * y', by rw [mul_pow, hw, Int.cast_natCast]⟩

theorem same_power_classes_of_implication (h0 : a = 0 ↔ a' = 0)
    (h1 : ∀ n c : ℕ, n ≠ 0 → (∃ y, y ^ n = c * a) → ∃ y, y ^ n = c * a') : SamePowerClasses a a' :=
  ⟨h0, fun n hn => by
    obtain ⟨c, y, c0, e⟩ := exists_limit_model_of_coprime_sequences h hn a
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    obtain ⟨z, hz⟩ := h1 _ (c ^ n) hn ⟨c * y, by rw [e, Nat.succ_eq_add_one]; push_cast; ring⟩
    have := zmod_cast_ne_of_lt_seven h' c0
    refine ⟨c, y, z / c, c0, e, ?_⟩
    rw [div_pow, hz, pow_succ]
    push_cast
    field_simp⟩

omit hp in
theorem same_power_classes_of_approximation (h1 : ∀ n : ℕ, n ≠ 0 → ∃ b b', SamePowerClasses b b' ∧ v (a - b) < v (n ^ 2 * b) ∧
    v' (a' - b') < v' (n ^ 2 * b')) : SamePowerClasses a a' := by
  constructor
  · obtain ⟨b, b', -, e, e'⟩ := h1 1 one_ne_zero
    refine iff_of_false ?_ ?_ <;> rintro rfl
    · simp at e
    · simp at e'
  · intro n hn
    obtain ⟨b, b', s, e, e'⟩ := h1 n hn
    obtain ⟨w, rfl⟩ := square_corner_bounds_pow h e
    obtain ⟨w', rfl⟩ := square_corner_bounds_pow h' e'
    obtain ⟨c, y, y', h0, rfl, rfl⟩ := s.2 n hn
    exact ⟨c, y * w, y' * w', h0, by ring, by ring⟩

variable {k : Type} [Field k] [Algebra k K] [Algebra k K']

local notation "ι" => algebraMap k K
local notation "ι'" => algebraMap k K'

variable (hs : ∀ c : k, SamePowerClasses (algebraMap k K c) (algebraMap k K' c))
include hs

theorem valuation_le_iff_inv_mul_mem_comap (c d : k) : v (ι c) ≤ v (ι d) ↔ v' (ι' c) ≤ v' (ι' d) := by
  have := hs (d ^ (p + 1) + p * c ^ (p + 1))
  simp only [map_add, map_mul, map_pow, map_natCast] at this
  rw [valuation_le_iff_exists_power h, valuation_le_iff_exists_power h']
  exact ⟨this.coordinate_derivative_of_simple_root h h' p.succ_ne_zero, this.symm.coordinate_derivative_of_simple_root h' h p.succ_ne_zero⟩

theorem norm_lt_one_iff_mem_of_fraction (c d : k) : v (ι c) < v (ι d) ↔ v' (ι' c) < v' (ι' d) := by
  rw [← not_le, ← not_le, valuation_le_iff_inv_mul_mem_comap h h' hs]

omit hp h h' hs in
theorem valuation_monomial_lt_comparison {L Γ : Type} [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation L Γ) {y : L} (hy : y ≠ 0) (c : k) {d : k} (hd : d ≠ 0) (i m : ℕ) :
    (w (algebraMap k L c * y ^ i) < w (algebraMap k L d * y ^ (i + m)) ↔
      w (algebraMap k L (c / d)) < w (y ^ m)) ∧
    (w (algebraMap k L d * y ^ (i + m)) < w (algebraMap k L c * y ^ i) ↔
      w (y ^ m) < w (algebraMap k L (c / d))) := by
  have d0 := (_root_.map_ne_zero (algebraMap k L)).2 hd
  have h0 := mul_ne_zero d0 (pow_ne_zero i hy)
  rw [show algebraMap k L c * y ^ i = algebraMap k L (c / d) * (algebraMap k L d * y ^ i) by
      rw [map_div₀]; field_simp,
    show algebraMap k L d * y ^ (i + m) = y ^ m * (algebraMap k L d * y ^ i) by ring]
  exact ⟨valuation_mul_lt_one_of_le_of_lt_1 h0, valuation_mul_lt_one_of_le_of_lt_1 h0⟩

theorem prime_quotient_substitution_relations {y : K} {y' : K'} (s : SamePowerClasses y y') (frame_residual : y ≠ 0) {n : ℕ}
    (field_tower_derivation_property_of_uniformity : ∀ m, m ≠ 0 → m < n → ∀ c, v (y ^ m) ≠ v (ι c))
    (cut : ∀ m, m ≠ 0 → ∀ c, (v (ι c) < v (y ^ m) → v' (ι' c) < v' (y' ^ m)) ∧
      (v (y ^ m) < v (ι c) → v' (y' ^ m) < v' (ι' c))) {g : k[X]} (hg : g.natDegree < n) :
    SamePowerClasses (aeval y g) (aeval y' g) := by
  rcases eq_or_ne g 0 with rfl | symmetric_shear_conjugation
  · simpa using same_power_classes_zero
  have exists_valuation_parameter := mt s.1.2 frame_residual
  have key : ∀ i j, i ≠ j → i < n → j < n → ∀ c d : k, c ≠ 0 → d ≠ 0 →
      v (ι c * y ^ i) ≠ v (ι d * y ^ j) ∧
      (v (ι c * y ^ i) < v (ι d * y ^ j) → v' (ι' c * y' ^ i) < v' (ι' d * y' ^ j)) := by
    intro i j hij hi hj c d hc hd
    rcases lt_or_gt_of_ne hij with l | l
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l.le
      rw [ne_iff_lt_or_gt, (valuation_monomial_lt_comparison v frame_residual c hd i m).1, (valuation_monomial_lt_comparison v frame_residual c hd i m).2,
        (valuation_monomial_lt_comparison v' exists_valuation_parameter c hd i m).1]
      exact ⟨(field_tower_derivation_property_of_uniformity m (by omega) (by omega) _).symm.lt_or_gt, (cut m (by omega) _).1⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l.le
      rw [ne_iff_lt_or_gt, (valuation_monomial_lt_comparison v frame_residual d hc j m).1, (valuation_monomial_lt_comparison v frame_residual d hc j m).2,
        (valuation_monomial_lt_comparison v' exists_valuation_parameter d hc j m).2]
      exact ⟨(field_tower_derivation_property_of_uniformity m (by omega) (by omega) _).lt_or_gt, (cut m (by omega) _).2⟩
  obtain ⟨i, hi, hm⟩ := g.support.exists_max_image (fun i => v (ι (g.coeff i) * y ^ i))
    (support_nonempty.2 symmetric_shear_conjugation)
  have lt : ∀ j ∈ g.support, j < n := fun j hj => (le_natDegree_of_mem_supp j hj).trans_lt hg
  have nz : ∀ {N : ℕ}, N ≠ 0 → (N : k) * g.coeff i ≠ 0 := fun hN => mul_ne_zero
    (fun e => zmod_cast_ne_of_lt_seven h hN (by rw [← map_natCast ι, e, map_zero])) (mem_support_iff.1 hi)
  refine same_power_classes_of_approximation h h' fun N hN => ⟨_, _, (hs (g.coeff i)).mul (s.pow i), ?_⟩
  have N2 := pow_ne_zero 2 hN
  have h1 : ∀ j ∈ g.support.erase i,
      v (ι (g.coeff j) * y ^ j) < v (ι ((N ^ 2 : ℕ) * g.coeff i) * y ^ i) := by
    intro j hj
    obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := Finset.mem_erase.1 hj
    by_contra h2
    rw [not_lt, map_mul ι, map_natCast, mul_assoc, map_mul, valuation_nat_eq_prime_power h N2, ← map_mul] at h2
    obtain ⟨t, ht⟩ := exists_nonzero_valuation_between_bounds h h2 (hm j deriv_eq_sub_base_value)
    refine (key j i derivation_coordinate_eq_sum (lt j deriv_eq_sub_base_value) (lt i hi) _ _ (mem_support_iff.1 deriv_eq_sub_base_value)
      (nz (pow_ne_zero t hp.out.ne_zero))).1 ?_
    rw [ht, map_mul ι, map_natCast, Nat.cast_pow, mul_assoc]
  have h2 := fun j hj => (key j i (Finset.mem_erase.1 hj).1 (lt j (Finset.mem_erase.1 hj).2)
    (lt i hi) _ _ (mem_support_iff.1 (Finset.mem_erase.1 hj).2) (nz N2)).2 (h1 j hj)
  have h3 := (v).map_sum_lt ((v).ne_zero_iff.2
    (mul_ne_zero ((_root_.map_ne_zero ι).2 (nz N2)) (pow_ne_zero i frame_residual))) h1
  have h4 := (v').map_sum_lt ((v').ne_zero_iff.2
    (mul_ne_zero ((_root_.map_ne_zero ι').2 (nz N2)) (pow_ne_zero i exists_valuation_parameter))) h2
  rw [Finset.sum_erase_eq_sub hi, map_mul (algebraMap k _), map_natCast, Nat.cast_pow,
    mul_assoc] at h3 h4
  simp only [aeval_def, eval₂_eq_sum, sum_def]
  exact ⟨h3, h4⟩

variable (hmax : ∀ (y : K) (y' : K'), IsAlgebraic k y →
  (∀ g : k[X], SamePowerClasses (aeval y g) (aeval y' g)) → y ∈ Set.range (algebraMap k K))
include hmax

theorem integral_factor_of_commuting_transform {y : K} (hy : ∃ n, n ≠ 0 ∧ ∃ c, v (y ^ n) = v (ι c)) : ∃ c, v y = v (ι c) := by
  classical
  rcases eq_or_ne y 0 with rfl | frame_residual
  · exact ⟨0, by simp⟩
  obtain ⟨hn, c, hc⟩ := Nat.find_spec hy
  have field_tower_derivation_property_of_uniformity : ∀ m, m ≠ 0 → m < Nat.find hy → ∀ c, v (y ^ m) ≠ v (ι c) :=
    fun m m0 hm c e => Nat.find_min hy hm ⟨m0, c, e⟩
  generalize Nat.find hy = n at *
  have h0 := (v).ne_zero_iff.2 (pow_ne_zero n frame_residual)
  obtain ⟨a, w, hw, e⟩ := unit_eq_nat_mul_power h hn (a := y ^ n / ι c) (by rw [map_div₀, ← hc, div_self h0])
  rw [div_eq_iff ((v).ne_zero_iff.1 (hc ▸ h0))] at e
  have wei_121 : w ≠ 0 := by rintro rfl; simp at hw
  obtain ⟨z, d, hz, hd⟩ : ∃ z d, v z = v y ∧ z ^ n = ι d :=
    ⟨y / w, a * c, by simp [hw], by rw [div_pow, e, map_mul, map_natCast]; field_simp⟩
  have z0 : z ≠ 0 := by rintro rfl; exact frame_residual (by simpa using hz.symm)
  have ex : ∀ N, N ≠ 0 → ∃ z' ∈ (nthRoots n (ι' d)).toFinset, ∃ (c : ℕ) (t : K) (t' : K'),
      c ≠ 0 ∧ z = c * t ^ N ∧ z' = c * t' ^ N := fun N hN => by
    obtain ⟨c, t, c0, e⟩ := exists_limit_model_of_coprime_sequences h hN z
    have := zmod_cast_ne_of_lt_seven h c0
    have := zmod_cast_ne_of_lt_seven h' c0
    obtain ⟨t', ht⟩ := (hs (d / c ^ n)).coordinate_derivative_of_simple_root h h' (mul_ne_zero hN hn) ⟨t, by
      rw [map_div₀, ← hd, e, map_pow, map_natCast, mul_pow, pow_mul]; field_simp⟩
    refine ⟨_, ?_, c, t, t', c0, e, rfl⟩
    rw [Multiset.mem_toFinset, mem_nthRoots (Nat.pos_of_ne_zero hn), mul_pow, ← pow_mul, ht,
      map_div₀, map_pow, map_natCast]
    field_simp
  obtain ⟨z', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ : ∃ z' ∈ (nthRoots n (ι' d)).toFinset, ∀ N, N ≠ 0 →
      ∃ (c : ℕ) (t : K) (t' : K'), c ≠ 0 ∧ z = c * t ^ N ∧ z' = c * t' ^ N := by
    by_contra h1
    simp only [not_exists (p := fun z' => _ ∧ ∀ _, _), not_and, not_forall, exists_prop] at h1
    choose! N exists_symplectic_action_with_shift N2 using h1
    obtain ⟨z', map_zeta_ratio_inv_action, c, t, t', c0, e, e'⟩ := ex _ (Finset.prod_ne_zero_iff.2 exists_symplectic_action_with_shift)
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem N map_zeta_ratio_inv_action
    rw [hq, pow_mul'] at e e'
    exact N2 z' map_zeta_ratio_inv_action ⟨c, _, _, c0, e, e'⟩
  rw [Multiset.mem_toFinset, mem_nthRoots (Nat.pos_of_ne_zero hn)] at map_zeta_ratio_inv_action
  have s : SamePowerClasses z z' := ⟨by rw [← pow_eq_zero_iff hn, hd, ← pow_eq_zero_iff hn (a := z'), map_zeta_ratio_inv_action,
    (hs d).1], determinant_product_equations_of_fintype⟩
  have hm := monic_X_pow_sub_C d hn
  have r1 : aeval z (X ^ n - C d) = 0 := by simp [hd]
  have r2 : aeval z' (X ^ n - C d) = 0 := by simp [map_zeta_ratio_inv_action]
  obtain ⟨c, hc⟩ := hmax z z' ⟨_, hm.ne_zero, r1⟩ fun g => by
    rw [← aeval_modByMonic_eq_self_of_root (p := g) r1, ← aeval_modByMonic_eq_self_of_root (p := g) r2]
    refine prime_quotient_substitution_relations h h' hs s z0 (n := n) (fun m a b c => by
      rw [map_pow, hz, ← map_pow]; exact field_tower_derivation_property_of_uniformity m a b c) (fun m _ c => ?_) ?_
    · rw [← norm_pow_sub_pow_lt_one hn, ← norm_pow_sub_pow_lt_one hn (a := z ^ m), ← norm_pow_sub_pow_lt_one hn (a := ι' c), ← norm_pow_sub_pow_lt_one hn (a := z' ^ m),
        pow_right_comm, pow_right_comm z', hd, map_zeta_ratio_inv_action]
      simp only [← map_pow (algebraMap k _), norm_lt_one_iff_mem_of_fraction h h' hs, imp_self, and_self]
    · refine (natDegree_modByMonic_lt g hm fun e => hn ?_).trans_eq natDegree_X_pow_sub_C
      rw [← natDegree_X_pow_sub_C (n := n) (r := d), e, natDegree_one]
  exact ⟨c, by rw [hc, hz]⟩

theorem exists_valuation_power_representative {n : ℕ} (hn : n ≠ 0) (c : k) : ∃ i < n, ∃ w, v (ι c) = v (ι (p ^ i * w ^ n)) := by
  obtain ⟨i, hi, y, e⟩ := rel_index_bound_and_finite_cover h hn (ι c)
  obtain ⟨w, hw⟩ := integral_factor_of_commuting_transform h h' hs hmax (y := y) ⟨n, hn, c / p ^ i, by
    rw [map_div₀, map_div₀, e, map_pow ι, map_natCast, ← map_div₀,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (prime_cast_ne_zero h))]⟩
  exact ⟨i, hi, w, by simp [e, hw]⟩

end ind_102.PolynomialValuation_2
